module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2605_09569.AdaptiveTests
public import Papers.arxiv_2605_09569.Model
public import Papers.arxiv_2605_09569.UpperBoundTests

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2605_09569.AdaptiveConstituents
import Papers.arxiv_2605_09569.AdaptiveMaxTrunc
import Papers.arxiv_2605_09569.LowerBoundCore
import Papers.arxiv_2605_09569.TruncatedChiSq
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Analytical Helpers for the Proposition 2 Shape Counterexample

Provides reusable matrix-normal concentration, projection, $\chi^2$-divergence, and shift
inequalities inside `Papers.arxiv_2605_09569` supporting the genuine-carrier refutation of
literal Proposition 2 (`\label{prop_ada_ub}`, lines 450–455 of `arXiv:2605.09569v2`) in
`AdaptiveProp2Counterexample.lean`.

## Main declarations

* `prob_sum_truncSqTerm_null_le_of_bounds`: generalized $(c_0, v_0)$ sub-Gamma null tail bound
  for centered truncated $\chi^2$ column sums.
* `prob_sub_sum_truncSqTerm_ge_le_p2`: sub-threshold shift Chebyshev inequality for column sums.
* `colMeanMat`, `rowMeanMat`, `map_colMeanMat_priorMixture`, `map_rowMeanMat_priorMixture`,
  `priorMixture_one_row_real_le_obsLaw`: linear/dense matrix-mean projections and $1 \times d$
  $\chi^2$-divergence total variation control.
* `prob_sub_sum_truncSqTerm_row_chernoff_le`: pointwise quadratic shift bound and $\chi^2$ Chernoff
  inequality for sparse row-sum shifts.

## Source correspondence

* Supports Section 3.1, Proposition 2 (`\label{prop_ada_ub}`, `arXiv:2605.09569v2` lines 450–455).
-/

public section

namespace Papers.arxiv_2605_09569

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Generalized Sub-Gamma Bound and Sub-Threshold Shift Chebyshev Inequality -/
section GeneralizedSubGamma

private lemma abs_gt_eq_Iio_union_Ioi_p2 (τ : ℝ) :
    {x : ℝ | τ < |x|} = Set.Iio (-τ) ∪ Set.Ioi τ := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs, lt_neg]
  tauto

private lemma disjoint_Iio_neg_Ioi_p2 {τ : ℝ} (hτ : 0 ≤ τ) :
    Disjoint (Set.Iio (-τ)) (Set.Ioi τ) :=
  Set.disjoint_left.mpr fun x h1 h2 ↦ by rw [Set.mem_Iio] at h1; rw [Set.mem_Ioi] at h2; linarith

private lemma setIntegral_Iio_neg_eq_Ioi_of_even_p2 {f : ℝ → ℝ} (hf : Measurable f)
    (heven : ∀ x, f (-x) = f x) (τ : ℝ) :
    ∫ x in Set.Iio (-τ), f x ∂gaussianReal 0 1 = ∫ x in Set.Ioi τ, f x ∂gaussianReal 0 1 := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  conv_lhs => rw [show gaussianReal (0 : ℝ) 1 = (gaussianReal 0 1).map Neg.neg from by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1)).symm]
  rw [integral_map (by fun_prop) (hf.indicator measurableSet_Iio).aestronglyMeasurable]
  congr 1 with x; simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff]
  split_ifs <;> simp [heven x]

private lemma setIntegral_gaussianReal_zero_one_eq_p2 {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℝ → ℝ) :
    ∫ x in s, f x ∂gaussianReal 0 1 = ∫ x in s, gaussianPDFReal 0 1 x * f x := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, ← Set.indicator_mul_right]; exact integral_indicator hs

private lemma integral_gaussianReal_zero_one_of_even_vanish_p2 {f : ℝ → ℝ} {τ : ℝ}
    (hf : Measurable f) (heven : ∀ x, f (-x) = f x) (hvan : ∀ x, |x| ≤ τ → f x = 0)
    (hint : Integrable f (gaussianReal 0 1)) (hτ : 0 ≤ τ) :
    ∫ x, f x ∂gaussianReal 0 1 = 2 * ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x * f x := by
  classical
  have hind : f = {x : ℝ | τ < |x|}.indicator f := by
    ext x; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hx
    · rfl
    · exact hvan x (not_lt.mp hx)
  conv_lhs => rw [hind]
  rw [integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
    abs_gt_eq_Iio_union_Ioi_p2,
    setIntegral_union (disjoint_Iio_neg_Ioi_p2 hτ) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, setIntegral_Iio_neg_eq_Ioi_of_even_p2 hf heven τ, ← two_mul,
    setIntegral_gaussianReal_zero_one_eq_p2 measurableSet_Ioi]

private lemma measureReal_Ioi_gaussianReal_zero_one_eq_p2 (τ : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi τ) = ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      gaussianPDFReal_nonneg _ _ _)]

private lemma exp_sub_one_sub_le_sq_div_two_mul_exp_p2 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y - 1 - y ≤ y ^ 2 / 2 * Real.exp y := by
  have hs : HasSum (fun n : ℕ ↦ y ^ n / Nat.factorial n) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  have hs2 : HasSum (fun n : ℕ ↦ y ^ (n + 2) / Nat.factorial (n + 2)) (Real.exp y - 1 - y) := by
    simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hs
  refine hasSum_le (fun n ↦ ?_) hs2 (hs.mul_left (y ^ 2 / 2))
  have hfac : (2 * Nat.factorial n : ℝ) ≤ Nat.factorial (n + 2) := by
    have hnat : 2 * Nat.factorial n ≤ Nat.factorial (n + 2) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact_mod_cast hnat
  rw [pow_add, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc y ^ n * y ^ 2 * (2 * Nat.factorial n) = y ^ 2 * y ^ n * (2 * Nat.factorial n) := by ring
    _ ≤ y ^ 2 * y ^ n * Nat.factorial (n + 2) := by gcongr

private lemma integral_Ioi_mul_add_sq_exp_p2 {a c τ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hτ : 0 ≤ τ) :
    IntegrableOn
        (fun x : ℝ ↦ x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
        (Set.Ioi τ) ∧
      ∫ x in Set.Ioi τ, x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) =
        a / (2 * c) + 1 / c ^ 3 := by
  let F : ℝ → ℝ := fun x ↦
    -(a / (2 * c) + (x ^ 2 - τ ^ 2) ^ 2 / (2 * c) + (x ^ 2 - τ ^ 2) / c ^ 2 + 1 / c ^ 3) *
      Real.exp (-c * (x ^ 2 - τ ^ 2))
  have hderiv : ∀ x ∈ Set.Ici τ,
      HasDerivAt F (x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) x :=
    fun x _ ↦ by
      have hu : HasDerivAt (fun y : ℝ ↦ y ^ 2 - τ ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).sub_const (τ ^ 2)).congr_deriv (by ring)
      have hp : HasDerivAt
          (fun y : ℝ ↦ -(a / (2 * c) + (y ^ 2 - τ ^ 2) ^ 2 / (2 * c) +
            (y ^ 2 - τ ^ 2) / c ^ 2 + 1 / c ^ 3))
          (-((2 * (x ^ 2 - τ ^ 2) * (2 * x)) / (2 * c) + (2 * x) / c ^ 2)) x := by
        convert (((((hu.pow 2).div_const (2 * c)).const_add
          (a / (2 * c))).add (hu.div_const (c ^ 2))).add_const (1 / c ^ 3)).neg using 1
        simp [pow_one]
      convert hp.mul ((hu.const_mul (-c)).exp) using 1; field_simp; ring
  have hnonneg : ∀ x ∈ Set.Ioi τ,
      0 ≤ x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := fun x hx ↦ by
    have hx0 : 0 ≤ x := hτ.trans hx.out.le; positivity
  have hcu : Tendsto (fun x : ℝ ↦ c * (x ^ 2 - τ ^ 2)) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add
      (tendsto_const_nhds (x := -(τ ^ 2)))).const_mul_atTop hc
  have hlim0 : Tendsto (fun x : ℝ ↦ Real.exp (-c * (x ^ 2 - τ ^ 2))) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcu).congr fun x ↦ by simp [neg_mul]
  have hlim1 : Tendsto (fun x : ℝ ↦ (x ^ 2 - τ ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hcu).const_mul c⁻¹
    rw [mul_zero] at h
    exact h.congr fun x ↦ by simp only [Function.comp_apply, pow_one, neg_mul]; field_simp
  have hlim2 : Tendsto (fun x : ℝ ↦ (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (-c * (x ^ 2 - τ ^ 2)))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hcu).const_mul (c ^ 2)⁻¹
    rw [mul_zero] at h
    exact h.congr fun x ↦ by simp only [Function.comp_apply, neg_mul]; field_simp
  have hlimF : Tendsto F atTop (𝓝 0) := by
    have hsum := (((hlim0.const_mul (-(a / (2 * c) + 1 / c ^ 3))).sub
      (hlim2.const_mul (1 / (2 * c)))).sub (hlim1.const_mul (1 / c ^ 2)))
    simpa only [sub_zero, mul_zero] using hsum.congr fun x ↦ by dsimp [F]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlimF, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlimF, zero_sub]
  dsimp [F]; simp [sub_self]

private lemma integral_Ioi_add_sq_exp_le_p2 {a c τ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hτ : 1 ≤ τ) :
    IntegrableOn (fun x : ℝ ↦ (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
        (Set.Ioi τ) ∧
      ∫ x in Set.Ioi τ, (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) ≤
        a / (2 * c) + 1 / c ^ 3 := by
  obtain ⟨hint, heq⟩ := integral_Ioi_mul_add_sq_exp_p2 ha hc (zero_le_one.trans hτ)
  have hpt : ∀ x ∈ Set.Ioi τ,
      (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) ≤
        x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := fun x hx ↦ by
    have hx1 : 1 ≤ x := hτ.trans hx.out.le
    calc (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))
        = 1 * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := by ring
      _ ≤ x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := by gcongr
  have hint' : IntegrableOn
      (fun x : ℝ ↦ (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) (Set.Ioi τ) :=
    hint.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x hx)
  exact ⟨hint', heq ▸ setIntegral_mono_on hint' hint measurableSet_Ioi hpt⟩

private lemma inv_sqrt_two_pi_le_half_p2 : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
  have hsqrt : (2 : ℝ) < √(2 * Real.pi) := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt.le

private lemma truncSqTerm_mgf_rem_le_p2 {τ t x : ℝ} (hτ : 1 ≤ τ) (ht : 0 ≤ t) (hx : τ < x) :
    Real.exp (t * truncSqTerm τ x) - 1 - t * truncSqTerm τ x ≤
      2 * t ^ 2 + (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)) := by
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  rw [truncSqTerm_of_lt (hx.trans_le (le_abs_self x))]
  rcases le_or_gt (x ^ 2) (nuTau τ) with hle | hgt
  · have hexp := Real.exp_le_one_add_add_sq_div_two_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hle))
    have hdiff : (x ^ 2 - nuTau τ) ^ 2 ≤ 4 := by
      have : τ ^ 2 < x ^ 2 := by nlinarith
      have h1 : 0 ≤ nuTau τ - x ^ 2 := sub_nonneg.mpr hle
      have h2 : nuTau τ - x ^ 2 ≤ 2 := by linarith [nuTau_lt_tau_sq_add_two hτ0]
      nlinarith
    have hsq : (t * (x ^ 2 - nuTau τ)) ^ 2 / 2 ≤ 2 * t ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg t]
    have : 0 ≤ (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)) := by positivity
    linarith
  · have h1 : x ^ 2 - nuTau τ ≤ x ^ 2 - τ ^ 2 := by linarith [tau_sq_lt_nuTau hτ0]
    have h2 : 0 ≤ x ^ 2 - nuTau τ := sub_nonneg.mpr hgt.le
    have hpow : (t * (x ^ 2 - nuTau τ)) ^ 2 / 2 ≤ (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 := by
      rw [mul_pow, mul_div_right_comm]; gcongr
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 ht)
    calc Real.exp (t * (x ^ 2 - nuTau τ)) - 1 - t * (x ^ 2 - nuTau τ)
        ≤ (t * (x ^ 2 - nuTau τ)) ^ 2 / 2 * Real.exp (t * (x ^ 2 - nuTau τ)) :=
          exp_sub_one_sub_le_sq_div_two_mul_exp_p2 (mul_nonneg ht h2)
      _ ≤ (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)) :=
          mul_le_mul hpow hexp_le (Real.exp_nonneg _) (by positivity)
      _ ≤ 2 * t ^ 2 + (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)) := by
          linarith [sq_nonneg t]

private lemma hasSubGammaMGF_truncSqTerm_of_bounds {τ c₀ v₀ : ℝ} (hτ : 1 ≤ τ) (hc₀ : 2 < c₀)
    (hv₀ : 2 * (2 + (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹) ≤ v₀) :
    HasSubGammaMGF (truncSqTerm τ) ⟨v₀ * Real.exp (-τ ^ 2 / 2), by
      have : 0 ≤ (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ := by positivity
      have hv_nn : 0 ≤ v₀ := by linarith
      exact mul_nonneg hv_nn (Real.exp_nonneg _)⟩ ⟨c₀, by linarith⟩ (gaussianReal 0 1) := by
  have hc₀_pos : 0 < c₀ := by linarith
  have hdelta_pos : 0 < (c₀ - 2) / (2 * c₀) := by positivity
  have hv_pos : 0 < v₀ := by
    have : 0 ≤ (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ := by positivity
    linarith
  have hint_exp : ∀ t : ℝ, 0 ≤ t → c₀ * t < 1 →
      Integrable (fun x ↦ Real.exp (t * truncSqTerm τ x)) (gaussianReal 0 1) := by
    intro t ht hct
    have ht_half : t < 1 / 2 := by nlinarith
    have hsq_mem : t ∈ integrableExpSet (fun x : ℝ ↦ 1 * x ^ 2) (gaussianReal 0 1) := by
      rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]; linarith
    have hnu : 0 ≤ nuTau τ := nuTau_nonneg τ
    refine hsq_mem.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    rcases lt_or_ge τ |x| with h | h
    · rw [truncSqTerm_of_lt h]; dsimp only; nlinarith
    · rw [truncSqTerm_of_le h, mul_zero]; dsimp only; positivity
  refine hasSubGammaMGF_iff.mpr ⟨hint_exp, fun t ht hct ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hct' : c₀ * t < 1 := hct
  have h1_2t : 0 < (1 - 2 * t) / 2 := by nlinarith
  let R : ℝ → ℝ := fun x ↦ Real.exp (t * truncSqTerm τ x) - 1 - t * truncSqTerm τ x
  have hint1 : Integrable (fun x ↦ Real.exp (t * truncSqTerm τ x) - 1) (gaussianReal 0 1) :=
    (hint_exp t ht hct').sub (integrable_const 1)
  have hR_int : Integrable R (gaussianReal 0 1) :=
    hint1.sub ((integrable_truncSqTerm_gaussianReal τ 0).const_mul t)
  have hmgf_sub : mgf (truncSqTerm τ) (gaussianReal 0 1) t - 1 = ∫ x, R x ∂gaussianReal 0 1 := by
    rw [mgf, integral_sub (f := fun x ↦ Real.exp (t * truncSqTerm τ x) - 1)
        (g := fun x ↦ t * truncSqTerm τ x) hint1
        ((integrable_truncSqTerm_gaussianReal τ 0).const_mul t),
      integral_sub (f := fun x ↦ Real.exp (t * truncSqTerm τ x)) (g := fun _ : ℝ ↦ (1 : ℝ))
        (hint_exp t ht hct') (integrable_const 1),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
      integral_const_mul, integral_truncSqTerm_gaussianReal_zero, mul_zero, sub_zero]
  have hR_split : ∫ x, R x ∂gaussianReal 0 1 =
      2 * ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x * R x :=
    integral_gaussianReal_zero_one_of_even_vanish_p2 (by fun_prop) (fun x ↦ by simp [R])
      (fun x hx ↦ by simp [R, truncSqTerm_of_le hx]) hR_int (zero_le_one.trans hτ)
  let c : ℝ := (1 - 2 * t) / 2
  let M : ℝ → ℝ := fun x ↦ 2 * t ^ 2 * gaussianPDFReal 0 1 x +
    (t ^ 2 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) *
      ((0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
  obtain ⟨hM_int2, hM_bd2⟩ := integral_Ioi_add_sq_exp_le_p2 le_rfl h1_2t hτ
  have hM_int : IntegrableOn M (Set.Ioi τ) :=
    ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _).add (hM_int2.const_mul _)
  have hpt : ∀ x ∈ Set.Ioi τ, gaussianPDFReal 0 1 x * R x ≤ M x := fun x hx ↦ by
    refine (mul_le_mul_of_nonneg_left (truncSqTerm_mgf_rem_le_p2 hτ ht hx.out)
      (gaussianPDFReal_nonneg 0 1 x)).trans_eq ?_
    have hexp_eq : gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - τ ^ 2)) =
        (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add, mul_assoc,
        ← Real.exp_add]
      congr 2; dsimp [c]; ring
    dsimp [M]
    calc gaussianPDFReal 0 1 x *
          (2 * t ^ 2 + t ^ 2 / 2 * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)))
        = 2 * t ^ 2 * gaussianPDFReal 0 1 x + t ^ 2 / 2 * (x ^ 2 - τ ^ 2) ^ 2 *
            (gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - τ ^ 2))) := by ring
      _ = _ := by rw [hexp_eq]; ring
  have hR_int_Ioi : IntegrableOn (fun x ↦ gaussianPDFReal 0 1 x * R x) (Set.Ioi τ) := by
    have h1 := hR_int
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at h1
    exact h1.integrableOn
  have hmono2 : 2 * ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x * R x ≤
      2 * (2 * t ^ 2 * (gaussianReal 0 1).real (Set.Ioi τ) +
        (t ^ 2 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) *
          ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) := by
    refine mul_le_mul_of_nonneg_left
      ((setIntegral_mono_on hR_int_Ioi hM_int measurableSet_Ioi hpt).trans_eq ?_) zero_le_two
    dsimp [M]
    rw [integral_add ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _)
      (hM_int2.const_mul _), integral_const_mul, integral_const_mul,
      measureReal_Ioi_gaussianReal_zero_one_eq_p2]
  have hterm1 : 2 * (2 * t ^ 2 * (gaussianReal 0 1).real (Set.Ioi τ)) ≤
      2 * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by
    have htail := measureReal_Ioi_gaussianReal_zero_one_le (zero_lt_one.trans_le hτ)
    have hpdf : gaussianPDFReal 0 1 τ / τ ≤ 1 / 2 * Real.exp (-τ ^ 2 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have h2 : (√(2 * Real.pi))⁻¹ * Real.exp (-(τ ^ 2 / 2)) ≤
          1 / 2 * Real.exp (-(τ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le_half_p2 (Real.exp_nonneg _)
      have h1 : (√(2 * Real.pi))⁻¹ * Real.exp (-(τ ^ 2 / 2)) / τ ≤
          1 / 2 * Real.exp (-(τ ^ 2 / 2)) :=
        (div_le_div_of_nonneg_left (by positivity) zero_lt_one hτ).trans (by rwa [div_one])
      simpa [neg_div] using h1
    nlinarith [sq_nonneg t]
  have hterm2 : 2 * ((t ^ 2 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) *
      ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) ≤
      (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by
    have hc_lo : (c₀ - 2) / (2 * c₀) < c := by
      dsimp [c]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    have hc_pow : 1 / c ^ 3 ≤ (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (pow_pos hdelta_pos 3) (pow_le_pow_left₀ hdelta_pos.le hc_lo.le 3)
    have hbd_val : ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) ≤
        (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ := by
      linarith [hM_bd2, show (0 : ℝ) / (2 * c) = 0 from zero_div _]
    have hconst_bd : (√(2 * Real.pi))⁻¹ * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ ≤
        (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le_half_p2 (by positivity)
    calc 2 * ((t ^ 2 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) *
          ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
        = t ^ 2 * Real.exp (-τ ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ *
            ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) := by
          ring
      _ ≤ t ^ 2 * Real.exp (-τ ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ *
            (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹) := by gcongr
      _ ≤ t ^ 2 * Real.exp (-τ ^ 2 / 2) * ((1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹) := by
          gcongr
      _ = (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by
          ring
  have h11 : mgf (truncSqTerm τ) (gaussianReal 0 1) t - 1 ≤
      (v₀ / 2) * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by
    rw [hmgf_sub, hR_split]
    have hsum : 2 * Real.exp (-τ ^ 2 / 2) * t ^ 2 +
        (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ * Real.exp (-τ ^ 2 / 2) * t ^ 2 ≤
        (v₀ / 2) * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by
      have hcoef : 2 + (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ ≤ v₀ / 2 := by linarith
      nlinarith [mul_nonneg (Real.exp_nonneg (-τ ^ 2 / 2)) (sq_nonneg t)]
    linarith
  have hden : 0 < 1 - c₀ * t := by linarith
  have hle_sg : (v₀ / 2) * Real.exp (-τ ^ 2 / 2) * t ^ 2 ≤
      v₀ * Real.exp (-τ ^ 2 / 2) * t ^ 2 / (2 * (1 - c₀ * t)) := by
    rw [le_div_iff₀ (by positivity)]
    have hct0 : 0 ≤ c₀ * t := mul_nonneg hc₀_pos.le ht
    have hcoef : (v₀ / 2) * (2 * (1 - c₀ * t)) ≤ v₀ := by nlinarith
    calc (v₀ / 2) * Real.exp (-τ ^ 2 / 2) * t ^ 2 * (2 * (1 - c₀ * t))
        = ((v₀ / 2) * (2 * (1 - c₀ * t))) * (Real.exp (-τ ^ 2 / 2) * t ^ 2) := by ring
      _ ≤ v₀ * (Real.exp (-τ ^ 2 / 2) * t ^ 2) := by gcongr
      _ = v₀ * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by ring
  have hsg := Real.add_one_le_exp (v₀ * Real.exp (-τ ^ 2 / 2) * t ^ 2 / (2 * (1 - c₀ * t)))
  change mgf (truncSqTerm τ) (gaussianReal 0 1) t ≤
    Real.exp (v₀ * Real.exp (-τ ^ 2 / 2) * t ^ 2 / (2 * (1 - c₀ * t)))
  linarith

/-- Generalized $(c_0, v_0)$ sub-gamma null tail bound for column-mean truncated $\chi^2$ sums. -/
theorem prob_sum_truncSqTerm_null_le_of_bounds {d₁ d₂ : ℕ} {J₁ : Finset (Fin d₁)}
    (hJ₁ : J₁.Nonempty) {τ c₀ v₀ u : ℝ} (hτ : 1 ≤ τ) (hc₀ : 2 < c₀)
    (hv₀ : 2 * (2 + (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹) ≤ v₀) (hu : 0 ≤ u) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | √(2 * v₀ * (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + c₀ * u ≤
          ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y)} ≤ Real.exp (-u) := by
  have hv₀_nn : 0 ≤ v₀ := by
    have : 0 ≤ (1 / 2 : ℝ) * (((c₀ - 2) / (2 * c₀)) ^ 3)⁻¹ := by positivity
    linarith
  have hc₀_pos : 0 < c₀ := by linarith
  rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, Real.sqrt_zero, zero_add,
      Finset.univ_eq_empty, Finset.sum_empty]
    rcases hu.eq_or_lt with rfl | hu_pos
    · simp
    · have hempty : {Y : Matrix (Fin d₁) (Fin 0) ℝ | c₀ * u ≤ 0} = ∅ := by
        ext Y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        nlinarith
      rw [hempty, measureReal_empty]; exact (Real.exp_pos (-u)).le
  · let P₀ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)
    let Z : Fin d₂ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun j Y ↦ submatrixColMean J₁ j Y
    have hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 1) P₀ := fun j ↦ by
      simpa only [Z, P₀, submatrixColMean_zero] using hasLaw_submatrixColMean 0 hJ₁ j
    have hindep := (iIndepFun_submatrixColMean (0 : Matrix (Fin d₁) (Fin d₂) ℝ) J₁).comp
      (fun _ ↦ truncSqTerm τ) (fun _ ↦ measurable_truncSqTerm τ)
    let v_nn : ℝ≥0 := ⟨v₀ * Real.exp (-τ ^ 2 / 2), mul_nonneg hv₀_nn (Real.exp_nonneg _)⟩
    let c_nn : ℝ≥0 := ⟨c₀, hc₀_pos.le⟩
    have hsg := HasSubGammaMGF.sum_of_iIndepFun hindep (v := fun _ ↦ v_nn) (c := fun _ ↦ c_nn)
      (s := Finset.univ) fun j _ ↦
        HasSubGammaMGF.of_map (hZ j).aemeasurable
          (by rw [(hZ j).map_eq]; exact hasSubGammaMGF_truncSqTerm_of_bounds hτ hc₀ hv₀)
    have hsup : (Finset.univ : Finset (Fin d₂)).sup (fun _ ↦ c_nn) = c_nn :=
      le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
        (Finset.le_sup (f := fun _ : Fin d₂ ↦ c_nn) (Finset.mem_univ ⟨0, hd₂⟩))
    have hc_pos : (0 : ℝ≥0) < (Finset.univ : Finset (Fin d₂)).sup (fun _ ↦ c_nn) := by
      rw [hsup]; exact hc₀_pos
    have hv_sum : ((∑ _j : Fin d₂, v_nn : ℝ≥0) : ℝ) = v₀ * (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) := by
      rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (d₂ : ℝ) * (v₀ * Real.exp (-τ ^ 2 / 2)) = _
      ring
    have htail := hsg.measureReal_ge_quantile_le (Or.inr hc_pos) hu
    rw [hv_sum, hsup] at htail
    refine (measureReal_mono fun Y hY ↦ ?_).trans htail
    simpa only [Set.mem_ofPred_eq, Z, show (c_nn : ℝ) = c₀ from rfl, mul_assoc,
      Function.comp_apply] using hY

/-- Translation of `obsLaw 0` by a mean matrix `X` equals `obsLaw X`. -/
lemma map_add_obsLaw_zero_p2 {d₁ d₂ : ℕ} (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).map (fun E ↦ E + X) = obsLaw X := by
  have h := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
    (0 : Matrix (Fin d₁) (Fin d₂) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
    (1 : Matrix (Fin d₁) (Fin d₁) ℝ) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) X
  simpa only [obsLaw_def, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, zero_add,
    Matrix.transpose_one] using h

/-- Rewrite `(obsLaw X).real S` as `(obsLaw 0).real {E | E + X ∈ S}`. -/
lemma obsLaw_real_eq_zero_add_p2 {d₁ d₂ : ℕ} (X : Matrix (Fin d₁) (Fin d₂) ℝ)
    {S : Set (Matrix (Fin d₁) (Fin d₂) ℝ)} (hS : MeasurableSet S) :
    (obsLaw X).real S = (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {E | E + X ∈ S} := by
  rw [← map_add_obsLaw_zero_p2 X, map_measureReal_apply (measurable_add_const X) hS]; rfl

private lemma integral_finset_sum_eq_p2 {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  have hboth : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      obtain ⟨ht_i, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      have ha_i := hf a (Finset.mem_cons_self a t)
      have hfn : (fun ω ↦ ∑ i ∈ Finset.cons a t hat, f i ω) = f a + fun ω ↦ ∑ i ∈ t, f i ω := by
        ext ω; simp
      refine ⟨hfn ▸ ha_i.add ht_i, ?_⟩
      simp_rw [Finset.sum_cons]
      rw [integral_add ha_i ht_i, ht_eq]
  exact hboth.2

/-- Sub-threshold Chebyshev bound on column-mean truncated $\chi^2$ signal shifts. -/
theorem prob_sub_sum_truncSqTerm_ge_le_p2 {d₁ d₂ : ℕ} {J₁ : Finset (Fin d₁)}
    (hJ₁ : J₁.Nonempty) (S₁ : Finset (Fin d₁)) (S₂ : Finset (Fin d₂)) {μ τ g : ℝ}
    (hτ : 1 ≤ τ) (hmτ : ∀ j ∈ S₂, 16 * |submatrixColMean J₁ j (constSubmatrix S₁ S₂ μ)| ≤ τ)
    (hg : 0 < g) (hmean_le : 74 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ g / 2) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {E | g ≤ (∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) -
        ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)} ≤
      2304 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 := by
  let P₀ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)
  let X := constSubmatrix S₁ S₂ μ
  let Z : Fin d₂ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun j E ↦ submatrixColMean J₁ j E
  let m : Fin d₂ → ℝ := fun j ↦ submatrixColMean J₁ j X
  let W : Fin d₂ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
    fun j E ↦ submatrixColMean J₁ j (E + X)
  have hZ_law : ∀ j, HasLaw (Z j) (gaussianReal 0 1) P₀ := fun j ↦ by
    simpa only [Z, P₀, submatrixColMean_zero] using hasLaw_submatrixColMean 0 hJ₁ j
  have hZ_indep : iIndepFun Z P₀ := iIndepFun_submatrixColMean 0 J₁
  have hW_eq : ∀ j, W j = (fun x ↦ x + m j) ∘ Z j := fun j ↦ by
    ext E; simp only [W, Z, m, Function.comp_apply, submatrixColMean_apply, Matrix.add_apply,
      Finset.sum_add_distrib, mul_add]
  have hW_law : ∀ j, HasLaw (W j) (gaussianReal (m j) 1) P₀ := fun j ↦ by
    have hX_law := hasLaw_submatrixColMean X hJ₁ j
    refine { aemeasurable := (hW_eq j) ▸ (hZ_law j).aemeasurable.add_const (m j), map_eq := ?_ }
    have hmap : P₀.map (W j) = (obsLaw X).map (submatrixColMean J₁ j) := by
      rw [← map_add_obsLaw_zero_p2 X,
        Measure.map_map (measurable_submatrixColMean J₁ j) (measurable_add_const X)]
      rfl
    exact hmap.trans hX_law.map_eq
  have hW_indep : iIndepFun W P₀ := by
    have hc := hZ_indep.comp (fun j x ↦ x + m j) (fun _ ↦ by fun_prop)
    simpa only [← hW_eq] using hc
  let S₀ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun E ↦ ∑ j ∈ S₂, truncSqTerm τ (Z j E)
  let S₁_X : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun E ↦ ∑ j ∈ S₂, truncSqTerm τ (W j E)
  have hS₀_mem : MemLp S₀ 2 P₀ :=
    memLp_finsetSum S₂ fun j _ ↦ memLp_truncSqTerm (hZ_law j) τ
  have hS₁_mem : MemLp S₁_X 2 P₀ :=
    memLp_finsetSum S₂ fun j _ ↦ memLp_truncSqTerm (hW_law j) τ
  have hE₀ : P₀[S₀] = 0 := by
    dsimp [S₀]
    rw [integral_finset_sum_eq_p2 S₂ fun j _ ↦ integrable_truncSqTerm (hZ_law j) τ]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ((hZ_law j).integral_comp (stronglyMeasurable_truncSqTerm τ).aestronglyMeasurable).trans
      (integral_truncSqTerm_gaussianReal_zero τ)
  have hE₁ : P₀[S₁_X] ≤ g / 2 := by
    dsimp [S₁_X]
    rw [integral_finset_sum_eq_p2 S₂ fun j _ ↦ integrable_truncSqTerm (hW_law j) τ]
    refine (Finset.sum_le_sum fun j hj ↦
      integral_truncSqTerm_le_of_abs_le (hW_law j) hτ (hmτ j hj)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hmean_le]
  have hV₀ : variance S₀ P₀ ≤ 72 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) := by
    have heq : S₀ = ∑ j ∈ S₂, fun E ↦ truncSqTerm τ (Z j E) := by ext E; simp [S₀]
    have hind := hZ_indep.comp (fun _ ↦ truncSqTerm τ) (fun _ ↦ measurable_truncSqTerm τ)
    rw [heq, IndepFun.variance_sum (fun j _ ↦ memLp_truncSqTerm (hZ_law j) τ)
      (fun _ _ _ _ hij ↦ hind.indepFun hij)]
    refine (Finset.sum_le_sum fun j _ ↦
      variance_truncSqTerm_le_of_abs_le (hZ_law j) hτ (by simp; linarith only [hτ])).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hV₁ : variance S₁_X P₀ ≤ 72 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) := by
    have heq : S₁_X = ∑ j ∈ S₂, fun E ↦ truncSqTerm τ (W j E) := by ext E; simp [S₁_X]
    have hind := hW_indep.comp (fun _ ↦ truncSqTerm τ) (fun _ ↦ measurable_truncSqTerm τ)
    rw [heq, IndepFun.variance_sum (fun j _ ↦ memLp_truncSqTerm (hW_law j) τ)
      (fun _ _ _ _ hij ↦ hind.indepFun hij)]
    refine (Finset.sum_le_sum fun j hj ↦
      variance_truncSqTerm_le_of_abs_le (hW_law j) hτ (hmτ j hj)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  let A₁ : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {E | g / 4 ≤ |S₁_X E - P₀[S₁_X]|}
  let A₀ : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {E | g / 4 ≤ |S₀ E - P₀[S₀]|}
  have hsub : {E | g ≤ S₁_X E - S₀ E} ⊆ A₁ ∪ A₀ := by
    intro E hE
    simp only [Set.mem_ofPred_eq, Set.mem_union, A₁, A₀] at hE ⊢
    by_contra hnot; push Not at hnot
    have h1 : S₁_X E - P₀[S₁_X] < g / 4 := (le_abs_self _).trans_lt hnot.1
    have h0 : P₀[S₀] - S₀ E < g / 4 :=
      ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans_lt hnot.2
    linarith only [hE, hE₀, hE₁, h1, h0]
  have hg4 : 0 < g / 4 := by positivity
  have hc₁ : P₀.real A₁ ≤ variance S₁_X P₀ / (g / 4) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq hS₁_mem hg4)
  have hc₀ : P₀.real A₀ ≤ variance S₀ P₀ / (g / 4) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq hS₀_mem hg4)
  refine (measureReal_mono hsub).trans ((measureReal_union_le A₁ A₀).trans ?_)
  calc P₀.real A₁ + P₀.real A₀
      ≤ variance S₁_X P₀ / (g / 4) ^ 2 + variance S₀ P₀ / (g / 4) ^ 2 := add_le_add hc₁ hc₀
    _ ≤ 72 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / (g / 4) ^ 2 +
          72 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / (g / 4) ^ 2 := by gcongr
    _ = 2304 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 := by
        field_simp [hg.ne']; ring

end GeneralizedSubGamma

/-! ### 2. Column-Mean / Row-Mean Projections and $\chi^2$ Divergence Bounds -/
section ProjectionsAndChiSq

/-- Column-mean projection mapping a $d_1 \times d_2$ matrix $Y$ to the $1 \times d_2$ row vector
$(|d_1|^{-1/2} \sum_i Y_{ij})_j$. -/
noncomputable def colMeanMat {d₁ d₂ : ℕ} (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin 1) (Fin d₂) ℝ :=
  Matrix.of fun _ j ↦ submatrixColMean Finset.univ j Y

lemma colMeanMat_def {d₁ d₂ : ℕ} (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    colMeanMat Y = Matrix.of fun _ j ↦ submatrixColMean Finset.univ j Y := (rfl)

@[simp, grind =] lemma colMeanMat_apply {d₁ d₂ : ℕ} (Y : Matrix (Fin d₁) (Fin d₂) ℝ)
    (i : Fin 1) (j : Fin d₂) :
    colMeanMat Y i j = submatrixColMean Finset.univ j Y := (rfl)

@[fun_prop] lemma measurable_colMeanMat (d₁ d₂ : ℕ) :
    Measurable (colMeanMat : Matrix (Fin d₁) (Fin d₂) ℝ → Matrix (Fin 1) (Fin d₂) ℝ) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun j ↦
    measurable_submatrixColMean Finset.univ j

/-- Row-mean projection mapping a $d_1 \times d_2$ matrix $Y$ to the $1 \times d_1$ row vector
$(|d_2|^{-1/2} \sum_j Y_{ij})_i$. -/
noncomputable def rowMeanMat {d₁ d₂ : ℕ} (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin 1) (Fin d₁) ℝ :=
  colMeanMat Yᵀ

lemma rowMeanMat_def {d₁ d₂ : ℕ} (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    rowMeanMat Y = colMeanMat Yᵀ := (rfl)

@[fun_prop] lemma measurable_rowMeanMat (d₁ d₂ : ℕ) :
    Measurable (rowMeanMat : Matrix (Fin d₁) (Fin d₂) ℝ → Matrix (Fin 1) (Fin d₁) ℝ) :=
  (measurable_colMeanMat d₂ d₁).comp (by fun_prop)

/-- Factor `deltaA` through `colMeanMat`. -/
lemma deltaA_eq_colMeanMat {s₂ d₁ d₂ : ℕ} (C h₁ h₂ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    deltaA s₂ d₁ d₂ C h₁ h₂ Y = deltaA s₂ 1 d₂ C h₁ h₂ (colMeanMat Y) := by
  have hstat : truncChiSqStat₁ (tauTruncChiSq₁ C s₂ d₂) (colMeanMat Y) =
      truncChiSqStat₁ (tauTruncChiSq₁ C s₂ d₂) Y := by
    rw [truncChiSqStat₁_def, truncChiSqStat₁_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [submatrixColMean_apply]
    simp [colMeanMat_apply]
  have htot : totalMeanStat (colMeanMat Y) = totalMeanStat Y := by
    rw [totalMeanStat_apply, totalMeanStat_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, colMeanMat_apply,
      Nat.cast_one, one_mul]
    simp only [submatrixColMean_apply, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
      Real.sqrt_mul (Nat.cast_nonneg d₁), mul_inv_rev]
  simp only [deltaA_def]
  split_ifs
  · simp only [truncChiSqTest₁_def, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hstat]
  · simp only [linTest_def, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, htot]

/-- Factor `maxLinTest₁ s₂ h Yᵀ` through `(colMeanMat Y)ᵀ`. -/
lemma maxLinTest₁_transpose_eq_colMeanMat {s₂ d₁ d₂ : ℕ} (h : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxLinTest₁ s₂ h Yᵀ = maxLinTest₁ s₂ h (colMeanMat Y)ᵀ := by
  have hsub (J₂ : Finset (Fin d₂)) :
      submatrixLinearStat J₂ (colMeanMat Y)ᵀ = submatrixLinearStat J₂ Yᵀ := by
    rw [submatrixLinearStat_apply, submatrixLinearStat_apply]
    simp only [Matrix.transpose_apply, colMeanMat_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_one, mul_one]
    have hsum : ∑ i ∈ J₂, submatrixColMean Finset.univ i Y =
        ∑ i ∈ J₂, (√(d₁ : ℝ))⁻¹ * ∑ j : Fin d₁, Y j i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [submatrixColMean_apply]
    rw [hsum, ← Finset.mul_sum, mul_left_comm, ← mul_assoc, ← mul_inv_rev,
      ← Real.sqrt_mul (Nat.cast_nonneg J₂.card)]
  have hmax : maxLinStat₁ s₂ (colMeanMat Y)ᵀ = maxLinStat₁ s₂ Yᵀ := by
    rw [maxLinStat₁_def, maxLinStat₁_def]
    split_ifs with hne
    · refine Finset.sup'_congr hne rfl fun J₂ _ ↦ hsub J₂
    · rfl
  simp only [maxLinTest₁_def, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hmax]

/-- Factor `deltaB` through `rowMeanMat`. -/
lemma deltaB_eq_rowMeanMat {s₁ d₁ d₂ : ℕ} (C h₁' h₂' : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    deltaB s₁ d₁ d₂ C h₁' h₂' Y = deltaA s₁ 1 d₁ C h₁' h₂' (rowMeanMat Y) := by
  rw [deltaB_def, rowMeanMat_def]
  exact deltaA_eq_colMeanMat C h₁' h₂' Yᵀ

/-- Factor `maxLinTest₁ s₁ h Y` through `(rowMeanMat Y)ᵀ`. -/
lemma maxLinTest₁_eq_rowMeanMat {s₁ d₁ d₂ : ℕ} (h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxLinTest₁ s₁ h Y = maxLinTest₁ s₁ h (rowMeanMat Y)ᵀ := by
  simpa only [rowMeanMat_def, Matrix.transpose_transpose] using
    maxLinTest₁_transpose_eq_colMeanMat h Yᵀ

private noncomputable def rowIndUniv (d₁ : ℕ) : Matrix (Fin 1) (Fin d₁) ℝ :=
  Matrix.of fun _ _ ↦ (√(d₁ : ℝ))⁻¹

private lemma map_colMeanMat_obsLaw {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (obsLaw X).map colMeanMat = obsLaw (colMeanMat X) := by
  have hA : rowIndUniv d₁ * (rowIndUniv d₁)ᵀ = 1 := by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
    simp only [rowIndUniv, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply_eq, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d₁), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hfn (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
      rowIndUniv d₁ * Y * (1 : Matrix (Fin d₂) (Fin d₂) ℝ) + 0 = colMeanMat Y := by
    ext i j; rw [Fin.eq_zero i]
    simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, Matrix.mul_one, Matrix.mul_apply,
      rowIndUniv, Matrix.of_apply, colMeanMat_apply, submatrixColMean_apply, Finset.mul_sum,
      Fintype.card_fin, Finset.card_univ]
  have hfn' : (fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦
      rowIndUniv d₁ * Y * (1 : Matrix (Fin d₂) (Fin d₂) ℝ) + 0) = colMeanMat := funext hfn
  have hfnX : rowIndUniv d₁ * X = colMeanMat X := by
    simpa [Matrix.mul_one, add_zero] using hfn X
  have hmap := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure X
    Matrix.PosSemidef.one Matrix.PosSemidef.one (rowIndUniv d₁) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) 0
  rw [hfn'] at hmap
  simpa only [obsLaw_def, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_one, hA, add_zero,
    hfnX] using hmap

/-- Pushforward of `obsLaw 0` under `colMeanMat` is `obsLaw 0`. -/
lemma map_colMeanMat_obsLaw_zero {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).map colMeanMat =
      obsLaw (0 : Matrix (Fin 1) (Fin d₂) ℝ) := by
  have h0 : colMeanMat (0 : Matrix (Fin d₁) (Fin d₂) ℝ) = 0 := by
    ext _ j; simp [colMeanMat_apply, submatrixColMean_apply]
  rw [map_colMeanMat_obsLaw hd₁ 0, h0]

/-- Pushforward of `obsLaw 0` under `rowMeanMat` is `obsLaw 0`. -/
lemma map_rowMeanMat_obsLaw_zero {d₁ d₂ : ℕ} (hd₂ : 1 ≤ d₂) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).map rowMeanMat =
      obsLaw (0 : Matrix (Fin 1) (Fin d₁) ℝ) := by
  rw [show (rowMeanMat : Matrix (Fin d₁) (Fin d₂) ℝ → Matrix (Fin 1) (Fin d₁) ℝ) =
    colMeanMat ∘ Matrix.transpose from rfl,
    ← Measure.map_map (measurable_colMeanMat d₂ d₁) (by fun_prop),
    map_transpose_obsLaw, Matrix.transpose_zero, map_colMeanMat_obsLaw_zero hd₂]

private lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (f : ι → Measure α) {g : α → β} (hg : Measurable g) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hg, ih]

/-- Pushforward of `priorMixture s₁ s₂ d₁ d₂ μ` under `colMeanMat`. -/
lemma map_colMeanMat_priorMixture {s₁ s₂ d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hs₁ : s₁ ≤ d₁) (μ : ℝ) :
    (priorMixture s₁ s₂ d₁ d₂ μ).map colMeanMat =
      priorMixture 1 s₂ 1 d₂ ((s₁ : ℝ) / √(d₁ : ℝ) * μ) := by
  classical
  let P₁ := (Finset.univ : Finset (Fin d₁)).powersetCard s₁
  let P₂ := (Finset.univ : Finset (Fin d₂)).powersetCard s₂
  have hcol (S₁ : Finset (Fin d₁)) (hS₁ : S₁ ∈ P₁) (S₂ : Finset (Fin d₂)) :
      colMeanMat (constSubmatrix S₁ S₂ μ) =
        constSubmatrix (Finset.univ : Finset (Fin 1)) S₂ ((s₁ : ℝ) / √(d₁ : ℝ) * μ) := by
    ext i j; rw [Fin.eq_zero i]
    simp only [colMeanMat_apply, submatrixColMean_apply, constSubmatrix_apply, Finset.mem_univ,
      true_and, Fintype.card_fin, Finset.card_univ]
    by_cases hj : j ∈ S₂
    · simp only [hj, and_true, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS₁).2]
      ring
    · simp [hj]
  have hP₁_card : P₁.card = d₁.choose s₁ := by
    simp [P₁, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch1 : (d₁.choose s₁ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hs₁)
  have h11 : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by decide
  rw [priorMixture_def, Measure.map_smul _ (measurable_colMeanMat d₁ d₂).aemeasurable,
    map_finset_sum_measure _ _ (measurable_colMeanMat d₁ d₂), Finset.sum_product_right]
  dsimp only
  have hinner (S₂ : Finset (Fin d₂)) :
      ∑ S₁ ∈ P₁, (obsLaw (constSubmatrix S₁ S₂ μ)).map colMeanMat = (d₁.choose s₁ : ℝ≥0∞) •
        obsLaw (constSubmatrix Finset.univ S₂ ((s₁ : ℝ) / √(d₁ : ℝ) * μ)) := by
    have hcon : ∀ S₁ ∈ P₁, (obsLaw (constSubmatrix S₁ S₂ μ)).map colMeanMat =
        obsLaw (constSubmatrix Finset.univ S₂ ((s₁ : ℝ) / √(d₁ : ℝ) * μ)) := fun S₁ hS₁ ↦ by
      rw [map_colMeanMat_obsLaw hd₁, hcol S₁ hS₁ S₂]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hP₁_card, Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rw [Finset.sum_congr rfl fun S₂ _ ↦ hinner S₂, ← Finset.smul_sum, smul_smul,
    ENNReal.mul_inv (Or.inl hch1) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_right_comm, ENNReal.inv_mul_cancel hch1 (ENNReal.natCast_ne_top _), one_mul]
  rw [priorMixture_def, Finset.sum_product, h11, Finset.sum_singleton]
  simp [Nat.choose_self]

/-- Pushforward of `priorMixture s₁ s₂ d₁ d₂ μ` under `rowMeanMat`. -/
lemma map_rowMeanMat_priorMixture {s₁ s₂ d₁ d₂ : ℕ} (hd₂ : 1 ≤ d₂) (hs₂ : s₂ ≤ d₂) (μ : ℝ) :
    (priorMixture s₁ s₂ d₁ d₂ μ).map rowMeanMat =
      priorMixture 1 s₁ 1 d₁ ((s₂ : ℝ) / √(d₂ : ℝ) * μ) := by
  have hm_tr : Measurable (Matrix.transpose : Matrix (Fin d₁) (Fin d₂) ℝ →
      Matrix (Fin d₂) (Fin d₁) ℝ) := by fun_prop
  have htr : (priorMixture s₁ s₂ d₁ d₂ μ).map Matrix.transpose = priorMixture s₂ s₁ d₂ d₁ μ := by
    rw [priorMixture_def, priorMixture_def, Measure.map_smul _ hm_tr.aemeasurable,
      map_finset_sum_measure _ _ hm_tr, Finset.sum_product, Finset.sum_product,
      Finset.sum_comm, mul_comm (d₁.choose s₁ : ℝ≥0∞) (d₂.choose s₂ : ℝ≥0∞)]
    dsimp only
    congr 1; refine Finset.sum_congr rfl fun S₂ _ ↦ Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [map_transpose_obsLaw]
    congr 1; ext i j; simp [constSubmatrix_apply, and_comm]
  rw [show (rowMeanMat : Matrix (Fin d₁) (Fin d₂) ℝ → Matrix (Fin 1) (Fin d₁) ℝ) =
    colMeanMat ∘ Matrix.transpose from rfl,
    ← Measure.map_map (measurable_colMeanMat d₂ d₁) hm_tr, htr,
    map_colMeanMat_priorMixture hd₂ hs₂ μ]

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1x : 0 < 1 - x := by linarith
  have hexp : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [Real.exp_neg] at h1
    rw [← one_div, le_div_iff₀ h1x]
    calc Real.exp x * (1 - x) ≤ Real.exp x * (Real.exp x)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one h1x.ne', div_le_iff₀ h1x]
    nlinarith
  linarith only [hexp, h2]

/-- On $1 \times d$ row matrices, `priorMixture 1 s 1 d a` is within $1 / 20$ of `obsLaw 0` in
measure whenever $a^2 \le 1 / 2$ and $2 s^2 a^2 / d \le 1 / 200$. -/
theorem priorMixture_one_row_real_le_obsLaw {s d : ℕ} {a : ℝ} (hs : 1 ≤ s) (hsd : s ≤ d)
    (ha : a ^ 2 ≤ 1 / 2) (hsmall : 2 * (s : ℝ) ^ 2 * a ^ 2 / d ≤ 1 / 200)
    {S : Set (Matrix (Fin 1) (Fin d) ℝ)} (hS : MeasurableSet S) :
    (priorMixture 1 s 1 d a).real S ≤
      (obsLaw (0 : Matrix (Fin 1) (Fin d) ℝ)).real S + 1 / 20 := by
  have _ : IsProbabilityMeasure (priorMixture 1 s 1 d a) :=
    isProbabilityMeasure_priorMixture (le_rfl) hsd a
  have hχ_ne := chiSqDiv_priorMixture_ne_top (s₁ := 1) (s₂ := s) (d₁ := 1) (d₂ := d)
    (le_rfl) hsd a
  have hbin := chiSqDiv_priorMixture_add_one_le_binomProdSum (s₁ := 1) (s₂ := s)
    (d₁ := 1) (d₂ := d) (le_rfl) hsd a
  have hbinom_eq : binomProdSum 1 s 1 d le_rfl hsd a (Finset.range 2) =
      (1 + ((s : ℝ) / d) * (Real.exp (a ^ 2) - 1)) ^ s := by
    rw [binomProdSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have hp1 : ((probRatio (le_rfl : 1 ≤ 1) : unitInterval) : ℝ) = 1 := by simp [coe_probRatio]
    have h0 : (binomial 1 (probRatio (le_rfl : 1 ≤ 1))).real {0} = 0 := by
      rw [binomial_real_singleton, hp1]; simp
    have h1 : (binomial 1 (probRatio (le_rfl : 1 ≤ 1))).real {1} = 1 := by
      rw [binomial_real_singleton, hp1]; simp
    rw [h0, zero_mul, zero_add, h1, one_mul, Nat.cast_one, one_mul, coe_probRatio]
  have hexp_a : Real.exp (a ^ 2) - 1 ≤ 2 * a ^ 2 :=
    exp_sub_one_le_two_mul (sq_nonneg a) ha
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (hs.trans hsd)
  have hbase_nn : 0 ≤ 1 + ((s : ℝ) / d) * (Real.exp (a ^ 2) - 1) := by
    have : 0 ≤ Real.exp (a ^ 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (sq_nonneg a))
    positivity
  have hbase_le : 1 + ((s : ℝ) / d) * (Real.exp (a ^ 2) - 1) ≤
      Real.exp ((s : ℝ) / d * (2 * a ^ 2)) := by
    calc 1 + ((s : ℝ) / d) * (Real.exp (a ^ 2) - 1)
        ≤ 1 + ((s : ℝ) / d) * (2 * a ^ 2) := by gcongr
      _ ≤ Real.exp ((s : ℝ) / d * (2 * a ^ 2)) := by
          linarith [Real.add_one_le_exp ((s : ℝ) / d * (2 * a ^ 2))]
  have hpow_le : (1 + ((s : ℝ) / d) * (Real.exp (a ^ 2) - 1)) ^ s ≤
      Real.exp (2 * (s : ℝ) ^ 2 * a ^ 2 / d) := by
    calc (1 + ((s : ℝ) / d) * (Real.exp (a ^ 2) - 1)) ^ s
        ≤ (Real.exp ((s : ℝ) / d * (2 * a ^ 2))) ^ s := pow_le_pow_left₀ hbase_nn hbase_le s
      _ = Real.exp ((s : ℝ) * ((s : ℝ) / d * (2 * a ^ 2))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * (s : ℝ) ^ 2 * a ^ 2 / d) := by ring_nf
  have hexp_100 : Real.exp (2 * (s : ℝ) ^ 2 * a ^ 2 / d) ≤ 1 + 1 / 100 := by
    calc Real.exp (2 * (s : ℝ) ^ 2 * a ^ 2 / d)
        ≤ Real.exp (1 / 200) := Real.exp_le_exp.mpr hsmall
      _ ≤ 1 + 2 * (1 / 200 : ℝ) := by
          linarith [exp_sub_one_le_two_mul (by norm_num : (0 : ℝ) ≤ 1 / 200) (by norm_num)]
      _ = 1 + 1 / 100 := by norm_num
  have hχ_le : (InformationTheory.chiSqDiv (priorMixture 1 s 1 d a)
      (obsLaw (0 : Matrix (Fin 1) (Fin d) ℝ))).toReal ≤ 1 / 100 := by
    linarith only [hbin, hbinom_eq, hpow_le, hexp_100]
  have htv := InformationTheory.abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv
    (μ := priorMixture 1 s 1 d a) (ν := obsLaw (0 : Matrix (Fin 1) (Fin d) ℝ)) hS hχ_ne
  have hsqrt : 2⁻¹ * √(InformationTheory.chiSqDiv (priorMixture 1 s 1 d a)
      (obsLaw (0 : Matrix (Fin 1) (Fin d) ℝ))).toReal ≤ 1 / 20 := by
    calc 2⁻¹ * √(InformationTheory.chiSqDiv (priorMixture 1 s 1 d a)
          (obsLaw (0 : Matrix (Fin 1) (Fin d) ℝ))).toReal
        ≤ 2⁻¹ * √(1 / 100) := by gcongr
      _ = 1 / 20 := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (100 : ℝ) = 10 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num
  linarith only [(abs_le.mp htv).2, hsqrt]

end ProjectionsAndChiSq

/-! ### 3. Pointwise Truncated-$\chi^2$ Shift Inequality and Sparse Row-Sum Chernoff Bound -/
section RowShiftChernoff

/-- Universal quadratic upper bound on a single shifted truncated-$\chi^2$ difference for
$\tau \ge 1$. -/
lemma truncSqTerm_add_sub_truncSqTerm_le {τ z m : ℝ} (hτ : 1 ≤ τ) :
    truncSqTerm τ (z + m) - truncSqTerm τ z ≤ (11 / 10 : ℝ) * z ^ 2 + 11 * m ^ 2 + 2 := by
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  have hcross : 2 * z * m ≤ (1 / 10 : ℝ) * z ^ 2 + 10 * m ^ 2 := by
    have : 0 ≤ (z - 10 * m) ^ 2 := sq_nonneg _
    linarith
  have hnu_pos : 0 < nuTau τ := (sq_nonneg τ).trans_lt (tau_sq_lt_nuTau hτ0)
  have hnu_ub : nuTau τ < τ ^ 2 + 2 := nuTau_lt_tau_sq_add_two hτ0
  rcases lt_or_ge τ |z + m| with hzm | hzm <;> rcases lt_or_ge τ |z| with hz | hz
  · rw [truncSqTerm_of_lt hzm, truncSqTerm_of_lt hz]
    have hring : (z + m) ^ 2 - nuTau τ - (z ^ 2 - nuTau τ) = 2 * z * m + m ^ 2 := by ring
    nlinarith [sq_nonneg z, sq_nonneg m]
  · rw [truncSqTerm_of_lt hzm, truncSqTerm_of_le hz, sub_zero]
    have hring : (z + m) ^ 2 - nuTau τ = z ^ 2 + 2 * z * m + m ^ 2 - nuTau τ := by ring
    nlinarith only [hcross, hnu_pos, hring, sq_nonneg z, sq_nonneg m]
  · rw [truncSqTerm_of_le hzm, truncSqTerm_of_lt hz, zero_sub]
    have hτz : τ ^ 2 < z ^ 2 := by nlinarith [sq_abs z, hτ0]
    nlinarith [sq_nonneg z, sq_nonneg m]
  · rw [truncSqTerm_of_le hzm, truncSqTerm_of_le hz, sub_self]
    positivity

/-- $\chi^2$ Chernoff bound for sparse row-sum shifts on $3$ active signal rows $S_1$. -/
theorem prob_sub_sum_truncSqTerm_row_chernoff_le {d₁ d₂ : ℕ} (S₁ : Finset (Fin d₁))
    (hS₁ : S₁.card = 3) (S₂ : Finset (Fin d₂)) {J₂ : Finset (Fin d₂)} (hJ₂ : J₂.Nonempty)
    {μ τ w g : ℝ} (hτ : 1 ≤ τ)
    (hm : 11 * ∑ i ∈ S₁, (submatrixRowMean i J₂ (constSubmatrix S₁ S₂ μ)) ^ 2 + 6 ≤ w / 2)
    (hg : 6 * w ≤ g) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {E | g ≤ (∑ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ (E + constSubmatrix S₁ S₂ μ))) -
        ∑ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ E)} ≤ 12 * Real.exp (-2 * w) := by
  let P₀ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)
  let X := constSubmatrix S₁ S₂ μ
  let Z : Fin d₁ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun i E ↦ submatrixRowMean i J₂ E
  let m : Fin d₁ → ℝ := fun i ↦ submatrixRowMean i J₂ X
  let Y_sq : Fin d₁ → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ := fun i E ↦ (Z i E) ^ 2
  have hadd (i : Fin d₁) (E : Matrix (Fin d₁) (Fin d₂) ℝ) :
      submatrixRowMean i J₂ (E + X) = Z i E + m i := by
    simp only [Z, m, submatrixRowMean_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  have hsub : {E : Matrix (Fin d₁) (Fin d₂) ℝ |
      g ≤ (∑ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ (E + X))) -
        ∑ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ E)} ⊆
      {E | 5 * w ≤ (∑ i ∈ S₁, Y_sq i) E} := by
    intro E hE
    simp only [Set.mem_ofPred_eq, Finset.sum_apply] at hE ⊢
    have hpt : (∑ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ (E + X))) -
        ∑ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ E) ≤
        (11 / 10 : ℝ) * (∑ i ∈ S₁, Y_sq i E) + (11 * ∑ i ∈ S₁, m i ^ 2 + 6) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ (E + X)) -
          truncSqTerm τ (submatrixRowMean i J₂ E) ≤
          (11 / 10 : ℝ) * Y_sq i E + 11 * m i ^ 2 + 2 := fun i _ ↦ by
        rw [hadd i E]; exact truncSqTerm_add_sub_truncSqTerm_le hτ
      calc ∑ i ∈ S₁, (truncSqTerm τ (submatrixRowMean i J₂ (E + X)) -
            truncSqTerm τ (submatrixRowMean i J₂ E))
          ≤ ∑ i ∈ S₁, ((11 / 10 : ℝ) * Y_sq i E + 11 * m i ^ 2 + 2) :=
            Finset.sum_le_sum hterm
        _ = (11 / 10 : ℝ) * (∑ i ∈ S₁, Y_sq i E) + (11 * ∑ i ∈ S₁, m i ^ 2 + 6) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, hS₁, ← Finset.mul_sum,
              nsmul_eq_mul]
            ring
    linarith only [hE, hpt, hm, hg]
  have hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P₀ := fun i ↦ by
    have hl := hasLaw_submatrixRowMean (0 : Matrix (Fin d₁) (Fin d₂) ℝ) i hJ₂
    have hm0 : submatrixRowMean i J₂ 0 = 0 := by simp [submatrixRowMean_apply]
    rwa [hm0] at hl
  have hZ_indep : iIndepFun Z P₀ := iIndepFun_submatrixRowMean 0 J₂
  have hY_indep : iIndepFun Y_sq P₀ := hZ_indep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hY_meas : ∀ i, Measurable (Y_sq i) := fun i ↦
    (measurable_submatrixRowMean i J₂).pow_const 2
  have ht_lt : (2 / 5 : ℝ) < 2⁻¹ := by norm_num
  have hmem_exp : (2 / 5 : ℝ) ∈ integrableExpSet (fun x : ℝ ↦ 1 * x ^ 2) (gaussianReal 0 1) := by
    rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]; norm_num
  have hY_int : ∀ i ∈ S₁, Integrable (fun E ↦ Real.exp ((2 / 5 : ℝ) * Y_sq i E)) P₀ := by
    intro i _
    have hcomp : Integrable (fun x : ℝ ↦ Real.exp ((2 / 5 : ℝ) * x ^ 2)) (P₀.map (Z i)) := by
      rw [(hZ_law i).map_eq]
      simpa only [one_mul, integrableExpSet, Set.mem_ofPred_eq] using hmem_exp
    exact (integrable_map_measure hcomp.aestronglyMeasurable (hZ_law i).aemeasurable).mp hcomp
  have hsum_int : Integrable (fun E ↦ Real.exp ((2 / 5 : ℝ) * (∑ i ∈ S₁, Y_sq i) E)) P₀ :=
    hY_indep.integrable_exp_mul_sum hY_meas hY_int
  have hmgf_sum : mgf (∑ i ∈ S₁, Y_sq i) P₀ (2 / 5) =
      ∏ i ∈ S₁, mgf (Y_sq i) P₀ (2 / 5) :=
    hY_indep.mgf_sum hY_meas S₁
  have hmgf_single : ∀ i, mgf (Y_sq i) P₀ (2 / 5) = √5 := fun i ↦ by
    have h1 : mgf (Y_sq i) P₀ (2 / 5) = mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) (2 / 5) := by
      change ∫ E, Real.exp ((2 / 5 : ℝ) * (Z i E) ^ 2) ∂P₀ =
        ∫ x, Real.exp ((2 / 5 : ℝ) * x ^ 2) ∂gaussianReal 0 1
      exact (hZ_law i).integral_comp (f := fun x : ℝ ↦ Real.exp ((2 / 5 : ℝ) * x ^ 2))
        (by fun_prop)
    rw [h1, TauCeti.Probability.mgf_sq_gaussianReal_one 0 ht_lt]
    have hexp0 : Real.exp ((0 : ℝ) ^ 2 * (2 / 5) / (1 - 2 * (2 / 5))) = 1 := by norm_num
    rw [hexp0, mul_one, show (1 - 2 * (2 / 5) : ℝ) = 1 / 5 by norm_num,
      show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
  have hmgf_pow : mgf (∑ i ∈ S₁, Y_sq i) P₀ (2 / 5) ≤ 12 := by
    rw [hmgf_sum, Finset.prod_congr rfl fun i _ ↦ hmgf_single i, Finset.prod_const, hS₁]
    have hsqrt5 : √(5 : ℝ) ≤ 12 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h5sq : (√(5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (√(5 : ℝ)) ^ 3 = (√(5 : ℝ)) ^ 2 * √(5 : ℝ) := by ring
      _ = 5 * √(5 : ℝ) := by rw [h5sq]
      _ ≤ 5 * (12 / 5) := by gcongr
      _ = 12 := by norm_num
  have hch := measure_ge_le_exp_mul_mgf (μ := P₀) (X := ∑ i ∈ S₁, Y_sq i) (5 * w)
    (by norm_num) hsum_int
  have heq : Real.exp (-(2 / 5 : ℝ) * (5 * w)) = Real.exp (-2 * w) := by ring_nf
  rw [heq] at hch
  refine (measureReal_mono hsub).trans (hch.trans ?_)
  calc Real.exp (-2 * w) * mgf (∑ i ∈ S₁, Y_sq i) P₀ (2 / 5)
      ≤ Real.exp (-2 * w) * 12 := mul_le_mul_of_nonneg_left hmgf_pow (Real.exp_nonneg _)
    _ = 12 * Real.exp (-2 * w) := by ring

end RowShiftChernoff

end Papers.arxiv_2605_09569
