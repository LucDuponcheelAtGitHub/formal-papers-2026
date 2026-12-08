module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Dumitru, Laurentiu Leustean,
   "Quantitative asymptotic regularity and $T$-asymptotic regularity for the inexact generalized
   Halpern iteration", arXiv:2603.17105v2, https://arxiv.org/abs/2603.17105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.ProductDecay
public import Papers.arxiv_2603_17105.Defs

import Papers.arxiv_2603_17105.Prerequisites.Analysis.QuantitativeRates.SeriesModuli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Example 1: Schedules and Quantitative Hypotheses

This module formalizes the parameter schedules and hypothesis verifications from Subsection 5.1
(Example 1) of Dumitru and Leu\c{s}tean (`arXiv:2603.17105v2`, updated `2026-07-15`):
$$\alpha_n = \frac{\lambda}{n + J}, \quad \beta_n = 1 - \frac{\lambda + 1}{n + J}, \quad
\delta_n = \frac{1}{n + J}, \quad r_n = \frac{1}{(n + P)^2} r^*,$$
establishing parameter admissibility (`isHalpernParam_ex1`), all seven parts of Lemma 5.1, the
residual series upper bound `M_r = 2 \lceil \|r^*\| \rceil`, and both items of Lemma 5.2.

## Main declarations

* `Papers.arxiv_2603_17105.ex1Alpha`, `Papers.arxiv_2603_17105.ex1Beta`,
  `Papers.arxiv_2603_17105.ex1Delta`, `Papers.arxiv_2603_17105.ex1Residual`.
* `Papers.arxiv_2603_17105.ex1Alpha_add_ex1Beta_add_ex1Delta`,
  `Papers.arxiv_2603_17105.isHalpernParam_ex1`.
* `Papers.arxiv_2603_17105.ex1_sum_defect_zero`,
  `Papers.arxiv_2603_17105.ex1_delta_isSeriesCauchyModulus`,
  `Papers.arxiv_2603_17105.ex1_alpha_isSeriesCauchyModulus`,
  `Papers.arxiv_2603_17105.ex1_beta_isSeriesCauchyModulus`,
  `Papers.arxiv_2603_17105.ex1_beta_isRateOfConvergence`,
  `Papers.arxiv_2603_17105.ex1_residual_sub_isSeriesCauchyModulus`,
  `Papers.arxiv_2603_17105.ex1_residual_isSeriesCauchyModulus`,
  `Papers.arxiv_2603_17105.ex1_residual_series_upperBound`.
* `Papers.arxiv_2603_17105.ex1_delta_isRateOfDivergence`,
  `Papers.arxiv_2603_17105.ex1_delta_isProductDecayModulus`.

## Source correspondence

Corresponds to `Dumitru+Leustean-main.tex`, Subsection 5.1 (Example 1), Lemmas 5.1 and 5.2.
-/

public section

namespace Papers.arxiv_2603_17105

open scoped BigOperators

/-! ### 1. Exponential Envelope Helpers -/

section Helpers

/-- Exponential envelope lower bound `r ≤ ⌈J * exp(r)⌉₊ - J` for `1 ≤ J` and `r : ℕ`. -/
theorem le_ceil_mul_exp_sub {J : ℕ} (hJ : 1 ≤ J) (r : ℕ) :
    r ≤ Nat.ceil ((J : ℝ) * Real.exp (r : ℝ)) - J := by
  have hJ_real : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hexp : (r : ℝ) + 1 ≤ Real.exp (r : ℝ) := by
    simpa only [add_comm] using Real.add_one_le_exp (r : ℝ)
  have hmul : (r : ℝ) + (J : ℝ) ≤ (J : ℝ) * Real.exp (r : ℝ) := by
    have hJ0 : 0 ≤ (J : ℝ) - 1 := by linarith
    have h1 : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (Nat.cast_nonneg r)
    nlinarith
  have hceil_r : ((r + J : ℕ) : ℝ) ≤ (J : ℝ) * Real.exp (r : ℝ) := by
    push_cast
    exact hmul
  have hceil : r + J ≤ Nat.ceil ((J : ℝ) * Real.exp (r : ℝ)) :=
    Nat.cast_le.mp (hceil_r.trans (Nat.le_ceil _))
  omega

/-- Monotonicity of `fun m ↦ ⌈J * exp(m)⌉₊ - J`. -/
theorem monotone_ceil_mul_exp_sub (J : ℕ) :
    Monotone (fun m : ℕ ↦ Nat.ceil ((J : ℝ) * Real.exp (m : ℝ)) - J) := by
  intro a b hab
  refine Nat.sub_le_sub_right (Nat.ceil_mono ?_) J
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Nat.cast_le.mpr hab)) (Nat.cast_nonneg J)

private lemma log_succ_sub_log_le_inv_ex1 {r : ℝ} (hr : 0 < r) :
    Real.log (r + 1) - Real.log r ≤ 1 / r := by
  have hdiv : (r + 1) / r = 1 + 1 / r := by field_simp
  have hpos : 0 < (r + 1) / r := by positivity
  rw [← Real.log_div (by positivity) hr.ne', hdiv]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / r)]

private lemma log_add_succ_sub_log_le_sum_range {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    Real.log ((m : ℝ) + (J : ℝ) + 1) - Real.log (J : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / ((i : ℝ) + (J : ℝ)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton]
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    exact log_succ_sub_log_le_inv_ex1 hJ_pos
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have hpos : 0 < ((m + 1 : ℕ) : ℝ) + (J : ℝ) := by positivity
    have hstep := log_succ_sub_log_le_inv_ex1 hpos
    have hcast : ((m + 1 : ℕ) : ℝ) + (J : ℝ) = (m : ℝ) + (J : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hstep ⊢
    linarith

end Helpers

/-! ### 2. Example 1 Schedules and Quantitative Hypotheses -/

section Example1Schedules

/-- Parameter `α_n = λ / (n + J)` of Example 1 (`\label{example1}`). -/
@[expose]
noncomputable def ex1Alpha (J : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  lam / ((n : ℝ) + (J : ℝ))

/-- Definitional expansion of `ex1Alpha`. -/
theorem ex1Alpha_def (J : ℕ) (lam : ℝ) (n : ℕ) :
    ex1Alpha J lam n = lam / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Evaluation formula for `ex1Alpha`. -/
@[simp, grind =]
theorem ex1Alpha_apply (J : ℕ) (lam : ℝ) (n : ℕ) :
    ex1Alpha J lam n = lam / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Parameter `β_n = 1 - (λ + 1) / (n + J)` of Example 1 (`\label{example1}`). -/
@[expose]
noncomputable def ex1Beta (J : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  1 - (lam + 1) / ((n : ℝ) + (J : ℝ))

/-- Definitional expansion of `ex1Beta`. -/
theorem ex1Beta_def (J : ℕ) (lam : ℝ) (n : ℕ) :
    ex1Beta J lam n = 1 - (lam + 1) / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Evaluation formula for `ex1Beta`. -/
@[simp, grind =]
theorem ex1Beta_apply (J : ℕ) (lam : ℝ) (n : ℕ) :
    ex1Beta J lam n = 1 - (lam + 1) / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Parameter `δ_n = 1 / (n + J)` of Example 1 (shared with Example 2). -/
@[expose]
noncomputable def ex1Delta (J : ℕ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + (J : ℝ))

/-- Definitional expansion of `ex1Delta`. -/
theorem ex1Delta_def (J : ℕ) (n : ℕ) :
    ex1Delta J n = 1 / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Evaluation formula for `ex1Delta`. -/
@[simp, grind =]
theorem ex1Delta_apply (J : ℕ) (n : ℕ) :
    ex1Delta J n = 1 / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Residual sequence `r_n = (1 / (n + P)^2) • r^*` of Examples 1, 2, and 3. -/
@[expose]
noncomputable def ex1Residual {X : Type*} [SMul ℝ X] (P : ℕ) (rStar : X) (n : ℕ) : X :=
  (1 / (((n : ℝ) + (P : ℝ)) ^ 2)) • rStar

/-- Definitional expansion of `ex1Residual`. -/
theorem ex1Residual_def {X : Type*} [SMul ℝ X] (P : ℕ) (rStar : X) (n : ℕ) :
    ex1Residual P rStar n = (1 / (((n : ℝ) + (P : ℝ)) ^ 2)) • rStar :=
  rfl

/-- Evaluation formula for `ex1Residual`. -/
@[simp, grind =]
theorem ex1Residual_apply {X : Type*} [SMul ℝ X] (P : ℕ) (rStar : X) (n : ℕ) :
    ex1Residual P rStar n = (1 / (((n : ℝ) + (P : ℝ)) ^ 2)) • rStar :=
  rfl

/-- Partition of unity `α_n + β_n + δ_n = 1` for Example 1 whenever `1 ≤ J`. -/
theorem ex1Alpha_add_ex1Beta_add_ex1Delta {J : ℕ} (hJ : 1 ≤ J) (lam : ℝ) (n : ℕ) :
    ex1Alpha J lam n + ex1Beta J lam n + ex1Delta J n = 1 := by
  rw [ex1Alpha_apply, ex1Beta_apply, ex1Delta_apply]
  have hnJ : (n : ℝ) + (J : ℝ) ≠ 0 := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    positivity
  field_simp
  ring

/-- Standing parameter admissibility `IsHalpernParam` for Example 1 (`1 ≤ J`, `0 ≤ λ ≤ J - 1`). -/
theorem isHalpernParam_ex1 {J : ℕ} {lam : ℝ} (hJ : 1 ≤ J) (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ (J : ℝ) - 1) :
    IsHalpernParam (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J) := by
  intro n
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hnJ_ge : (1 : ℝ) ≤ (n : ℝ) + (J : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum := ex1Alpha_add_ex1Beta_add_ex1Delta hJ lam n
  have hα₀ : 0 ≤ ex1Alpha J lam n := by rw [ex1Alpha_apply]; positivity
  have hα₁ : ex1Alpha J lam n ≤ 1 := by
    rw [ex1Alpha_apply]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hβ₀ : 0 ≤ ex1Beta J lam n := by
    rw [ex1Beta_apply, sub_nonneg]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hβ₁ : ex1Beta J lam n ≤ 1 := by
    rw [ex1Beta_apply, sub_le_self_iff]
    positivity
  have hδ₀ : 0 ≤ ex1Delta J n := by rw [ex1Delta_apply]; positivity
  have hδ₁ : ex1Delta J n ≤ 1 := by
    rw [ex1Delta_apply]
    exact div_le_one_of_le₀ hnJ_ge (by positivity)
  exact ⟨⟨hα₀, hα₁⟩, ⟨hβ₀, hβ₁⟩, ⟨hδ₀, hδ₁⟩, hsum.le⟩

/-- `(Q0)` with `Mabd = 0` for Example 1 (`\label{example1-quant-hyp-1}`(i)). -/
theorem ex1_sum_defect_zero {J : ℕ} (hJ : 1 ≤ J) (lam : ℝ) :
    Summable (fun n ↦ 1 - ex1Alpha J lam n - ex1Beta J lam n - ex1Delta J n) ∧
      ∑' n : ℕ, (1 - ex1Alpha J lam n - ex1Beta J lam n - ex1Delta J n) ≤ ((0 : ℕ) : ℝ) := by
  have hzero : (fun n ↦ 1 - ex1Alpha J lam n - ex1Beta J lam n - ex1Delta J n) = fun _ ↦ 0 := by
    ext n
    linarith [ex1Alpha_add_ex1Beta_add_ex1Delta hJ lam n]
  rw [hzero]
  simp

/-- `(Q2 δ_n)` with `σ₂(k) = k + 1` for Example 1 (`\label{example1-quant-hyp-1}`(ii)). -/
theorem ex1_delta_isSeriesCauchyModulus {J : ℕ} (hJ : 1 ≤ J) :
    IsSeriesCauchyModulus (fun n ↦ |ex1Delta J n - ex1Delta J (n + 1)|) (fun k ↦ k + 1) := by
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hanti : Antitone (ex1Delta J) := fun a b hab ↦ by
    rw [ex1Delta_apply, ex1Delta_apply]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  refine QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_antitone hanti
    (fun m ↦ by rw [ex1Delta_apply]; positivity) fun k n hn ↦ ?_
  rw [ex1Delta_apply]
  have hrate := QuantitativeRates.isRateOfConvergence_div_add (t := 1) (L := J)
    zero_le_one hJ k (n + 1) (by
      dsimp only
      have hceil : Nat.ceil ((1 : ℝ) * ((k : ℝ) + 1)) = k + 1 := by
        simpa only [one_mul, Nat.cast_add, Nat.cast_one] using Nat.ceil_natCast (k + 1)
      omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrate
  exact hrate

/-- `(Q1 α_n)` with `θ₁(k) = ⌈λ(k + 1)⌉₊` for Example 1 (`\label{example1-quant-hyp-1}`(iii)). -/
theorem ex1_alpha_isSeriesCauchyModulus {J : ℕ} {lam : ℝ} (hJ : 1 ≤ J) (hlam₀ : 0 ≤ lam) :
    IsSeriesCauchyModulus (fun n ↦ |ex1Alpha J lam n - ex1Alpha J lam (n + 1)|)
      (fun k ↦ Nat.ceil (lam * ((k : ℝ) + 1))) := by
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hanti : Antitone (ex1Alpha J lam) := fun a b hab ↦ by
    rw [ex1Alpha_apply, ex1Alpha_apply]
    exact div_le_div_of_nonneg_left hlam₀ (by positivity) (by gcongr)
  refine QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_antitone hanti
    (fun m ↦ by rw [ex1Alpha_apply]; positivity) fun k n hn ↦ ?_
  rw [ex1Alpha_apply]
  have hrate := QuantitativeRates.isRateOfConvergence_div_add hlam₀ hJ k (n + 1)
    (by dsimp only; omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrate
  exact hrate

/-- `(Q1 β_n)` with `γ₁(k) = ⌈(λ + 1)(k + 1)⌉₊` for Example 1
(`\label{example1-quant-hyp-1}`(iv)). -/
theorem ex1_beta_isSeriesCauchyModulus {J : ℕ} {lam : ℝ} (hJ : 1 ≤ J) (hlam₀ : 0 ≤ lam) :
    IsSeriesCauchyModulus (fun n ↦ |ex1Beta J lam n - ex1Beta J lam (n + 1)|)
      (fun k ↦ Nat.ceil ((lam + 1) * ((k : ℝ) + 1))) := by
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hmono : Monotone (ex1Beta J lam) := fun a b hab ↦ by
    rw [ex1Beta_apply, ex1Beta_apply, sub_le_sub_iff_left]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
  have hle : ∀ m, ex1Beta J lam m ≤ 1 := fun m ↦ by
    rw [ex1Beta_apply, sub_le_self_iff]
    positivity
  refine QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_monotone_le_one hmono hle
    fun k n hn ↦ ?_
  rw [ex1Beta_apply, sub_sub_cancel]
  have hrate := QuantitativeRates.isRateOfConvergence_div_add (t := lam + 1) (L := J)
    (by linarith) hJ k (n + 1) (by dsimp only; omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrate
  exact hrate

/-- `(Q2 β_n)` with `γ₂(k) = ⌈(λ + 1)(k + 1)⌉₊` for Example 1
(`\label{example1-quant-hyp-1}`(v)). -/
theorem ex1_beta_isRateOfConvergence {J : ℕ} {lam : ℝ} (hJ : 1 ≤ J) (hlam₀ : 0 ≤ lam) :
    IsRateOfConvergence (ex1Beta J lam) 1
      (fun k ↦ Nat.ceil ((lam + 1) * ((k : ℝ) + 1))) := by
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hrate := QuantitativeRates.isRateOfConvergence_div_add (t := lam + 1) (L := J)
    (by linarith) hJ
  intro k n hn
  have h1 := hrate k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  rw [Real.dist_eq, ex1Beta_apply, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  exact h1

/-- `(Q1 r_n)` with `λ₁(k) = ⌈√(‖r^*‖(k + 1))⌉₊` for Example 1 (`\label{example1-quant-hyp-1}`(vi)).
-/
theorem ex1_residual_sub_isSeriesCauchyModulus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ℕ} (hP : 1 ≤ P) (rStar : X) :
    IsSeriesCauchyModulus
      (fun n ↦ ‖ex1Residual P rStar n - ex1Residual P rStar (n + 1)‖)
      (fun k ↦ Nat.ceil (Real.sqrt (‖rStar‖ * ((k : ℝ) + 1)))) := by
  let a : ℕ → ℝ := fun n ↦ ‖rStar‖ / (((n : ℝ) + (P : ℝ)) ^ 2)
  have hnorm_eq : ∀ n, ‖ex1Residual P rStar n - ex1Residual P rStar (n + 1)‖ =
      |a n - a (n + 1)| := fun n ↦ by
    rw [ex1Residual_apply, ex1Residual_apply, ← sub_smul, norm_smul, Real.norm_eq_abs,
      ← abs_of_nonneg (norm_nonneg rStar), ← abs_mul]
    congr 1
    simp only [a]
    ring
  simp_rw [hnorm_eq]
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hanti : Antitone a := fun i j hij ↦ by
    simp only [a]
    exact div_le_div_of_nonneg_left (norm_nonneg rStar) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
  refine QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_antitone hanti
    (fun m ↦ by simp only [a]; positivity) fun k n hn ↦ ?_
  have hrate := QuantitativeRates.isRateOfConvergence_div_add_sq (norm_nonneg rStar) hP k (n + 1)
    (by dsimp only; omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrate
  simpa only [a, Nat.cast_add, Nat.cast_one] using hrate

/-- `(Q2 r_n)` with `λ₂(k) = ⌈‖r^*‖(k + 1)⌉₊` for Example 1 (`\label{example1-quant-hyp-1}`(vii)).
-/
theorem ex1_residual_isSeriesCauchyModulus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ℕ} (hP : 1 ≤ P) (rStar : X) :
    IsSeriesCauchyModulus (fun n ↦ ‖ex1Residual P rStar n‖)
      (fun k ↦ Nat.ceil (‖rStar‖ * ((k : ℝ) + 1))) := by
  have hnorm : (fun n ↦ ‖ex1Residual P rStar n‖) =
      fun n : ℕ ↦ ‖rStar‖ / (((n : ℝ) + (P : ℝ)) ^ 2) := by
    ext n
    rw [ex1Residual_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), one_div_mul_eq_div]
  rw [hnorm]
  exact QuantitativeRates.isSeriesCauchyModulus_div_add_sq (norm_nonneg rStar) hP

/-- Infinite series upper bound `M_r = 2 ⌈‖r^*‖⌉₊` for `∑ ‖r_n‖` when `1 ≤ P`. -/
theorem ex1_residual_series_upperBound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ℕ} (hP : 1 ≤ P) (rStar : X) :
    Summable (fun n ↦ ‖ex1Residual P rStar n‖) ∧
      ∑' n : ℕ, ‖ex1Residual P rStar n‖ ≤ ((2 * Nat.ceil ‖rStar‖ : ℕ) : ℝ) := by
  have hnorm : (fun n ↦ ‖ex1Residual P rStar n‖) =
      fun n : ℕ ↦ ‖rStar‖ / (((n : ℝ) + (P : ℝ)) ^ 2) := by
    ext n
    rw [ex1Residual_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), one_div_mul_eq_div]
  rw [hnorm, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨QuantitativeRates.summable_div_add_sq (norm_nonneg rStar) hP,
    QuantitativeRates.tsum_div_add_sq_le (norm_nonneg rStar) hP⟩

/-- `(Q1 δ_n)` with `σ₁(n) = ⌈J exp(n)⌉₊ - J` for Example 1 (`\label{example1-quant-hyp-2}`(i)). -/
theorem ex1_delta_isRateOfDivergence {J : ℕ} (hJ : 1 ≤ J) :
    IsRateOfDivergence (ex1Delta J) (fun n ↦ Nat.ceil ((J : ℝ) * Real.exp (n : ℝ)) - J) := by
  intro n
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := by positivity
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
  have hJ_le_ceil : J ≤ Nat.ceil ((J : ℝ) * Real.exp (n : ℝ)) := by
    have h1 : (J : ℝ) ≤ (J : ℝ) * Real.exp (n : ℝ) := le_mul_of_one_le_right hJ0 hexp_ge1
    exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
  set M : ℕ := Nat.ceil ((J : ℝ) * Real.exp (n : ℝ)) - J
  have hM_J : M + J = Nat.ceil ((J : ℝ) * Real.exp (n : ℝ)) := Nat.sub_add_cancel hJ_le_ceil
  have hprod_le : (J : ℝ) * Real.exp (n : ℝ) ≤ (M : ℝ) + (J : ℝ) := by
    have h1 : (J : ℝ) * Real.exp (n : ℝ) ≤ ((M + J : ℕ) : ℝ) := by
      rw [hM_J]
      exact Nat.le_ceil _
    push_cast at h1
    exact h1
  have hlt : (J : ℝ) * Real.exp (n : ℝ) < (M : ℝ) + (J : ℝ) + 1 := by linarith
  have hdiv : Real.exp (n : ℝ) < ((M : ℝ) + (J : ℝ) + 1) / (J : ℝ) := by
    rwa [lt_div_iff₀ (by positivity), mul_comm]
  have hn_log : (n : ℝ) ≤ Real.log ((M : ℝ) + (J : ℝ) + 1) - Real.log (J : ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have hle := (Real.log_lt_log (Real.exp_pos _) hdiv).le
    rwa [Real.log_exp] at hle
  simpa only [ex1Delta_apply] using hn_log.trans (log_add_succ_sub_log_le_sum_range hJ M)

/-- `(Q1^* δ_n)` with `σ₁^*(m, k) = ⌈(m + J + 1)(k + 1)^{1/(1 - ρ)}⌉₊ - J - 1` for Example 1
(`\label{example1-quant-hyp-2}`(ii)). -/
theorem ex1_delta_isProductDecayModulus {J : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * ex1Delta J (n + 1))
      (fun m k ↦
        Nat.ceil (((m : ℝ) + (J : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / (1 - ρ))) - J - 1) := by
  have hprod := QuantitativeRates.isProductDecayModulus_div_add (J := J + 1) (γ := 1 - ρ)
    (by omega) (sub_pos.mpr hρ₁) (by linarith)
  have hfun : (fun n ↦ (1 - ρ) * ex1Delta J (n + 1)) =
      fun n : ℕ ↦ (1 - ρ) / ((n : ℝ) + ((J + 1 : ℕ) : ℝ)) := by
    ext n
    rw [ex1Delta_apply]
    push_cast
    ring
  have hrate :
      (fun m k : ℕ ↦
        Nat.ceil (((m : ℝ) + ((J + 1 : ℕ) : ℝ)) * ((k : ℝ) + 1) ^ (1 / (1 - ρ))) - (J + 1)) =
      fun m k : ℕ ↦
        Nat.ceil (((m : ℝ) + (J : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / (1 - ρ))) - J - 1 := by
    ext m k
    push_cast
    rw [← add_assoc, Nat.sub_add_eq]
  rwa [← hfun, hrate] at hprod

end Example1Schedules

end Papers.arxiv_2603_17105
