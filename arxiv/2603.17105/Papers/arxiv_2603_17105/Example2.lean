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

public import Papers.arxiv_2603_17105.Example1
public import Papers.arxiv_2603_17105.MainTheorems

import Papers.arxiv_2603_17105.Prerequisites.Analysis.QuantitativeRates.SeriesModuli
import PaperLib.Analysis.QuantitativeRates.XuLemma
import Mathlib.Tactic.Positivity

/-!
# Example 2: Schedules, Quantitative Hypotheses, and Rates

This module formalizes Subsection 5.2 (Example 2) of Dumitru and Leu\c{s}tean
(`arXiv:2603.17105v2`, updated `2026-07-15`) for the inexact generalized Halpern iteration and its
Kanzow--Shehu specialization with strict defect
$$1 - (\alpha_n + \beta_n + \delta_n) = \frac{1}{(n + J)^2} > 0, \qquad
M_{\alpha,\beta,\delta} = 2.$$

## Main declarations

* `Papers.arxiv_2603_17105.ex2Alpha`, `Papers.arxiv_2603_17105.ex2Beta`,
  `Papers.arxiv_2603_17105.one_sub_ex2_sum_eq`, `Papers.arxiv_2603_17105.isHalpernParam_ex2`.
* `Papers.arxiv_2603_17105.ex2_defect_series_upperBound`,
  `Papers.arxiv_2603_17105.ex2_alpha_isSeriesCauchyModulus`,
  `Papers.arxiv_2603_17105.ex2_beta_isSeriesCauchyModulus`,
  `Papers.arxiv_2603_17105.ex2_beta_isRateOfConvergence`.
* `Papers.arxiv_2603_17105.ex2Const`, `Papers.arxiv_2603_17105.ex2Chi`,
  `Papers.arxiv_2603_17105.ex2Phi`, `Papers.arxiv_2603_17105.ex2Psi`,
  `Papers.arxiv_2603_17105.ex2PhiStar`, `Papers.arxiv_2603_17105.ex2PsiStar`.
* `Papers.arxiv_2603_17105.ex2_asymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.ex2_tAsymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.ex2_asymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.ex2_tAsymptoticRegularity_rate_Q1s`.
* `Papers.arxiv_2603_17105.ex2TildePhi`, `Papers.arxiv_2603_17105.ex2TildePsi`,
  `Papers.arxiv_2603_17105.ex2_kanzowShehu_exact_rates`.

## Source correspondence

Corresponds to `Dumitru+Leustean-main.tex`, Subsection 5.2 (Example 2), Equation (18),
Propositions 5.6 and 5.7, and Corollary 5.8.
-/

public section

namespace Papers.arxiv_2603_17105

open scoped BigOperators

/-! ### 1. Schedules and Quantitative Hypotheses (`\label{example2}`) -/

section Example2Schedules

/-- Parameter `α_n = 1 / (n + J)` of Example 2 (`\label{example2}`). -/
@[expose]
noncomputable def ex2Alpha (J : ℕ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + (J : ℝ))

/-- Definitional expansion of `ex2Alpha`. -/
theorem ex2Alpha_def (J : ℕ) (n : ℕ) :
    ex2Alpha J n = 1 / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Evaluation formula for `ex2Alpha`. -/
@[simp, grind =]
theorem ex2Alpha_apply (J : ℕ) (n : ℕ) :
    ex2Alpha J n = 1 / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Parameter `β_n = 1 - 2 / (n + J) - 1 / (n + J)^2` of Example 2 (`\label{example2}`). -/
@[expose]
noncomputable def ex2Beta (J : ℕ) (n : ℕ) : ℝ :=
  1 - 2 / ((n : ℝ) + (J : ℝ)) - 1 / (((n : ℝ) + (J : ℝ)) ^ 2)

/-- Definitional expansion of `ex2Beta`. -/
theorem ex2Beta_def (J : ℕ) (n : ℕ) :
    ex2Beta J n = 1 - 2 / ((n : ℝ) + (J : ℝ)) - 1 / (((n : ℝ) + (J : ℝ)) ^ 2) :=
  rfl

/-- Evaluation formula for `ex2Beta`. -/
@[simp, grind =]
theorem ex2Beta_apply (J : ℕ) (n : ℕ) :
    ex2Beta J n = 1 - 2 / ((n : ℝ) + (J : ℝ)) - 1 / (((n : ℝ) + (J : ℝ)) ^ 2) :=
  rfl

/-- Defect identity `1 - (α_n + β_n + δ_n) = 1 / (n + J)^2` (`\eqref{unu-sumabd-2}`) for
Example 2. -/
theorem one_sub_ex2_sum_eq {J : ℕ} (n : ℕ) :
    1 - (ex2Alpha J n + ex2Beta J n + ex1Delta J n) = 1 / (((n : ℝ) + (J : ℝ)) ^ 2) := by
  rw [ex2Alpha_apply, ex2Beta_apply, ex1Delta_apply]
  ring

/-- Standing parameter admissibility `IsHalpernParam` for Example 2 (`3 ≤ J`). -/
theorem isHalpernParam_ex2 {J : ℕ} (hJ : 3 ≤ J) :
    IsHalpernParam (ex2Alpha J) (ex2Beta J) (ex1Delta J) := by
  intro n
  have hJ3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hnJ_ge : (3 : ℝ) ≤ (n : ℝ) + (J : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hα₀ : 0 ≤ ex2Alpha J n := by rw [ex2Alpha_apply]; positivity
  have hα₁ : ex2Alpha J n ≤ 1 := by
    rw [ex2Alpha_apply]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hβ₀ : 0 ≤ ex2Beta J n := by
    rw [ex2Beta_apply]
    have h2 : 2 / ((n : ℝ) + (J : ℝ)) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnJ_ge
    have h1 : 1 / (((n : ℝ) + (J : ℝ)) ^ 2) ≤ 1 / 9 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    linarith
  have hβ₁ : ex2Beta J n ≤ 1 := by
    rw [ex2Beta_apply]
    have h2 : 0 ≤ 2 / ((n : ℝ) + (J : ℝ)) := by positivity
    have h1 : 0 ≤ 1 / (((n : ℝ) + (J : ℝ)) ^ 2) := by positivity
    linarith
  have hδ₀ : 0 ≤ ex1Delta J n := by rw [ex1Delta_apply]; positivity
  have hδ₁ : ex1Delta J n ≤ 1 := by
    rw [ex1Delta_apply]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hsum : ex2Alpha J n + ex2Beta J n + ex1Delta J n ≤ 1 := by
    have hdef := one_sub_ex2_sum_eq (J := J) n
    have hpos : (0 : ℝ) ≤ 1 / (((n : ℝ) + (J : ℝ)) ^ 2) := by positivity
    linarith
  exact ⟨⟨hα₀, hα₁⟩, ⟨hβ₀, hβ₁⟩, ⟨hδ₀, hδ₁⟩, hsum⟩

/-- `(Q0)` with `Mabd = 2` for Example 2 (`\label{example2}`). -/
theorem ex2_defect_series_upperBound {J : ℕ} (hJ : 3 ≤ J) :
    Summable (fun n ↦ 1 - ex2Alpha J n - ex2Beta J n - ex1Delta J n) ∧
      ∑' n : ℕ, (1 - ex2Alpha J n - ex2Beta J n - ex1Delta J n) ≤ ((2 : ℕ) : ℝ) := by
  have heq : (fun n ↦ 1 - ex2Alpha J n - ex2Beta J n - ex1Delta J n) =
      fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + (J : ℝ)) ^ 2) := by
    ext n
    linarith [one_sub_ex2_sum_eq (J := J) n]
  rw [heq, Nat.cast_ofNat]
  refine ⟨QuantitativeRates.summable_div_add_sq zero_le_one (by omega), ?_⟩
  simpa only [Nat.ceil_one, Nat.cast_one, mul_one] using
    QuantitativeRates.tsum_div_add_sq_le (t := 1) (L := J) zero_le_one (by omega)

/-- `(Q1 α_n)` with `θ₁(k) = k + 1` for Example 2 (`\label{example2}`). -/
theorem ex2_alpha_isSeriesCauchyModulus {J : ℕ} (hJ : 3 ≤ J) :
    IsSeriesCauchyModulus (fun n ↦ |ex2Alpha J n - ex2Alpha J (n + 1)|) (fun k ↦ k + 1) := by
  have heq : (fun n ↦ |ex2Alpha J n - ex2Alpha J (n + 1)|) =
      fun n ↦ |ex1Delta J n - ex1Delta J (n + 1)| := by
    ext n
    rw [ex2Alpha_apply, ex2Alpha_apply, ex1Delta_apply, ex1Delta_apply]
  rw [heq]
  exact ex1_delta_isSeriesCauchyModulus (by omega)

private lemma one_sub_ex2Beta_le_three_div {J : ℕ} (hJ : 3 ≤ J) (m : ℕ) :
    1 - ex2Beta J m ≤ 3 / ((m : ℝ) + (J : ℝ)) := by
  have hJ3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hge1 : (1 : ℝ) ≤ (m : ℝ) + (J : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsq_le : 1 / (((m : ℝ) + (J : ℝ)) ^ 2) ≤ 1 / ((m : ℝ) + (J : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hge1 (by omega))
  rw [ex2Beta_apply]
  have hsub : 1 - (1 - 2 / ((m : ℝ) + (J : ℝ)) - 1 / (((m : ℝ) + (J : ℝ)) ^ 2)) =
      2 / ((m : ℝ) + (J : ℝ)) + 1 / (((m : ℝ) + (J : ℝ)) ^ 2) := by
    ring
  have h3 : 3 / ((m : ℝ) + (J : ℝ)) = 2 / ((m : ℝ) + (J : ℝ)) + 1 / ((m : ℝ) + (J : ℝ)) := by
    ring
  linarith

/-- `(Q1 β_n)` with `γ₁(k) = 3(k + 1)` for Example 2 (`\label{example2}`). -/
theorem ex2_beta_isSeriesCauchyModulus {J : ℕ} (hJ : 3 ≤ J) :
    IsSeriesCauchyModulus (fun n ↦ |ex2Beta J n - ex2Beta J (n + 1)|) (fun k ↦ 3 * (k + 1)) := by
  have hJ3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hmono : Monotone (ex2Beta J) := fun a b hab ↦ by
    rw [ex2Beta_apply, ex2Beta_apply]
    have h2 : 2 / ((b : ℝ) + (J : ℝ)) ≤ 2 / ((a : ℝ) + (J : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
    have h1 : 1 / (((b : ℝ) + (J : ℝ)) ^ 2) ≤ 1 / (((a : ℝ) + (J : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
    linarith
  refine QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_monotone_le_one hmono
    (fun m ↦ (isHalpernParam_ex2 hJ).beta_le_one m) fun k n hn ↦ ?_
  refine (one_sub_ex2Beta_le_three_div hJ (n + 1)).trans ?_
  have hk : 3 * ((k : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) + (J : ℝ) := by
    have hn_r : ((3 * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at hn_r ⊢
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `(Q2 β_n)` with `γ₂(k) = 3(k + 1)` for Example 2 (`\label{example2}`). -/
theorem ex2_beta_isRateOfConvergence {J : ℕ} (hJ : 3 ≤ J) :
    IsRateOfConvergence (ex2Beta J) 1 (fun k ↦ 3 * (k + 1)) := by
  intro k n hn
  have hle := (isHalpernParam_ex2 hJ).beta_le_one n
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  refine (one_sub_ex2Beta_le_three_div hJ n).trans ?_
  have hJ3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hk : 3 * ((k : ℝ) + 1) ≤ (n : ℝ) + (J : ℝ) := by
    have hn_r : ((3 * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at hn_r ⊢
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Example2Schedules

/-! ### 2. Rate Constructors and Propositions `\label{prop1-ex2-1}` and `\label{prop1-ex2-2}` -/

section Example2Rates

/-- Constant `K_p = ⌈4 K_p^0⌉₊ + 2 ⌈‖r^*‖⌉₊ + 1` for Example 2 (`\label{prop1-ex2-1}`). -/
@[expose]
noncomputable def ex2Const {X : Type*} [NormedAddCommGroup X] (f : X → X) (ρ : ℝ)
    (x₀ p rStar : X) : ℕ :=
  halpernConst f ρ x₀ p 2 (2 * Nat.ceil ‖rStar‖)

/-- Definitional expansion of `ex2Const`. -/
theorem ex2Const_def {X : Type*} [NormedAddCommGroup X] (f : X → X) (ρ : ℝ) (x₀ p rStar : X) :
    ex2Const f ρ x₀ p rStar = halpernConst f ρ x₀ p 2 (2 * Nat.ceil ‖rStar‖) :=
  rfl

/-- Evaluation formula for `ex2Const`. -/
@[simp, grind =]
theorem ex2Const_apply {X : Type*} [NormedAddCommGroup X] (f : X → X) (ρ : ℝ)
    (x₀ p rStar : X) :
    ex2Const f ρ x₀ p rStar = halpernConst f ρ x₀ p 2 (2 * Nat.ceil ‖rStar‖) :=
  rfl

/-- Explicit ceiling formula for `ex2Const`. -/
theorem ex2Const_eq {X : Type*} [NormedAddCommGroup X] (f : X → X) (ρ : ℝ) (x₀ p rStar : X) :
    ex2Const f ρ x₀ p rStar =
      Nat.ceil (4 * halpernBoundZero f ρ x₀ p) + 2 * Nat.ceil ‖rStar‖ + 1 := by
  rw [ex2Const_def, halpernConst_def]
  norm_num

/-- Combined perturbation Cauchy modulus `χ(k)` for Example 2 (`\label{prop1-ex2-1}`). -/
@[expose]
noncomputable def ex2Chi (Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) : ℕ :=
  max (12 * Kp * (k + 1)) (Nat.ceil (Real.sqrt (2 * rStarNorm * ((k : ℝ) + 1))))

/-- Definitional expansion of `ex2Chi`. -/
theorem ex2Chi_def (Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2Chi Kp rStarNorm k =
      max (12 * Kp * (k + 1)) (Nat.ceil (Real.sqrt (2 * rStarNorm * ((k : ℝ) + 1)))) :=
  rfl

/-- Evaluation formula for `ex2Chi`. -/
@[simp, grind =]
theorem ex2Chi_apply (Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2Chi Kp rStarNorm k =
      max (12 * Kp * (k + 1)) (Nat.ceil (Real.sqrt (2 * rStarNorm * ((k : ℝ) + 1)))) :=
  rfl

/-- Exponential rate of asymptotic regularity `Φ(k)` for Example 2 (`\label{prop1-ex2-1}`). -/
@[expose]
noncomputable def ex2Phi (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil ((J : ℝ) * Real.exp
    (((Nat.ceil (((ex2Chi Kp rStarNorm (2 * k + 1) : ℝ) + 1 +
      (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1 : ℕ) : ℝ))) - J

/-- Definitional expansion of `ex2Phi`. -/
theorem ex2Phi_def (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2Phi ρ J Kp rStarNorm k =
      Nat.ceil ((J : ℝ) * Real.exp
        (((Nat.ceil (((ex2Chi Kp rStarNorm (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1 : ℕ) : ℝ))) -
        J :=
  rfl

/-- Evaluation formula for `ex2Phi`. -/
@[simp, grind =]
theorem ex2Phi_apply (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2Phi ρ J Kp rStarNorm k =
      Nat.ceil ((J : ℝ) * Real.exp
        (((Nat.ceil (((ex2Chi Kp rStarNorm (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1 : ℕ) : ℝ))) -
        J :=
  rfl

/-- Exponential rate of `T`-asymptotic regularity `Ψ(k)` for Example 2 (`\label{prop1-ex2-1}`). -/
@[expose]
noncomputable def ex2Psi (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) : ℕ :=
  max (ex2Phi ρ J Kp rStarNorm (3 * k + 2)) (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1)

/-- Definitional expansion of `ex2Psi`. -/
theorem ex2Psi_def (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2Psi ρ J Kp rStarNorm k =
      max (ex2Phi ρ J Kp rStarNorm (3 * k + 2)) (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1) :=
  rfl

/-- Evaluation formula for `ex2Psi`. -/
@[simp, grind =]
theorem ex2Psi_apply (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2Psi ρ J Kp rStarNorm k =
      max (ex2Phi ρ J Kp rStarNorm (3 * k + 2)) (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1) :=
  rfl

/-- Polynomial rate of asymptotic regularity `Φ^*(k)` for Example 2 (`\label{prop1-ex2-2}`). -/
@[expose]
noncomputable def ex2PhiStar (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (((ex2Chi Kp rStarNorm (2 * k + 1) : ℝ) + (J : ℝ) + 2) *
    ((4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ)))) - J

/-- Definitional expansion of `ex2PhiStar`. -/
theorem ex2PhiStar_def (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2PhiStar ρ J Kp rStarNorm k =
      Nat.ceil (((ex2Chi Kp rStarNorm (2 * k + 1) : ℝ) + (J : ℝ) + 2) *
        ((4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ)))) - J :=
  rfl

/-- Evaluation formula for `ex2PhiStar`. -/
@[simp, grind =]
theorem ex2PhiStar_apply (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2PhiStar ρ J Kp rStarNorm k =
      Nat.ceil (((ex2Chi Kp rStarNorm (2 * k + 1) : ℝ) + (J : ℝ) + 2) *
        ((4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ)))) - J :=
  rfl

/-- Polynomial rate of `T`-asymptotic regularity `Ψ^*(k)` for Example 2 (`\label{prop1-ex2-2}`).
-/
@[expose]
noncomputable def ex2PsiStar (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) : ℕ :=
  max (ex2PhiStar ρ J Kp rStarNorm (3 * k + 2)) (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1)

/-- Definitional expansion of `ex2PsiStar`. -/
theorem ex2PsiStar_def (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2PsiStar ρ J Kp rStarNorm k =
      max (ex2PhiStar ρ J Kp rStarNorm (3 * k + 2))
        (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1) :=
  rfl

/-- Evaluation formula for `ex2PsiStar`. -/
@[simp, grind =]
theorem ex2PsiStar_apply (ρ : ℝ) (J Kp : ℕ) (rStarNorm : ℝ) (k : ℕ) :
    ex2PsiStar ρ J Kp rStarNorm k =
      max (ex2PhiStar ρ J Kp rStarNorm (3 * k + 2))
        (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1) :=
  rfl

/-- Direct verification that `ex2Chi` is a series Cauchy modulus for the Example 2 perturbation
sequence `Kp * d_n + ‖r (n + 1) - r n‖`. -/
private lemma ex2_perturbation_isSeriesCauchyModulus {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {J P Kp : ℕ} (hJ : 3 ≤ J) (hP : 1 ≤ P) (hKp : 1 ≤ Kp) (rStar : X) :
    IsSeriesCauchyModulus
      (fun n ↦ (Kp : ℝ) * (|ex2Alpha J (n + 1) - ex2Alpha J n| +
        |ex2Beta J (n + 1) - ex2Beta J n| + |ex1Delta J (n + 1) - ex1Delta J n|) +
        ‖ex1Residual P rStar (n + 1) - ex1Residual P rStar n‖)
      (ex2Chi Kp ‖rStar‖) := by
  let d : ℕ → ℝ := fun n ↦ |ex2Alpha J (n + 1) - ex2Alpha J n| +
    |ex2Beta J (n + 1) - ex2Beta J n| + |ex1Delta J (n + 1) - ex1Delta J n|
  let dr : ℕ → ℝ := fun n ↦ ‖ex1Residual P rStar (n + 1) - ex1Residual P rStar n‖
  rw [isSeriesCauchyModulus_iff]
  intro k n l hn
  have hsub : ∑ i ∈ Finset.range (n + l + 1), ((Kp : ℝ) * d i + dr i) -
      ∑ i ∈ Finset.range (n + 1), ((Kp : ℝ) * d i + dr i) =
      ∑ i ∈ Finset.Icc (n + 1) (n + l), ((Kp : ℝ) * d i + dr i) := by
    have hs := (Finset.sum_range_add_sum_Ico (fun i ↦ (Kp : ℝ) * d i + dr i)
      (by omega : n + 1 ≤ n + l + 1)).symm
    have hico : Finset.Ico (n + 1) (n + l + 1) = Finset.Icc (n + 1) (n + l) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hico] at hs; linarith
  rw [hsub, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.sum_add_distrib]
  have hJ3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have h12 : 12 * Kp * (k + 1) ≤ n := (le_max_left _ _).trans hn
  have hr_idx : Nat.ceil (Real.sqrt (2 * ‖rStar‖ * ((k : ℝ) + 1))) ≤ n :=
    (le_max_right _ _).trans hn
  let g : ℕ → ℝ := fun i ↦ 4 / ((i : ℝ) + (J : ℝ)) + 1 / (((i : ℝ) + (J : ℝ)) ^ 2)
  have htel : ∀ i, d i = g i - g (i + 1) := fun i ↦ by
    have hα : |ex2Alpha J (i + 1) - ex2Alpha J i| =
        1 / ((i : ℝ) + (J : ℝ)) - 1 / (((i + 1 : ℕ) : ℝ) + (J : ℝ)) := by
      rw [ex2Alpha_apply, ex2Alpha_apply, abs_of_nonpos]
      · push_cast; ring
      · exact sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    have hδ : |ex1Delta J (i + 1) - ex1Delta J i| =
        1 / ((i : ℝ) + (J : ℝ)) - 1 / (((i + 1 : ℕ) : ℝ) + (J : ℝ)) := by
      rw [ex1Delta_apply, ex1Delta_apply, abs_of_nonpos]
      · push_cast; ring
      · exact sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    have hβ : |ex2Beta J (i + 1) - ex2Beta J i| =
        (2 / ((i : ℝ) + (J : ℝ)) + 1 / (((i : ℝ) + (J : ℝ)) ^ 2)) -
        (2 / (((i + 1 : ℕ) : ℝ) + (J : ℝ)) + 1 / ((((i + 1 : ℕ) : ℝ) + (J : ℝ)) ^ 2)) := by
      rw [ex2Beta_apply, ex2Beta_apply, abs_of_nonneg]
      · push_cast; ring
      · have h2 : 2 / (((i + 1 : ℕ) : ℝ) + (J : ℝ)) ≤ 2 / ((i : ℝ) + (J : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; linarith)
        have h1 : 1 / ((((i + 1 : ℕ) : ℝ) + (J : ℝ)) ^ 2) ≤ 1 / (((i : ℝ) + (J : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2)
        linarith
    simp only [d, g]; rw [hα, hβ, hδ]; ring
  have hset : Finset.Icc (n + 1) (n + l) = Finset.Ico (n + 1) (n + 1 + l) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsum_d : ∑ i ∈ Finset.Icc (n + 1) (n + l), (Kp : ℝ) * d i ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    simp_rw [htel]
    rw [← Finset.mul_sum, hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have hshift : ∑ i ∈ Finset.range l, (g (n + 1 + i) - g (n + 1 + i + 1)) =
        g (n + 1) - g (n + 1 + l) := by
      simpa only [Nat.add_assoc] using
        Finset.sum_range_sub' (fun i ↦ g (n + 1 + i)) l
    rw [hshift]
    have hg_nonneg : 0 ≤ g (n + 1 + l) := by simp only [g]; positivity
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ hg_nonneg) (Nat.cast_nonneg Kp)).trans ?_
    have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + (J : ℝ) := by push_cast; linarith
    have hsq_le : 1 / ((((n + 1 : ℕ) : ℝ) + (J : ℝ)) ^ 2) ≤
        1 / (((n + 1 : ℕ) : ℝ) + (J : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hge1 (by omega))
    have hg_le : g (n + 1) ≤ 6 / (((n + 1 : ℕ) : ℝ) + (J : ℝ)) := by
      simp only [g]
      have h6 : 6 / (((n + 1 : ℕ) : ℝ) + (J : ℝ)) =
          4 / (((n + 1 : ℕ) : ℝ) + (J : ℝ)) + 2 / (((n + 1 : ℕ) : ℝ) + (J : ℝ)) := by ring
      have h12' : 1 / (((n + 1 : ℕ) : ℝ) + (J : ℝ)) ≤ 2 / (((n + 1 : ℕ) : ℝ) + (J : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_left hg_le (Nat.cast_nonneg Kp)).trans ?_
    have hden_ge : 12 * (Kp : ℝ) * ((k : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) + (J : ℝ) := by
      have h12_r : ((12 * Kp * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h12
      push_cast at h12_r ⊢; linarith
    rw [mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) Kp]
  have hsum_r : ∑ i ∈ Finset.Icc (n + 1) (n + l), dr i ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have hrev : ∀ i, dr i = ‖ex1Residual P rStar i - ex1Residual P rStar (i + 1)‖ := fun i ↦
      norm_sub_rev _ _
    simp_rw [hrev]
    have hcast : Real.sqrt (‖rStar‖ * (((2 * k + 1 : ℕ) : ℝ) + 1)) =
        Real.sqrt (2 * ‖rStar‖ * ((k : ℝ) + 1)) := by congr 1; push_cast; ring
    have hr_mod := sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ norm_nonneg _)
      (ex1_residual_sub_isSeriesCauchyModulus hP rStar) (k := 2 * k + 1) (n := n)
      (by rw [hcast]; exact hr_idx) l
    have h2k : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [h2k] at hr_mod
  have hhalf : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  linarith

private lemma one_sub_mul_ex1Delta_mem {J : ℕ} {ρ : ℝ} (hJ : 3 ≤ J) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (n : ℕ) :
    (1 - ρ) * ex1Delta J (n + 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr hρ₁.le) ((isHalpernParam_ex2 hJ).delta_nonneg (n + 1)),
    by
      nlinarith [hρ₀, (isHalpernParam_ex2 hJ).delta_nonneg (n + 1),
        (isHalpernParam_ex2 hJ).delta_le_one (n + 1)]⟩

private lemma eighteen_mul_le_ex2Chi {Kp : ℕ} (hKp : 1 ≤ Kp) (rStarNorm : ℝ) (k : ℕ) :
    3 * (6 * Kp * (k + 1) - 1 + 1) ≤ ex2Chi Kp rStarNorm (2 * (3 * k + 2) + 1) := by
  rw [ex2Chi_def]
  refine le_trans ?_ (le_max_left _ _)
  have h6 : 1 ≤ 6 * Kp * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hKp) (Nat.succ_pos k)
  have hsub : 3 * (6 * Kp * (k + 1) - 1 + 1) = 18 * Kp * (k + 1) := by
    rw [Nat.sub_add_cancel h6]; ring
  have : 18 * Kp * (k + 1) ≤ 72 * Kp * (k + 1) := Nat.mul_le_mul_right _ (by gcongr; omega)
  have heq : 12 * Kp * (2 * (3 * k + 2) + 1 + 1) = 72 * Kp * (k + 1) := by ring
  omega

/-- Proposition `\label{prop1-ex2-1}`(i): exponential rate of asymptotic regularity `ex2Phi` for
Example 2. -/
theorem ex2_asymptoticRegularity_rate_Q1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hJ : 3 ≤ J) (hP : 1 ≤ P) :
    IsRateOfAsymptoticRegularity
      (inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J) (ex1Residual P rStar) x₀)
      (ex2Phi ρ J (ex2Const f ρ x₀ p rStar) ‖rStar‖) := by
  set Kp := ex2Const f ρ x₀ p rStar
  have hKp_pos : 1 ≤ Kp := halpernConst_ge_one _ _ _ _ _ _
  have hparam := isHalpernParam_ex2 hJ
  have hQ0 := ex2_defect_series_upperBound hJ
  have hMr := ex1_residual_series_upperBound hP rStar
  have hχ := ex2_perturbation_isSeriesCauchyModulus hJ hP hKp_pos rStar
  have hθ := isRateOfDivergence_one_sub_mul_delta_shift hparam hρ₁
    (ex1_delta_isRateOfDivergence (by omega : 1 ≤ J))
  have hxu := isRateOfConvergence_xu_add
    (s := fun n ↦ ‖inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J)
      (ex1Residual P rStar) x₀ (n + 1) -
      inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J)
        (ex1Residual P rStar) x₀ n‖)
    (L := 2 * Kp) (by omega)
    (one_sub_mul_ex1Delta_mem hJ hρ₀ hρ₁)
    (fun _ ↦ by positivity)
    (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      have hb := norm_inexactGenHalpern_succ_sub_le_two_mul_halpernConst
        hT hρ₀ hρ₁ hf hparam hp hQ0.1 hQ0.2 hMr.1 hMr.2 x₀ n
      rw [← ex2Const_def] at hb
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hb)
    hθ hχ
    (fun n ↦ by
      have hr := norm_inexactGenHalpern_succ_succ_sub_le_const
        hT hρ₀ hρ₁ hf hparam hp hQ0.1 hQ0.2 hMr.1 hMr.2 x₀ n
      rw [← ex2Const_def] at hr
      simpa only [Nat.add_assoc, add_assoc] using hr)
  refine (isRateOfAsymptoticRegularity_iff_norm_sub (X := X)).mpr
    (QuantitativeRates.isRateOfConvergence_mono hxu fun k ↦ ?_)
  rw [maxPrefix_eq_self_of_mono (monotone_ceil_mul_exp_sub J), ex2Phi_def]
  have hL_cast : 2 * ((2 * Kp : ℕ) : ℝ) * ((k : ℝ) + 1) = 4 * (Kp : ℝ) * ((k : ℝ) + 1) := by
    push_cast; ring
  have hnat_cast :
      ((ex2Chi Kp ‖rStar‖ (2 * k + 1) + 1 +
          Nat.ceil (Real.log (2 * ((2 * Kp : ℕ) : ℝ) * ((k : ℝ) + 1))) : ℕ) : ℝ) =
        (ex2Chi Kp ‖rStar‖ (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ) := by
    rw [hL_cast]; push_cast; ring
  rw [hnat_cast]
  set m := Nat.ceil (((ex2Chi Kp ‖rStar‖ (2 * k + 1) : ℝ) + 1 +
    (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1
  have h1 : 1 ≤ Nat.ceil ((J : ℝ) * Real.exp (m : ℝ)) - J :=
    (Nat.le_add_left 1 _).trans (le_ceil_mul_exp_sub (by omega : 1 ≤ J) m)
  dsimp only
  omega

/-- Proposition `\label{prop1-ex2-1}`(ii): exponential rate of `T`-asymptotic regularity `ex2Psi`
for Example 2. -/
theorem ex2_tAsymptoticRegularity_rate_Q1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hJ : 3 ≤ J) (hP : 1 ≤ P) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J)
        (ex1Residual P rStar) x₀ n -
        T (inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J)
          (ex1Residual P rStar) x₀ n)‖) 0
      (ex2Psi ρ J (ex2Const f ρ x₀ p rStar) ‖rStar‖) := by
  have hQ0 := ex2_defect_series_upperBound hJ
  have hMr := ex1_residual_series_upperBound hP rStar
  have hbase := tAsymptoticRegularity_of_rate hT hp hρ₀ hρ₁ hf (isHalpernParam_ex2 hJ)
    hQ0.1 hQ0.2 hMr.1 hMr.2
    (ex2_asymptoticRegularity_rate_Q1 rStar x₀ hT hp hρ₀ hρ₁ hf hJ hP)
    (ex2_beta_isRateOfConvergence hJ) (ex1_residual_isSeriesCauchyModulus hP rStar)
  rw [← ex2Const_def] at hbase
  set Kp := ex2Const f ρ x₀ p rStar
  refine QuantitativeRates.isRateOfConvergence_mono hbase fun k ↦ ?_
  rw [ex2Psi_def]
  have hKp_pos : 1 ≤ Kp := halpernConst_ge_one _ _ _ _ _ _
  have h18 : 3 * (6 * Kp * (k + 1) - 1 + 1) ≤ ex2Phi ρ J Kp ‖rStar‖ (3 * k + 2) := by
    rw [ex2Phi_def]
    have harg : ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1) ≤
        Nat.ceil (((ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1))) : ℝ)) /
          (1 - ρ)) + 1 := by
      have hdiv : (ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) ≤
          ((ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) + 1 +
            (Nat.ceil (Real.log (4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1))) : ℝ)) / (1 - ρ) := by
        rw [le_div_iff₀ (sub_pos.mpr hρ₁)]
        nlinarith [hρ₀, Nat.cast_nonneg (α := ℝ) (ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1)),
          Nat.cast_nonneg (α := ℝ)
            (Nat.ceil (Real.log (4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1))))]
      have hceil := Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))
      omega
    exact (eighteen_mul_le_ex2Chi hKp_pos ‖rStar‖ k).trans
      (harg.trans (le_ceil_mul_exp_sub (by omega : 1 ≤ J) _))
  have hceil_eq : Nat.ceil (‖rStar‖ * (((3 * k + 2 : ℕ) : ℝ) + 1)) + 1 =
      Nat.ceil (3 * ‖rStar‖ * ((k : ℝ) + 1)) + 1 := by congr 2; push_cast; ring
  rw [hceil_eq]
  exact max_le ((le_max_left _ _).trans (le_refl _))
    (max_le (h18.trans (le_max_left _ _)) (le_max_right _ _))

/-- Proposition `\label{prop1-ex2-2}`(i): polynomial rate of asymptotic regularity `ex2PhiStar`
for Example 2. -/
theorem ex2_asymptoticRegularity_rate_Q1s {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hJ : 3 ≤ J) (hP : 1 ≤ P) :
    IsRateOfAsymptoticRegularity
      (inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J) (ex1Residual P rStar) x₀)
      (ex2PhiStar ρ J (ex2Const f ρ x₀ p rStar) ‖rStar‖) := by
  set Kp := ex2Const f ρ x₀ p rStar
  have hKp_pos : 1 ≤ Kp := halpernConst_ge_one _ _ _ _ _ _
  have hparam := isHalpernParam_ex2 hJ
  have hQ0 := ex2_defect_series_upperBound hJ
  have hMr := ex1_residual_series_upperBound hP rStar
  have hχ := ex2_perturbation_isSeriesCauchyModulus hJ hP hKp_pos rStar
  have hQ1s := ex1_delta_isProductDecayModulus (J := J) hρ₀ hρ₁
  have hxu := QuantitativeRates.isRateOfConvergence_xu_prod
    (s := fun n ↦ ‖inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J)
      (ex1Residual P rStar) x₀ (n + 1) -
      inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J)
        (ex1Residual P rStar) x₀ n‖)
    (L := 2 * Kp) (by omega)
    (one_sub_mul_ex1Delta_mem hJ hρ₀ hρ₁)
    (fun _ ↦ by positivity)
    (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      have hb := norm_inexactGenHalpern_succ_sub_le_two_mul_halpernConst
        hT hρ₀ hρ₁ hf hparam hp hQ0.1 hQ0.2 hMr.1 hMr.2 x₀ n
      rw [← ex2Const_def] at hb
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hb)
    (fun n ↦ by
      have hr := norm_inexactGenHalpern_succ_succ_sub_le_const
        hT hρ₀ hρ₁ hf hparam hp hQ0.1 hQ0.2 hMr.1 hMr.2 x₀ n
      rw [← ex2Const_def] at hr
      simpa only [Nat.add_assoc, add_assoc] using hr)
    hχ hQ1s
  refine (isRateOfAsymptoticRegularity_iff_norm_sub (X := X)).mpr
    (QuantitativeRates.isRateOfConvergence_mono hxu fun k ↦ ?_)
  rw [ex2PhiStar_def]
  have h1_4k : 1 ≤ 2 * (2 * Kp) * (k + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega : 0 < 2 * Kp)) (Nat.succ_pos k)
  have h4k_cast :
      ((2 * (2 * Kp) * (k + 1) - 1 : ℕ) : ℝ) + 1 = 4 * (Kp : ℝ) * ((k : ℝ) + 1) := by
    have hsub : ((2 * (2 * Kp) * (k + 1) - 1 : ℕ) : ℝ) + 1 =
        ((2 * (2 * Kp) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_add_cancel h1_4k)
    rw [hsub]; push_cast; ring
  rw [h4k_cast]
  have hadd : ((ex2Chi Kp ‖rStar‖ (2 * k + 1) + 1 : ℕ) : ℝ) + (J : ℝ) + 1 =
      (ex2Chi Kp ‖rStar‖ (2 * k + 1) : ℝ) + (J : ℝ) + 2 := by push_cast; ring
  rw [hadd]
  have h4kp : 1 ≤ 4 * Kp * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hKp_pos) (Nat.succ_pos k)
  have hrpow_ge_one : (1 : ℝ) ≤ (4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ)) :=
    Real.one_le_rpow (by
      have hcast : (4 : ℝ) * (Kp : ℝ) * ((k : ℝ) + 1) = ((4 * Kp * (k + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]; exact_mod_cast h4kp) (div_nonneg zero_le_one (sub_pos.mpr hρ₁).le)
  have hmul : ((J + 1 : ℕ) : ℝ) ≤
      ((ex2Chi Kp ‖rStar‖ (2 * k + 1) : ℝ) + (J : ℝ) + 2) *
        ((4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ))) := by
    have hleft : ((J + 1 : ℕ) : ℝ) ≤ (ex2Chi Kp ‖rStar‖ (2 * k + 1) : ℝ) + (J : ℝ) + 2 := by
      push_cast; linarith
    exact hleft.trans (le_mul_of_one_le_right (by positivity) hrpow_ge_one)
  have hceil_ge : J + 1 ≤ Nat.ceil (((ex2Chi Kp ‖rStar‖ (2 * k + 1) : ℝ) + (J : ℝ) + 2) *
      ((4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ)))) :=
    Nat.cast_le.mp (hmul.trans (Nat.le_ceil _))
  omega

/-- Proposition `\label{prop1-ex2-2}`(ii): polynomial rate of `T`-asymptotic regularity
`ex2PsiStar` for Example 2. -/
theorem ex2_tAsymptoticRegularity_rate_Q1s {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hJ : 3 ≤ J) (hP : 1 ≤ P) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J)
        (ex1Residual P rStar) x₀ n -
        T (inexactGenHalpern T f (ex2Alpha J) (ex2Beta J) (ex1Delta J)
          (ex1Residual P rStar) x₀ n)‖) 0
      (ex2PsiStar ρ J (ex2Const f ρ x₀ p rStar) ‖rStar‖) := by
  have hQ0 := ex2_defect_series_upperBound hJ
  have hMr := ex1_residual_series_upperBound hP rStar
  have hbase := tAsymptoticRegularity_of_rate hT hp hρ₀ hρ₁ hf (isHalpernParam_ex2 hJ)
    hQ0.1 hQ0.2 hMr.1 hMr.2
    (ex2_asymptoticRegularity_rate_Q1s rStar x₀ hT hp hρ₀ hρ₁ hf hJ hP)
    (ex2_beta_isRateOfConvergence hJ) (ex1_residual_isSeriesCauchyModulus hP rStar)
  rw [← ex2Const_def] at hbase
  set Kp := ex2Const f ρ x₀ p rStar
  refine QuantitativeRates.isRateOfConvergence_mono hbase fun k ↦ ?_
  rw [ex2PsiStar_def]
  have hKp_pos : 1 ≤ Kp := halpernConst_ge_one _ _ _ _ _ _
  have h18 : 3 * (6 * Kp * (k + 1) - 1 + 1) ≤ ex2PhiStar ρ J Kp ‖rStar‖ (3 * k + 2) := by
    rw [ex2PhiStar_def]
    have hchi := eighteen_mul_le_ex2Chi hKp_pos ‖rStar‖ k
    have h4kp : 1 ≤ 4 * Kp * (3 * k + 2 + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) hKp_pos) (Nat.succ_pos _)
    have hrpow_ge_one :
        (1 : ℝ) ≤ (4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1)) ^ (1 / (1 - ρ)) :=
      Real.one_le_rpow (by
        have hcast : (4 : ℝ) * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1) =
            ((4 * Kp * (3 * k + 2 + 1) : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]; exact_mod_cast h4kp) (div_nonneg zero_le_one (sub_pos.mpr hρ₁).le)
    have hmul : ((ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1) + J + 2 : ℕ) : ℝ) ≤
        ((ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) + (J : ℝ) + 2) *
          ((4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1)) ^ (1 / (1 - ρ))) := by
      have hleft : ((ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1) + J + 2 : ℕ) : ℝ) =
          (ex2Chi Kp ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) + (J : ℝ) + 2 := by push_cast; ring
      rw [hleft]; exact le_mul_of_one_le_right (by positivity) hrpow_ge_one
    have hceil := Nat.cast_le.mp (hmul.trans (Nat.le_ceil _))
    omega
  have hceil_eq : Nat.ceil (‖rStar‖ * (((3 * k + 2 : ℕ) : ℝ) + 1)) + 1 =
      Nat.ceil (3 * ‖rStar‖ * ((k : ℝ) + 1)) + 1 := by congr 2; push_cast; ring
  rw [hceil_eq]
  exact max_le ((le_max_left _ _).trans (le_refl _))
    (max_le (h18.trans (le_max_left _ _)) (le_max_right _ _))

end Example2Rates

/-! ### 3. Kanzow--Shehu Exact Specialization (`\label{cor-ex2-rrhozero}`) -/

section Example2KanzowShehu

/-- Quadratic rate of asymptotic regularity `Φ̃(k)` for the exact Kanzow--Shehu specialization of
Example 2 (`\label{cor-ex2-rrhozero}`). -/
@[expose]
def ex2TildePhi (J Kp : ℕ) (k : ℕ) : ℕ :=
  144 * Kp ^ 2 * (k + 1) ^ 2 + 4 * (J + 2) * Kp * (k + 1) - J

/-- Definitional expansion of `ex2TildePhi`. -/
theorem ex2TildePhi_def (J Kp : ℕ) (k : ℕ) :
    ex2TildePhi J Kp k = 144 * Kp ^ 2 * (k + 1) ^ 2 + 4 * (J + 2) * Kp * (k + 1) - J :=
  rfl

/-- Evaluation formula for `ex2TildePhi`. -/
@[simp, grind =]
theorem ex2TildePhi_apply (J Kp : ℕ) (k : ℕ) :
    ex2TildePhi J Kp k = 144 * Kp ^ 2 * (k + 1) ^ 2 + 4 * (J + 2) * Kp * (k + 1) - J :=
  rfl

/-- Quadratic rate of `T`-asymptotic regularity `Ψ̃(k) = Φ̃(3k + 2)` for the exact Kanzow--Shehu
specialization of Example 2 (`\label{cor-ex2-rrhozero}`). -/
@[expose]
def ex2TildePsi (J Kp : ℕ) (k : ℕ) : ℕ :=
  ex2TildePhi J Kp (3 * k + 2)

/-- Definitional expansion of `ex2TildePsi`. -/
theorem ex2TildePsi_def (J Kp : ℕ) (k : ℕ) :
    ex2TildePsi J Kp k = ex2TildePhi J Kp (3 * k + 2) :=
  rfl

/-- Evaluation formula for `ex2TildePsi`. -/
@[simp, grind =]
theorem ex2TildePsi_apply (J Kp : ℕ) (k : ℕ) :
    ex2TildePsi J Kp k = ex2TildePhi J Kp (3 * k + 2) :=
  rfl

/-- Corollary `\label{cor-ex2-rrhozero}`: quadratic rates `ex2TildePhi` and `ex2TildePsi` for the
exact Kanzow--Shehu specialization of Example 2 (`r^* = 0`, `ρ = 0`, `f = const u`). -/
theorem ex2_kanzowShehu_exact_rates {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (u : X) {J P : ℕ} (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hJ : 3 ≤ J) (hP : 1 ≤ P) :
    let Kp := Nat.ceil (4 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1
    IsRateOfAsymptoticRegularity
      (kanzowShehuIter T u (ex2Alpha J) (ex2Beta J) (ex1Delta J) (ex1Residual P (0 : X)) x₀)
      (ex2TildePhi J Kp) ∧
    IsRateOfConvergence
      (fun n ↦ ‖kanzowShehuIter T u (ex2Alpha J) (ex2Beta J) (ex1Delta J)
        (ex1Residual P (0 : X)) x₀ n -
        T (kanzowShehuIter T u (ex2Alpha J) (ex2Beta J) (ex1Delta J)
          (ex1Residual P (0 : X)) x₀ n)‖) 0
      (ex2TildePsi J Kp) := by
  have hf : ∀ x y : X, ‖(fun _ ↦ u) x - (fun _ ↦ u) y‖ ≤ (0 : ℝ) * ‖x - y‖ := by
    intro x y
    simp only [sub_self, norm_zero, zero_mul, le_refl]
  have hKp : ex2Const (fun _ ↦ u) 0 x₀ p (0 : X) =
      Nat.ceil (4 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1 := by
    rw [ex2Const_eq, halpernBoundZero_const]
    simp
  have h1 := ex2_asymptoticRegularity_rate_Q1s (0 : X) x₀ hT hp le_rfl zero_lt_one hf hJ hP
  have h2 := ex2_tAsymptoticRegularity_rate_Q1s (0 : X) x₀ hT hp le_rfl zero_lt_one hf hJ hP
  rw [hKp] at h1 h2
  set Kp := Nat.ceil (4 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1
  have hPhi_le : ∀ k : ℕ, ex2PhiStar 0 J Kp ‖(0 : X)‖ k ≤ ex2TildePhi J Kp k := by
    intro k
    rw [ex2PhiStar_def, ex2TildePhi_def, ex2Chi_def]
    simp only [norm_zero, mul_zero, zero_mul, Real.sqrt_zero, Nat.ceil_zero, Nat.max_zero,
      sub_zero, div_one, Real.rpow_one]
    have hnat_prod :
        (((12 * Kp * ((2 * k + 1) + 1) : ℕ) : ℝ) + (J : ℝ) + 2) *
          (4 * (Kp : ℝ) * ((k : ℝ) + 1)) =
        (((96 * Kp ^ 2 * (k + 1) ^ 2 + 4 * (J + 2) * Kp * (k + 1) : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hnat_prod, Nat.ceil_natCast]
    refine Nat.sub_le_sub_right ?_ J
    nlinarith
  have hPsi_le : ∀ k : ℕ, ex2PsiStar 0 J Kp ‖(0 : X)‖ k ≤ ex2TildePsi J Kp k := by
    intro k
    rw [ex2PsiStar_def, ex2TildePsi_def]
    have hzero : Nat.ceil (3 * ‖(0 : X)‖ * ((k : ℝ) + 1)) + 1 = 1 := by simp
    rw [hzero]
    refine max_le (hPhi_le (3 * k + 2)) ?_
    rw [ex2TildePhi_def]
    have hKp_pos : 1 ≤ Kp := Nat.le_add_left 1 _
    have hprod : J + 1 ≤ 4 * (J + 2) * Kp * (3 * k + 2 + 1) := by
      have : 4 * (J + 2) * 1 * 3 ≤ 4 * (J + 2) * Kp * (3 * k + 2 + 1) := by gcongr; omega
      omega
    omega
  refine ⟨(isRateOfAsymptoticRegularity_iff_norm_sub (X := X)).mpr
      (QuantitativeRates.isRateOfConvergence_mono
        ((isRateOfAsymptoticRegularity_iff_norm_sub (X := X)).mp h1) hPhi_le),
    QuantitativeRates.isRateOfConvergence_mono h2 hPsi_le⟩

end Example2KanzowShehu

end Papers.arxiv_2603_17105
