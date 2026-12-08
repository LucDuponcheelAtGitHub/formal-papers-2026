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

public import Papers.arxiv_2603_17105.Defs

import Papers.arxiv_2603_17105.Prerequisites.Analysis.QuantitativeRates.SeriesModuli
import Mathlib.Tactic.Positivity

/-!
# Inexact Generalized Halpern Iteration: Norm Bounds and Divergence Shifts

This module formalizes Section 3 of Dumitru and Leu\c{s}tean (`arXiv:2603.17105v2`, updated
`2026-07-15`):

* Explicit series upper bound `M_r` (`halpernErrBound`) computed from `(Q2 r_n)`.
* Inductive fixed-point distance estimates (Lemmas 3.1 and 3.2, Equation (4)).
* Main technical consecutive-step and operator-residual inequalities (Lemma 3.3, Equations (6)–(7)).
* Divergence-rate properties (Lemma 3.4): the unconditional lower bound
  `le_divergenceRate_add_one` (`n ≤ σ₁ n + 1`, matching Lemma 3.4(i)), the shifted-and-scaled rate
  `isRateOfDivergence_one_sub_mul_delta_shift` (Lemma 3.4(ii)), plus the supplementary strict-bound
  strengthening `le_divergenceRate_of_lt_one` (`δ i < 1 → n ≤ σ₁ n`) and sharpness witness
  `exists_halpern_divergenceRate_counterexample`.
* Uniform norm bounds (Lemma 3.5) and simplified recurrences (Lemma 3.6, Equations (9)–(10)) in
  terms of `K_p`.

## Main declarations

* `Papers.arxiv_2603_17105.halpernErrBound`,
  `Papers.arxiv_2603_17105.halpernErrBound_eq_zero`,
  `Papers.arxiv_2603_17105.halpernErrBound_spec`.
* `Papers.arxiv_2603_17105.norm_inexactGenHalpern_succ_sub_le`,
  `Papers.arxiv_2603_17105.norm_inexactGenHalpern_sub_le_halpernBoundSeq`,
  `Papers.arxiv_2603_17105.norm_apply_inexactGenHalpern_sub_le_halpernBoundSeq`.
* `Papers.arxiv_2603_17105.norm_inexactGenHalpern_succ_succ_sub_le`,
  `Papers.arxiv_2603_17105.norm_inexactGenHalpern_sub_apply_le`,
  `Papers.arxiv_2603_17105.norm_apply_inexactGenHalpern_sub_le`.
* `Papers.arxiv_2603_17105.le_divergenceRate_add_one`,
  `Papers.arxiv_2603_17105.le_divergenceRate_of_lt_one`,
  `Papers.arxiv_2603_17105.isRateOfDivergence_one_sub_mul_delta_shift`,
  `Papers.arxiv_2603_17105.exists_halpern_divergenceRate_counterexample`.
* `Papers.arxiv_2603_17105.halpernBoundSeq_le_upper`,
  `Papers.arxiv_2603_17105.halpernBoundSeq_le_halpernConst`,
  `Papers.arxiv_2603_17105.norm_inexactGenHalpern_le_halpernConst`,
  `Papers.arxiv_2603_17105.norm_inexactGenHalpern_succ_succ_sub_le_const`,
  `Papers.arxiv_2603_17105.norm_apply_inexactGenHalpern_sub_le_const`.

## Source correspondence

Corresponds to `Dumitru+Leustean-main.tex`, Section 3 (`arXiv:2603.17105v2`, updated
`2026-07-15`): Lemmas 3.1–3.6 and Equations (4), (6)–(7), (9)–(10).
-/

public section

namespace Papers.arxiv_2603_17105

open scoped BigOperators

/-! ### 1. Residual Series Upper Bound `M_r` from `(Q2 r_n)` -/

section ResidualBound

/-- Explicit natural-number series upper bound `M_r` for `∑ ‖r n‖` computed from a series Cauchy
modulus `lam₂` (`lam₂` from `(Q2 r_n)`), taking `M_r = 0` when `r n = 0` for all `n`. -/
noncomputable def halpernErrBound {X : Type*} [NormedAddCommGroup X] (r : ℕ → X)
    (lam₂ : ℕ → ℕ) : ℕ :=
  @ite ℕ (∀ n : ℕ, r n = 0) (Classical.propDecidable _) 0
    (Nat.ceil (∑ i ∈ Finset.range (lam₂ 0 + 1), ‖r i‖ + 1))

/-- When `r n = 0` for all `n`, `halpernErrBound r lam₂ = 0`. -/
theorem halpernErrBound_eq_zero {X : Type*} [NormedAddCommGroup X] {r : ℕ → X}
    (lam₂ : ℕ → ℕ) (hr : ∀ n : ℕ, r n = 0) :
    halpernErrBound r lam₂ = 0 := by
  rw [halpernErrBound]
  split_ifs
  rfl

/-- When some `r n ≠ 0`, `halpernErrBound r lam₂ = ⌈∑ i ∈ range (lam₂ 0 + 1), ‖r i‖ + 1⌉₊`. -/
theorem halpernErrBound_eq_ceil {X : Type*} [NormedAddCommGroup X] {r : ℕ → X}
    (lam₂ : ℕ → ℕ) (hr : ¬ ∀ n : ℕ, r n = 0) :
    halpernErrBound r lam₂ = Nat.ceil (∑ i ∈ Finset.range (lam₂ 0 + 1), ‖r i‖ + 1) := by
  rw [halpernErrBound]
  split_ifs
  rfl

/-- Specification of `halpernErrBound`: under `(Q2 r_n)`, `M_r = halpernErrBound r lam₂`
equals `0` when `r = 0`, `∑ ‖r n‖` is summable, and `∑' n, ‖r n‖ ≤ (M_r : ℝ)`. -/
theorem halpernErrBound_spec {X : Type*} [NormedAddCommGroup X] {r : ℕ → X} {lam₂ : ℕ → ℕ}
    (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    ((∀ n : ℕ, r n = 0) → halpernErrBound r lam₂ = 0) ∧
      Summable (fun n ↦ ‖r n‖) ∧
      ∑' n : ℕ, ‖r n‖ ≤ (halpernErrBound r lam₂ : ℝ) := by
  have hsum : Summable (fun n ↦ ‖r n‖) :=
    summable_of_isSeriesCauchyModulus (fun _ ↦ norm_nonneg _) hQ2r
  refine ⟨halpernErrBound_eq_zero lam₂, hsum, ?_⟩
  by_cases hr : ∀ n : ℕ, r n = 0
  · rw [halpernErrBound_eq_zero lam₂ hr]
    simp [hr]
  · rw [halpernErrBound_eq_ceil lam₂ hr]
    exact QuantitativeRates.tsum_le_of_isSeriesCauchyModulus (fun _ ↦ norm_nonneg _) hQ2r
      (Nat.le_ceil _)

end ResidualBound

/-! ### 2. Stepwise Fixed-Point and Main Technical Norm Inequalities -/

section StepwiseNormBounds

section Helpers

variable {X : Type*} [NormedAddCommGroup X]

private lemma norm_add₅_le (v₁ v₂ v₃ v₄ v₅ : X) :
    ‖v₁ + v₂ + v₃ + v₄ + v₅‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ := by
  calc
    ‖v₁ + v₂ + v₃ + v₄ + v₅‖
      ≤ ‖v₁ + v₂ + v₃ + v₄‖ + ‖v₅‖ := norm_add_le _ _
    _ ≤ ‖v₁ + v₂ + v₃‖ + ‖v₄‖ + ‖v₅‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖v₁ + v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ := by gcongr; exact norm_add_le _ _

private lemma norm_contraction_sub_le_of_le {f : X → X} {ρ K : ℝ} {x₀ p y : X}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ ρ * ‖u - v‖)
    (hK₀ : halpernBoundZero f ρ x₀ p ≤ K) (hy : ‖y - p‖ ≤ K) :
    ‖f y - p‖ ≤ K := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hfp_div : ‖f p - p‖ / (1 - ρ) ≤ K :=
    (div_norm_sub_le_halpernBoundZero f ρ x₀ p).trans hK₀
  have hfp : ‖f p - p‖ ≤ K * (1 - ρ) := (div_le_iff₀ h1ρ).mp hfp_div
  have hfy : ‖f y - f p‖ ≤ ρ * K := (hf y p).trans (mul_le_mul_of_nonneg_left hy hρ₀)
  calc
    ‖f y - p‖ = ‖(f y - f p) + (f p - p)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖f y - f p‖ + ‖f p - p‖ := norm_add_le _ _
    _ ≤ ρ * K + K * (1 - ρ) := add_le_add hfy hfp
    _ = K := by ring

end Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- One-step fixed-point distance inequality (`\eqref{xn-p-ineq-viscosity}`):
`‖x (n + 1) - p‖ ≤ δ n * ‖f (x n) - p‖ + (1 - δ n) * ‖x n - p‖ +`
`(1 - α n - β n - δ n) * ‖p‖ + ‖r n‖`. -/
theorem norm_inexactGenHalpern_succ_sub_le {T : X → X} (f : X → X) {α β δ : ℕ → ℝ}
    (r : ℕ → X) (x₀ : X) {p : X} (hT : LipschitzWith 1 T) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ (n + 1) - p‖ ≤
      δ n * ‖f (inexactGenHalpern T f α β δ r x₀ n) - p‖ +
        (1 - δ n) * ‖inexactGenHalpern T f α β δ r x₀ n - p‖ +
        (1 - α n - β n - δ n) * ‖p‖ + ‖r n‖ := by
  set xn := inexactGenHalpern T f α β δ r x₀ n
  have hdecomp :
      inexactGenHalpern T f α β δ r x₀ (n + 1) - p =
        δ n • (f xn - p) + α n • (xn - p) + β n • (T xn - p) +
          (α n + β n + δ n - 1) • p + r n := by
    change δ n • f xn + α n • xn + β n • T xn + r n - p = _
    simp only [smul_sub, add_smul, sub_smul, one_smul]
    abel
  rw [hdecomp]
  have htri := norm_add₅_le (δ n • (f xn - p)) (α n • (xn - p)) (β n • (T xn - p))
    ((α n + β n + δ n - 1) • p) (r n)
  simp only [norm_smul, Real.norm_eq_abs] at htri
  rw [abs_of_nonneg (hparam.delta_nonneg n), abs_of_nonneg (hparam.alpha_nonneg n),
    abs_of_nonneg (hparam.beta_nonneg n),
    abs_of_nonpos (by linarith [hparam.sum_le_one n] : α n + β n + δ n - 1 ≤ 0)] at htri
  have hTp : β n * ‖T xn - p‖ ≤ β n * ‖xn - p‖ :=
    mul_le_mul_of_nonneg_left (norm_apply_sub_fixedPt_le hT hp xn) (hparam.beta_nonneg n)
  have hab : (α n + β n) * ‖xn - p‖ ≤ (1 - δ n) * ‖xn - p‖ :=
    mul_le_mul_of_nonneg_right (hparam.alpha_add_beta_le_one_sub_delta n) (norm_nonneg _)
  linarith

private lemma norm_inexactGenHalpern_and_contraction_sub_le {T f : X → X} {ρ : ℝ}
    {α β δ : ℕ → ℝ} (r : ℕ → X) (x₀ : X) {p : X} (hT : LipschitzWith 1 T)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hparam : IsHalpernParam α β δ) (hp : Function.IsFixedPt T p) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ n - p‖ ≤ halpernBoundSeq f ρ α β δ r x₀ p n ∧
      ‖f (inexactGenHalpern T f α β δ r x₀ n) - p‖ ≤ halpernBoundSeq f ρ α β δ r x₀ p n := by
  induction n with
  | zero =>
    rw [inexactGenHalpern_zero, halpernBoundSeq_zero]
    have hx₀ : ‖x₀ - p‖ ≤ halpernBoundZero f ρ x₀ p := norm_sub_le_halpernBoundZero f ρ x₀ p
    exact ⟨hx₀, norm_contraction_sub_le_of_le hρ₀ hρ₁ hf le_rfl hx₀⟩
  | succ m ih =>
    have hstep := norm_inexactGenHalpern_succ_sub_le f r x₀ hT hparam hp m
    have hxm1 :
        ‖inexactGenHalpern T f α β δ r x₀ (m + 1) - p‖ ≤
          halpernBoundSeq f ρ α β δ r x₀ p (m + 1) := by
      rw [halpernBoundSeq_succ]
      have h1 : δ m * ‖f (inexactGenHalpern T f α β δ r x₀ m) - p‖ ≤
          δ m * halpernBoundSeq f ρ α β δ r x₀ p m :=
        mul_le_mul_of_nonneg_left ih.2 (hparam.delta_nonneg m)
      have h2 : (1 - δ m) * ‖inexactGenHalpern T f α β δ r x₀ m - p‖ ≤
          (1 - δ m) * halpernBoundSeq f ρ α β δ r x₀ p m :=
        mul_le_mul_of_nonneg_left ih.1 (hparam.one_sub_delta_nonneg m)
      linarith
    exact ⟨hxm1, norm_contraction_sub_le_of_le hρ₀ hρ₁ hf
      (halpernBoundZero_le_halpernBoundSeq hparam f ρ r x₀ p (m + 1)) hxm1⟩

/-- Inductive fixed-point distance bound `‖x n - p‖ ≤ K_p^n` (`\label{upper-bds}`). -/
theorem norm_inexactGenHalpern_sub_le_halpernBoundSeq {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    (r : ℕ → X) (x₀ : X) {p : X} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ n - p‖ ≤ halpernBoundSeq f ρ α β δ r x₀ p n :=
  (norm_inexactGenHalpern_and_contraction_sub_le r x₀ hT hρ₀ hρ₁ hf hparam hp n).1

/-- Inductive contraction-iterate distance bound `‖f (x n) - p‖ ≤ K_p^n`
(`\label{upper-bds}`). -/
theorem norm_apply_inexactGenHalpern_sub_le_halpernBoundSeq {T f : X → X} {ρ : ℝ}
    {α β δ : ℕ → ℝ} (r : ℕ → X) (x₀ : X) {p : X} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p) (n : ℕ) :
    ‖f (inexactGenHalpern T f α β δ r x₀ n) - p‖ ≤ halpernBoundSeq f ρ α β δ r x₀ p n :=
  (norm_inexactGenHalpern_and_contraction_sub_le r x₀ hT hρ₀ hρ₁ hf hparam hp n).2

/-- Main consecutive-step recurrence inequality (`\eqref{ineq-rec-xnp-xn}`):
`‖x (n + 2) - x (n + 1)‖` is bounded by `(1 - (1 - ρ) * δ (n + 1)) * ‖x (n + 1) - x n‖` plus
parameter-increment and residual-increment terms. -/
theorem norm_inexactGenHalpern_succ_succ_sub_le {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    (r : ℕ → X) (x₀ : X) (hT : LipschitzWith 1 T)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ (n + 2) - inexactGenHalpern T f α β δ r x₀ (n + 1)‖ ≤
      (1 - (1 - ρ) * δ (n + 1)) *
          ‖inexactGenHalpern T f α β δ r x₀ (n + 1) - inexactGenHalpern T f α β δ r x₀ n‖ +
        |δ (n + 1) - δ n| * ‖f (inexactGenHalpern T f α β δ r x₀ n)‖ +
        |α (n + 1) - α n| * ‖inexactGenHalpern T f α β δ r x₀ n‖ +
        |β (n + 1) - β n| * ‖T (inexactGenHalpern T f α β δ r x₀ n)‖ +
        ‖r (n + 1) - r n‖ := by
  set x := inexactGenHalpern T f α β δ r x₀
  have hdecomp :
      x (n + 2) - x (n + 1) =
        (δ (n + 1) • (f (x (n + 1)) - f (x n)) +
          α (n + 1) • (x (n + 1) - x n) +
          β (n + 1) • (T (x (n + 1)) - T (x n))) +
        (δ (n + 1) - δ n) • f (x n) +
        (α (n + 1) - α n) • x n +
        (β (n + 1) - β n) • T (x n) +
        (r (n + 1) - r n) := by
    change inexactGenHalpern T f α β δ r x₀ (n + 2) -
      inexactGenHalpern T f α β δ r x₀ (n + 1) = _
    rw [inexactGenHalpern_succ, inexactGenHalpern_succ]
    change (δ (n + 1) • f (x (n + 1)) + α (n + 1) • x (n + 1) +
        β (n + 1) • T (x (n + 1)) + r (n + 1)) -
      (δ n • f (x n) + α n • x n + β n • T (x n) + r n) = _
    simp only [smul_sub, sub_smul]
    abel
  rw [hdecomp]
  have htri5 := norm_add₅_le
    (δ (n + 1) • (f (x (n + 1)) - f (x n)) +
      α (n + 1) • (x (n + 1) - x n) +
      β (n + 1) • (T (x (n + 1)) - T (x n)))
    ((δ (n + 1) - δ n) • f (x n))
    ((α (n + 1) - α n) • x n)
    ((β (n + 1) - β n) • T (x n))
    (r (n + 1) - r n)
  have htri3 :
      ‖δ (n + 1) • (f (x (n + 1)) - f (x n)) +
          α (n + 1) • (x (n + 1) - x n) +
          β (n + 1) • (T (x (n + 1)) - T (x n))‖ ≤
        (1 - (1 - ρ) * δ (n + 1)) * ‖x (n + 1) - x n‖ := by
    have h1 :
        ‖δ (n + 1) • (f (x (n + 1)) - f (x n)) +
            α (n + 1) • (x (n + 1) - x n) +
            β (n + 1) • (T (x (n + 1)) - T (x n))‖ ≤
          ‖δ (n + 1) • (f (x (n + 1)) - f (x n))‖ +
            ‖α (n + 1) • (x (n + 1) - x n)‖ +
            ‖β (n + 1) • (T (x (n + 1)) - T (x n))‖ := by
      calc
        ‖δ (n + 1) • (f (x (n + 1)) - f (x n)) +
            α (n + 1) • (x (n + 1) - x n) +
            β (n + 1) • (T (x (n + 1)) - T (x n))‖
          ≤ ‖δ (n + 1) • (f (x (n + 1)) - f (x n)) +
              α (n + 1) • (x (n + 1) - x n)‖ +
              ‖β (n + 1) • (T (x (n + 1)) - T (x n))‖ := norm_add_le _ _
        _ ≤ ‖δ (n + 1) • (f (x (n + 1)) - f (x n))‖ +
              ‖α (n + 1) • (x (n + 1) - x n)‖ +
              ‖β (n + 1) • (T (x (n + 1)) - T (x n))‖ := by
            gcongr
            exact norm_add_le _ _
    simp only [norm_smul, Real.norm_eq_abs] at h1
    rw [abs_of_nonneg (hparam.delta_nonneg (n + 1)),
      abs_of_nonneg (hparam.alpha_nonneg (n + 1)),
      abs_of_nonneg (hparam.beta_nonneg (n + 1))] at h1
    have hf_step : δ (n + 1) * ‖f (x (n + 1)) - f (x n)‖ ≤
        δ (n + 1) * (ρ * ‖x (n + 1) - x n‖) :=
      mul_le_mul_of_nonneg_left (hf (x (n + 1)) (x n)) (hparam.delta_nonneg (n + 1))
    have hT_step : β (n + 1) * ‖T (x (n + 1)) - T (x n)‖ ≤
        β (n + 1) * ‖x (n + 1) - x n‖ :=
      mul_le_mul_of_nonneg_left
        (norm_apply_sub_apply_le_of_lipschitzWith_one hT (x (n + 1)) (x n))
        (hparam.beta_nonneg (n + 1))
    have hab_step : (α (n + 1) + β (n + 1)) * ‖x (n + 1) - x n‖ ≤
        (1 - δ (n + 1)) * ‖x (n + 1) - x n‖ :=
      mul_le_mul_of_nonneg_right (hparam.alpha_add_beta_le_one_sub_delta (n + 1)) (norm_nonneg _)
    linarith
  simp only [norm_smul, Real.norm_eq_abs] at htri5
  linarith

/-- Fixed-point residual inequality (`\eqref{ineq-Txn-xn-xnp-xn}`):
`‖x n - T (x n)‖` is bounded by
`‖x (n + 1) - x n‖ + (1 - β n) * ‖T (x n)‖ + α n * ‖x n‖ + δ n * ‖f (x n)‖ + ‖r n‖`. -/
theorem norm_inexactGenHalpern_sub_apply_le (T f : X → X) {α β δ : ℕ → ℝ} (r : ℕ → X) (x₀ : X)
    (hparam : IsHalpernParam α β δ) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ n - T (inexactGenHalpern T f α β δ r x₀ n)‖ ≤
      ‖inexactGenHalpern T f α β δ r x₀ (n + 1) - inexactGenHalpern T f α β δ r x₀ n‖ +
        (1 - β n) * ‖T (inexactGenHalpern T f α β δ r x₀ n)‖ +
        α n * ‖inexactGenHalpern T f α β δ r x₀ n‖ +
        δ n * ‖f (inexactGenHalpern T f α β δ r x₀ n)‖ +
        ‖r n‖ := by
  set x := inexactGenHalpern T f α β δ r x₀
  have hdecomp :
      x n - T (x n) =
        -(x (n + 1) - x n) + (-(1 - β n)) • T (x n) + α n • x n + δ n • f (x n) + r n := by
    change x n - T (x n) =
      -(inexactGenHalpern T f α β δ r x₀ (n + 1) - x n) +
        (-(1 - β n)) • T (x n) + α n • x n + δ n • f (x n) + r n
    rw [inexactGenHalpern_succ]
    change x n - T (x n) =
      -(δ n • f (x n) + α n • x n + β n • T (x n) + r n - x n) +
        (-(1 - β n)) • T (x n) + α n • x n + δ n • f (x n) + r n
    simp only [neg_sub, sub_smul, one_smul]
    abel
  rw [hdecomp]
  have htri := norm_add₅_le (-(x (n + 1) - x n)) ((-(1 - β n)) • T (x n))
    (α n • x n) (δ n • f (x n)) (r n)
  simp only [norm_neg, norm_smul, Real.norm_eq_abs] at htri
  rw [abs_of_nonneg (hparam.one_sub_beta_nonneg n),
    abs_of_nonneg (hparam.alpha_nonneg n),
    abs_of_nonneg (hparam.delta_nonneg n)] at htri
  exact htri

/-- Symmetric form `‖T (x n) - x n‖ ≤ ‖x (n + 1) - x n‖ + (1 - β n) * ‖T (x n)‖ + ...`. -/
theorem norm_apply_inexactGenHalpern_sub_le (T f : X → X) {α β δ : ℕ → ℝ} (r : ℕ → X) (x₀ : X)
    (hparam : IsHalpernParam α β δ) (n : ℕ) :
    ‖T (inexactGenHalpern T f α β δ r x₀ n) - inexactGenHalpern T f α β δ r x₀ n‖ ≤
      ‖inexactGenHalpern T f α β δ r x₀ (n + 1) - inexactGenHalpern T f α β δ r x₀ n‖ +
        (1 - β n) * ‖T (inexactGenHalpern T f α β δ r x₀ n)‖ +
        α n * ‖inexactGenHalpern T f α β δ r x₀ n‖ +
        δ n * ‖f (inexactGenHalpern T f α β δ r x₀ n)‖ +
        ‖r n‖ := by
  rw [norm_sub_rev]
  exact norm_inexactGenHalpern_sub_apply_le T f r x₀ hparam n

end StepwiseNormBounds

/-! ### 3. Divergence-Rate Properties and Sharpness Witness -/

section DivergenceRateProperties

/-- Lemma 3.4(i): lower bound `n ≤ σ₁ n + 1` (equivalently `σ₁ n ≥ n - 1`) on any divergence rate
`σ₁` of `∑ δ n` for admissible parameters `(α, β, δ)`. -/
theorem le_divergenceRate_add_one {α β δ : ℕ → ℝ} {σ₁ : ℕ → ℕ}
    (hparam : IsHalpernParam α β δ) (hδ : IsRateOfDivergence δ σ₁) (n : ℕ) :
    n ≤ σ₁ n + 1 := by
  have h := hδ.sub_one_le hparam.delta_mem n
  omega

/-- Under the strict step-size bound `∀ i, δ i < 1`, any rate of divergence `σ₁` of `∑ δ n`
satisfies the stronger bound `n ≤ σ₁ n` for every `n : ℕ`. -/
theorem le_divergenceRate_of_lt_one {δ : ℕ → ℝ} {σ₁ : ℕ → ℕ}
    (hδ : IsRateOfDivergence δ σ₁) (hlt : ∀ i : ℕ, δ i < 1) (n : ℕ) :
    n ≤ σ₁ n :=
  QuantitativeRates.le_isRateOfDivergence_of_lt_one hlt hδ n

/-- Lemma 3.4(ii): for `ρ < 1`, `n ↦ maxPrefix σ₁ (⌈n / (1 - ρ)⌉₊ + 1) - 1` is a rate of
divergence for `∑ (1 - ρ) * δ (n + 1)`. -/
theorem isRateOfDivergence_one_sub_mul_delta_shift {α β δ : ℕ → ℝ} {ρ : ℝ} {σ₁ : ℕ → ℕ}
    (hparam : IsHalpernParam α β δ) (hρ₁ : ρ < 1) (hδ : IsRateOfDivergence δ σ₁) :
    IsRateOfDivergence (fun n ↦ (1 - ρ) * δ (n + 1))
      (fun n ↦ maxPrefix σ₁ (Nat.ceil ((n : ℝ) / (1 - ρ)) + 1) - 1) :=
  QuantitativeRates.isRateOfDivergence_const_mul_shift_one hparam.delta_mem hδ (sub_pos.mpr hρ₁)

/-- Sharpness witness on `X = ℝ` (`T = id`, `f = 0`, `ρ = 0`, `α = 0`, `δ n = 1 / (n + 1)` with
`δ 0 = 1` and `δ (n + 1) = 1 / (n + 2)`, `β n = 1 - δ n`, `r = 0`) satisfying all standing
assumptions and `(Q0)`--`(Q2 r_n)`, for which `σ₁ 1 = 0 < 1` demonstrates that the `- 1` slack in
Lemma 3.4(i) (`σ₁ n ≥ n - 1`) cannot be omitted under `δ n ∈ [0, 1]`. -/
theorem exists_halpern_divergenceRate_counterexample :
    ∃ (T f : ℝ → ℝ) (ρ : ℝ) (α β δ : ℕ → ℝ) (r : ℕ → ℝ) (σ₁ σ₂ σ₃ : ℕ → ℕ),
      LipschitzWith 1 T ∧
      (Function.fixedPoints T).Nonempty ∧
      0 ≤ ρ ∧ ρ < 1 ∧ (∀ x y : ℝ, ‖f x - f y‖ ≤ ρ * ‖x - y‖) ∧
      IsHalpernParam α β δ ∧
      δ 0 = 1 ∧ (∀ n : ℕ, δ (n + 1) = 1 / ((n : ℝ) + 2)) ∧
      (Summable (fun n ↦ 1 - α n - β n - δ n) ∧
        ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (0 : ℕ)) ∧
      IsRateOfDivergence δ σ₁ ∧
      IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂ ∧
      IsRateOfConvergence δ 0 σ₃ ∧
      IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) (fun _ ↦ 0) ∧
      IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) σ₂ ∧
      IsRateOfConvergence β 1 σ₃ ∧
      IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) (fun _ ↦ 0) ∧
      IsSeriesCauchyModulus (fun n ↦ ‖r n‖) (fun _ ↦ 0) ∧
      σ₁ 1 = 0 ∧ ¬ ∀ n : ℕ, n ≤ σ₁ n := by
  obtain ⟨δ, σ₁, hδIcc, hδ0, hδsucc, hdiv, hσ₁_eq, hσ₁_not⟩ :=
    QuantitativeRates.exists_isRateOfDivergence_lt_self_at_one
  have hδ_formula : ∀ n : ℕ, δ n = 1 / ((n : ℝ) + 1) := by
    intro n
    rcases n with _ | m
    · simpa only [CharP.cast_eq_zero, zero_add, div_one] using hδ0
    · rw [hδsucc m]
      push_cast
      ring
  have hδ_anti : Antitone δ := fun a b hab ↦ by
    rw [hδ_formula a, hδ_formula b]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hσ₂ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) (fun k ↦ k + 1) := by
    refine QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_antitone hδ_anti
      (fun n ↦ (hδIcc n).1) fun k n hn ↦ ?_
    rw [hδ_formula]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hn_r : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    linarith
  have hσ₃ : IsRateOfConvergence δ 0 (fun k ↦ k + 1) := by
    intro k n hn
    have hrate := QuantitativeRates.isRateOfConvergence_div_add (t := 1) (L := 1)
      zero_le_one le_rfl k n (by
        have hceil : Nat.ceil ((1 : ℝ) * ((k : ℝ) + 1)) = k + 1 := by
          simpa only [one_mul, Nat.cast_add, Nat.cast_one] using Nat.ceil_natCast (k + 1)
        exact hceil.trans_le hn)
    simpa only [hδ_formula n, Nat.cast_one] using hrate
  have hβ_var : IsSeriesCauchyModulus (fun n ↦ |(1 - δ n) - (1 - δ (n + 1))|)
      (fun k ↦ k + 1) := by
    have heq : (fun n ↦ |(1 - δ n) - (1 - δ (n + 1))|) = fun n ↦ |δ n - δ (n + 1)| := by
      ext n
      rw [show (1 - δ n) - (1 - δ (n + 1)) = -(δ n - δ (n + 1)) by ring, abs_neg]
    rw [heq]
    exact hσ₂
  have hβ_conv : IsRateOfConvergence (fun n ↦ 1 - δ n) 1 (fun k ↦ k + 1) := by
    intro k n hn
    have h := hσ₃ k n hn
    rw [Real.dist_eq] at h ⊢
    simpa only [sub_zero, show (1 - δ n) - 1 = -(δ n) by ring, abs_neg] using h
  refine ⟨id, fun _ ↦ 0, 0, fun _ ↦ 0, fun n ↦ 1 - δ n, δ, fun _ ↦ 0,
    σ₁, fun k ↦ k + 1, fun k ↦ k + 1,
    LipschitzWith.id, ⟨0, rfl⟩, le_rfl, zero_lt_one, ?_,
    isHalpernParam_sam hδIcc, hδ0, hδsucc, ?_, hdiv, hσ₂, hσ₃, ?_, hβ_var, hβ_conv, ?_, ?_,
    hσ₁_eq, hσ₁_not⟩
  · intro x y
    simp only [sub_self, norm_zero, zero_mul, le_refl]
  · simp only [sub_zero, sub_sub_cancel, sub_self, summable_zero, tsum_zero, Nat.cast_zero,
      le_refl, and_self]
  · simpa only [sub_self, abs_zero] using QuantitativeRates.isSeriesCauchyModulus_zero
  · simpa only [sub_self, norm_zero] using QuantitativeRates.isSeriesCauchyModulus_zero
  · simpa only [norm_zero] using QuantitativeRates.isSeriesCauchyModulus_zero

end DivergenceRateProperties

/-! ### 4. Uniform Norm Bounds by `K_p` and Simplified Recurrences -/

section UniformNormBounds

section BoundSeqEstimates

variable {X : Type*} [NormedAddCommGroup X]

/-- Under `(Q0)` and `∑' n, ‖r n‖ ≤ Mr`, every term of `halpernBoundSeq` satisfies
`K_p^n ≤ (1 + Mabd) * K_p^0 + Mr` (`\label{explicit-upper-b-xn-txn}`(i)). -/
theorem halpernBoundSeq_le_upper {f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} {x₀ p : X}
    {Mabd Mr : ℕ} (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (n : ℕ) :
    halpernBoundSeq f ρ α β δ r x₀ p n ≤
      (1 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p + (Mr : ℝ) := by
  rw [halpernBoundSeq_eq]
  have hrange_abd : ∑ i ∈ Finset.range n, (1 - α i - β i - δ i) ≤ (Mabd : ℝ) :=
    (hsum_abd.sum_le_tsum (Finset.range n) fun i _ ↦ hparam.one_sub_sum_nonneg i).trans hMabd
  have hrange_r : ∑ i ∈ Finset.range n, ‖r i‖ ≤ (Mr : ℝ) :=
    (hsum_r.sum_le_tsum (Finset.range n) fun i _ ↦ norm_nonneg (r i)).trans hMr
  have hmul :
      (∑ i ∈ Finset.range n, (1 - α i - β i - δ i)) * ‖p‖ ≤
        (Mabd : ℝ) * halpernBoundZero f ρ x₀ p :=
    calc
      (∑ i ∈ Finset.range n, (1 - α i - β i - δ i)) * ‖p‖
        ≤ (Mabd : ℝ) * ‖p‖ := mul_le_mul_of_nonneg_right hrange_abd (norm_nonneg p)
      _ ≤ (Mabd : ℝ) * halpernBoundZero f ρ x₀ p :=
          mul_le_mul_of_nonneg_left (norm_le_halpernBoundZero f ρ x₀ p) (Nat.cast_nonneg Mabd)
  linarith

/-- Comparison `(2 + Mabd) * K_p^0 + Mr ≤ K_p`. -/
theorem two_add_mul_halpernBoundZero_add_le_halpernConst (f : X → X) (ρ : ℝ) (x₀ p : X)
    (Mabd Mr : ℕ) :
    (2 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p + (Mr : ℝ) ≤
      (halpernConst f ρ x₀ p Mabd Mr : ℝ) := by
  rw [halpernConst_def]
  push_cast
  have hceil :
      (2 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p ≤
        (Nat.ceil ((2 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p) : ℝ) :=
    Nat.le_ceil _
  linarith

/-- Comparison `(1 + Mabd) * K_p^0 + Mr ≤ K_p`. -/
theorem upper_le_halpernConst (f : X → X) (ρ : ℝ) (x₀ p : X) (Mabd Mr : ℕ) :
    (1 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p + (Mr : ℝ) ≤
      (halpernConst f ρ x₀ p Mabd Mr : ℝ) := by
  have hK₀ : 0 ≤ halpernBoundZero f ρ x₀ p := halpernBoundZero_nonneg f ρ x₀ p
  have htwo := two_add_mul_halpernBoundZero_add_le_halpernConst f ρ x₀ p Mabd Mr
  linarith

/-- Under `(Q0)` and `∑' n, ‖r n‖ ≤ Mr`, every term `K_p^n` is bounded above by `K_p`
(`\label{explicit-upper-b-xn-txn}`(i)). -/
theorem halpernBoundSeq_le_halpernConst {f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X}
    {x₀ p : X} {Mabd Mr : ℕ} (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (n : ℕ) :
    halpernBoundSeq f ρ α β δ r x₀ p n ≤ (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
  (halpernBoundSeq_le_upper hparam hsum_abd hMabd hsum_r hMr n).trans
    (upper_le_halpernConst f ρ x₀ p Mabd Mr)

private lemma norm_le_halpernConst_of_sub_le_upper {f : X → X} {ρ : ℝ} {x₀ p v : X}
    {Mabd Mr : ℕ}
    (hv : ‖v - p‖ ≤ (1 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p + (Mr : ℝ)) :
    ‖v‖ ≤ (halpernConst f ρ x₀ p Mabd Mr : ℝ) := by
  have hp_le : ‖p‖ ≤ halpernBoundZero f ρ x₀ p := norm_le_halpernBoundZero f ρ x₀ p
  have htwo := two_add_mul_halpernBoundZero_add_le_halpernConst f ρ x₀ p Mabd Mr
  calc
    ‖v‖ = ‖(v - p) + p‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - p‖ + ‖p‖ := norm_add_le _ _
    _ ≤ (halpernConst f ρ x₀ p Mabd Mr : ℝ) := by linarith

end BoundSeqEstimates

section IterateUniformBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform fixed-point distance bound `‖x n - p‖ ≤ (1 + Mabd) * K_p^0 + Mr`
(`\label{explicit-upper-b-xn-txn}`(ii)). -/
theorem norm_inexactGenHalpern_sub_le_upper {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X}
    {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ n - p‖ ≤
      (1 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p + (Mr : ℝ) :=
  (norm_inexactGenHalpern_sub_le_halpernBoundSeq r x₀ hT hρ₀ hρ₁ hf hparam hp n).trans
    (halpernBoundSeq_le_upper hparam hsum_abd hMabd hsum_r hMr n)

/-- Uniform contraction-iterate distance bound `‖f (x n) - p‖ ≤ (1 + Mabd) * K_p^0 + Mr`
(`\label{explicit-upper-b-xn-txn}`(ii)). -/
theorem norm_contraction_inexactGenHalpern_sub_le_upper {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖f (inexactGenHalpern T f α β δ r x₀ n) - p‖ ≤
      (1 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p + (Mr : ℝ) :=
  (norm_apply_inexactGenHalpern_sub_le_halpernBoundSeq r x₀ hT hρ₀ hρ₁ hf hparam hp n).trans
    (halpernBoundSeq_le_upper hparam hsum_abd hMabd hsum_r hMr n)

/-- Uniform operator-iterate distance bound `‖T (x n) - p‖ ≤ (1 + Mabd) * K_p^0 + Mr`
(`\label{explicit-upper-b-xn-txn}`(ii)). -/
theorem norm_apply_inexactGenHalpern_sub_le_upper {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖T (inexactGenHalpern T f α β δ r x₀ n) - p‖ ≤
      (1 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p + (Mr : ℝ) :=
  (norm_apply_sub_fixedPt_le hT hp _).trans
    (norm_inexactGenHalpern_sub_le_upper hT hρ₀ hρ₁ hf hparam hp hsum_abd hMabd hsum_r hMr x₀ n)

/-- Uniform iterate norm bound `‖x n‖ ≤ K_p` (`\label{explicit-upper-b-xn-txn}`(iii)). -/
theorem norm_inexactGenHalpern_le_halpernConst {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X}
    {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ n‖ ≤ (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
  norm_le_halpernConst_of_sub_le_upper
    (norm_inexactGenHalpern_sub_le_upper hT hρ₀ hρ₁ hf hparam hp hsum_abd hMabd hsum_r hMr x₀ n)

/-- Uniform operator-iterate norm bound `‖T (x n)‖ ≤ K_p`
(`\label{explicit-upper-b-xn-txn}`(iii)). -/
theorem norm_apply_inexactGenHalpern_le_halpernConst {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖T (inexactGenHalpern T f α β δ r x₀ n)‖ ≤ (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
  norm_le_halpernConst_of_sub_le_upper
    (norm_apply_inexactGenHalpern_sub_le_upper hT hρ₀ hρ₁ hf hparam hp
      hsum_abd hMabd hsum_r hMr x₀ n)

/-- Uniform contraction-iterate norm bound `‖f (x n)‖ ≤ K_p`
(`\label{explicit-upper-b-xn-txn}`(iii)). -/
theorem norm_contraction_inexactGenHalpern_le_halpernConst {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖f (inexactGenHalpern T f α β δ r x₀ n)‖ ≤ (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
  norm_le_halpernConst_of_sub_le_upper
    (norm_contraction_inexactGenHalpern_sub_le_upper hT hρ₀ hρ₁ hf hparam hp
      hsum_abd hMabd hsum_r hMr x₀ n)

/-- Uniform contraction-displacement bound `‖x n - f (x n)‖ ≤ 2 * K_p`
(`\label{explicit-upper-b-xn-txn}`(iv)). -/
theorem norm_inexactGenHalpern_sub_contraction_le {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ n - f (inexactGenHalpern T f α β δ r x₀ n)‖ ≤
      2 * (halpernConst f ρ x₀ p Mabd Mr : ℝ) := by
  have hx := norm_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have hfx := norm_contraction_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have hsub := norm_sub_le (inexactGenHalpern T f α β δ r x₀ n)
    (f (inexactGenHalpern T f α β δ r x₀ n))
  linarith

/-- Uniform step-length bound `‖x (n + 1) - x n‖ ≤ 2 * K_p`
(`\label{explicit-upper-b-xn-txn}`(iv)). -/
theorem norm_inexactGenHalpern_succ_sub_le_two_mul_halpernConst {T f : X → X} {ρ : ℝ}
    {α β δ : ℕ → ℝ} {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hparam : IsHalpernParam α β δ) (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ (n + 1) - inexactGenHalpern T f α β δ r x₀ n‖ ≤
      2 * (halpernConst f ρ x₀ p Mabd Mr : ℝ) := by
  have hx1 := norm_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ (n + 1)
  have hx0 := norm_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have hsub := norm_sub_le (inexactGenHalpern T f α β δ r x₀ (n + 1))
    (inexactGenHalpern T f α β δ r x₀ n)
  linarith

/-- Simplified consecutive-step recurrence (`\eqref{xnpuxn-ineq-main}`):
`‖x (n + 2) - x (n + 1)‖ ≤ (1 - (1 - ρ) * δ (n + 1)) * ‖x (n + 1) - x n‖ +`
`K_p * (|α (n + 1) - α n| + |β (n + 1) - β n| + |δ (n + 1) - δ n|) + ‖r (n + 1) - r n‖`. -/
theorem norm_inexactGenHalpern_succ_succ_sub_le_const {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ (n + 2) - inexactGenHalpern T f α β δ r x₀ (n + 1)‖ ≤
      (1 - (1 - ρ) * δ (n + 1)) *
          ‖inexactGenHalpern T f α β δ r x₀ (n + 1) - inexactGenHalpern T f α β δ r x₀ n‖ +
        (halpernConst f ρ x₀ p Mabd Mr : ℝ) *
          (|α (n + 1) - α n| + |β (n + 1) - β n| + |δ (n + 1) - δ n|) +
        ‖r (n + 1) - r n‖ := by
  have hrec := norm_inexactGenHalpern_succ_succ_sub_le r x₀ hT hf hparam n
  have hx := norm_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have hTx := norm_apply_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have hfx := norm_contraction_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have ha : |α (n + 1) - α n| * ‖inexactGenHalpern T f α β δ r x₀ n‖ ≤
      |α (n + 1) - α n| * (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hb : |β (n + 1) - β n| * ‖T (inexactGenHalpern T f α β δ r x₀ n)‖ ≤
      |β (n + 1) - β n| * (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
    mul_le_mul_of_nonneg_left hTx (abs_nonneg _)
  have hd : |δ (n + 1) - δ n| * ‖f (inexactGenHalpern T f α β δ r x₀ n)‖ ≤
      |δ (n + 1) - δ n| * (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
    mul_le_mul_of_nonneg_left hfx (abs_nonneg _)
  linarith

/-- Simplified operator-residual inequality (`\eqref{xnTxn-ineq-main}`):
`‖T (x n) - x n‖ ≤ ‖x (n + 1) - x n‖ + 2 * K_p * (1 - β n) + ‖r n‖`. -/
theorem norm_apply_inexactGenHalpern_sub_le_const {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖T (inexactGenHalpern T f α β δ r x₀ n) - inexactGenHalpern T f α β δ r x₀ n‖ ≤
      ‖inexactGenHalpern T f α β δ r x₀ (n + 1) - inexactGenHalpern T f α β δ r x₀ n‖ +
        2 * (halpernConst f ρ x₀ p Mabd Mr : ℝ) * (1 - β n) + ‖r n‖ := by
  rw [norm_sub_rev]
  have hres := norm_inexactGenHalpern_sub_apply_le T f r x₀ hparam n
  have hx := norm_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have hTx := norm_apply_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have hfx := norm_contraction_inexactGenHalpern_le_halpernConst hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have h1 : (1 - β n) * ‖T (inexactGenHalpern T f α β δ r x₀ n)‖ ≤
      (1 - β n) * (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
    mul_le_mul_of_nonneg_left hTx (hparam.one_sub_beta_nonneg n)
  have h2 : α n * ‖inexactGenHalpern T f α β δ r x₀ n‖ ≤
      α n * (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
    mul_le_mul_of_nonneg_left hx (hparam.alpha_nonneg n)
  have h3 : δ n * ‖f (inexactGenHalpern T f α β δ r x₀ n)‖ ≤
      δ n * (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
    mul_le_mul_of_nonneg_left hfx (hparam.delta_nonneg n)
  have had : (α n + δ n) * (halpernConst f ρ x₀ p Mabd Mr : ℝ) ≤
      (1 - β n) * (halpernConst f ρ x₀ p Mabd Mr : ℝ) :=
    mul_le_mul_of_nonneg_right (hparam.alpha_add_delta_le_one_sub_beta n) (Nat.cast_nonneg _)
  linarith

/-- Symmetric form `‖x n - T (x n)‖ ≤ ‖x (n + 1) - x n‖ + 2 * K_p * (1 - β n) + ‖r n‖`. -/
theorem norm_inexactGenHalpern_sub_apply_le_const {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ}
    {r : ℕ → X} {p : X} {Mabd Mr : ℕ} (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hp : Function.IsFixedPt T p)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) (x₀ : X) (n : ℕ) :
    ‖inexactGenHalpern T f α β δ r x₀ n - T (inexactGenHalpern T f α β δ r x₀ n)‖ ≤
      ‖inexactGenHalpern T f α β δ r x₀ (n + 1) - inexactGenHalpern T f α β δ r x₀ n‖ +
        2 * (halpernConst f ρ x₀ p Mabd Mr : ℝ) * (1 - β n) + ‖r n‖ := by
  rw [norm_sub_rev]
  exact norm_apply_inexactGenHalpern_sub_le_const hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n

end IterateUniformBounds

end UniformNormBounds

end Papers.arxiv_2603_17105
