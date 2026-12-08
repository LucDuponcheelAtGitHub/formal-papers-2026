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
public import Papers.arxiv_2603_17105.Example2
public import Papers.arxiv_2603_17105.NormBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.QuantitativeRates.SabachShtern
import Papers.arxiv_2603_17105.Prerequisites.Analysis.QuantitativeRates.SeriesModuli
import Mathlib.Tactic.Positivity

/-!
# Linear Rates (Example 3) and Intended-Domain Witness

This module formalizes Subsection 5.3 (Example 3) of Dumitru and Leu\c{s}tean
(`arXiv:2603.17105v2`, updated `2026-07-15`) on linear $O(1 / (n + J))$ rates of ($T$-)asymptotic
regularity via the Sabach--Shtern recurrence lemma (`sabachShtern_le`), together with a concrete
non-degenerate intended-domain witness in $\mathbb{R}^2$ under the Euclidean norm jointly
inhabiting Examples 1, 2, and 3.

## Main declarations

* `Papers.arxiv_2603_17105.ex3Alpha`, `Papers.arxiv_2603_17105.ex3Beta`,
  `Papers.arxiv_2603_17105.ex3Delta`,
  `Papers.arxiv_2603_17105.ex3Alpha_add_ex3Beta_add_ex3Delta`,
  `Papers.arxiv_2603_17105.isHalpernParam_ex3`.
* `Papers.arxiv_2603_17105.ex3_norm_succ_sub_le`,
  `Papers.arxiv_2603_17105.ex3_norm_apply_sub_le`,
  `Papers.arxiv_2603_17105.ex3_asymptoticRegularity_rate`,
  `Papers.arxiv_2603_17105.ex3_tAsymptoticRegularity_rate`.
* `Papers.arxiv_2603_17105.ex3_kanzowShehu_rates`,
  `Papers.arxiv_2603_17105.ex3_kanzowShehu_exact_rates`.
* `Papers.arxiv_2603_17105.intended_domain_nonvacuity_witness`.

## Source correspondence

Corresponds to `Dumitru+Leustean-main.tex`, Subsection 5.3 (Example 3), Equation (19),
Proposition 5.10 (Equations (20)–(21)), and its Kanzow--Shehu specialization.
-/

public section

namespace Papers.arxiv_2603_17105

/-! ### 1. Example 3 Schedules and Admissibility (`\label{example3}`) -/

section Example3Schedules

/-- Parameter `α_n = 1 / (n + J)` of Example 3 (`\label{example3}`). -/
@[expose]
noncomputable def ex3Alpha (J : ℕ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + (J : ℝ))

/-- Definitional expansion of `ex3Alpha`. -/
theorem ex3Alpha_def (J : ℕ) (n : ℕ) :
    ex3Alpha J n = 1 / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Evaluation formula for `ex3Alpha`. -/
@[simp, grind =]
theorem ex3Alpha_apply (J : ℕ) (n : ℕ) :
    ex3Alpha J n = 1 / ((n : ℝ) + (J : ℝ)) :=
  rfl

/-- Parameter `β_n = 1 - (3 - ρ) / ((1 - ρ)(n + J))` of Example 3 (`\label{example3}`). -/
@[expose]
noncomputable def ex3Beta (J : ℕ) (ρ : ℝ) (n : ℕ) : ℝ :=
  1 - (3 - ρ) / ((1 - ρ) * ((n : ℝ) + (J : ℝ)))

/-- Definitional expansion of `ex3Beta`. -/
theorem ex3Beta_def (J : ℕ) (ρ : ℝ) (n : ℕ) :
    ex3Beta J ρ n = 1 - (3 - ρ) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) :=
  rfl

/-- Evaluation formula for `ex3Beta`. -/
@[simp, grind =]
theorem ex3Beta_apply (J : ℕ) (ρ : ℝ) (n : ℕ) :
    ex3Beta J ρ n = 1 - (3 - ρ) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) :=
  rfl

/-- Parameter `δ_n = 2 / ((1 - ρ)(n + J))` of Example 3 (`\label{example3}`). -/
@[expose]
noncomputable def ex3Delta (J : ℕ) (ρ : ℝ) (n : ℕ) : ℝ :=
  2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ)))

/-- Definitional expansion of `ex3Delta`. -/
theorem ex3Delta_def (J : ℕ) (ρ : ℝ) (n : ℕ) :
    ex3Delta J ρ n = 2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) :=
  rfl

/-- Evaluation formula for `ex3Delta`. -/
@[simp, grind =]
theorem ex3Delta_apply (J : ℕ) (ρ : ℝ) (n : ℕ) :
    ex3Delta J ρ n = 2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) :=
  rfl

/-- Partition of unity `α_n + β_n + δ_n = 1` for Example 3 whenever `ρ < 1` and `1 ≤ J`. -/
theorem ex3Alpha_add_ex3Beta_add_ex3Delta {J : ℕ} {ρ : ℝ} (hρ₁ : ρ < 1) (hJ : 1 ≤ J) (n : ℕ) :
    ex3Alpha J n + ex3Beta J ρ n + ex3Delta J ρ n = 1 := by
  rw [ex3Alpha_apply, ex3Beta_apply, ex3Delta_apply]
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ₁).ne'
  have hnJ : (n : ℝ) + (J : ℝ) ≠ 0 := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    positivity
  field_simp
  ring

/-- Standing parameter admissibility `IsHalpernParam` for Example 3
(`0 ≤ ρ < 1` and `(3 - ρ) / (1 - ρ) < J`). -/
theorem isHalpernParam_ex3 {J : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hJ : (3 - ρ) / (1 - ρ) < (J : ℝ)) :
    IsHalpernParam (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h3ρ_gt : (3 : ℝ) < (J : ℝ) := by
    have h3 : (3 : ℝ) ≤ (3 - ρ) / (1 - ρ) := by
      rw [le_div_iff₀ h1ρ]
      linarith
    linarith
  have hJ1 : 1 ≤ J := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ_pos
    · norm_num at h3ρ_gt
    · exact hJ_pos
  intro n
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hJ_gt : 3 - ρ < (1 - ρ) * (J : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ h1ρ).mp hJ
  have hnJ_gt : 3 - ρ < (1 - ρ) * ((n : ℝ) + (J : ℝ)) := by nlinarith
  have hα₀ : 0 ≤ ex3Alpha J n := by rw [ex3Alpha_apply]; positivity
  have hα₁ : ex3Alpha J n ≤ 1 := by
    rw [ex3Alpha_apply]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hβ₀ : 0 ≤ ex3Beta J ρ n := by
    rw [ex3Beta_apply, sub_nonneg]
    exact div_le_one_of_le₀ hnJ_gt.le (by positivity)
  have hβ₁ : ex3Beta J ρ n ≤ 1 := by
    rw [ex3Beta_apply, sub_le_self_iff]
    exact div_nonneg (by linarith) (by positivity)
  have hδ₀ : 0 ≤ ex3Delta J ρ n := by rw [ex3Delta_apply]; positivity
  have hδ₁ : ex3Delta J ρ n ≤ 1 := by
    rw [ex3Delta_apply]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hsum := ex3Alpha_add_ex3Beta_add_ex3Delta hρ₁ hJ1 n
  exact ⟨⟨hα₀, hα₁⟩, ⟨hβ₀, hβ₁⟩, ⟨hδ₀, hδ₁⟩, hsum.le⟩

end Example3Schedules

/-! ### 2. Proposition `\label{SS-applied-to-ex3}` and Kanzow--Shehu Specialization -/

section Example3Rates

private lemma four_le_of_three_sub_div_lt {J : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hJ : (3 - ρ) / (1 - ρ) < (J : ℝ)) : 4 ≤ J := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h3ρ_ge : (3 : ℝ) ≤ (3 - ρ) / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ]
    linarith
  have hJ_gt3 : (3 : ℝ) < (J : ℝ) := lt_of_le_of_lt h3ρ_ge hJ
  have : 3 < J := Nat.cast_lt.mp (by exact_mod_cast hJ_gt3)
  omega

private lemma ex3_sum_defect_zero {J : ℕ} {ρ : ℝ} (hρ₁ : ρ < 1) (hJ : 1 ≤ J) :
    Summable (fun m ↦ 1 - ex3Alpha J m - ex3Beta J ρ m - ex3Delta J ρ m) ∧
      ∑' m : ℕ, (1 - ex3Alpha J m - ex3Beta J ρ m - ex3Delta J ρ m) ≤ ((0 : ℕ) : ℝ) := by
  have hzero :
      (fun m ↦ 1 - ex3Alpha J m - ex3Beta J ρ m - ex3Delta J ρ m) = fun _ ↦ 0 := by
    ext m
    linarith [ex3Alpha_add_ex3Beta_add_ex3Delta hρ₁ hJ m]
  rw [hzero]
  simp

/-- Upper barrier `‖x (n + 1) - x n‖ ≤ (J * L) / ((1 - ρ)(n + J))` (`\eqref{xnp-xn-inq-SS}`) for
Example 3 (`\label{SS-applied-to-ex3}`). -/
theorem ex3_norm_succ_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {J P Mr L : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hJ : (3 - ρ) / (1 - ρ) < (J : ℝ)) (hPJ : J ≤ P)
    (hsum_r : Summable (fun n ↦ ‖ex1Residual P rStar n‖))
    (hMr : ∑' n : ℕ, ‖ex1Residual P rStar n‖ ≤ (Mr : ℝ))
    (hL : max
      ‖inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀ 1 - x₀‖
      ((halpernConst f ρ x₀ p 0 Mr : ℝ) * (3 - ρ) +
        ((1 - ρ) * ‖rStar‖ / 2) * ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)))) ≤ (L : ℝ))
    (n : ℕ) :
    ‖inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀ (n + 1) -
      inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀ n‖ ≤
      ((J : ℝ) * (L : ℝ)) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hJ_ge4 : 4 ≤ J := four_le_of_three_sub_div_lt hρ₀ hρ₁ hJ
  have hP_ge4 : 4 ≤ P := hJ_ge4.trans hPJ
  set Kp := halpernConst f ρ x₀ p 0 Mr
  have hKp_ge1 : (1 : ℝ) ≤ (Kp : ℝ) := by exact_mod_cast halpernConst_ge_one f ρ x₀ p 0 Mr
  have hr_nonneg : 0 ≤ ((1 - ρ) * ‖rStar‖ / 2) *
      ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1))) := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have h1 : (2 : ℝ) < (Kp : ℝ) * (3 - ρ) := by nlinarith
    linarith [(le_max_right _ _).trans hL]
  have hparam := isHalpernParam_ex3 hρ₀ hρ₁ hJ
  have hQ0 := ex3_sum_defect_zero hρ₁ (by omega : 1 ≤ J)
  set x := inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ) (ex1Residual P rStar) x₀
  set s : ℕ → ℝ := fun m ↦ ‖x (m + 1) - x m‖
  set c : ℕ → ℝ := fun m ↦ (Kp : ℝ) * (3 - ρ) +
    ((1 - ρ) * ‖rStar‖ * ((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1) *
      (2 * (m : ℝ) + 2 * (P : ℝ) + 1)) /
      (2 * (((m : ℝ) + (P : ℝ)) ^ 2) * ((((m : ℝ) + (P : ℝ) + 1) ^ 2)))
  have hc_le : ∀ m : ℕ, c m ≤ (L : ℝ) := by
    intro m
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hmJ_pos : 0 < (m : ℝ) + (J : ℝ) := by positivity
    have hmP_pos : 0 < (m : ℝ) + (P : ℝ) := by positivity
    have hJP : (J : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPJ
    have hmJP : (m : ℝ) + (J : ℝ) ≤ (m : ℝ) + (P : ℝ) := by linarith
    have hmJP1 : (m : ℝ) + (J : ℝ) + 1 ≤ (m : ℝ) + (P : ℝ) + 1 := by linarith
    have hnum_le :
        ((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1) ≤
          ((m : ℝ) + (P : ℝ)) * ((m : ℝ) + (P : ℝ) + 1) :=
      mul_le_mul hmJP hmJP1 (by positivity) (by positivity)
    have hfrac1 :
        ((1 - ρ) * ‖rStar‖ * ((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1) *
          (2 * (m : ℝ) + 2 * (P : ℝ) + 1)) /
            (2 * (((m : ℝ) + (P : ℝ)) ^ 2) * ((((m : ℝ) + (P : ℝ) + 1) ^ 2))) ≤
          ((1 - ρ) * ‖rStar‖ / 2) *
            ((2 * (m : ℝ) + 2 * (P : ℝ) + 1) /
              (((m : ℝ) + (P : ℝ)) * ((m : ℝ) + (P : ℝ) + 1))) := by
      have hden_pos :
          0 < 2 * (((m : ℝ) + (P : ℝ)) ^ 2) * ((((m : ℝ) + (P : ℝ) + 1) ^ 2)) := by positivity
      have hmul_num :
          ((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1) * (2 * (m : ℝ) + 2 * (P : ℝ) + 1) ≤
            ((m : ℝ) + (P : ℝ)) * ((m : ℝ) + (P : ℝ) + 1) * (2 * (m : ℝ) + 2 * (P : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hnum_le (by positivity)
      have hscaled :
          (1 - ρ) * ‖rStar‖ * (((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1) *
            (2 * (m : ℝ) + 2 * (P : ℝ) + 1)) ≤
          (1 - ρ) * ‖rStar‖ * (((m : ℝ) + (P : ℝ)) * ((m : ℝ) + (P : ℝ) + 1) *
            (2 * (m : ℝ) + 2 * (P : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hmul_num (by positivity)
      have heq_r :
          ((1 - ρ) * ‖rStar‖ / 2) *
            ((2 * (m : ℝ) + 2 * (P : ℝ) + 1) /
              (((m : ℝ) + (P : ℝ)) * ((m : ℝ) + (P : ℝ) + 1))) =
          ((1 - ρ) * ‖rStar‖ * (((m : ℝ) + (P : ℝ)) * ((m : ℝ) + (P : ℝ) + 1) *
            (2 * (m : ℝ) + 2 * (P : ℝ) + 1))) /
            (2 * (((m : ℝ) + (P : ℝ)) ^ 2) * ((((m : ℝ) + (P : ℝ) + 1) ^ 2))) := by
        have ha : (m : ℝ) + (P : ℝ) ≠ 0 := hmP_pos.ne'
        have hb : (m : ℝ) + (P : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [heq_r]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have hsplit_m :
        (2 * (m : ℝ) + 2 * (P : ℝ) + 1) / (((m : ℝ) + (P : ℝ)) * ((m : ℝ) + (P : ℝ) + 1)) =
          1 / ((m : ℝ) + (P : ℝ) + 1) + 1 / ((m : ℝ) + (P : ℝ)) := by
      have ha : (m : ℝ) + (P : ℝ) ≠ 0 := hmP_pos.ne'
      have hb : (m : ℝ) + (P : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hsplit_P :
        (2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)) = 1 / ((P : ℝ) + 1) + 1 / (P : ℝ) := by
      have ha : (P : ℝ) ≠ 0 := hP_pos.ne'
      have hb : (P : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hfrac2 :
        (2 * (m : ℝ) + 2 * (P : ℝ) + 1) / (((m : ℝ) + (P : ℝ)) * ((m : ℝ) + (P : ℝ) + 1)) ≤
          (2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)) := by
      rw [hsplit_m, hsplit_P]
      exact add_le_add
        (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
        (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hcomb : c m ≤ (Kp : ℝ) * (3 - ρ) +
        ((1 - ρ) * ‖rStar‖ / 2) * ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1))) := by
      dsimp only [c]
      have hmul2 := mul_le_mul_of_nonneg_left hfrac2 (by positivity : 0 ≤ (1 - ρ) * ‖rStar‖ / 2)
      linarith
    exact hcomb.trans ((le_max_right _ _).trans hL)
  have hrec : ∀ m : ℕ, s (m + 1) ≤ (1 - (1 - ρ) * ex3Delta J ρ (m + 1)) * s m +
      (ex3Delta J ρ m - ex3Delta J ρ (m + 1)) * c m := by
    intro m
    have hm_base := norm_inexactGenHalpern_succ_succ_sub_le_const hT hρ₀ hρ₁ hf hparam hp
      hQ0.1 hQ0.2 hsum_r hMr x₀ m
    have hmJ_pos : 0 < (m : ℝ) + (J : ℝ) := by positivity
    have hmP_pos : 0 < (m : ℝ) + (P : ℝ) := by positivity
    have hdiff_a :
        ex3Delta J ρ m - ex3Delta J ρ (m + 1) =
          2 / ((1 - ρ) * ((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1)) := by
      rw [ex3Delta_apply, ex3Delta_apply]
      push_cast
      have h1 : 1 - ρ ≠ 0 := h1ρ.ne'
      have h2 : (m : ℝ) + (J : ℝ) ≠ 0 := hmJ_pos.ne'
      have h3 : (m : ℝ) + (J : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hd_eq :
        |ex3Alpha J (m + 1) - ex3Alpha J m| + |ex3Beta J ρ (m + 1) - ex3Beta J ρ m| +
          |ex3Delta J ρ (m + 1) - ex3Delta J ρ m| =
          (3 - ρ) * (ex3Delta J ρ m - ex3Delta J ρ (m + 1)) := by
      have hα : |ex3Alpha J (m + 1) - ex3Alpha J m| =
          1 / (((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1)) := by
        rw [ex3Alpha_apply, ex3Alpha_apply, abs_of_nonpos]
        · push_cast
          have h2 : (m : ℝ) + (J : ℝ) ≠ 0 := hmJ_pos.ne'
          have h3 : (m : ℝ) + (J : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        · exact sub_nonpos.mpr (one_div_le_one_div_of_le hmJ_pos (by push_cast; linarith))
      have hβ : |ex3Beta J ρ (m + 1) - ex3Beta J ρ m| =
          (3 - ρ) / ((1 - ρ) * ((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1)) := by
        rw [ex3Beta_apply, ex3Beta_apply, abs_of_nonneg]
        · push_cast
          have h1 : 1 - ρ ≠ 0 := h1ρ.ne'
          have h2 : (m : ℝ) + (J : ℝ) ≠ 0 := hmJ_pos.ne'
          have h3 : (m : ℝ) + (J : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        · have hle : (3 - ρ) / ((1 - ρ) * (((m + 1 : ℕ) : ℝ) + (J : ℝ))) ≤
              (3 - ρ) / ((1 - ρ) * ((m : ℝ) + (J : ℝ))) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity)
              (mul_le_mul_of_nonneg_left (by push_cast; linarith) h1ρ.le)
          linarith
      have hδ : |ex3Delta J ρ (m + 1) - ex3Delta J ρ m| =
          ex3Delta J ρ m - ex3Delta J ρ (m + 1) := by
        rw [abs_of_nonpos]
        · ring
        · rw [ex3Delta_apply, ex3Delta_apply, sub_nonpos]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (by push_cast; linarith) h1ρ.le)
      rw [hα, hβ, hδ, hdiff_a]
      have h1 : 1 - ρ ≠ 0 := h1ρ.ne'
      have h2 : (m : ℝ) + (J : ℝ) ≠ 0 := hmJ_pos.ne'
      have h3 : (m : ℝ) + (J : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hr_eq :
        ‖ex1Residual P rStar (m + 1) - ex1Residual P rStar m‖ =
          (ex3Delta J ρ m - ex3Delta J ρ (m + 1)) *
            (((1 - ρ) * ‖rStar‖ * ((m : ℝ) + (J : ℝ)) * ((m : ℝ) + (J : ℝ) + 1) *
              (2 * (m : ℝ) + 2 * (P : ℝ) + 1)) /
              (2 * (((m : ℝ) + (P : ℝ)) ^ 2) * ((((m : ℝ) + (P : ℝ) + 1) ^ 2)))) := by
      rw [ex1Residual_apply, ex1Residual_apply, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos, hdiff_a]
      · push_cast
        have h1 : 1 - ρ ≠ 0 := h1ρ.ne'
        have h2 : (m : ℝ) + (J : ℝ) ≠ 0 := hmJ_pos.ne'
        have h3 : (m : ℝ) + (J : ℝ) + 1 ≠ 0 := by positivity
        have h4 : (m : ℝ) + (P : ℝ) ≠ 0 := hmP_pos.ne'
        have h5 : (m : ℝ) + (P : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      · rw [sub_nonpos]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2)
    have hrhs_eq :
        (Kp : ℝ) * (|ex3Alpha J (m + 1) - ex3Alpha J m| + |ex3Beta J ρ (m + 1) - ex3Beta J ρ m| +
            |ex3Delta J ρ (m + 1) - ex3Delta J ρ m|) +
          ‖ex1Residual P rStar (m + 1) - ex1Residual P rStar m‖ =
        (ex3Delta J ρ m - ex3Delta J ρ (m + 1)) * c m := by
      rw [hd_eq, hr_eq]
      dsimp only [c]
      ring
    rw [← hrhs_eq]
    simpa only [s, x, Nat.add_assoc, add_assoc] using hm_base
  exact sabachShtern_le (J := J) (N := 2) hL_pos (by omega) (by omega) h1ρ (by linarith)
    hc_le ((le_max_left _ _).trans hL)
    (fun m ↦ by
      simpa only [ex3Delta_apply, Nat.cast_ofNat] using hrec m) n

/-- Upper barrier `‖T (x n) - x n‖ ≤ ((J + 2) * L) / ((1 - ρ)(n + J))` (`\eqref{Txn-xn-inq-SS}`)
for Example 3 (`\label{SS-applied-to-ex3}`). -/
theorem ex3_norm_apply_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {J P Mr L : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hJ : (3 - ρ) / (1 - ρ) < (J : ℝ)) (hPJ : J ≤ P)
    (hsum_r : Summable (fun n ↦ ‖ex1Residual P rStar n‖))
    (hMr : ∑' n : ℕ, ‖ex1Residual P rStar n‖ ≤ (Mr : ℝ))
    (hL : max
      ‖inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀ 1 - x₀‖
      ((halpernConst f ρ x₀ p 0 Mr : ℝ) * (3 - ρ) +
        ((1 - ρ) * ‖rStar‖ / 2) * ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)))) ≤ (L : ℝ))
    (n : ℕ) :
    ‖T (inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀ n) -
      inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀ n‖ ≤
      (((J : ℝ) + 2) * (L : ℝ)) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hJ_ge4 : 4 ≤ J := four_le_of_three_sub_div_lt hρ₀ hρ₁ hJ
  have hP_ge4 : 4 ≤ P := hJ_ge4.trans hPJ
  set Kp := halpernConst f ρ x₀ p 0 Mr
  have hparam := isHalpernParam_ex3 hρ₀ hρ₁ hJ
  have hQ0 := ex3_sum_defect_zero hρ₁ (by omega : 1 ≤ J)
  have hres := norm_apply_inexactGenHalpern_sub_le_const hT hρ₀ hρ₁ hf hparam hp
    hQ0.1 hQ0.2 hsum_r hMr x₀ n
  have hsucc := ex3_norm_succ_sub_le rStar x₀ hT hp hρ₀ hρ₁ hf hJ hPJ hsum_r hMr hL n
  have hnJ_pos : 0 < (n : ℝ) + (J : ℝ) := by positivity
  have hnP_pos : 0 < (n : ℝ) + (P : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hJP : (J : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPJ
  have hnJP : (n : ℝ) + (J : ℝ) ≤ (n : ℝ) + (P : ℝ) := by linarith
  have h1β : 1 - ex3Beta J ρ n = (3 - ρ) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) := by
    rw [ex3Beta_apply]
    ring
  have hr_norm : ‖ex1Residual P rStar n‖ = ‖rStar‖ / (((n : ℝ) + (P : ℝ)) ^ 2) := by
    rw [ex1Residual_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      one_div_mul_eq_div]
  have hr_le : ‖ex1Residual P rStar n‖ ≤
      (2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ)))) *
        (((1 - ρ) * ‖rStar‖ / 2) * (1 / ((n : ℝ) + (P : ℝ)))) := by
    rw [hr_norm]
    have heq :
        (2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ)))) *
          (((1 - ρ) * ‖rStar‖ / 2) * (1 / ((n : ℝ) + (P : ℝ)))) =
        ‖rStar‖ / (((n : ℝ) + (J : ℝ)) * ((n : ℝ) + (P : ℝ))) := by
      have h1 : 1 - ρ ≠ 0 := h1ρ.ne'
      have h2 : (n : ℝ) + (J : ℝ) ≠ 0 := hnJ_pos.ne'
      have h3 : (n : ℝ) + (P : ℝ) ≠ 0 := hnP_pos.ne'
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left (norm_nonneg rStar) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hnJP hnP_pos.le)
  have h1nP_le : 1 / ((n : ℝ) + (P : ℝ)) ≤ (2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)) := by
    have h1P : 1 / ((n : ℝ) + (P : ℝ)) ≤ 1 / (P : ℝ) :=
      one_div_le_one_div_of_le hP_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hP2 : 1 / (P : ℝ) ≤ (2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)) := by
      rw [div_le_div_iff₀ hP_pos (by positivity)]
      nlinarith
    exact h1P.trans hP2
  have h2Kp_r :
      2 * (Kp : ℝ) * (1 - ex3Beta J ρ n) + ‖ex1Residual P rStar n‖ ≤
        (2 * (L : ℝ)) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) := by
    have hleft :
        2 * (Kp : ℝ) * (1 - ex3Beta J ρ n) + ‖ex1Residual P rStar n‖ ≤
          (2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ)))) *
            ((Kp : ℝ) * (3 - ρ) + ((1 - ρ) * ‖rStar‖ / 2) *
              ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)))) := by
      have h2Kp_eq :
          2 * (Kp : ℝ) * (1 - ex3Beta J ρ n) =
            (2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ)))) * ((Kp : ℝ) * (3 - ρ)) := by
        rw [h1β]
        ring
      have hmul_r := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1nP_le (by positivity : 0 ≤ (1 - ρ) * ‖rStar‖ / 2))
        (by positivity : 0 ≤ 2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ))))
      linarith
    refine hleft.trans ?_
    have hL_r := (le_max_right _ _).trans hL
    calc
      (2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ)))) *
          ((Kp : ℝ) * (3 - ρ) + ((1 - ρ) * ‖rStar‖ / 2) *
            ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1))))
        ≤ (2 / ((1 - ρ) * ((n : ℝ) + (J : ℝ)))) * (L : ℝ) :=
            mul_le_mul_of_nonneg_left hL_r (by positivity)
      _ = (2 * (L : ℝ)) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) := by ring
  have hsum_eq :
      ((J : ℝ) * (L : ℝ)) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) +
        (2 * (L : ℝ)) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) =
      (((J : ℝ) + 2) * (L : ℝ)) / ((1 - ρ) * ((n : ℝ) + (J : ℝ))) := by
    ring
  linarith

/-- Linear rate of asymptotic regularity `Φ(k) = ⌈(J L / (1 - ρ))(k + 1)⌉₊` for Example 3
(`\label{SS-applied-to-ex3}`). -/
theorem ex3_asymptoticRegularity_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {J P Mr L : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hJ : (3 - ρ) / (1 - ρ) < (J : ℝ)) (hPJ : J ≤ P)
    (hsum_r : Summable (fun n ↦ ‖ex1Residual P rStar n‖))
    (hMr : ∑' n : ℕ, ‖ex1Residual P rStar n‖ ≤ (Mr : ℝ))
    (hL : max
      ‖inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀ 1 - x₀‖
      ((halpernConst f ρ x₀ p 0 Mr : ℝ) * (3 - ρ) +
        ((1 - ρ) * ‖rStar‖ / 2) * ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)))) ≤ (L : ℝ)) :
    IsRateOfAsymptoticRegularity
      (inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀)
      (fun k ↦ Nat.ceil (((J : ℝ) * (L : ℝ) / (1 - ρ)) * ((k : ℝ) + 1))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h3ρ_ge : (3 : ℝ) ≤ (3 - ρ) / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ]
    linarith
  have hJ_pos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ_p
    · linarith
    · exact hJ_p
  refine isRateOfAsymptoticRegularity_iff_norm_sub.mpr fun k n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hbound := ex3_norm_succ_sub_le rStar x₀ hT hp hρ₀ hρ₁ hf hJ hPJ hsum_r hMr hL n
  have hrate := QuantitativeRates.isRateOfConvergence_div_add
    (t := (J : ℝ) * (L : ℝ) / (1 - ρ)) (L := J) (by positivity) hJ_pos k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrate
  refine hbound.trans (le_of_eq_of_le ?_ hrate)
  dsimp only
  rw [div_div]

/-- Linear rate of `T`-asymptotic regularity `Ψ(k) = ⌈((2 + J) L / (1 - ρ))(k + 1)⌉₊` for
Example 3 (`\label{SS-applied-to-ex3}`). -/
theorem ex3_tAsymptoticRegularity_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {J P Mr L : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hJ : (3 - ρ) / (1 - ρ) < (J : ℝ)) (hPJ : J ≤ P)
    (hsum_r : Summable (fun n ↦ ‖ex1Residual P rStar n‖))
    (hMr : ∑' n : ℕ, ‖ex1Residual P rStar n‖ ≤ (Mr : ℝ))
    (hL : max
      ‖inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
        (ex1Residual P rStar) x₀ 1 - x₀‖
      ((halpernConst f ρ x₀ p 0 Mr : ℝ) * (3 - ρ) +
        ((1 - ρ) * ‖rStar‖ / 2) * ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)))) ≤ (L : ℝ)) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
          (ex1Residual P rStar) x₀ n -
        T (inexactGenHalpern T f (ex3Alpha J) (ex3Beta J ρ) (ex3Delta J ρ)
          (ex1Residual P rStar) x₀ n)‖) 0
      (fun k ↦ Nat.ceil ((((2 : ℝ) + (J : ℝ)) * (L : ℝ) / (1 - ρ)) * ((k : ℝ) + 1))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h3ρ_ge : (3 : ℝ) ≤ (3 - ρ) / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ]
    linarith
  have hJ_pos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ_p
    · linarith
    · exact hJ_p
  intro k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  have hbound := ex3_norm_apply_sub_le rStar x₀ hT hp hρ₀ hρ₁ hf hJ hPJ hsum_r hMr hL n
  have hrate := QuantitativeRates.isRateOfConvergence_div_add
    (t := ((2 : ℝ) + (J : ℝ)) * (L : ℝ) / (1 - ρ)) (L := J) (by positivity) hJ_pos k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrate
  refine hbound.trans (le_of_eq_of_le ?_ hrate)
  dsimp only
  rw [div_div, add_comm (J : ℝ) 2]

/-- Linear rates of ($T$-)asymptotic regularity for the Kanzow--Shehu specialization of Example 3
(`ρ = 0`, `f = const u`). -/
theorem ex3_kanzowShehu_rates {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (u : X) {J P Mr L : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hJ : 3 < J) (hPJ : J ≤ P)
    (hsum_r : Summable (fun n ↦ ‖ex1Residual P rStar n‖))
    (hMr : ∑' n : ℕ, ‖ex1Residual P rStar n‖ ≤ (Mr : ℝ))
    (hL : max
      ‖kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
        (ex1Residual P rStar) x₀ 1 - x₀‖
      (3 * (Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + Mr + 1 : ℝ) +
        ‖rStar‖ * (2 * (P : ℝ) + 1) / (2 * (P : ℝ) * ((P : ℝ) + 1))) ≤ (L : ℝ)) :
    IsRateOfAsymptoticRegularity
      (kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
        (ex1Residual P rStar) x₀)
      (fun k ↦ J * L * (k + 1)) ∧
    IsRateOfConvergence
      (fun n ↦ ‖kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
          (ex1Residual P rStar) x₀ n -
        T (kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
          (ex1Residual P rStar) x₀ n)‖) 0
      (fun k ↦ (2 + J) * L * (k + 1)) := by
  have hf : ∀ x y : X, ‖(fun _ ↦ u) x - (fun _ ↦ u) y‖ ≤ (0 : ℝ) * ‖x - y‖ := fun _ _ ↦ by
    simp only [sub_self, norm_zero, zero_mul, le_refl]
  have hJ_r : (3 - (0 : ℝ)) / (1 - (0 : ℝ)) < (J : ℝ) := by
    have : (3 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hKp : (halpernConst (fun _ ↦ u) 0 x₀ p 0 Mr : ℝ) =
      (Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + Mr + 1 : ℝ) := by
    rw [halpernConst_const, Nat.cast_zero, add_zero]; push_cast; ring
  have hL' : max
      ‖inexactGenHalpern T (fun _ ↦ u) (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
        (ex1Residual P rStar) x₀ 1 - x₀‖
      ((halpernConst (fun _ ↦ u) 0 x₀ p 0 Mr : ℝ) * (3 - (0 : ℝ)) +
        ((1 - (0 : ℝ)) * ‖rStar‖ / 2) *
          ((2 * (P : ℝ) + 1) / ((P : ℝ) * ((P : ℝ) + 1)))) ≤ (L : ℝ) := by
    refine le_trans (le_of_eq ?_) hL
    rw [kanzowShehuIter_def, hKp]
    congr 1
    have hP0 : (P : ℝ) ≠ 0 := hP_pos.ne'
    have hP1 : (P : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have h1 := ex3_asymptoticRegularity_rate rStar x₀ hT hp le_rfl zero_lt_one hf hJ_r hPJ
    hsum_r hMr hL'
  have h2 := ex3_tAsymptoticRegularity_rate rStar x₀ hT hp le_rfl zero_lt_one hf hJ_r hPJ
    hsum_r hMr hL'
  rw [← kanzowShehuIter_def] at h1 h2
  refine ⟨isRateOfAsymptoticRegularity_iff_norm_sub.mpr
      (QuantitativeRates.isRateOfConvergence_mono
        (isRateOfAsymptoticRegularity_iff_norm_sub.mp h1) fun k ↦ ?_),
    QuantitativeRates.isRateOfConvergence_mono h2 fun k ↦ ?_⟩
  · have heq : ((J : ℝ) * (L : ℝ) / (1 - (0 : ℝ))) * ((k : ℝ) + 1) =
        ((J * L * (k + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Nat.ceil_natCast]
  · have heq : (((2 : ℝ) + (J : ℝ)) * (L : ℝ) / (1 - (0 : ℝ))) * ((k : ℝ) + 1) =
        (((2 + J) * L * (k + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Nat.ceil_natCast]

/-- Simplified linear rates for the exact Kanzow--Shehu specialization of Example 3 when
`r^* = 0` (`Mr = 0`). -/
theorem ex3_kanzowShehu_exact_rates {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (u : X) {J P L : ℕ} (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hJ : 3 < J) (hPJ : J ≤ P)
    (hL : max
      ‖kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
        (ex1Residual P (0 : X)) x₀ 1 - x₀‖
      (3 * (Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1 : ℝ)) ≤ (L : ℝ)) :
    IsRateOfAsymptoticRegularity
      (kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
        (ex1Residual P (0 : X)) x₀)
      (fun k ↦ J * L * (k + 1)) ∧
    IsRateOfConvergence
      (fun n ↦ ‖kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
          (ex1Residual P (0 : X)) x₀ n -
        T (kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
          (ex1Residual P (0 : X)) x₀ n)‖) 0
      (fun k ↦ (2 + J) * L * (k + 1)) := by
  have hzero : (fun n ↦ ‖ex1Residual P (0 : X) n‖) = fun _ ↦ 0 := by
    ext n; rw [ex1Residual_apply, smul_zero, norm_zero]
  have hL' : max
      ‖kanzowShehuIter T u (ex3Alpha J) (ex3Beta J 0) (ex3Delta J 0)
        (ex1Residual P (0 : X)) x₀ 1 - x₀‖
      (3 * (Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + (0 : ℕ) + 1 : ℝ) +
        ‖(0 : X)‖ * (2 * (P : ℝ) + 1) / (2 * (P : ℝ) * ((P : ℝ) + 1))) ≤ (L : ℝ) := by
    simpa only [Nat.cast_zero, add_zero, norm_zero, zero_mul, zero_div] using hL
  exact ex3_kanzowShehu_rates u (0 : X) x₀ hT hp hJ hPJ
    (by rw [hzero]; exact summable_zero) (by rw [hzero]; simp) hL'

end Example3Rates

/-! ### 3. Non-Degenerate Intended-Domain Witness -/

section IntendedDomainWitness

/-- Concrete 2-dimensional Euclidean space witness (`X = EuclideanSpace ℝ (Fin 2)`) with
non-identity nonexpansive coordinate reflection `T`, non-constant `1/2`-contraction `f`, nonzero
fixed point `p = (1, 1)`, initial point `x₀ = (2, 0) ≠ p`, and nonzero residual amplitude
`r^* = (1, 0)`, simultaneously inhabiting Examples 1, 2, and 3 together with qualitative
($T$-)asymptotic regularity. -/
theorem intended_domain_nonvacuity_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let T : X → X := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
    let f : X → X := fun v ↦ (1 / 2 : ℝ) • v + WithLp.toLp 2 ![1, 0]
    let p : X := WithLp.toLp 2 ![1, 1]
    let x₀ : X := WithLp.toLp 2 ![2, 0]
    let rStar : X := WithLp.toLp 2 ![1, 0]
    LipschitzWith 1 T ∧
    T ≠ id ∧
    Function.IsFixedPt T p ∧
    p ≠ 0 ∧
    (∀ x y : X, ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) ∧
    f p ≠ p ∧
    f 0 ≠ f p ∧
    x₀ ≠ p ∧
    rStar ≠ 0 ∧
    IsAsymptoticallyRegular
      (inexactGenHalpern T f (ex1Alpha 2 (1 / 2)) (ex1Beta 2 (1 / 2)) (ex1Delta 2)
        (ex1Residual 2 rStar) x₀) ∧
    IsTAsymptoticallyRegular T
      (inexactGenHalpern T f (ex1Alpha 2 (1 / 2)) (ex1Beta 2 (1 / 2)) (ex1Delta 2)
        (ex1Residual 2 rStar) x₀) ∧
    IsAsymptoticallyRegular
      (inexactGenHalpern T f (ex2Alpha 3) (ex2Beta 3) (ex1Delta 3)
        (ex1Residual 3 rStar) x₀) ∧
    IsTAsymptoticallyRegular T
      (inexactGenHalpern T f (ex2Alpha 3) (ex2Beta 3) (ex1Delta 3)
        (ex1Residual 3 rStar) x₀) ∧
    IsAsymptoticallyRegular
      (inexactGenHalpern T f (ex3Alpha 6) (ex3Beta 6 (1 / 2)) (ex3Delta 6 (1 / 2))
        (ex1Residual 6 rStar) x₀) ∧
    IsTAsymptoticallyRegular T
      (inexactGenHalpern T f (ex3Alpha 6) (ex3Beta 6 (1 / 2)) (ex3Delta 6 (1 / 2))
        (ex1Residual 6 rStar) x₀) := by
  intro X T f p x₀ rStar
  have hT_lip : LipschitzWith 1 T := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    refine le_of_eq ?_
    simp only [Fin.sum_univ_two, T, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    ring
  have hT_ne_id : T ≠ id := fun heq ↦ by
    have h0 := congrArg (fun v : X ↦ v 0) (congrFun heq x₀)
    simp only [T, id_eq, x₀, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
  have hp_fix : Function.IsFixedPt T p := by
    ext i; fin_cases i <;> simp [T, p]
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : X ↦ v 0) h0
    simp [p] at h
  have hf_lip : ∀ x y : X, ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := fun x y ↦ by
    have hsub : f x - f y = (1 / 2 : ℝ) • (x - y) := by simp only [f]; rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hf_ne_p : f p ≠ p := fun hfp ↦ by
    have h0 : (1 / 2 : ℝ) * p 0 + 1 = p 0 := congrArg (fun v : X ↦ v 0) hfp
    have hp0 : p 0 = 1 := rfl
    rw [hp0] at h0; norm_num at h0
  have hf_nonconst : f 0 ≠ f p := fun hfp ↦ by
    have h0 : (1 / 2 : ℝ) * (0 : X) 0 + 1 = (1 / 2 : ℝ) * p 0 + 1 :=
      congrArg (fun v : X ↦ v 0) hfp
    have hzero0 : (0 : X) 0 = 0 := rfl
    have hp0 : p 0 = 1 := rfl
    rw [hzero0, hp0] at h0; norm_num at h0
  have hx₀_ne : x₀ ≠ p := fun hxp ↦ by
    have h0 := congrArg (fun v : X ↦ v 0) hxp
    simp only [x₀, p, Fin.isValue, Matrix.cons_val_zero] at h0; norm_num at h0
  have hr_ne : rStar ≠ 0 := fun hr0 ↦ by
    have h0 := congrArg (fun v : X ↦ v 0) hr0; simp [rStar] at h0
  have hQ0_1 := ex1_sum_defect_zero (J := 2) (by omega) (1 / 2)
  have hp1 := isHalpernParam_ex1 (J := 2) (lam := 1 / 2) (by omega) (by norm_num) (by norm_num)
  have hd1 := ex1_delta_isRateOfDivergence (J := 2) (by omega)
  have hq2d1 := ex1_delta_isSeriesCauchyModulus (J := 2) (by omega)
  have hq1a1 := ex1_alpha_isSeriesCauchyModulus (J := 2) (lam := 1 / 2) (by omega) (by norm_num)
  have hq1b1 := ex1_beta_isSeriesCauchyModulus (J := 2) (lam := 1 / 2) (by omega) (by norm_num)
  have hq1r1 := ex1_residual_sub_isSeriesCauchyModulus (by omega : 1 ≤ 2) rStar
  have hq2r1 := ex1_residual_isSeriesCauchyModulus (by omega : 1 ≤ 2) rStar
  let x3 := inexactGenHalpern T f (ex3Alpha 6) (ex3Beta 6 (1 / 2)) (ex3Delta 6 (1 / 2))
    (ex1Residual 6 rStar) x₀
  let L3 : ℕ := Nat.ceil (max ‖x3 1 - x₀‖
    ((halpernConst f (1 / 2) x₀ p 0 (2 * Nat.ceil ‖rStar‖) : ℝ) * (3 - (1 / 2 : ℝ)) +
      ((1 - (1 / 2 : ℝ)) * ‖rStar‖ / 2) *
        ((2 * (6 : ℝ) + 1) / ((6 : ℝ) * ((6 : ℝ) + 1)))))
  have hr3 := ex1_residual_series_upperBound (by omega : 1 ≤ 6) rStar
  exact ⟨hT_lip, hT_ne_id, hp_fix, hp_ne, hf_lip, hf_ne_p, hf_nonconst, hx₀_ne, hr_ne,
    isAsymptoticallyRegular_of_isRateOfAsymptoticRegularity
      (inexactGenHalpern_asymptoticRegularity_rate_Q1 x₀ hT_lip hp_fix (by norm_num) (by norm_num)
        hf_lip hp1 hQ0_1.1 hQ0_1.2 hd1 hq2d1 hq1a1 hq1b1 hq1r1 hq2r1),
    isTAsymptoticallyRegular_of_isRateOfConvergence
      (inexactGenHalpern_tAsymptoticRegularity_rate_Q1 x₀ hT_lip hp_fix (by norm_num) (by norm_num)
        hf_lip hp1 hQ0_1.1 hQ0_1.2 hd1 hq2d1 hq1a1 hq1b1 hq1r1
        (ex1_beta_isRateOfConvergence (by omega) (by norm_num)) hq2r1),
    isAsymptoticallyRegular_of_isRateOfAsymptoticRegularity
      (ex2_asymptoticRegularity_rate_Q1s (J := 3) (P := 3) rStar x₀ hT_lip hp_fix
        (by norm_num) (by norm_num) hf_lip (by omega) (by omega)),
    isTAsymptoticallyRegular_of_isRateOfConvergence
      (ex2_tAsymptoticRegularity_rate_Q1s (J := 3) (P := 3) rStar x₀ hT_lip hp_fix
        (by norm_num) (by norm_num) hf_lip (by omega) (by omega)),
    isAsymptoticallyRegular_of_isRateOfAsymptoticRegularity
      (ex3_asymptoticRegularity_rate (J := 6) (P := 6) (Mr := 2 * Nat.ceil ‖rStar‖) (L := L3)
        rStar x₀ hT_lip hp_fix (by norm_num) (by norm_num) hf_lip (by norm_num) le_rfl
        hr3.1 hr3.2 (Nat.le_ceil _)),
    isTAsymptoticallyRegular_of_isRateOfConvergence
      (ex3_tAsymptoticRegularity_rate (J := 6) (P := 6) (Mr := 2 * Nat.ceil ‖rStar‖) (L := L3)
        rStar x₀ hT_lip hp_fix (by norm_num) (by norm_num) hf_lip (by norm_num) le_rfl
        hr3.1 hr3.2 (Nat.le_ceil _))⟩

end IntendedDomainWitness

end Papers.arxiv_2603_17105
