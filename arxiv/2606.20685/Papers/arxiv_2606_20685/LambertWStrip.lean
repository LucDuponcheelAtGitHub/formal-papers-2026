/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadratrix-Bounded Complex Lambert $W$ Branches

Exact single-valued integer-indexed complex Lambert $W_m$ branch regions (Corless–Gonnet–Hare–
Jeffrey–Knuth, bounded by the quadratrix $\mathrm{Re}\,w = -\mathrm{Im}\,w \cot(\mathrm{Im}\,w)$),
partitioning $\mathbb{C}$ and establishing both unique branch assignment for every root of
$w e^w = z$ and single-valuedness of each branch $W_m(z)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_20685.IsLambertWBranchRoot`,
  `Papers.arxiv_2606_20685.isLambertWBranchRoot_def`,
  `Papers.arxiv_2606_20685.isLambertWBranchRoot_iff`: multivalued relation $w e^w = z$.
* `Papers.arxiv_2606_20685.lambertWStrip`,
  `Papers.arxiv_2606_20685.lambertWStrip.isLambertWBranchRoot`,
  `Papers.arxiv_2606_20685.lambertWStrip_zero_iff`,
  `Papers.arxiv_2606_20685.lambertWStrip_neg_one_iff`,
  `Papers.arxiv_2606_20685.lambertWStrip_pos_iff`,
  `Papers.arxiv_2606_20685.lambertWStrip_le_neg_two_iff`: quadratrix-bounded $W_m$ branches.
* `Papers.arxiv_2606_20685.existsUnique_lambertWStrip_of_root`,
  `Papers.arxiv_2606_20685.isLambertWBranchRoot_iff_exists_lambertWStrip`,
  `Papers.arxiv_2606_20685.lambertWStrip_zero_ofReal`,
  `Papers.arxiv_2606_20685.lambertWStrip_neg_one_ofReal`,
  `Papers.arxiv_2606_20685.lambertWStrip_unique`: branch partition, real-branch compatibility,
  and single-valuedness for fixed $(m, z)$.

## Source correspondence

* Supports `4_delayed.tex` (`arXiv:2606.20685`), Section 5.3
  (`\eqref{eq:lambda-lambert}` and `\label{thm:common-delay-spectral}`).
-/

public section

namespace Papers.arxiv_2606_20685

open Set

/-- Multivalued complex Lambert $W$ branch relation: $w$ is a branch value of $W(z)$ iff
$w e^w = z$. -/
def IsLambertWBranchRoot (z w : ℂ) : Prop := w * Complex.exp w = z

/-- Definitional unfolding of `IsLambertWBranchRoot`. -/
theorem isLambertWBranchRoot_def (z w : ℂ) :
    IsLambertWBranchRoot z w = (w * Complex.exp w = z) := by rfl

/-- Equational characterization of `IsLambertWBranchRoot`. -/
@[simp, grind =]
theorem isLambertWBranchRoot_iff {z w : ℂ} :
    IsLambertWBranchRoot z w ↔ w * Complex.exp w = z := by exact Iff.rfl

private noncomputable def lambertImSign (w : ℂ) : ℝ :=
  w.re * Real.sin w.im + w.im * Real.cos w.im

private lemma mul_exp_im_eq (w : ℂ) :
    (w * Complex.exp w).im = Real.exp w.re * lambertImSign w := by
  simp only [Complex.mul_im, Complex.exp_re, Complex.exp_im, lambertImSign]
  ring

private def bandCond (m : ℤ) (w : ℂ) : Prop :=
  if m = 0 then
    (0 < w.im ∧ w.im < Real.pi ∧ 0 ≤ lambertImSign w) ∨
      (w.im = 0 ∧ -1 ≤ w.re) ∨
      (-Real.pi < w.im ∧ w.im < 0 ∧ lambertImSign w < 0)
  else if 0 < m then
    ((2 * (m : ℝ) - 2) * Real.pi < w.im ∧ w.im < (2 * (m : ℝ) - 1) * Real.pi ∧
        lambertImSign w < 0) ∨
      ((2 * (m : ℝ) - 1) * Real.pi ≤ w.im ∧ w.im ≤ (2 * (m : ℝ)) * Real.pi) ∨
      ((2 * (m : ℝ)) * Real.pi < w.im ∧ w.im < (2 * (m : ℝ) + 1) * Real.pi ∧
        0 ≤ lambertImSign w)
  else
    (m = -1 ∧ w.im = 0 ∧ w.re < -1) ∨
      ((2 * (m : ℝ) + 1) * Real.pi < w.im ∧ w.im < (2 * (m : ℝ) + 2) * Real.pi ∧
        0 ≤ lambertImSign w) ∨
      ((2 * (m : ℝ)) * Real.pi ≤ w.im ∧ w.im ≤ (2 * (m : ℝ) + 1) * Real.pi) ∨
      ((2 * (m : ℝ) - 1) * Real.pi < w.im ∧ w.im < (2 * (m : ℝ)) * Real.pi ∧
        lambertImSign w < 0)

/-- Integer-indexed Lambert $W$ branch relation: $w$ solves $w e^w = z$ in the $m$-th standard
quadratrix-bounded complex branch region $W_m$ (bounded by $\mathrm{Re}\,w = -\mathrm{Im}\,w
\cot(\mathrm{Im}\,w)$ and separating $W_0$ on $[-1, \infty)$ from $W_{-1}$ on $(-\infty, -1)$). -/
def lambertWStrip (m : ℤ) (z w : ℂ) : Prop := IsLambertWBranchRoot z w ∧ bandCond m w

/-- Any root in `lambertWStrip m z` satisfies `IsLambertWBranchRoot z w`. -/
theorem lambertWStrip.isLambertWBranchRoot {m : ℤ} {z w : ℂ} (h : lambertWStrip m z w) :
    IsLambertWBranchRoot z w := h.1

/-- Characterization of `lambertWStrip 0 z w`. -/
theorem lambertWStrip_zero_iff {z w : ℂ} :
    lambertWStrip 0 z w ↔
      w * Complex.exp w = z ∧
        ((0 < w.im ∧ w.im < Real.pi ∧ 0 ≤ w.re * Real.sin w.im + w.im * Real.cos w.im) ∨
          (w.im = 0 ∧ -1 ≤ w.re) ∨
          (-Real.pi < w.im ∧ w.im < 0 ∧ w.re * Real.sin w.im + w.im * Real.cos w.im < 0)) := by
  simp only [lambertWStrip, isLambertWBranchRoot_iff, bandCond, ↓reduceIte, lambertImSign]

/-- Characterization of `lambertWStrip (-1) z w`. -/
theorem lambertWStrip_neg_one_iff {z w : ℂ} :
    lambertWStrip (-1) z w ↔
      w * Complex.exp w = z ∧
        ((w.im = 0 ∧ w.re < -1) ∨
          (-Real.pi < w.im ∧ w.im < 0 ∧ 0 ≤ w.re * Real.sin w.im + w.im * Real.cos w.im) ∨
          (-2 * Real.pi ≤ w.im ∧ w.im ≤ -Real.pi) ∨
          (-3 * Real.pi < w.im ∧ w.im < -2 * Real.pi ∧
            w.re * Real.sin w.im + w.im * Real.cos w.im < 0)) := by
  simp only [lambertWStrip, isLambertWBranchRoot_iff, bandCond, Int.reduceNeg, lambertImSign]
  have h1 : (-1 : ℤ) ≠ 0 := by omega
  have h2 : ¬ ((0 : ℤ) < -1) := by omega
  simp only [h1, h2, ↓reduceIte, true_and, Int.cast_neg, Int.cast_one]
  norm_num

/-- Characterization of `lambertWStrip m z w` for $m > 0$. -/
theorem lambertWStrip_pos_iff {m : ℤ} (hm : 0 < m) {z w : ℂ} :
    lambertWStrip m z w ↔
      w * Complex.exp w = z ∧
        (((2 * (m : ℝ) - 2) * Real.pi < w.im ∧ w.im < (2 * (m : ℝ) - 1) * Real.pi ∧
            w.re * Real.sin w.im + w.im * Real.cos w.im < 0) ∨
          ((2 * (m : ℝ) - 1) * Real.pi ≤ w.im ∧ w.im ≤ (2 * (m : ℝ)) * Real.pi) ∨
          ((2 * (m : ℝ)) * Real.pi < w.im ∧ w.im < (2 * (m : ℝ) + 1) * Real.pi ∧
            0 ≤ w.re * Real.sin w.im + w.im * Real.cos w.im)) := by
  have hm0 : m ≠ 0 := hm.ne'
  simp only [lambertWStrip, isLambertWBranchRoot_iff, bandCond, hm0, hm, ↓reduceIte, lambertImSign]

/-- Characterization of `lambertWStrip m z w` for $m \le -2$. -/
theorem lambertWStrip_le_neg_two_iff {m : ℤ} (hm : m ≤ -2) {z w : ℂ} :
    lambertWStrip m z w ↔
      w * Complex.exp w = z ∧
        (((2 * (m : ℝ) + 1) * Real.pi < w.im ∧ w.im < (2 * (m : ℝ) + 2) * Real.pi ∧
            0 ≤ w.re * Real.sin w.im + w.im * Real.cos w.im) ∨
          ((2 * (m : ℝ)) * Real.pi ≤ w.im ∧ w.im ≤ (2 * (m : ℝ) + 1) * Real.pi) ∨
          ((2 * (m : ℝ) - 1) * Real.pi < w.im ∧ w.im < (2 * (m : ℝ)) * Real.pi ∧
            w.re * Real.sin w.im + w.im * Real.cos w.im < 0)) := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : ¬ (0 < m) := by omega
  have hm1 : m ≠ -1 := by omega
  simp only [lambertWStrip, isLambertWBranchRoot_iff, bandCond, hm0, hmpos, hm1, ↓reduceIte,
    false_and, false_or, lambertImSign]

private lemma pi_le_int_mul_pi {m : ℤ} (hm : 0 < m) : Real.pi ≤ (m : ℝ) * Real.pi := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm
  simpa using mul_le_mul_of_nonneg_right h1 Real.pi_pos.le

private lemma int_mul_pi_le_neg_pi {m : ℤ} (hm : m < 0) : (m : ℝ) * Real.pi ≤ -Real.pi := by
  have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
  simpa using mul_le_mul_of_nonneg_right h1 Real.pi_pos.le

private lemma int_eq_of_Ico_two_pi {a y : ℝ} {m₁ m₂ : ℤ}
    (h₁ : a + 2 * (m₁ : ℝ) * Real.pi ≤ y ∧ y < a + 2 * ((m₁ : ℝ) + 1) * Real.pi)
    (h₂ : a + 2 * (m₂ : ℝ) * Real.pi ≤ y ∧ y < a + 2 * ((m₂ : ℝ) + 1) * Real.pi) : m₁ = m₂ := by
  by_contra hne
  have h2pi : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [mul_le_mul_of_nonneg_right (show (m₁ : ℝ) + 1 ≤ m₂ by exact_mod_cast h) h2pi]
  · linarith [mul_le_mul_of_nonneg_right (show (m₂ : ℝ) + 1 ≤ m₁ by exact_mod_cast h) h2pi]

private lemma int_eq_of_Ioc_two_pi {a y : ℝ} {m₁ m₂ : ℤ}
    (h₁ : a + 2 * (m₁ : ℝ) * Real.pi < y ∧ y ≤ a + 2 * ((m₁ : ℝ) + 1) * Real.pi)
    (h₂ : a + 2 * (m₂ : ℝ) * Real.pi < y ∧ y ≤ a + 2 * ((m₂ : ℝ) + 1) * Real.pi) : m₁ = m₂ := by
  by_contra hne
  have h2pi : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [mul_le_mul_of_nonneg_right (show (m₁ : ℝ) + 1 ≤ m₂ by exact_mod_cast h) h2pi]
  · linarith [mul_le_mul_of_nonneg_right (show (m₂ : ℝ) + 1 ≤ m₁ by exact_mod_cast h) h2pi]

private lemma bandCond_pos_im_bounds {m : ℤ} {w : ℂ} (hy : 0 < w.im) (hb : bandCond m w) :
    (0 ≤ lambertImSign w →
      -Real.pi + 2 * (m : ℝ) * Real.pi ≤ w.im ∧ w.im < -Real.pi + 2 * ((m : ℝ) + 1) * Real.pi) ∧
    (lambertImSign w < 0 →
      -2 * Real.pi + 2 * (m : ℝ) * Real.pi < w.im ∧
        w.im ≤ -2 * Real.pi + 2 * ((m : ℝ) + 1) * Real.pi) := by
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hmp := int_mul_pi_le_neg_pi hm
    simp only [bandCond, hm.ne, show ¬ (0 < m) by omega, ↓reduceIte] at hb
    exfalso; rcases hb with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> linarith
  · simp only [bandCond, ↓reduceIte] at hb; simp only [Int.cast_zero]
    rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
    · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩
    all_goals linarith
  · simp only [bandCond, hm.ne', hm, ↓reduceIte] at hb
    rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
    · exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩

private lemma bandCond_neg_im_bounds {m : ℤ} {w : ℂ} (hy : w.im < 0) (hb : bandCond m w) :
    (0 ≤ lambertImSign w →
      0 + 2 * (m : ℝ) * Real.pi ≤ w.im ∧ w.im < 0 + 2 * ((m : ℝ) + 1) * Real.pi) ∧
    (lambertImSign w < 0 →
      -Real.pi + 2 * (m : ℝ) * Real.pi < w.im ∧
        w.im ≤ -Real.pi + 2 * ((m : ℝ) + 1) * Real.pi) := by
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp only [bandCond, hm.ne, show ¬ (0 < m) by omega, ↓reduceIte] at hb
    rcases hb with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
    · linarith
    · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩
    · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · simp only [bandCond, ↓reduceIte] at hb; simp only [Int.cast_zero]
    rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
    · linarith
    · linarith
    · exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · have hmp := pi_le_int_mul_pi hm
    simp only [bandCond, hm.ne', hm, ↓reduceIte] at hb
    exfalso; rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> linarith

private lemma bandCond_zero_im_eq {m : ℤ} {w : ℂ} (hy : w.im = 0) (hb : bandCond m w) :
    (m = 0 ∧ -1 ≤ w.re) ∨ (m = -1 ∧ w.re < -1) := by
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hmp := int_mul_pi_le_neg_pi hm
    simp only [bandCond, hm.ne, show ¬ (0 < m) by omega, ↓reduceIte] at hb
    rcases hb with ⟨rfl, _, hx⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
    · exact Or.inr ⟨rfl, hx⟩
    all_goals linarith
  · simp only [bandCond, ↓reduceIte] at hb
    rcases hb with ⟨_, _, _⟩ | ⟨_, hx⟩ | ⟨_, _, _⟩
    · linarith
    · exact Or.inl ⟨rfl, hx⟩
    · linarith
  · have hmp := pi_le_int_mul_pi hm
    simp only [bandCond, hm.ne', hm, ↓reduceIte] at hb
    rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> linarith

private lemma bandCond_unique {m₁ m₂ : ℤ} {w : ℂ}
    (h₁ : bandCond m₁ w) (h₂ : bandCond m₂ w) : m₁ = m₂ := by
  rcases lt_trichotomy w.im 0 with hy | hy | hy
  · rcases le_or_gt 0 (lambertImSign w) with hs | hs
    · exact int_eq_of_Ico_two_pi ((bandCond_neg_im_bounds hy h₁).1 hs)
        ((bandCond_neg_im_bounds hy h₂).1 hs)
    · exact int_eq_of_Ioc_two_pi ((bandCond_neg_im_bounds hy h₁).2 hs)
        ((bandCond_neg_im_bounds hy h₂).2 hs)
  · rcases bandCond_zero_im_eq hy h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases bandCond_zero_im_eq hy h₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | rfl | linarith
  · rcases le_or_gt 0 (lambertImSign w) with hs | hs
    · exact int_eq_of_Ico_two_pi ((bandCond_pos_im_bounds hy h₁).1 hs)
        ((bandCond_pos_im_bounds hy h₂).1 hs)
    · exact int_eq_of_Ioc_two_pi ((bandCond_pos_im_bounds hy h₁).2 hs)
        ((bandCond_pos_im_bounds hy h₂).2 hs)

private lemma bandCond_exists (w : ℂ) : ∃ m : ℤ, bandCond m w := by
  have hpi := Real.pi_pos; have h2pi : 0 < 2 * Real.pi := by linarith
  by_cases hy0 : w.im = 0
  · rcases le_or_gt (-1) w.re with hre | hre
    · exact ⟨0, by simp [bandCond, hy0, hre]⟩
    · exact ⟨-1, by simp only [bandCond, Int.reduceNeg, show (-1 : ℤ) ≠ 0 by omega,
        show ¬ ((0 : ℤ) < -1) by omega, ↓reduceIte]; exact Or.inl ⟨trivial, hy0, hre⟩⟩
  · set q : ℤ := ⌊w.im / (2 * Real.pi)⌋
    have hq_lo : (2 * (q : ℝ)) * Real.pi ≤ w.im := by
      linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (w.im / (2 * Real.pi)))]
    have hq_hi : w.im < (2 * (q : ℝ) + 2) * Real.pi := by
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (w.im / (2 * Real.pi)))]
    rcases lt_trichotomy q 0 with hq_neg | hq_zero | hq_pos
    · by_cases hmid : w.im ≤ (2 * (q : ℝ) + 1) * Real.pi
      · refine ⟨q, ?_⟩; simp only [bandCond, hq_neg.ne, show ¬ (0 < q) by omega, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inl ⟨hq_lo, hmid⟩))
      · push Not at hmid
        rcases le_or_gt 0 (lambertImSign w) with hs | hs
        · refine ⟨q, ?_⟩; simp only [bandCond, hq_neg.ne, show ¬ (0 < q) by omega, ↓reduceIte]
          exact Or.inr (Or.inl ⟨hmid, hq_hi, hs⟩)
        · by_cases hq1 : q = -1
          · rw [hq1] at hmid hq_hi; norm_num at hmid hq_hi
            exact ⟨0, by simp only [bandCond, ↓reduceIte]; exact Or.inr (Or.inr ⟨by linarith,
              by linarith, hs⟩)⟩
          · refine ⟨q + 1, ?_⟩
            simp only [bandCond, show q + 1 ≠ 0 by omega, show ¬ (0 < q + 1) by omega, ↓reduceIte]
            exact Or.inr (Or.inr (Or.inr ⟨by push_cast; linarith, by push_cast; linarith, hs⟩))
    · rw [hq_zero] at hq_lo hq_hi
      have hy_pos : 0 < w.im := lt_of_le_of_ne (by simpa using hq_lo) (Ne.symm hy0)
      have hy_lt : w.im < 2 * Real.pi := by simpa using hq_hi
      by_cases hltpi : w.im < Real.pi
      · rcases le_or_gt 0 (lambertImSign w) with hs | hs
        · exact ⟨0, by simp only [bandCond, ↓reduceIte]; exact Or.inl ⟨hy_pos, hltpi, hs⟩⟩
        · refine ⟨1, ?_⟩; simp only [bandCond, one_ne_zero, zero_lt_one, ↓reduceIte]
          exact Or.inl ⟨by norm_num; exact hy_pos, by norm_num; exact hltpi, hs⟩
      · push Not at hltpi
        refine ⟨1, ?_⟩; simp only [bandCond, one_ne_zero, zero_lt_one, ↓reduceIte]
        exact Or.inr (Or.inl ⟨by norm_num; exact hltpi, by norm_num; exact hy_lt.le⟩)
    · by_cases heq : w.im = (2 * (q : ℝ)) * Real.pi
      · refine ⟨q, ?_⟩; simp only [bandCond, hq_pos.ne', hq_pos, ↓reduceIte]
        exact Or.inr (Or.inl ⟨by linarith, heq.le⟩)
      · have hy_gt : (2 * (q : ℝ)) * Real.pi < w.im := lt_of_le_of_ne hq_lo (Ne.symm heq)
        by_cases hmid : w.im < (2 * (q : ℝ) + 1) * Real.pi
        · rcases le_or_gt 0 (lambertImSign w) with hs | hs
          · refine ⟨q, ?_⟩; simp only [bandCond, hq_pos.ne', hq_pos, ↓reduceIte]
            exact Or.inr (Or.inr ⟨hy_gt, hmid, hs⟩)
          · refine ⟨q + 1, ?_⟩
            simp only [bandCond, show q + 1 ≠ 0 by omega, show 0 < q + 1 by omega, ↓reduceIte]
            exact Or.inl ⟨by push_cast; linarith, by push_cast; linarith, hs⟩
        · push Not at hmid
          refine ⟨q + 1, ?_⟩
          simp only [bandCond, show q + 1 ≠ 0 by omega, show 0 < q + 1 by omega, ↓reduceIte]
          exact Or.inr (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)

/-- Every solution of $w e^w = z$ lies in a unique integer-indexed branch region. -/
theorem existsUnique_lambertWStrip_of_root {z w : ℂ} (hw : IsLambertWBranchRoot z w) :
    ∃! m : ℤ, lambertWStrip m z w := by
  obtain ⟨m, hm⟩ := bandCond_exists w
  exact ⟨m, ⟨hw, hm⟩, fun m' hm' ↦ bandCond_unique hm'.2 hm⟩

/-- Equivalence between `IsLambertWBranchRoot z w` and `∃ m : ℤ, lambertWStrip m z w`. -/
theorem isLambertWBranchRoot_iff_exists_lambertWStrip (z w : ℂ) :
    IsLambertWBranchRoot z w ↔ ∃ m : ℤ, lambertWStrip m z w :=
  ⟨fun h ↦ let ⟨m, hm, _⟩ := existsUnique_lambertWStrip_of_root h; ⟨m, hm⟩, fun ⟨_, h⟩ ↦ h.1⟩

/-- `Real.lambertW c` lies in `lambertWStrip 0 (c : ℂ)` for $c \ge -e^{-1}$. -/
theorem lambertWStrip_zero_ofReal {c : ℝ} (hc : -Real.exp (-1) ≤ c) :
    lambertWStrip 0 (c : ℂ) (Real.lambertW c : ℂ) := by
  rw [lambertWStrip_zero_iff]
  refine ⟨?_, Or.inr (Or.inl ⟨rfl, Real.lambertW_ge_neg_one hc⟩)⟩
  rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (Real.lambertW_mul_exp hc)

/-- `Real.lambertWNeg c` lies in `lambertWStrip (-1) (c : ℂ)` for $-e^{-1} < c < 0$. -/
theorem lambertWStrip_neg_one_ofReal {c : ℝ} (hc₁ : -Real.exp (-1) < c) (hc₂ : c < 0) :
    lambertWStrip (-1) (c : ℂ) (Real.lambertWNeg c : ℂ) := by
  rw [lambertWStrip_neg_one_iff]
  refine ⟨?_, Or.inl ⟨rfl, Real.lambertWNeg_lt_neg_one hc₁ hc₂⟩⟩
  rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (Real.lambertWNeg_mul_exp hc₁.le hc₂)

private noncomputable def lambertRadius (θ y : ℝ) : ℝ :=
  (-y / Real.sin (y - θ)) * Real.exp (-y * Real.cos (y - θ) / Real.sin (y - θ))

private lemma hasDerivAt_lambertRadius {θ y : ℝ} (hs : Real.sin (y - θ) ≠ 0) :
    HasDerivAt (lambertRadius θ)
      (Real.exp (-y * Real.cos (y - θ) / Real.sin (y - θ)) *
        (-((y - Real.sin (y - θ) * Real.cos (y - θ)) ^ 2 + Real.sin (y - θ) ^ 4) /
          Real.sin (y - θ) ^ 3)) y := by
  have hu : HasDerivAt (fun t : ℝ ↦ t - θ) 1 y := (hasDerivAt_id y).sub_const θ
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t - θ)) (Real.cos (y - θ)) y := by
    simpa using hu.sin
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - θ)) (-Real.sin (y - θ)) y := by
    simpa using hu.cos
  set s := Real.sin (y - θ); set c := Real.cos (y - θ); set e := Real.exp (-y * c / s)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (y - θ)
  have hnum : (y * c - s) * s - y * (y - s * c) = -((y - s * c) ^ 2 + s ^ 4) := by
    linear_combination s ^ 2 * hsc
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) y := (hasDerivAt_id y).neg
  have h1 : HasDerivAt (fun t : ℝ ↦ -t / Real.sin (t - θ)) ((y * c - s) / s ^ 2) y :=
    (hneg.div hsin hs).congr_deriv (by dsimp only [s, c]; ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * Real.cos (t - θ) / Real.sin (t - θ)))
      (e * ((y - s * c) / s ^ 2)) y :=
    (((hneg.mul hcos).div hsin hs).congr_deriv
      (by congr 1; dsimp only [Pi.mul_apply, s, c] at hsc ⊢; linear_combination y * hsc)).exp
  refine (h1.mul h2).congr_deriv ?_
  calc (y * c - s) / s ^ 2 * e + -y / s * (e * ((y - s * c) / s ^ 2))
      = e * (((y * c - s) * s - y * (y - s * c)) / s ^ 3) := by field_simp [hs]; ring
    _ = e * (-((y - s * c) ^ 2 + s ^ 4) / s ^ 3) := by rw [hnum]

private lemma lambert_polar_eqs {z w : ℂ} (hw : w * Complex.exp w = z) :
    Real.exp w.re *
        (w.re * Real.cos (w.im - Complex.arg z) - w.im * Real.sin (w.im - Complex.arg z)) = ‖z‖ ∧
      w.re * Real.sin (w.im - Complex.arg z) + w.im * Real.cos (w.im - Complex.arg z) = 0 ∧
      Real.exp w.re * lambertImSign w = ‖z‖ * Real.sin (Complex.arg z) := by
  set θ := Complex.arg z
  have hz_polar := Complex.norm_mul_exp_arg_mul_I z
  have hrot : w * Complex.exp (w - (θ : ℂ) * Complex.I) = (‖z‖ : ℂ) := by
    calc w * Complex.exp (w - (θ : ℂ) * Complex.I)
        = (w * Complex.exp w) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
            rw [sub_eq_add_neg, Complex.exp_add, mul_assoc]
      _ = ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((θ : ℂ) * Complex.I)) := by rw [hw, hz_polar]
      _ = (‖z‖ : ℂ) := by rw [mul_assoc, ← Complex.exp_add]; simp
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg Complex.re hrot
    simp only [Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, mul_one, add_zero] at h
    linarith
  · have h := congrArg Complex.im hrot
    simp only [Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, mul_one, add_zero] at h
    exact (mul_eq_zero.mp (show Real.exp w.re * (w.re * Real.sin (w.im - θ) +
      w.im * Real.cos (w.im - θ)) = 0 by linarith)).resolve_left (Real.exp_pos w.re).ne'
  · have h := congrArg Complex.im hz_polar
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
      Complex.exp_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, mul_one, add_zero, Real.exp_zero, one_mul] at h
    rw [← mul_exp_im_eq, hw]; linarith

private lemma lambert_nonzero_im_formulas {z w : ℂ} (hw : w * Complex.exp w = z) (hz : z ≠ 0)
    (hy : w.im ≠ 0) :
    Real.sin (w.im - Complex.arg z) ≠ 0 ∧
      w.re = -w.im * Real.cos (w.im - Complex.arg z) / Real.sin (w.im - Complex.arg z) ∧
      0 < -w.im / Real.sin (w.im - Complex.arg z) ∧
      lambertRadius (Complex.arg z) w.im = ‖z‖ := by
  obtain ⟨hre, him, _⟩ := lambert_polar_eqs hw
  set u := w.im - Complex.arg z
  have hs : Real.sin u ≠ 0 := by
    intro hs0
    have hc0 : Real.cos u = 0 := by
      rw [hs0, mul_zero, zero_add] at him; exact (mul_eq_zero.mp him).resolve_left hy
    have h1 := Real.sin_sq_add_cos_sq u; rw [hs0, hc0] at h1; norm_num at h1
  have hx : w.re = -w.im * Real.cos u / Real.sin u := eq_div_of_mul_eq hs (by linarith)
  have hprod : Real.exp w.re * (-w.im / Real.sin u) = ‖z‖ := by
    rw [← hre]; congr 1
    calc -w.im / Real.sin u
        = -w.im * (Real.sin u ^ 2 + Real.cos u ^ 2) / Real.sin u := by
            rw [Real.sin_sq_add_cos_sq u, mul_one]
      _ = (-w.im * Real.cos u / Real.sin u) * Real.cos u - w.im * Real.sin u := by
            field_simp [hs]; ring
      _ = w.re * Real.cos u - w.im * Real.sin u := by rw [← hx]
  have hpos : 0 < -w.im / Real.sin u :=
    pos_of_mul_pos_right (hprod.symm ▸ norm_pos_iff.mpr hz) (Real.exp_pos w.re).le
  exact ⟨hs, hx, hpos, by rw [lambertRadius, ← hx, mul_comm, hprod]⟩

private lemma lambert_eq_of_mem_Ioo_pos {z w₁ w₂ : ℂ} {a b : ℝ} (h₁ : w₁ * Complex.exp w₁ = z)
    (h₂ : w₂ * Complex.exp w₂ = z) (hz : z ≠ 0)
    (hI : ∀ y ∈ Ioo a b, 0 < y ∧ Real.sin (y - Complex.arg z) < 0)
    (hm₁ : w₁.im ∈ Ioo a b) (hm₂ : w₂.im ∈ Ioo a b) : w₁ = w₂ := by
  have hd : ∀ y ∈ Ioo a b, HasDerivAt (lambertRadius (Complex.arg z)) _ y := fun y hy ↦
    hasDerivAt_lambertRadius (hI y hy).2.ne
  have hmono : StrictMonoOn (lambertRadius (Complex.arg z)) (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) fun y hy ↦ by
        rw [interior_Ioo] at hy; rw [(hd y hy).deriv]
        have hs := (hI y hy).2
        have hs4 : 0 < Real.sin (y - Complex.arg z) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_pos_of_pos (sq_pos_of_neg hs)
        have hs3 : Real.sin (y - Complex.arg z) ^ 3 < 0 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
          exact mul_neg_of_pos_of_neg (sq_pos_of_neg hs) hs
        exact mul_pos (Real.exp_pos _)
          (div_pos_of_neg_of_neg (neg_lt_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hs4)) hs3)
  obtain ⟨_, hx₁, _, hr₁⟩ := lambert_nonzero_im_formulas h₁ hz (hI _ hm₁).1.ne'
  obtain ⟨_, hx₂, _, hr₂⟩ := lambert_nonzero_im_formulas h₂ hz (hI _ hm₂).1.ne'
  have hy : w₁.im = w₂.im := hmono.injOn hm₁ hm₂ (hr₁.trans hr₂.symm)
  exact Complex.ext (by rw [hx₁, hx₂, hy]) hy

private lemma lambert_eq_of_mem_Ioo_neg {z w₁ w₂ : ℂ} {a b : ℝ} (h₁ : w₁ * Complex.exp w₁ = z)
    (h₂ : w₂ * Complex.exp w₂ = z) (hz : z ≠ 0)
    (hI : ∀ y ∈ Ioo a b, y < 0 ∧ 0 < Real.sin (y - Complex.arg z))
    (hm₁ : w₁.im ∈ Ioo a b) (hm₂ : w₂.im ∈ Ioo a b) : w₁ = w₂ := by
  have hd : ∀ y ∈ Ioo a b, HasDerivAt (lambertRadius (Complex.arg z)) _ y := fun y hy ↦
    hasDerivAt_lambertRadius (hI y hy).2.ne'
  have hanti : StrictAntiOn (lambertRadius (Complex.arg z)) (Ioo a b) :=
    strictAntiOn_of_deriv_neg (convex_Ioo a b)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) fun y hy ↦ by
        rw [interior_Ioo] at hy; rw [(hd y hy).deriv]
        have hs := (hI y hy).2
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos
          (neg_lt_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hs 4))) (pow_pos hs 3))
  obtain ⟨_, hx₁, _, hr₁⟩ := lambert_nonzero_im_formulas h₁ hz (hI _ hm₁).1.ne
  obtain ⟨_, hx₂, _, hr₂⟩ := lambert_nonzero_im_formulas h₂ hz (hI _ hm₂).1.ne
  have hy : w₁.im = w₂.im := hanti.injOn hm₁ hm₂ (hr₁.trans hr₂.symm)
  exact Complex.ext (by rw [hx₁, hx₂, hy]) hy

private lemma ofReal_mul_exp_eq_of_im_zero {z w : ℂ} (hw : w * Complex.exp w = z)
    (hy : w.im = 0) : ((w.re * Real.exp w.re : ℝ) : ℂ) = z := by
  have hweq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hy)
  rw [Complex.ofReal_mul, Complex.ofReal_exp, ← hweq, hw]

private lemma not_real_neg_and_complex_small_im {z w₁ w₂ : ℂ} (h₁ : w₁ * Complex.exp w₁ = z)
    (h₂ : w₂ * Complex.exp w₂ = z) (hz : z ≠ 0) (hy₁ : w₁.im = 0) (hx₁ : w₁.re < 0)
    (hy₂ : w₂.im ≠ 0) (habs₂ : |w₂.im| < Real.pi) : False := by
  have hz_eq := (ofReal_mul_exp_eq_of_im_zero h₁ hy₁).symm
  have harg : Complex.arg z = Real.pi := by
    rw [hz_eq, Complex.arg_eq_pi_iff]
    exact ⟨by rw [Complex.ofReal_re]; exact mul_neg_of_neg_of_pos hx₁ (Real.exp_pos w₁.re),
      by simp⟩
  have hle : ‖z‖ ≤ Real.exp (-1) := by
    rw [hz_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (mul_neg_of_neg_of_pos hx₁ (Real.exp_pos w₁.re))]
    linarith [Real.neg_exp_neg_one_le_mul_exp w₁.re]
  obtain ⟨_, _, _, hrad⟩ := lambert_nonzero_im_formulas h₂ hz hy₂
  rw [harg, lambertRadius] at hrad
  set t := |w₂.im|
  have ht0 : 0 < t := abs_pos.mpr hy₂
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 habs₂
  have hrat : -w₂.im / Real.sin (w₂.im - Real.pi) = t / Real.sin t := by
    rw [Real.sin_sub_pi, div_neg, neg_div, neg_neg]
    rcases lt_or_gt_of_ne hy₂ with hlt | hgt
    · rw [show t = -w₂.im from abs_of_neg hlt, Real.sin_neg, div_neg, neg_div, neg_neg]
    · rw [show t = w₂.im from abs_of_pos hgt]
  have hcot : -w₂.im * Real.cos (w₂.im - Real.pi) / Real.sin (w₂.im - Real.pi) =
      -(t * Real.cos t / Real.sin t) := by
    rw [Real.cos_sub_pi, Real.sin_sub_pi]
    rcases lt_or_gt_of_ne hy₂ with hlt | hgt
    · rw [show t = -w₂.im from abs_of_neg hlt, Real.cos_neg, Real.sin_neg]; ring
    · rw [show t = w₂.im from abs_of_pos hgt]; ring
  have hsub_pos : 0 < Real.sin t - t * Real.cos t := by
    have hd : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (x * Real.sin x) x :=
      fun x ↦ ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)))
        |>.congr_deriv (by dsimp; ring)
    have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hd x).deriv]
        exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
    simpa using hm ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0.le, habs₂.le⟩ ht0
  have hnorm : ‖z‖ = (t / Real.sin t) * Real.exp (-(t * Real.cos t / Real.sin t)) := by
    rw [← hrad, hrat, hcot]
  have h1 : 1 < t / Real.sin t := (one_lt_div hsin_pos).mpr (Real.sin_lt ht0)
  have hcot_lt : t * Real.cos t / Real.sin t < 1 := (div_lt_one hsin_pos).mpr (by linarith)
  have h2 : Real.exp (-1) < Real.exp (-(t * Real.cos t / Real.sin t)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hlt : Real.exp (-1) < ‖z‖ := by
    rw [hnorm]; exact (one_mul _).symm.trans_lt
      (mul_lt_mul'' h1 h2 zero_le_one (Real.exp_pos (-1)).le)
  linarith

private lemma arg_neg_of_lambertImSign_neg {z w : ℂ} (hw : w * Complex.exp w = z)
    (hs : lambertImSign w < 0) : Complex.arg z < 0 := by
  obtain ⟨_, _, hsign⟩ := lambert_polar_eqs hw
  by_contra hge; push Not at hge
  have h1 := mul_neg_of_pos_of_neg (Real.exp_pos w.re) hs
  have h2 := mul_nonneg (norm_nonneg z)
    (Real.sin_nonneg_of_nonneg_of_le_pi hge (Complex.arg_le_pi z))
  linarith

private lemma arg_nonneg_of_lambertImSign_nonneg {z w : ℂ} (hw : w * Complex.exp w = z)
    (hz : z ≠ 0) (hs : 0 ≤ lambertImSign w) : 0 ≤ Complex.arg z := by
  obtain ⟨_, _, hsign⟩ := lambert_polar_eqs hw
  by_contra hlt; push Not at hlt
  have h1 := mul_nonneg (Real.exp_pos w.re).le hs
  have h2 := mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz)
    (Real.sin_neg_of_neg_of_neg_pi_lt hlt (Complex.neg_pi_lt_arg z))
  linarith

private lemma lambertWStrip_pos_im_mem_Ioo {m : ℤ} (hm : 0 < m) {z w : ℂ}
    (hw : lambertWStrip m z w) (hz : z ≠ 0) :
    w.im ∈ Ioo ((2 * (m : ℝ) - 1) * Real.pi + Complex.arg z)
      ((2 * (m : ℝ)) * Real.pi + Complex.arg z) := by
  have hpi := Real.pi_pos; have hmp := pi_le_int_mul_pi hm
  have hband := hw.2; simp only [bandCond, hm.ne', hm, ↓reduceIte] at hband
  have hy_pos : 0 < w.im := by rcases hband with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> linarith
  obtain ⟨_, _, hpos, _⟩ := lambert_nonzero_im_formulas hw.1 hz hy_pos.ne'
  set θ := Complex.arg z; set v := w.im - θ - (2 * (m : ℝ)) * Real.pi
  have harg_lo := Complex.neg_pi_lt_arg z; have harg_hi := Complex.arg_le_pi z
  have hv_sin : Real.sin v < 0 := by
    rw [show v = w.im - θ - (m : ℤ) * (2 * Real.pi) by simp [v]; ring, Real.sin_sub_int_mul_two_pi]
    by_contra hge; push Not at hge
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : -w.im ≤ 0) hge]
  have hv_lo : -2 * Real.pi ≤ v := by
    rcases hband with ⟨_, _, hs⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
    · have := arg_neg_of_lambertImSign_neg hw.1 hs; simp only [v]; linarith
    all_goals simp only [v]; linarith
  have hv_hi : v < Real.pi := by
    rcases hband with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, hs⟩
    · simp only [v]; linarith
    · simp only [v]; linarith
    · have := arg_nonneg_of_lambertImSign_nonneg hw.1 hz hs; simp only [v]; linarith
  have hv_gt : -Real.pi < v := by
    by_contra hle; push Not at hle
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ v + 2 * Real.pi) (by linarith)
    rw [Real.sin_add_two_pi] at hnn; linarith
  have hv_lt : v < 0 := by
    by_contra hge; push Not at hge; linarith [Real.sin_nonneg_of_nonneg_of_le_pi hge hv_hi.le]
  exact ⟨by simp only [v] at hv_gt; linarith, by simp only [v] at hv_lt; linarith⟩

private lemma lambertWStrip_neg_im_mem_Ioo {m : ℤ} (hm : m < 0) {z w : ℂ}
    (hw : lambertWStrip m z w) (hz : z ≠ 0) (hy : w.im ≠ 0) :
    w.im ∈ Ioo ((2 * (m : ℝ)) * Real.pi + Complex.arg z)
      ((2 * (m : ℝ) + 1) * Real.pi + Complex.arg z) := by
  have hpi := Real.pi_pos; have hmp := int_mul_pi_le_neg_pi hm
  have hband := hw.2; simp only [bandCond, hm.ne, show ¬ (0 < m) by omega, ↓reduceIte] at hband
  have hy_neg : w.im < 0 := by
    rcases hband with ⟨_, hy0, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
    · exact (hy hy0).elim
    all_goals linarith
  obtain ⟨_, _, hpos, _⟩ := lambert_nonzero_im_formulas hw.1 hz hy
  set θ := Complex.arg z; set v := w.im - θ - (2 * (m : ℝ)) * Real.pi
  have harg_lo := Complex.neg_pi_lt_arg z; have harg_hi := Complex.arg_le_pi z
  have hv_sin : 0 < Real.sin v := by
    rw [show v = w.im - θ - (m : ℤ) * (2 * Real.pi) by simp [v]; ring, Real.sin_sub_int_mul_two_pi]
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ -w.im) hle]
  have hv_lo : -Real.pi ≤ v := by
    rcases hband with ⟨_, hy0, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, hs⟩
    · exact (hy hy0).elim
    · simp only [v]; linarith
    · simp only [v]; linarith
    · have := arg_neg_of_lambertImSign_neg hw.1 hs; simp only [v]; linarith
  have hv_hi : v < 2 * Real.pi := by
    rcases hband with ⟨_, hy0, _⟩ | ⟨_, _, hs⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
    · exact (hy hy0).elim
    · have := arg_nonneg_of_lambertImSign_nonneg hw.1 hz hs; simp only [v]; linarith
    all_goals simp only [v]; linarith
  have hv_gt : 0 < v := by
    by_contra hle; push Not at hle; linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hv_lo]
  have hv_lt : v < Real.pi := by
    by_contra hge; push Not at hge
    have hnp := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : v - 2 * Real.pi ≤ 0)
      (by linarith)
    rw [Real.sin_sub_two_pi] at hnp; linarith
  exact ⟨by simp only [v] at hv_gt; linarith, by simp only [v] at hv_lt; linarith⟩

private lemma lambertWStrip_unique_neg {m : ℤ} (hm : m < 0) {z w₁ w₂ : ℂ} (hz : z ≠ 0)
    (h₁ : lambertWStrip m z w₁) (h₂ : lambertWStrip m z w₂) : w₁ = w₂ := by
  have hreal_info : ∀ {w : ℂ}, lambertWStrip m z w → w.im = 0 → m = -1 ∧ w.re < -1 := fun hw hy ↦
    (bandCond_zero_im_eq hy hw.2).resolve_left (by omega)
  have hmix : ∀ {u v : ℂ}, lambertWStrip m z u → lambertWStrip m z v →
      u.im = 0 → v.im ≠ 0 → False := fun {u v} hu hv huy hvy ↦ by
    obtain ⟨rfl, hux⟩ := hreal_info hu huy
    have hmem := lambertWStrip_neg_im_mem_Ioo hm hv hz hvy
    have harg : Complex.arg z = Real.pi := by
      rw [← ofReal_mul_exp_eq_of_im_zero hu.1 huy, Complex.arg_eq_pi_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _),
        by simp⟩
    rw [harg] at hmem
    exact not_real_neg_and_complex_small_im hu.1 hv.1 hz huy (by linarith) hvy
      (abs_lt.mpr ⟨by norm_num at hmem; linarith [hmem.1], by norm_num at hmem; linarith [hmem.2]⟩)
  by_cases hy1 : w₁.im = 0
  · by_cases hy2 : w₂.im = 0
    · obtain ⟨_, hx1⟩ := hreal_info h₁ hy1; obtain ⟨_, hx2⟩ := hreal_info h₂ hy2
      have hre : w₁.re * Real.exp w₁.re = w₂.re * Real.exp w₂.re :=
        Complex.ofReal_injective ((ofReal_mul_exp_eq_of_im_zero h₁.1 hy1).trans
          (ofReal_mul_exp_eq_of_im_zero h₂.1 hy2).symm)
      exact Complex.ext (by
        rw [← Real.lambertWNeg_mul_exp_self hx1.le, hre, Real.lambertWNeg_mul_exp_self hx2.le])
        (hy1.trans hy2.symm)
    · exact (hmix h₁ h₂ hy1 hy2).elim
  · by_cases hy2 : w₂.im = 0
    · exact (hmix h₂ h₁ hy2 hy1).elim
    · have hmp := int_mul_pi_le_neg_pi hm
      refine lambert_eq_of_mem_Ioo_neg h₁.1 h₂.1 hz (fun y hy ↦ ?_)
        (lambertWStrip_neg_im_mem_Ioo hm h₁ hz hy1) (lambertWStrip_neg_im_mem_Ioo hm h₂ hz hy2)
      refine ⟨by linarith [hy.2, Complex.arg_le_pi z], ?_⟩
      rw [← Real.sin_sub_int_mul_two_pi (y - Complex.arg z) m]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])

private lemma lambertWStrip_unique_zero {z w₁ w₂ : ℂ} (hz : z ≠ 0)
    (h₁ : lambertWStrip 0 z w₁) (h₂ : lambertWStrip 0 z w₂) : w₁ = w₂ := by
  set θ := Complex.arg z
  have harg_lo : -Real.pi < θ := Complex.neg_pi_lt_arg z
  have harg_hi : θ ≤ Real.pi := Complex.arg_le_pi z
  have hreal_eq : ∀ (hy1 : w₁.im = 0) (hy2 : w₂.im = 0), w₁ = w₂ := fun hy1 hy2 ↦ by
    have hx1 := (bandCond_zero_im_eq hy1 h₁.2).resolve_right (by omega) |>.2
    have hx2 := (bandCond_zero_im_eq hy2 h₂.2).resolve_right (by omega) |>.2
    have hre : w₁.re * Real.exp w₁.re = w₂.re * Real.exp w₂.re :=
      Complex.ofReal_injective ((ofReal_mul_exp_eq_of_im_zero h₁.1 hy1).trans
        (ofReal_mul_exp_eq_of_im_zero h₂.1 hy2).symm)
    exact Complex.ext (by
      rw [← Real.lambertW_mul_exp_self hx1, hre, Real.lambertW_mul_exp_self hx2])
      (hy1.trans hy2.symm)
  rcases lt_trichotomy θ 0 with hθ_neg | hθ_zero | hθ_pos
  · have hmem : ∀ {w : ℂ}, lambertWStrip 0 z w → w.im ∈ Ioo θ 0 := fun {w} hw ↦ by
      have hb := hw.2; simp only [bandCond, ↓reduceIte] at hb
      obtain ⟨_, _, hsign⟩ := lambert_polar_eqs hw.1
      have hs_neg : lambertImSign w < 0 := by
        by_contra hge; push Not at hge
        have h1 := mul_nonneg (Real.exp_pos w.re).le hge
        have h2 := mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz)
          (Real.sin_neg_of_neg_of_neg_pi_lt hθ_neg harg_lo)
        linarith
      rcases hb with ⟨_, _, _⟩ | ⟨hy0, _⟩ | ⟨_, hhi, _⟩
      · linarith
      · simp [lambertImSign, hy0] at hs_neg
      · obtain ⟨_, _, hpos, _⟩ := lambert_nonzero_im_formulas hw.1 hz hhi.ne
        refine ⟨?_, hhi⟩; by_contra hle; push Not at hle
        have hnp := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : w.im - θ ≤
          0) (by linarith)
        linarith [div_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ -w.im) hnp]
    exact lambert_eq_of_mem_Ioo_neg h₁.1 h₂.1 hz
      (fun y hy ↦ ⟨hy.2, Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])⟩)
      (hmem h₁) (hmem h₂)
  · have hy0 : ∀ {w : ℂ}, lambertWStrip 0 z w → w.im = 0 := fun {w} hw ↦ by
      have hb := hw.2; simp only [bandCond, ↓reduceIte] at hb
      obtain ⟨_, _, hsign⟩ := lambert_polar_eqs hw.1
      have hs0 : lambertImSign w = 0 := by
        rw [show Complex.arg z = 0 from hθ_zero, Real.sin_zero, mul_zero] at hsign
        exact (mul_eq_zero.mp hsign).resolve_left (Real.exp_pos w.re).ne'
      rcases hb with ⟨hlo, hhi, _⟩ | ⟨hy, _⟩ | ⟨_, _, _⟩
      · obtain ⟨_, _, hpos, _⟩ := lambert_nonzero_im_formulas hw.1 hz hlo.ne'
        rw [show Complex.arg z = 0 from hθ_zero, sub_zero] at hpos
        linarith [div_neg_of_neg_of_pos (by linarith : -w.im < 0)
          (Real.sin_pos_of_pos_of_lt_pi hlo hhi)]
      · exact hy
      · linarith
    exact hreal_eq (hy0 h₁) (hy0 h₂)
  · rcases eq_or_lt_of_le harg_hi with hθ_pi | hθ_lt_pi
    · have hmix : ∀ {u v : ℂ}, lambertWStrip 0 z u → lambertWStrip 0 z v →
          u.im = 0 → v.im ≠ 0 → False := fun {u v} hu hv huy hvy ↦ by
        have hre_neg := (Complex.arg_eq_pi_iff.mp hθ_pi).1
        rw [← ofReal_mul_exp_eq_of_im_zero hu.1 huy, Complex.ofReal_re] at hre_neg
        have hux : u.re < 0 := by
          by_contra hge; push Not at hge; linarith [mul_nonneg hge (Real.exp_pos u.re).le]
        have hb := hv.2; simp only [bandCond, ↓reduceIte] at hb
        have habs : |v.im| < Real.pi := by
          rcases hb with ⟨_, hhi, _⟩ | ⟨hy0, _⟩ | ⟨hlo, _, _⟩
          · exact abs_lt.mpr ⟨by linarith, hhi⟩
          · exact (hvy hy0).elim
          · exact abs_lt.mpr ⟨hlo, by linarith⟩
        exact not_real_neg_and_complex_small_im hu.1 hv.1 hz huy hux hvy habs
      by_cases hy1 : w₁.im = 0
      · by_cases hy2 : w₂.im = 0
        · exact hreal_eq hy1 hy2
        · exact (hmix h₁ h₂ hy1 hy2).elim
      · by_cases hy2 : w₂.im = 0
        · exact (hmix h₂ h₁ hy2 hy1).elim
        · have hmem : ∀ {w : ℂ}, lambertWStrip 0 z w → w.im ≠ 0 → w.im ∈ Ioo 0 Real.pi :=
            fun {w} hw hy ↦ by
              have hb := hw.2; simp only [bandCond, ↓reduceIte] at hb
              obtain ⟨_, _, hsign⟩ := lambert_polar_eqs hw.1
              have hs0 : lambertImSign w = 0 := by
                rw [show Complex.arg z = Real.pi from hθ_pi, Real.sin_pi, mul_zero] at hsign
                exact (mul_eq_zero.mp hsign).resolve_left (Real.exp_pos w.re).ne'
              rcases hb with ⟨hlo, hhi, _⟩ | ⟨hy0, _⟩ | ⟨_, _, _⟩
              · exact ⟨hlo, hhi⟩
              · exact (hy hy0).elim
              · linarith
          exact lambert_eq_of_mem_Ioo_pos h₁.1 h₂.1 hz
            (fun y hy ↦ ⟨hy.1, by rw [show Complex.arg z = Real.pi from hθ_pi, Real.sin_sub_pi]
                                  exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)⟩)
            (hmem h₁ hy1) (hmem h₂ hy2)
    · have hmem : ∀ {w : ℂ}, lambertWStrip 0 z w → w.im ∈ Ioo 0 θ := fun {w} hw ↦ by
        have hb := hw.2; simp only [bandCond, ↓reduceIte] at hb
        obtain ⟨_, _, hsign⟩ := lambert_polar_eqs hw.1
        have hs_pos : 0 < lambertImSign w := pos_of_mul_pos_right
          (hsign.symm ▸ mul_pos (norm_pos_iff.mpr hz)
            (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)) (Real.exp_pos w.re).le
        rcases hb with ⟨hlo, _, _⟩ | ⟨hy0, _⟩ | ⟨_, _, _⟩
        · obtain ⟨_, _, hpos, _⟩ := lambert_nonzero_im_formulas hw.1 hz hlo.ne'
          refine ⟨hlo, ?_⟩; by_contra hge; push Not at hge
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ w.im - θ) (by linarith)
          linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : -w.im ≤ 0) hnn]
        · simp [lambertImSign, hy0] at hs_pos
        · linarith
      exact lambert_eq_of_mem_Ioo_pos h₁.1 h₂.1 hz
        (fun y hy ↦ ⟨hy.1, Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hy.2])
          (by linarith [hy.1])⟩) (hmem h₁) (hmem h₂)

/-- Each quadratrix-bounded Lambert $W_m$ branch is single-valued: for fixed $m \in \mathbb{Z}$
and $z \in \mathbb{C}$, at most one $w \in \mathbb{C}$ satisfies `lambertWStrip m z w`. -/
theorem lambertWStrip_unique {m : ℤ} {z w₁ w₂ : ℂ}
    (h₁ : lambertWStrip m z w₁) (h₂ : lambertWStrip m z w₂) : w₁ = w₂ := by
  by_cases hz : z = 0
  · subst hz
    exact ((Complex.mul_exp_eq_zero_iff w₁).mp h₁.1).trans
      ((Complex.mul_exp_eq_zero_iff w₂).mp h₂.1).symm
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · exact lambertWStrip_unique_neg hm_neg hz h₁ h₂
  · exact lambertWStrip_unique_zero hz h₁ h₂
  · have hmp := pi_le_int_mul_pi hm_pos
    refine lambert_eq_of_mem_Ioo_pos h₁.1 h₂.1 hz (fun y hy ↦ ?_)
      (lambertWStrip_pos_im_mem_Ioo hm_pos h₁ hz) (lambertWStrip_pos_im_mem_Ioo hm_pos h₂ hz)
    refine ⟨by linarith [hy.1, Complex.neg_pi_lt_arg z], ?_⟩
    rw [← Real.sin_sub_int_mul_two_pi (y - Complex.arg z) m]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hy.2]) (by linarith [hy.1])

end Papers.arxiv_2606_20685

end
