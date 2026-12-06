/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Rodrigo Hernández,
   "Harmonic mappings, univalence criteria and a theorem of Lehtinen", arXiv:2604.00269,
   https://arxiv.org/abs/2604.00269, DOI: https://doi.org/10.1007/s41478-026-01157-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HyperbolicDomain.Density
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.Complex.SchwarzianZero
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hyperbolic Density Near Punctures and Rational Schwarzian Structure

This module establishes hyperbolic density upper bounds near isolated punctures, exterior balls,
and interior discs on finitely punctured planes `ℂ \ S`, shows that any locally univalent
holomorphic function on `ℂ \ S` (`2 ≤ S.card`) with finite Schwarzian norm has a rational
Schwarzian derivative with simple poles at `S` satisfying `∑ a q = 0` and `∑ q * a q = 0`, and
deduces the exact inner radius evaluation `Complex.innerRadius ({(0 : ℂ), 1}ᶜ : Set ℂ) = ⊤`.

## Main declarations

* `Papers.arxiv_2604_00269.hyperbolicDensity_le_of_puncturedBall_subset`: upper bound on the
  hyperbolic density near an isolated puncture.
* `Papers.arxiv_2604_00269.hyperbolicDensity_le_of_ball_subset`: upper bound on the hyperbolic
  density at the center of an inscribed disc.
* `Papers.arxiv_2604_00269.schwarzian_eq_sum_div_sub_of_norm_le`: simple-pole partial fraction
  representation of `TauCeti.schwarzian f` on `ℂ \ S` when `schwarzianNorm f (S : Set ℂ)ᶜ ≤ c`.
* `Papers.arxiv_2604_00269.innerRadius_compl_zero_one_eq_top`: exact evaluation
  `Complex.innerRadius ({(0 : ℂ), 1}ᶜ : Set ℂ) = ⊤`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Hyperbolic density upper bounds near punctures and infinity -/

section DensityBounds

private lemma re_one_add_div_one_sub {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hnorm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hnorm)
  rw [Complex.div_re, ← add_div]
  have hre : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re,
      Complex.sub_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hre]
  have hden : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w
  have hnum : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  positivity

private lemma hasDerivAt_neg_one_add_div_one_sub {w : ℂ} (hw : 1 - w ≠ 0) :
    HasDerivAt (fun ζ : ℂ ↦ -(1 + ζ) / (1 - ζ)) (-2 / (1 - w) ^ 2) w := by
  have h1 : HasDerivAt (fun ζ : ℂ ↦ -(1 + ζ)) (-1) w :=
    ((hasDerivAt_id' w).const_add 1).neg
  have h2 : HasDerivAt (fun ζ : ℂ ↦ 1 - ζ) (-1) w := by
    simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_id' w)
  convert h1.div h2 hw using 1
  field_simp [hw]
  ring

private lemma hasDerivAt_one_add_div_one_sub {w : ℂ} (hw : 1 - w ≠ 0) :
    HasDerivAt (fun ζ : ℂ ↦ (1 + ζ) / (1 - ζ)) (2 / (1 - w) ^ 2) w := by
  have h := (hasDerivAt_neg_one_add_div_one_sub hw).neg
  convert h using 1
  · ext ζ; dsimp; ring
  · ring

/-- Upper bound on the hyperbolic density in a punctured disc `ball p r \ {p} ⊆ Ω`. -/
lemma hyperbolicDensity_le_of_puncturedBall_subset {Ω : Set ℂ}
    (hΩ : Complex.IsHyperbolicDomain Ω) {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball p r \ {p} ⊆ Ω) {z : ℂ} (hz : z ∈ ball p r \ {p}) :
    Complex.hyperbolicDensity Ω z ≤ (2 * ‖z - p‖ * Real.log (r / ‖z - p‖))⁻¹ := by
  have hzp_ne : z - p ≠ 0 := sub_ne_zero.mpr hz.2
  have hnorm_pos : 0 < ‖z - p‖ := norm_pos_iff.mpr hzp_ne
  have hnorm_lt : ‖z - p‖ < r := mem_ball_iff_norm.mp hz.1
  have hratio_gt : 1 < r / ‖z - p‖ := (one_lt_div hnorm_pos).mpr hnorm_lt
  let t : ℝ := Real.log (r / ‖z - p‖)
  have ht_pos : 0 < t := Real.log_pos hratio_gt
  let u : ℂ := (z - p) / (‖z - p‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  let φ : ℂ → ℂ := fun w ↦ p + (r : ℂ) * u * Complex.exp (-(1 + w) / (1 - w))
  have hmaps : MapsTo φ (ball (0 : ℂ) 1) Ω := fun w hw ↦ by
    refine hsub ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm]
      dsimp [φ]
      rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        hu_norm, mul_one, Complex.norm_exp]
      have hre : (-(1 + w) / (1 - w)).re < 0 := by
        rw [neg_div, Complex.neg_re]
        exact neg_lt_zero.mpr (re_one_add_div_one_sub hw)
      exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr hre)
    · dsimp [φ]
      intro heq
      have hmul : (r : ℂ) * u * Complex.exp (-(1 + w) / (1 - w)) = 0 := add_eq_left.mp heq
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
      exact (mul_ne_zero (mul_ne_zero hr0 hu0) (Complex.exp_ne_zero _)) hmul
  have hdiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := fun w hw ↦ by
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hnorm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      subst h; simp at hnorm
    have hd : HasDerivAt φ
        ((r : ℂ) * u * (Complex.exp (-(1 + w) / (1 - w)) * (-2 / (1 - w) ^ 2))) w :=
      (((hasDerivAt_neg_one_add_div_one_sub h1w).cexp).const_mul ((r : ℂ) * u)).const_add p
    exact hd.differentiableAt.differentiableWithinAt
  let w₀r : ℝ := (t - 1) / (t + 1)
  let w₀ : ℂ := (w₀r : ℂ)
  have hw₀_abs : |w₀r| < 1 := by
    rw [abs_lt]
    constructor <;> dsimp [w₀r] <;> [rw [lt_div_iff₀ (by linarith)]; rw [div_lt_iff₀ (by linarith)]]
      <;> linarith
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hw₀_abs
  have htc : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : t + 1 ≠ 0)
  have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by rw [add_comm]; exact htc
  have h1w₀ : 1 - w₀ = ((2 / (t + 1) : ℝ) : ℂ) := by
    dsimp [w₀, w₀r]; push_cast; field_simp [htc, h1t]; ring
  have h1w₀_ne : 1 - w₀ ≠ 0 := by
    rw [h1w₀, Complex.ofReal_ne_zero]; positivity
  have hquot : -(1 + w₀) / (1 - w₀) = -(t : ℂ) := by
    dsimp [w₀, w₀r]; push_cast; field_simp [htc, h1t]; ring
  have hexp_val : Complex.exp (-(t : ℂ)) = ((‖z - p‖ / r : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
      show Real.exp t = r / ‖z - p‖ from Real.exp_log (div_pos hr hnorm_pos), inv_div]
  have hφ_w₀ : φ w₀ = z := by
    dsimp [φ]
    rw [hquot, hexp_val]
    dsimp [u]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hnc : (‖z - p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    push_cast
    field_simp [hrc, hnc]
    ring
  have hd_φ : deriv φ w₀ = -(z - p) * (2 / (1 - w₀) ^ 2) := by
    have hd : HasDerivAt φ
        ((r : ℂ) * u * (Complex.exp (-(1 + w₀) / (1 - w₀)) * (-2 / (1 - w₀) ^ 2))) w₀ :=
      (((hasDerivAt_neg_one_add_div_one_sub h1w₀_ne).cexp).const_mul ((r : ℂ) * u)).const_add p
    rw [hd.deriv, hquot, hexp_val]
    dsimp [u]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hnc : (‖z - p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    push_cast
    field_simp [hrc, hnc]
  have hnorm_deriv : ‖deriv φ w₀‖ = ‖z - p‖ * (t + 1) ^ 2 / 2 := by
    rw [hd_φ, norm_mul, norm_neg, norm_div, norm_pow, h1w₀, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), show ‖(2 : ℂ)‖ = 2 by norm_num]
    field_simp [show t + 1 ≠ 0 by linarith]
  have hden_ball :
      Complex.hyperbolicDensity (ball (0 : ℂ) 1) w₀ = (t + 1) ^ 2 / (4 * t) := by
    have hw0sq : 1 - w₀r ^ 2 = 4 * t / (t + 1) ^ 2 := by
      dsimp [w₀r]; field_simp [show t + 1 ≠ 0 by linarith]; ring
    rw [Complex.hyperbolicDensity_ball_zero_one hw₀_ball,
      show ‖w₀‖ ^ 2 = w₀r ^ 2 by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs], hw0sq]
    field_simp [show t + 1 ≠ 0 by linarith, ht_pos.ne']
  have hsp := Complex.hyperbolicDensity_le_of_mapsTo Complex.isHyperbolicDomain_ball_zero_one hΩ
    hdiff hmaps hw₀_ball
  rw [hφ_w₀, hnorm_deriv, hden_ball] at hsp
  have hpos_d : 0 < ‖z - p‖ * (t + 1) ^ 2 / 2 := by positivity
  calc Complex.hyperbolicDensity Ω z
      ≤ ((t + 1) ^ 2 / (4 * t)) / (‖z - p‖ * (t + 1) ^ 2 / 2) := (le_div_iff₀ hpos_d).mpr hsp
    _ = (2 * ‖z - p‖ * t)⁻¹ := by
        field_simp [show t + 1 ≠ 0 by linarith, ht_pos.ne', hnorm_pos.ne']
        norm_num

private lemma hyperbolicDensity_le_of_exteriorBall_subset {Ω : Set ℂ}
    (hΩ : Complex.IsHyperbolicDomain Ω) {R : ℝ} (hR : 0 < R)
    (hsub : {z : ℂ | R < ‖z‖} ⊆ Ω) {z : ℂ} (hz : R < ‖z‖) :
    Complex.hyperbolicDensity Ω z ≤ (2 * ‖z‖ * Real.log (‖z‖ / R))⁻¹ := by
  have hnorm_pos : 0 < ‖z‖ := hR.trans hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hnorm_pos
  have hratio_gt : 1 < ‖z‖ / R := (one_lt_div hR).mpr hz
  let t : ℝ := Real.log (‖z‖ / R)
  have ht_pos : 0 < t := Real.log_pos hratio_gt
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  let φ : ℂ → ℂ := fun w ↦ (R : ℂ) * u * Complex.exp ((1 + w) / (1 - w))
  have hmaps : MapsTo φ (ball (0 : ℂ) 1) Ω := fun w hw ↦ by
    refine hsub ?_
    change R < ‖φ w‖
    dsimp [φ]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, hu_norm, mul_one,
      Complex.norm_exp]
    exact lt_mul_of_one_lt_right hR (Real.one_lt_exp_iff.mpr (re_one_add_div_one_sub hw))
  have hdiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := fun w hw ↦ by
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hnorm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      subst h; simp at hnorm
    have hd : HasDerivAt φ
        ((R : ℂ) * u * (Complex.exp ((1 + w) / (1 - w)) * (2 / (1 - w) ^ 2))) w :=
      ((hasDerivAt_one_add_div_one_sub h1w).cexp).const_mul ((R : ℂ) * u)
    exact hd.differentiableAt.differentiableWithinAt
  let w₀r : ℝ := (t - 1) / (t + 1)
  let w₀ : ℂ := (w₀r : ℂ)
  have hw₀_abs : |w₀r| < 1 := by
    rw [abs_lt]
    constructor <;> dsimp [w₀r] <;> [rw [lt_div_iff₀ (by linarith)]; rw [div_lt_iff₀ (by linarith)]]
      <;> linarith
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hw₀_abs
  have htc : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : t + 1 ≠ 0)
  have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by rw [add_comm]; exact htc
  have h1w₀ : 1 - w₀ = ((2 / (t + 1) : ℝ) : ℂ) := by
    dsimp [w₀, w₀r]; push_cast; field_simp [htc, h1t]; ring
  have h1w₀_ne : 1 - w₀ ≠ 0 := by
    rw [h1w₀, Complex.ofReal_ne_zero]; positivity
  have hquot : (1 + w₀) / (1 - w₀) = (t : ℂ) := by
    dsimp [w₀, w₀r]; push_cast; field_simp [htc, h1t]; ring
  have hexp_val : Complex.exp (t : ℂ) = ((‖z‖ / R : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (div_pos hnorm_pos hR)]
  have hφ_w₀ : φ w₀ = z := by
    dsimp [φ]
    rw [hquot, hexp_val]
    dsimp [u]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hnc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    push_cast
    field_simp [hRc, hnc]
  have hd_φ : deriv φ w₀ = z * (2 / (1 - w₀) ^ 2) := by
    have hd : HasDerivAt φ
        ((R : ℂ) * u * (Complex.exp ((1 + w₀) / (1 - w₀)) * (2 / (1 - w₀) ^ 2))) w₀ :=
      ((hasDerivAt_one_add_div_one_sub h1w₀_ne).cexp).const_mul ((R : ℂ) * u)
    rw [hd.deriv, hquot, hexp_val]
    dsimp [u]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hnc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    push_cast
    field_simp [hRc, hnc]
  have hnorm_deriv : ‖deriv φ w₀‖ = ‖z‖ * (t + 1) ^ 2 / 2 := by
    rw [hd_φ, norm_mul, norm_div, norm_pow, h1w₀, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), show ‖(2 : ℂ)‖ = 2 by norm_num]
    field_simp [show t + 1 ≠ 0 by linarith]
  have hden_ball :
      Complex.hyperbolicDensity (ball (0 : ℂ) 1) w₀ = (t + 1) ^ 2 / (4 * t) := by
    have hw0sq : 1 - w₀r ^ 2 = 4 * t / (t + 1) ^ 2 := by
      dsimp [w₀r]; field_simp [show t + 1 ≠ 0 by linarith]; ring
    rw [Complex.hyperbolicDensity_ball_zero_one hw₀_ball,
      show ‖w₀‖ ^ 2 = w₀r ^ 2 by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs], hw0sq]
    field_simp [show t + 1 ≠ 0 by linarith, ht_pos.ne']
  have hsp := Complex.hyperbolicDensity_le_of_mapsTo Complex.isHyperbolicDomain_ball_zero_one hΩ
    hdiff hmaps hw₀_ball
  rw [hφ_w₀, hnorm_deriv, hden_ball] at hsp
  have hpos_d : 0 < ‖z‖ * (t + 1) ^ 2 / 2 := by positivity
  calc Complex.hyperbolicDensity Ω z
      ≤ ((t + 1) ^ 2 / (4 * t)) / (‖z‖ * (t + 1) ^ 2 / 2) := (le_div_iff₀ hpos_d).mpr hsp
    _ = (2 * ‖z‖ * t)⁻¹ := by
        field_simp [show t + 1 ≠ 0 by linarith, ht_pos.ne', hnorm_pos.ne']
        norm_num

/-- Upper bound on the hyperbolic density at the center of an inscribed disc `ball z₀ r ⊆ Ω`. -/
lemma hyperbolicDensity_le_of_ball_subset {Ω : Set ℂ}
    (hΩ : Complex.IsHyperbolicDomain Ω) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball z₀ r ⊆ Ω) :
    Complex.hyperbolicDensity Ω z₀ ≤ r⁻¹ := by
  let φ : ℂ → ℂ := fun w ↦ z₀ + (r : ℂ) * w
  have hmaps : MapsTo φ (ball (0 : ℂ) 1) Ω := fun w hw ↦ by
    refine hsub ?_
    rw [mem_ball_iff_norm]
    dsimp [φ]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hw)
  have hdiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by dsimp [φ]; fun_prop
  have hd0 : deriv φ 0 = (r : ℂ) := by
    have hd : HasDerivAt φ (r : ℂ) 0 := by
      dsimp [φ]
      convert (hasDerivAt_const (0 : ℂ) z₀).fun_add
        ((hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)) using 1
      ring
    exact hd.deriv
  have hsp := Complex.hyperbolicDensity_le_of_mapsTo Complex.isHyperbolicDomain_ball_zero_one hΩ
    hdiff hmaps (mem_ball_self one_pos)
  simp only [φ, mul_zero, add_zero, hd0, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.hyperbolicDensity_ball_zero_one (mem_ball_self one_pos), norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one] at hsp
  exact (le_div_iff₀ hr).mpr (by simpa using hsp) |>.trans_eq (one_div r)

end DensityBounds

/-! ### Section 2: Rational structure of bounded-norm Schwarzians on `ℂ \ S` -/

section RationalSchwarzian

/-- The complement `(S : Set ℂ)ᶜ` of any finite set `S` with `2 ≤ S.card` is a hyperbolic
domain. -/
lemma isHyperbolicDomain_compl_finset {S : Finset ℂ} (hS : 2 ≤ S.card) :
    Complex.IsHyperbolicDomain (S : Set ℂ)ᶜ := by
  classical
  have h1 : 0 < S.card := by omega
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp h1
  have h2 : 0 < (S.erase p₁).card := by rw [Finset.card_erase_of_mem hp₁]; omega
  obtain ⟨p₂, hp₂_er⟩ := Finset.card_pos.mp h2
  have hp₂ : p₂ ∈ S := (Finset.mem_erase.mp hp₂_er).2
  have hne : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂_er).1.symm
  have hpair : Complex.IsHyperbolicDomain ({p₁, p₂}ᶜ : Set ℂ) :=
    Complex.isHyperbolicDomain_compl_pair hne
  have hconn : IsConnected (({p₁, p₂}ᶜ : Set ℂ) \ ((S \ {p₁, p₂} : Finset ℂ) : Set ℂ)) :=
    Complex.isConnected_sdiff_finset hpair.isOpen hpair.isConnected (S \ {p₁, p₂})
  have hopen : IsOpen (({p₁, p₂}ᶜ : Set ℂ) \ ((S \ {p₁, p₂} : Finset ℂ) : Set ℂ)) :=
    hpair.isOpen.sdiff (S \ {p₁, p₂}).finite_toSet.isClosed
  have heq : (({p₁, p₂}ᶜ : Set ℂ) \ ((S \ {p₁, p₂} : Finset ℂ) : Set ℂ)) = (S : Set ℂ)ᶜ := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    have h1S : z = p₁ → z ∈ S := fun h ↦ h ▸ hp₁
    have h2S : z = p₂ → z ∈ S := fun h ↦ h ▸ hp₂
    tauto
  rw [← heq]
  exact Complex.isHyperbolicDomain_of_omits_two_points hopen hconn hne (by simp) (by simp)

/-- Separation radius `δ > 0` and enclosing radius `R > 0` for a finite puncture set `S` with
`2 ≤ S.card`. -/
lemma exists_sep_radius_finset {S : Finset ℂ} (hS : 2 ≤ S.card) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * δ ≤ ‖p - q‖) ∧
      (∀ p ∈ S, ball p δ \ {p} ⊆ (S : Set ℂ)ᶜ) ∧
      (∀ z : ℂ, R < ‖z‖ → z ∈ (S : Set ℂ)ᶜ) := by
  classical
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let pairs := (S ×ˢ S).filter fun pq ↦ pq.1 ≠ pq.2
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨p₁, hp₁⟩ := hS_ne
    have h2 : 0 < (S.erase p₁).card := by rw [Finset.card_erase_of_mem hp₁]; omega
    obtain ⟨p₂, hp₂_er⟩ := Finset.card_pos.mp h2
    exact ⟨(p₁, p₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp₁, (Finset.mem_erase.mp hp₂_er).2⟩,
        (Finset.mem_erase.mp hp₂_er).1.symm⟩⟩
  let m : ℝ := pairs.inf' hpairs_ne fun pq ↦ ‖pq.1 - pq.2‖
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro pq hpq
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hpq).2)
  let δ : ℝ := m / 2
  let R : ℝ := 1 + S.sup' hS_ne norm
  have hδ_pos : 0 < δ := by positivity
  have hR_pos : 0 < R := by
    have h0 : 0 ≤ S.sup' hS_ne norm := by
      obtain ⟨p, hp⟩ := hS_ne
      exact (norm_nonneg p).trans (Finset.le_sup' norm hp)
    linarith
  refine ⟨δ, R, hδ_pos, hR_pos, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    have hmem : (p, q) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
    have hle : m ≤ ‖p - q‖ := pairs.inf'_le (fun pq ↦ ‖pq.1 - pq.2‖) hmem
    dsimp [δ]; linarith
  · intro p hp z ⟨hz_ball, hz_ne⟩ hzS
    have hq_mem : z ∈ S := hzS
    have hpq : p ≠ z := fun h ↦ hz_ne (by simp [h])
    have hmem : (p, z) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq_mem⟩, hpq⟩
    have hle : m ≤ ‖p - z‖ := pairs.inf'_le (fun pq ↦ ‖pq.1 - pq.2‖) hmem
    have hlt : ‖z - p‖ < m / 2 := mem_ball_iff_norm.mp hz_ball
    rw [norm_sub_rev] at hle
    linarith
  · intro z hz hzS
    have hle : ‖z‖ ≤ S.sup' hS_ne norm := Finset.le_sup' norm hzS
    linarith

/-- Holomorphicity of `TauCeti.schwarzian f` on an open set `Ω` where `f` is holomorphic with
nonvanishing derivative. -/
lemma schwarzian_differentiableOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hdf : ∀ z ∈ Ω, deriv f z ≠ 0) :
    DifferentiableOn ℂ (TauCeti.schwarzian f) Ω := by
  have hfan : AnalyticOnNhd ℂ f Ω := hf.analyticOnNhd hΩ
  have hd1 : DifferentiableOn ℂ (deriv f) Ω := fun z hz ↦
    (hfan z hz).deriv.differentiableAt.differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (iteratedDeriv 2 f) Ω := fun z hz ↦
    (((hfan z hz).deriv).deriv.differentiableAt.congr_of_eventuallyEq
      (by simp [iteratedDeriv_succ])).differentiableWithinAt
  have hd3 : DifferentiableOn ℂ (iteratedDeriv 3 f) Ω := fun z hz ↦
    ((((hfan z hz).deriv).deriv).deriv.differentiableAt.congr_of_eventuallyEq
      (by simp [iteratedDeriv_succ])).differentiableWithinAt
  intro z hz
  have hcongr : TauCeti.schwarzian f =
      fun w ↦ iteratedDeriv 3 f w / deriv f w -
        3 / 2 * (iteratedDeriv 2 f w / deriv f w) ^ 2 := by
    ext w; exact TauCeti.schwarzian_eq_div_sub_sq f w
  rw [hcongr]
  exact ((hd3 z hz).div (hd1 z hz) (hdf z hz)).sub
    (((hd2 z hz).div (hd1 z hz) (hdf z hz)).pow 2 |>.const_mul _)

/-- Pointwise Schwarzian bound `‖TauCeti.schwarzian f z‖ ≤ c * hyperbolicDensity Ω z ^ 2`. -/
lemma norm_schwarzian_le_of_schwarzianNorm_le {Ω : Set ℂ}
    (hΩ : Complex.IsHyperbolicDomain Ω) {f : ℂ → ℂ} {c : ℝ≥0}
    (hS_norm : Complex.schwarzianNorm f Ω ≤ (c : ℝ≥0∞)) {z : ℂ} (hz : z ∈ Ω) :
    ‖TauCeti.schwarzian f z‖ ≤ (c : ℝ) * Complex.hyperbolicDensity Ω z ^ 2 := by
  have hle := Complex.schwarzianNorm_le_iff.mp hS_norm z hz
  have hpos : 0 < Complex.hyperbolicDensity Ω z ^ 2 :=
    sq_pos_of_pos (Complex.hyperbolicDensity_pos hΩ hz)
  exact (div_le_iff₀ hpos).mp hle

private lemma tendsto_log_inv_norm_sub_atTop (p : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℂ ↦ Real.log (r / ‖z - p‖)) (𝓝[≠] p) atTop := by
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z - p‖) (𝓝[≠] p) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun z : ℂ ↦ ‖z - p‖) p :=
        ((continuous_id (X := ℂ)).sub (continuous_const (y := p))).norm.continuousAt (x := p)
      rw [ContinuousAt, sub_self, norm_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hdiv : Tendsto (fun z : ℂ ↦ r / ‖z - p‖) (𝓝[≠] p) atTop :=
    (Tendsto.const_mul_atTop hr (tendsto_inv_nhdsGT_zero.comp hnorm)).congr
      fun _ ↦ (div_eq_mul_inv _ _).symm
  exact Real.tendsto_log_atTop.comp hdiv

private lemma tendsto_log_norm_div_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun z : ℂ ↦ Real.log (‖z‖ / R)) (cocompact ℂ) atTop := by
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  have hdiv : Tendsto (fun z : ℂ ↦ ‖z‖ / R) (cocompact ℂ) atTop := by
    simpa [div_eq_mul_inv] using hnorm.atTop_mul_const (inv_pos.mpr hR)
  exact Real.tendsto_log_atTop.comp hdiv

/-- Simple-pole partial fraction decomposition for `TauCeti.schwarzian f` on `ℂ \ S` under a
finite Schwarzian norm bound. -/
lemma schwarzian_eq_sum_div_sub_of_norm_le {S : Finset ℂ} (hS : 2 ≤ S.card)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (S : Set ℂ)ᶜ)
    (hdf : ∀ z ∈ (S : Set ℂ)ᶜ, deriv f z ≠ 0) {c : ℝ≥0}
    (hS_norm : Complex.schwarzianNorm f (S : Set ℂ)ᶜ ≤ (c : ℝ≥0∞)) :
    ∃ a : ℂ → ℂ,
      (∀ z ∈ (S : Set ℂ)ᶜ, TauCeti.schwarzian f z = ∑ q ∈ S, a q / (z - q)) ∧
      (∑ q ∈ S, a q = 0) ∧
      (∑ q ∈ S, q * a q = 0) := by
  classical
  let Ω : Set ℂ := (S : Set ℂ)ᶜ
  have hΩ : Complex.IsHyperbolicDomain Ω := isHyperbolicDomain_compl_finset hS
  obtain ⟨δ, R, hδ_pos, hR_pos, _, hδ_sub, hR_sub⟩ := exists_sep_radius_finset hS
  let g : ℂ → ℂ := TauCeti.schwarzian f
  have hg_diff : DifferentiableOn ℂ g Ω := schwarzian_differentiableOn hΩ.isOpen hf hdf
  have h_isLittleO : ∀ p ∈ S,
      (fun z ↦ (z - p) * g z - ((p - p) * g p)) =o[𝓝[≠] p] fun z ↦ (z - p)⁻¹ := by
    intro p hp
    have hinv_ne : ∀ᶠ z in 𝓝[≠] p, (z - p)⁻¹ ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact inv_ne_zero (sub_ne_zero.mpr hz)
    rw [Asymptotics.isLittleO_iff_tendsto'
      (by filter_upwards [hinv_ne] with z hz h0; exact (hz h0).elim)]
    have hbd : ∀ᶠ z in 𝓝[≠] p,
        ‖((z - p) * g z - (p - p) * g p) / (z - p)⁻¹‖ ≤
          (c : ℝ) / (2 * Real.log (δ / ‖z - p‖)) ^ 2 := by
      have hmem : ball p δ \ {p} ∈ 𝓝[≠] p := by
        rw [Set.sdiff_eq, inter_comm]
        exact inter_mem_nhdsWithin {p}ᶜ (ball_mem_nhds p hδ_pos)
      filter_upwards [hmem, (tendsto_log_inv_norm_sub_atTop p hδ_pos).eventually_gt_atTop 0]
        with z hz hlog
      have hzΩ : z ∈ Ω := hδ_sub p hp hz
      have hden_le := hyperbolicDensity_le_of_puncturedBall_subset hΩ hδ_pos (hδ_sub p hp) hz
      have hgz := norm_schwarzian_le_of_schwarzianNorm_le hΩ hS_norm hzΩ
      have hnorm_pos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
      have hden_nn : 0 ≤ Complex.hyperbolicDensity Ω z := Complex.hyperbolicDensity_nonneg Ω z
      have hinv_le : (2 * ‖z - p‖ * Real.log (δ / ‖z - p‖))⁻¹ ^ 2 ≥
          Complex.hyperbolicDensity Ω z ^ 2 :=
        pow_le_pow_left₀ hden_nn hden_le 2
      have hsim : ((z - p) * g z - (p - p) * g p) / (z - p)⁻¹ = (z - p) ^ 2 * g z := by
        simp only [sub_self, zero_mul, sub_zero, div_inv_eq_mul]; ring
      rw [hsim, norm_mul, norm_pow]
      calc ‖z - p‖ ^ 2 * ‖g z‖
          ≤ ‖z - p‖ ^ 2 * ((c : ℝ) * Complex.hyperbolicDensity Ω z ^ 2) :=
            mul_le_mul_of_nonneg_left hgz (sq_nonneg _)
        _ ≤ ‖z - p‖ ^ 2 * ((c : ℝ) * (2 * ‖z - p‖ * Real.log (δ / ‖z - p‖))⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_le c.2) (sq_nonneg _)
        _ = (c : ℝ) / (2 * Real.log (δ / ‖z - p‖)) ^ 2 := by
            field_simp [hnorm_pos.ne', hlog.ne']
    have hlog_tendsto :
        Tendsto (fun z : ℂ ↦ (c : ℝ) / (2 * Real.log (δ / ‖z - p‖)) ^ 2) (𝓝[≠] p) (𝓝 0) := by
      have hden_atTop :
          Tendsto (fun z : ℂ ↦ (2 * Real.log (δ / ‖z - p‖)) ^ 2) (𝓝[≠] p) atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (Tendsto.const_mul_atTop zero_lt_two (tendsto_log_inv_norm_sub_atTop p hδ_pos))
      simpa [div_eq_mul_inv] using
        Tendsto.const_mul (c : ℝ) (tendsto_inv_atTop_zero.comp hden_atTop)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
  let a : ℂ → ℂ := fun p ↦ limUnder (𝓝[≠] p) (fun z ↦ (z - p) * g z)
  let G : ℂ → ℂ → ℂ := fun p ↦ Function.update (fun z ↦ (z - p) * g z) p (a p)
  have hG_diff : ∀ p ∈ S, DifferentiableOn ℂ (G p) (ball p δ) := fun p hp ↦ by
    refine Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds p hδ_pos) ?_
      (h_isLittleO p hp)
    exact (differentiableOn_id.sub_const p).mul (hg_diff.mono (hδ_sub p hp))
  have hdslope_diff : ∀ p ∈ S, DifferentiableOn ℂ (dslope (G p) p) (ball p δ) := fun p hp ↦
    (Complex.differentiableOn_dslope (ball_mem_nhds p hδ_pos)).mpr (hG_diff p hp)
  have hdslope_eq : ∀ p ∈ S, ∀ z ∈ ball p δ \ {p},
      dslope (G p) p z = g z - a p / (z - p) := fun p hp z hz ↦ by
    have hzp : z ≠ p := hz.2
    rw [dslope_of_ne _ hzp, slope_def_field]
    dsimp [G]
    rw [Function.update_of_ne hzp, Function.update_self]
    have hsub_ne : z - p ≠ 0 := sub_ne_zero.mpr hzp
    field_simp [hsub_ne]
  let H : ℂ → ℂ := fun z ↦
    if hz : z ∈ Ω then g z - ∑ q ∈ S, a q / (z - q)
    else dslope (G z) z z - ∑ q ∈ S.erase z, a q / (z - q)
  have hH_eq_Ω : ∀ z ∈ Ω, H z = g z - ∑ q ∈ S, a q / (z - q) := fun z hz ↦ by simp [H, hz]
  have hH_eq_ball : ∀ p ∈ S, ∀ z ∈ ball p δ,
      H z = dslope (G p) p z - ∑ q ∈ S.erase p, a q / (z - q) := fun p hp z hz ↦ by
    rcases eq_or_ne z p with rfl | hzp
    · have hnot : z ∉ Ω := fun h ↦ h hp
      simp [H, hnot]
    · have hzΩ : z ∈ Ω := hδ_sub p hp ⟨hz, hzp⟩
      rw [hH_eq_Ω z hzΩ, hdslope_eq p hp z ⟨hz, hzp⟩, ← Finset.add_sum_erase S _ hp]
      ring
  have hH_diff : Differentiable ℂ H := fun z ↦ by
    by_cases hz : z ∈ Ω
    · have hsub_diff : DifferentiableOn ℂ (fun w ↦ g w - ∑ q ∈ S, a q / (w - q)) Ω := by
        refine hg_diff.sub (DifferentiableOn.fun_sum fun q hq ↦ ?_)
        exact (differentiableOn_const _).div (differentiableOn_id.sub_const q)
          fun w hw ↦ sub_ne_zero.mpr fun heq ↦ hw (heq ▸ hq)
      have hagree : H =ᶠ[𝓝 z] fun w ↦ g w - ∑ q ∈ S, a q / (w - q) := by
        filter_upwards [hΩ.isOpen.mem_nhds hz] with w hw
        exact hH_eq_Ω w hw
      exact ((hsub_diff.differentiableAt (hΩ.isOpen.mem_nhds hz)).congr_of_eventuallyEq hagree)
    · have hzS : z ∈ S := not_not.mp hz
      have hsub_diff :
          DifferentiableOn ℂ (fun w ↦ dslope (G z) z w - ∑ q ∈ S.erase z, a q / (w - q))
            (ball z δ) := by
        refine (hdslope_diff z hzS).sub (DifferentiableOn.fun_sum fun q hq ↦ ?_)
        refine (differentiableOn_const _).div (differentiableOn_id.sub_const q) fun w hw ↦ ?_
        have hzq : z ≠ q := (Finset.mem_erase.mp hq).1.symm
        rcases eq_or_ne w z with rfl | hwz
        · exact sub_ne_zero.mpr hzq
        · exact sub_ne_zero.mpr fun heq ↦
            (hδ_sub z hzS ⟨hw, hwz⟩) (heq ▸ (Finset.mem_erase.mp hq).2)
      have hagree :
          H =ᶠ[𝓝 z] fun w ↦ dslope (G z) z w - ∑ q ∈ S.erase z, a q / (w - q) := by
        filter_upwards [ball_mem_nhds z hδ_pos] with w hw
        exact hH_eq_ball z hzS w hw
      exact ((hsub_diff.differentiableAt (ball_mem_nhds z hδ_pos)).congr_of_eventuallyEq hagree)
  have hgz_sq_tendsto : Tendsto (fun z : ℂ ↦ z ^ 2 * g z) (cocompact ℂ) (𝓝 0) := by
    have hbd : ∀ᶠ z in cocompact ℂ,
        ‖z ^ 2 * g z‖ ≤ (c : ℝ) / (2 * Real.log (‖z‖ / R)) ^ 2 := by
      have hlarge : ∀ᶠ z in cocompact ℂ, R < ‖z‖ :=
        tendsto_norm_cocompact_atTop.eventually_gt_atTop R
      filter_upwards [hlarge, (tendsto_log_norm_div_atTop hR_pos).eventually_gt_atTop 0]
        with z hz hlog
      have hzΩ : z ∈ Ω := hR_sub z hz
      have hden_le := hyperbolicDensity_le_of_exteriorBall_subset hΩ hR_pos hR_sub hz
      have hgz := norm_schwarzian_le_of_schwarzianNorm_le hΩ hS_norm hzΩ
      have hnorm_pos : 0 < ‖z‖ := hR_pos.trans hz
      have hinv_le : (2 * ‖z‖ * Real.log (‖z‖ / R))⁻¹ ^ 2 ≥
          Complex.hyperbolicDensity Ω z ^ 2 :=
        pow_le_pow_left₀ (Complex.hyperbolicDensity_nonneg Ω z) hden_le 2
      rw [norm_mul, norm_pow]
      calc ‖z‖ ^ 2 * ‖g z‖
          ≤ ‖z‖ ^ 2 * ((c : ℝ) * Complex.hyperbolicDensity Ω z ^ 2) :=
            mul_le_mul_of_nonneg_left hgz (sq_nonneg _)
        _ ≤ ‖z‖ ^ 2 * ((c : ℝ) * (2 * ‖z‖ * Real.log (‖z‖ / R))⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_le c.2) (sq_nonneg _)
        _ = (c : ℝ) / (2 * Real.log (‖z‖ / R)) ^ 2 := by
            field_simp [hnorm_pos.ne', hlog.ne']
    have hlog_tendsto :
        Tendsto (fun z : ℂ ↦ (c : ℝ) / (2 * Real.log (‖z‖ / R)) ^ 2) (cocompact ℂ) (𝓝 0) := by
      have hden_atTop :
          Tendsto (fun z : ℂ ↦ (2 * Real.log (‖z‖ / R)) ^ 2) (cocompact ℂ) atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (Tendsto.const_mul_atTop zero_lt_two (tendsto_log_norm_div_atTop hR_pos))
      simpa [div_eq_mul_inv] using
        Tendsto.const_mul (c : ℝ) (tendsto_inv_atTop_zero.comp hden_atTop)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
  have hgz_tendsto : Tendsto g (cocompact ℂ) (𝓝 0) := by
    have hinv2 : Tendsto (fun z : ℂ ↦ (z ^ 2)⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv, norm_pow]
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop)
    have hmul : Tendsto (fun z : ℂ ↦ (z ^ 2)⁻¹ * (z ^ 2 * g z)) (cocompact ℂ) (𝓝 (0 * 0)) :=
      hinv2.mul hgz_sq_tendsto
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz
    field_simp [hz_ne]
  have hnorm_sub_atTop : ∀ q : ℂ, Tendsto (fun z : ℂ ↦ ‖z - q‖) (cocompact ℂ) atTop := fun q ↦
    tendsto_atTop_mono (fun z ↦ norm_sub_norm_le z q)
      (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds)
  have hdiv_tendsto : ∀ b q : ℂ, Tendsto (fun z : ℂ ↦ b / (z - q)) (cocompact ℂ) (𝓝 0) := by
    intro b q
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div]
    have hinv : Tendsto (fun z : ℂ ↦ ‖b‖ * ‖z - q‖⁻¹) (cocompact ℂ) (𝓝 (‖b‖ * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (hnorm_sub_atTop q))
    simpa [div_eq_mul_inv] using hinv
  have hsum_tendsto_zero :
      ∀ (T : Finset ℂ) (b : ℂ → ℂ),
        Tendsto (fun z : ℂ ↦ ∑ q ∈ T, b q / (z - q)) (cocompact ℂ) (𝓝 0) := by
    intro T b
    induction T using Finset.induction with
    | empty => simp
    | @insert q T hq ih =>
      have h : (fun z : ℂ ↦ ∑ x ∈ insert q T, b x / (z - x)) =
          fun z : ℂ ↦ b q / (z - q) + ∑ x ∈ T, b x / (z - x) := by
        ext z; exact Finset.sum_insert hq
      rw [h]
      simpa using (hdiv_tendsto (b q) q).add ih
  have hH_tendsto : Tendsto H (cocompact ℂ) (𝓝 0) := by
    have hsum : Tendsto (fun z : ℂ ↦ g z - ∑ q ∈ S, a q / (z - q)) (cocompact ℂ) (𝓝 0) := by
      simpa using hgz_tendsto.sub (hsum_tendsto_zero S a)
    refine hsum.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
    exact (hH_eq_Ω z (hR_sub z hz)).symm
  have hH_zero : H = Function.const ℂ 0 := hH_diff.eq_const_of_tendsto_cocompact hH_tendsto
  have hg_eq : ∀ z ∈ Ω, g z = ∑ q ∈ S, a q / (z - q) := fun z hz ↦ by
    have hHz : H z = 0 := congrFun hH_zero z
    rw [hH_eq_Ω z hz, sub_eq_zero] at hHz
    exact hHz
  have hlin_tendsto :
      Tendsto (fun z : ℂ ↦ (∑ q ∈ S, a q) * z + ∑ q ∈ S, q * a q) (cocompact ℂ) (𝓝 0) := by
    have hrem : Tendsto (fun z : ℂ ↦ ∑ q ∈ S, q ^ 2 * a q / (z - q)) (cocompact ℂ) (𝓝 0) :=
      hsum_tendsto_zero S (fun q ↦ q ^ 2 * a q)
    have hdiff :
        Tendsto (fun z : ℂ ↦ z ^ 2 * g z - ∑ q ∈ S, q ^ 2 * a q / (z - q))
          (cocompact ℂ) (𝓝 (0 - 0)) :=
      hgz_sq_tendsto.sub hrem
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
    have hzΩ : z ∈ Ω := hR_sub z hz
    rw [hg_eq z hzΩ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ q ∈ S,
        z ^ 2 * (a q / (z - q)) - q ^ 2 * a q / (z - q) = a q * z + q * a q := fun q hq ↦ by
      have hzq : z - q ≠ 0 := sub_ne_zero.mpr fun heq ↦ hzΩ (heq ▸ hq)
      field_simp [hzq]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℂ)) atTop (cocompact ℂ) := by
    rw [(Filter.hasBasis_cocompact (X := ℂ)).tendsto_right_iff]
    rintro K hK
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine eventually_atTop.mpr ⟨N, fun n hn hnK ↦ ?_⟩
    have hn_le : ‖(n : ℂ)‖ ≤ M := mem_closedBall_zero_iff.mp (hM hnK)
    rw [Complex.norm_natCast] at hn_le
    have hlt : M < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    linarith
  have hlin_nat := hlin_tendsto.comp hnat
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ by simp
  have ha_sum : ∑ q ∈ S, a q = 0 := by
    have h1 :
        Tendsto (fun n : ℕ ↦ ((∑ q ∈ S, a q) * (n : ℂ) + ∑ q ∈ S, q * a q) * (n : ℂ)⁻¹)
          atTop (𝓝 (0 * 0)) :=
      hlin_nat.mul hinv_nat
    rw [mul_zero] at h1
    have h2 :
        Tendsto (fun n : ℕ ↦ ∑ q ∈ S, a q + (∑ q ∈ S, q * a q) * (n : ℂ)⁻¹)
          atTop (𝓝 (∑ q ∈ S, a q + (∑ q ∈ S, q * a q) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_nat)
    rw [mul_zero, add_zero] at h2
    have h1' :
        Tendsto (fun n : ℕ ↦ ∑ q ∈ S, a q + (∑ q ∈ S, q * a q) * (n : ℂ)⁻¹) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn0]
    exact (tendsto_nhds_unique h1' h2).symm
  have hpa_sum : ∑ q ∈ S, q * a q = 0 := by
    simp only [ha_sum, zero_mul, zero_add] at hlin_nat
    exact tendsto_const_nhds_iff.mp hlin_nat
  exact ⟨a, hg_eq, ha_sum, hpa_sum⟩

/-- Exact inner radius of univalence of the twice-punctured plane `ℂ \ {0, 1}`:
every locally univalent holomorphic function on `{0, 1}ᶜ` with finite Schwarzian norm has
identically vanishing Schwarzian derivative and is therefore a Möbius transformation, so
`Complex.innerRadius ({(0 : ℂ), 1}ᶜ : Set ℂ) = ⊤`. -/
theorem innerRadius_compl_zero_one_eq_top :
    Complex.innerRadius ({(0 : ℂ), 1}ᶜ : Set ℂ) = ⊤ := by
  rw [Complex.innerRadius_def, eq_top_iff]
  refine le_of_forall_lt fun r hr ↦ ?_
  lift r to ℝ≥0 using hr.ne
  have hcard : 2 ≤ ({(0 : ℂ), 1} : Finset ℂ).card := by
    rw [Finset.card_pair zero_ne_one]
  have hpair : Complex.IsHyperbolicDomain ({(0 : ℂ), 1}ᶜ : Set ℂ) :=
    Complex.isHyperbolicDomain_compl_pair zero_ne_one
  have hset : ({(0 : ℂ), 1}ᶜ : Set ℂ) = (({(0 : ℂ), 1} : Finset ℂ) : Set ℂ)ᶜ := by simp
  have hle : ((r + 1 : ℝ≥0) : ℝ≥0∞) ≤
      ⨆ (c : ℝ≥0) (_ : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f ({(0 : ℂ), 1}ᶜ : Set ℂ) →
        (∀ z ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ), deriv f z ≠ 0) →
        Complex.schwarzianNorm f ({(0 : ℂ), 1}ᶜ : Set ℂ) ≤ (c : ℝ≥0∞) →
        InjOn f ({(0 : ℂ), 1}ᶜ : Set ℂ)), (c : ℝ≥0∞) := by
    refine le_iSup₂_of_le (r + 1) ?_ le_rfl
    intro f hf hdf hS_norm
    rw [hset] at hf hdf hS_norm
    obtain ⟨a, hg_eq, ha_sum, hpa_sum⟩ :=
      schwarzian_eq_sum_div_sub_of_norm_le hcard hf hdf hS_norm
    have ha1 : a 1 = 0 := by
      simpa [Finset.sum_pair zero_ne_one] using hpa_sum
    have ha0 : a 0 = 0 := by
      have h01 := ha_sum
      rw [Finset.sum_pair zero_ne_one, ha1, add_zero] at h01
      exact h01
    have hSz : ∀ z ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ), TauCeti.schwarzian f z = 0 := fun z hz ↦ by
      rw [hset] at hz
      rw [hg_eq z hz, Finset.sum_pair zero_ne_one, ha0, ha1, zero_div, zero_div, add_zero]
    rw [← hset] at hf hdf
    obtain ⟨A, B, C, D, hD, hmob⟩ := Complex.eqOn_moebius_of_schwarzian_eq_zero hpair.isOpen
      hpair.isConnected hf hdf hSz
    intro z₁ hz₁ z₂ hz₂ hfeq
    have h1 := hmob z₁ hz₁
    have h2 := hmob z₂ hz₂
    rw [h1.2, h2.2] at hfeq
    have hden₁ : C * z₁ + D ≠ 0 := h1.1
    have hden₂ : C * z₂ + D ≠ 0 := h2.1
    have hcross : (A * z₁ + B) * (C * z₂ + D) = (A * z₂ + B) * (C * z₁ + D) :=
      (div_eq_div_iff hden₁ hden₂).mp hfeq
    have hfac : (A * D - B * C) * (z₁ - z₂) = 0 := by linear_combination hcross
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hD)
  exact lt_of_lt_of_le (by exact_mod_cast lt_add_one r) hle

end RationalSchwarzian

end Papers.arxiv_2604_00269
