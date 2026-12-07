module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2608_12844.OymaStep

import PaperLib.Analysis.Complex.HerglotzConcentration
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Base Mushroom $C^1$ Stability and Explicit Inverse Domain

This module provides quantitative $C^1$ stability for `oymaBaseG θ a` on `closedBall 0 1` away
from `-1`, the Schwarz ball contraction `‖oymaBaseG θ a w‖ ≤ ‖w‖`, and an explicit quantitative
domain and $C^1$ stability estimate for `oymaBasePsi θ a` off the mushroom cap.

## Main declarations

* `Papers.«arxiv-2608.12844».oymaBaseG_c1_stability`: quantitative $C^1$ stability of
  `oymaBaseG θ a` on `closedBall 0 1` away from `-1`.
* `Papers.«arxiv-2608.12844».oymaBaseG_norm_le_in_ball`: Schwarz contraction
  `‖oymaBaseG θ a w‖ ≤ ‖w‖` on `ball 0 1`.
* `Papers.«arxiv-2608.12844».oymaBasePsi_explicit_domain_and_c1`: explicit off-cap domain and
  $C^1$ stability of `oymaBasePsi θ a`.

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

private lemma conj_ne0 {z : ℂ} (hz : z ≠ 0) : starRingEnd ℂ z ≠ 0 :=
  fun h ↦ hz ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))

/-! ### Section 1: Base mushroom $C^1$ stability and explicit inverse domain -/

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 2 ∧ Real.exp x - 1 ≤ 2 * x := by
  have hb := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
  refine ⟨hb.trans (by rw [div_le_iff₀ (by linarith)]; linarith),
    (sub_le_sub_right hb 1).trans
      (by rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith)⟩

/-- Quantitative $C^1$ stability of `oymaBaseG θ a` on the closed unit disc away from `-1`. -/
theorem oymaBaseG_c1_stability {θ a d : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    (ha_le : a ≤ Real.tan (θ / 2) / 2) (ha_half : a ≤ 1 / 2) (hd : 0 < d) (had : 4 * a ≤ d)
    {w : ℂ} (hw1 : ‖w‖ ≤ 1) (hdw : d ≤ ‖1 + w‖) :
    ‖oymaBaseG θ a w - w‖ ≤ 8 * a ^ 2 / d ∧
      ‖deriv (oymaBaseG θ a) w - 1‖ ≤ 8 * a ^ 2 / d + 16 * a ^ 2 / d ^ 2 := by
  obtain ⟨hU_open, ⟨W, hW_open, hUW, hg_diff⟩, hmaps, hg_zero, _, hre, him, hmass, hunimod⟩ :=
    oymaBaseG_properties hθ ha
  obtain ⟨_, _, _, _, _, _, _, hg_inj, _, _⟩ := oymaBasePsi_properties hθ ha ha_le
  have hg_nz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → oymaBaseG θ a z ≠ 0 := fun z hz hne h0 ↦
    hne (hg_inj (Or.inl hz) (Or.inl (mem_ball_self zero_lt_one)) (h0.trans hg_zero.symm))
  obtain ⟨_, _, _, _, _, hstab⟩ := Complex.herglotz_c1_stability_of_unimodular_arc_holomorphic
    hU_open hW_open hUW hg_diff hg_nz hmaps hg_zero hre him hunimod
  let δ : ℝ := d / 2
  have hδ : 0 < δ := half_pos hd
  have hdist : ∀ ξ : Circle, ξ ∉ oymaBaseArc a → δ ≤ ‖(ξ : ℂ) - w‖ := fun ξ hξ ↦ by
    have hle : ‖1 + (ξ : ℂ)‖ ≤ 2 * Real.sin (Real.arctan a) :=
      not_lt.mp (by simpa [oymaBaseArc_def] using hξ)
    have hsin_le := (Real.sin_le (Real.arctan_nonneg.mpr ha.le)).trans (Real.arctan_le_self ha.le)
    have htri' := norm_add_le (1 + (ξ : ℂ)) (w - (ξ : ℂ))
    rw [show (1 + (ξ : ℂ)) + (w - (ξ : ℂ)) = 1 + w by ring, norm_sub_rev] at htri'
    dsimp [δ]; linarith
  have hw_mem : w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseArc a) := by
    rcases lt_or_eq_of_le hw1 with hw_lt | hw_eq
    · exact Or.inl (mem_ball_zero_iff.mpr hw_lt)
    · refine Or.inr ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw_eq⟩, ?_, rfl⟩
      by_contra hnot
      have h := hdist ⟨w, mem_sphere_zero_iff_norm.mpr hw_eq⟩ hnot
      change δ ≤ ‖w - w‖ at h; rw [sub_self, norm_zero] at h; linarith
  obtain ⟨_, _, hgw, hdg⟩ := hstab δ hδ w (hUW hw_mem) hw1 hdist
  set κ := -Real.log (deriv (oymaBaseG θ a) 0).re
  have hκ_nn : 0 ≤ κ := Complex.nonneg_neg_log_re_deriv_zero_of_mapsTo_ball
    (hg_diff.mono (subset_union_left.trans hUW)) hmaps hg_zero hre him
  have hx_nn : 0 ≤ (2 / δ) * κ := by positivity
  have hx_le_a : (2 / δ) * κ ≤ 4 * a ^ 2 / d := by
    rw [show (2 : ℝ) / δ = 4 / d by dsimp [δ]; ring]
    exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by ring)
  have hx_half : (2 / δ) * κ ≤ 1 / 2 := hx_le_a.trans (by
    rw [div_le_iff₀ hd]; nlinarith [mul_le_mul had ha_half ha.le hd.le])
  obtain ⟨hexp2, hexp_sub⟩ := exp_sub_one_le_two_mul hx_nn hx_half
  have hterm : (2 / δ ^ 2) * κ ≤ 8 * a ^ 2 / d ^ 2 := by
    rw [show (2 : ℝ) / δ ^ 2 = 8 / d ^ 2 by dsimp [δ]; ring]
    exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by ring)
  have h1 : ‖oymaBaseG θ a w - w‖ ≤ 8 * a ^ 2 / d := calc
    ‖oymaBaseG θ a w - w‖ ≤ ‖w‖ * (Real.exp ((2 / δ) * κ) - 1) := hgw
    _ ≤ 1 * (2 * ((2 / δ) * κ)) := mul_le_mul hw1 hexp_sub
        (by linarith [Real.one_le_exp hx_nn]) zero_le_one
    _ ≤ 1 * (2 * (4 * a ^ 2 / d)) := by linarith
    _ = 8 * a ^ 2 / d := by ring
  have h2 : ‖deriv (oymaBaseG θ a) w - 1‖ ≤ 8 * a ^ 2 / d + 16 * a ^ 2 / d ^ 2 := calc
    ‖deriv (oymaBaseG θ a) w - 1‖ ≤
        (Real.exp ((2 / δ) * κ) - 1) + ‖w‖ * Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ) := hdg
    _ ≤ 2 * (4 * a ^ 2 / d) + 1 * 2 * (8 * a ^ 2 / d ^ 2) := add_le_add
        (hexp_sub.trans (by linarith))
        (mul_le_mul (mul_le_mul hw1 hexp2 (Real.exp_pos _).le zero_le_one) hterm
          (by positivity) (by positivity))
    _ = 8 * a ^ 2 / d + 16 * a ^ 2 / d ^ 2 := by ring
  exact ⟨h1, h2⟩

/-- Schwarz contraction on `ball 0 1`: `‖oymaBaseG θ a w‖ ≤ ‖w‖` for `w ∈ ball 0 1`. -/
theorem oymaBaseG_norm_le_in_ball {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    (ha_le : a ≤ Real.tan (θ / 2) / 2) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖oymaBaseG θ a w‖ ≤ ‖w‖ := by
  obtain ⟨hU_open, ⟨W, hW_open, hUW, hg_diff⟩, hmaps, hg_zero, _, hre, him, _, hunimod⟩ :=
    oymaBaseG_properties hθ ha
  obtain ⟨_, _, _, _, _, _, _, hg_inj, _, _⟩ := oymaBasePsi_properties hθ ha ha_le
  have hg_nz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → oymaBaseG θ a z ≠ 0 := fun z hz hne h0 ↦
    hne (hg_inj (Or.inl hz) (Or.inl (mem_ball_self zero_lt_one)) (h0.trans hg_zero.symm))
  obtain ⟨F, _, hF_car, _, hF_eq, _⟩ :=
    Complex.herglotz_c1_stability_of_unimodular_arc_holomorphic
      hU_open hW_open hUW hg_diff hg_nz hmaps hg_zero hre him hunimod
  rw [hF_eq w (Or.inl hw), norm_mul, Complex.norm_exp, Complex.neg_re]
  exact mul_le_of_le_one_right (norm_nonneg w) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr ((Complex.isCaratheodoryOnDisc_iff.mp hF_car).2 w hw)))

private def oymaV0Exp (θ a : ℝ) : ℂ :=
  (Real.sin (oymaDelta θ a) : ℂ) + I * (Real.cos (oymaDelta θ a) : ℂ)

private def oymaW1Exp (θ a : ℝ) (z : ℂ) : ℂ := I * oymaV0Exp θ a * z

private def oymaVInvExp (θ a : ℝ) (z : ℂ) : ℂ :=
  (Real.sin (oymaDelta θ a) : ℂ) * ((1 + oymaW1Exp θ a z) / (1 - oymaW1Exp θ a z)) +
    I * (Real.cos (oymaDelta θ a) : ℂ)

private def oymaPInvExp (θ a : ℝ) (z : ℂ) : ℂ :=
  (oymaVInvExp θ a z) ^ ((oymaAlpha θ : ℝ) : ℂ)

private def oymaMInvExp (θ a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-I * ((π - θ / 2 : ℝ) : ℂ)) * oymaPInvExp θ a z

private def oymaPsiDomainExp (θ a : ℝ) : Set ℂ :=
  ({z : ℂ | 1 - oymaW1Exp θ a z ≠ 0} ∩
    oymaVInvExp θ a ⁻¹' (Complex.slitPlane ∩
      Complex.arg ⁻¹' Ioo (-(π / oymaAlpha θ)) (π / oymaAlpha θ))) ∩
    {z : ℂ | (1 - oymaMInvExp θ a z) + I * (a : ℂ) * (1 + oymaMInvExp θ a z) ≠ 0}

private lemma oymaBasePsi_eq_exp (θ a : ℝ) (z : ℂ) :
    oymaBasePsi θ a z =
      (I * (a : ℂ) * (1 + oymaMInvExp θ a z) - (1 - oymaMInvExp θ a z)) /
        ((1 - oymaMInvExp θ a z) + I * (a : ℂ) * (1 + oymaMInvExp θ a z)) :=
  oymaBasePsi_def θ a z

private lemma oymaDelta_pos_lt {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    0 < oymaDelta θ a ∧ oymaDelta θ a < 2 * π / 3 ∧ 0 < Real.sin (oymaDelta θ a) := by
  have hβpos : 0 < oymaBeta θ := by
    rw [oymaBeta_def]; exact div_pos Real.pi_pos (by linarith [hθ.2, Real.pi_pos])
  have hβ2 : oymaBeta θ < 2 / 3 := by
    rw [oymaBeta_def, div_lt_div_iff₀ (by linarith [hθ.2, Real.pi_pos]) (by norm_num)]
    linarith [hθ.2]
  have hδpos : 0 < oymaDelta θ a := by
    rw [oymaDelta_def]; exact mul_pos (mul_pos two_pos hβpos) (Real.arctan_pos.mpr ha)
  have hδlt : oymaDelta θ a < 2 * π / 3 := by
    rw [oymaDelta_def]; have := Real.arctan_lt_pi_div_two a; nlinarith [Real.pi_pos]
  exact ⟨hδpos, hδlt, Real.sin_pos_of_pos_of_lt_pi hδpos (by linarith [Real.pi_pos])⟩

private lemma one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2); have hsc := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h; linarith

private lemma oymaAlpha_mul_pi_div_two (θ : ℝ) : oymaAlpha θ * (π / 2) = π - θ / 2 := by
  rw [oymaAlpha_def]; field_simp [Real.pi_ne_zero]

private lemma oymaTan_half_ge {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 4)) : θ / 4 ≤ Real.tan (θ / 2) := by
  have hsin := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith [hθ.1])
    (show θ / 2 ≤ π / 2 by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have h1 : θ / 4 ≤ 2 / π * (θ / 2) := by
    rw [show 2 / π * (θ / 2) = θ / π by field_simp [Real.pi_ne_zero]]
    exact div_le_div_of_nonneg_left hθ.1.le Real.pi_pos Real.pi_lt_four.le
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
  nlinarith [hsin, Real.cos_le_one (θ / 2), hcos_pos, h1, hθ.1]

private lemma norm_circle_sq_eq (ξ : Circle) : (ξ : ℂ).re ^ 2 + (ξ : ℂ).im ^ 2 = 1 := by
  have h : ‖(ξ : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith

private lemma oymaAlpha_pos_lt {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    0 < oymaAlpha θ ∧ oymaAlpha θ < 2 ∧ π / 2 < π / oymaAlpha θ := by
  have hαpos : 0 < oymaAlpha θ := by
    rw [oymaAlpha_def]; exact div_pos (by linarith [hθ.2, Real.pi_pos]) Real.pi_pos
  have hα2 : oymaAlpha θ < 2 := by rw [oymaAlpha_def, div_lt_iff₀ Real.pi_pos]; linarith [hθ.1]
  exact ⟨hαpos, hα2, by rw [div_lt_div_iff₀ zero_lt_two hαpos]; nlinarith [Real.pi_pos]⟩

private lemma norm_oymaV0Exp (θ a : ℝ) : ‖oymaV0Exp θ a‖ = 1 := by
  have hv0 : oymaV0Exp θ a = Complex.exp (I * ((π / 2 - oymaDelta θ a : ℝ) : ℂ)) := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; dsimp [oymaV0Exp]; ring
  rw [hv0, mul_comm I, Complex.norm_exp_ofReal_mul_I]

private lemma cpow_ofReal_eq_norm_rpow_mul_exp {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    z ^ (r : ℂ) = ((‖z‖ ^ r : ℝ) : ℂ) * Complex.exp (I * ((r * z.arg : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.re_add_im (Complex.log z), Complex.log_re,
    Complex.log_im, show (((Real.log ‖z‖ : ℝ) : ℂ) + (z.arg : ℂ) * I) * (r : ℂ) =
      ((Real.log ‖z‖ * r : ℝ) : ℂ) + I * ((r * z.arg : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma oymaBaseG_oymaBasePsi_of_mem {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {z : ℂ} (hz : z ∈ oymaPsiDomainExp θ a) : oymaBaseG θ a (oymaBasePsi θ a z) = z := by
  obtain ⟨⟨hz1, hv_slit, hv_arg⟩, hDm⟩ := hz
  set m := oymaMInvExp θ a z; set v := oymaVInvExp θ a z
  set Dm := (1 - m) + I * (a : ℂ) * (1 + m); set w := oymaBasePsi θ a z
  have h4a_ne : (4 : ℂ) * I * (a : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Complex.ofReal_ne_zero.mpr ha.ne')
  have hm_disc : ((1 + w) - I * (a : ℂ) * (1 - w)) / ((1 + w) + I * (a : ℂ) * (1 - w)) = m := by
    have h1p : 1 + w = (2 * I * (a : ℂ) * (1 + m)) / Dm := by
      rw [show w = (I * (a : ℂ) * (1 + m) - (1 - m)) / Dm from oymaBasePsi_eq_exp θ a z,
        one_add_div hDm]; dsimp [Dm]; ring
    have h1m : 1 - w = (2 * (1 - m)) / Dm := by
      rw [show w = (I * (a : ℂ) * (1 + m) - (1 - m)) / Dm from oymaBasePsi_eq_exp θ a z,
        one_sub_div hDm]; dsimp [Dm]; ring
    rw [h1p, h1m, ← mul_div_assoc, ← add_div, ← sub_div, div_div_div_cancel_right₀ hDm,
      show (2 * I * (a : ℂ) * (1 + m) - I * (a : ℂ) * (2 * (1 - m))) /
        (2 * I * (a : ℂ) * (1 + m) + I * (a : ℂ) * (2 * (1 - m))) =
        ((4 : ℂ) * I * (a : ℂ) * m) / ((4 : ℂ) * I * (a : ℂ)) by congr 1 <;> ring,
      mul_div_cancel_left₀ m h4a_ne]
  have hp_disc : Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * m = oymaPInvExp θ a z := by
    dsimp [m, oymaMInvExp]; rw [← mul_assoc, ← Complex.exp_add,
      show I * ((π - θ / 2 : ℝ) : ℂ) + -I * ((π - θ / 2 : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero, one_mul]
  obtain ⟨hαpos, _, _⟩ := oymaAlpha_pos_lt hθ
  have hαβ : oymaAlpha θ * oymaBeta θ = 1 := by
    rw [oymaAlpha_def, oymaBeta_def, div_mul_div_comm, mul_comm (2 * π - θ) π,
      div_self (mul_ne_zero Real.pi_ne_zero (by linarith [hθ.2, Real.pi_pos]))]
  have hv_ne := Complex.slitPlane_ne_zero hv_slit
  have hp_pow : oymaPInvExp θ a z ^ ((oymaBeta θ : ℝ) : ℂ) = v := by
    have hr_pos : 0 < ‖v‖ ^ oymaAlpha θ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hv_ne) _
    have hγ : oymaAlpha θ * v.arg ∈ Ioo (-π) π := ⟨by
      rw [← show oymaAlpha θ * (-(π / oymaAlpha θ)) = -π by field_simp [hαpos.ne']]
      exact mul_lt_mul_of_pos_left hv_arg.1 hαpos, by
      rw [← show oymaAlpha θ * (π / oymaAlpha θ) = π by field_simp [hαpos.ne']]
      exact mul_lt_mul_of_pos_left hv_arg.2 hαpos⟩
    have hp_cs : oymaPInvExp θ a z = ((‖v‖ ^ oymaAlpha θ : ℝ) : ℂ) *
        (Complex.cos ((oymaAlpha θ * v.arg : ℝ) : ℂ) +
          Complex.sin ((oymaAlpha θ * v.arg : ℝ) : ℂ) * I) := by
      dsimp [oymaPInvExp, v]
      rw [cpow_ofReal_eq_norm_rpow_mul_exp hv_ne, mul_comm I, Complex.exp_mul_I]
    have hp_ne : oymaPInvExp θ a z ≠ 0 := by
      rw [hp_cs]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
        (by rw [← Complex.exp_mul_I]; exact Complex.exp_ne_zero _)
    have hp_norm : ‖oymaPInvExp θ a z‖ = ‖v‖ ^ oymaAlpha θ := by
      dsimp [oymaPInvExp]; rw [cpow_ofReal_eq_norm_rpow_mul_exp hv_ne, norm_mul, mul_comm I,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have harg_p : (oymaPInvExp θ a z).arg = oymaAlpha θ * v.arg := by
      rw [hp_cs, Complex.arg_mul_cos_add_sin_mul_I hr_pos (Ioo_subset_Ioc_self hγ)]
    rw [cpow_ofReal_eq_norm_rpow_mul_exp hp_ne, hp_norm, harg_p,
      ← Real.rpow_mul (norm_nonneg v), hαβ, Real.rpow_one,
      show oymaBeta θ * (oymaAlpha θ * v.arg) = v.arg by
        rw [← mul_assoc, mul_comm (oymaBeta θ), hαβ, one_mul],
      mul_comm I, Complex.exp_mul_I, Complex.norm_mul_cos_add_sin_mul_I]
  rw [oymaBaseG_def]
  change (-I * starRingEnd ℂ (oymaV0Exp θ a)) *
    (((((Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * (((1 + w) - I * (a : ℂ) * (1 - w)) /
      ((1 + w) + I * (a : ℂ) * (1 - w)))) ^ ((oymaBeta θ : ℝ) : ℂ))) - oymaV0Exp θ a) /
    ((((Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * (((1 + w) - I * (a : ℂ) * (1 - w)) /
      ((1 + w) + I * (a : ℂ) * (1 - w)))) ^ ((oymaBeta θ : ℝ) : ℂ))) +
      starRingEnd ℂ (oymaV0Exp θ a))) = z
  rw [hm_disc, hp_disc, hp_pow]
  have hs_ne : (Real.sin (oymaDelta θ a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (oymaDelta_pos_lt hθ ha).2.2.ne'
  have hv_sub : v - oymaV0Exp θ a =
      (Real.sin (oymaDelta θ a) : ℂ) * (2 * oymaW1Exp θ a z) / (1 - oymaW1Exp θ a z) := by
    dsimp [v, oymaVInvExp, oymaV0Exp]
    rw [show (Real.sin (oymaDelta θ a) : ℂ) * ((1 + oymaW1Exp θ a z) / (1 - oymaW1Exp θ a z)) +
        I * (Real.cos (oymaDelta θ a) : ℂ) - ((Real.sin (oymaDelta θ a) : ℂ) +
        I * (Real.cos (oymaDelta θ a) : ℂ)) = (Real.sin (oymaDelta θ a) : ℂ) *
        ((1 + oymaW1Exp θ a z) / (1 - oymaW1Exp θ a z) - 1) by ring, div_sub_one hz1]; ring
  have hv_add : v + starRingEnd ℂ (oymaV0Exp θ a) =
      (Real.sin (oymaDelta θ a) : ℂ) * 2 / (1 - oymaW1Exp θ a z) := by
    dsimp [v, oymaVInvExp, oymaV0Exp]
    simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
    rw [show (Real.sin (oymaDelta θ a) : ℂ) * ((1 + oymaW1Exp θ a z) / (1 - oymaW1Exp θ a z)) +
        I * (Real.cos (oymaDelta θ a) : ℂ) + ((Real.sin (oymaDelta θ a) : ℂ) +
        -I * (Real.cos (oymaDelta θ a) : ℂ)) = (Real.sin (oymaDelta θ a) : ℂ) *
        ((1 + oymaW1Exp θ a z) / (1 - oymaW1Exp θ a z) + 1) by ring, div_add_one hz1]; ring
  have hu_conj : (-I * starRingEnd ℂ (oymaV0Exp θ a)) * (I * oymaV0Exp θ a) = 1 := by
    have hc : starRingEnd ℂ (oymaV0Exp θ a) * oymaV0Exp θ a = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_oymaV0Exp]; simp
    rw [show (-I * starRingEnd ℂ (oymaV0Exp θ a)) * (I * oymaV0Exp θ a) =
      (-I * I) * (starRingEnd ℂ (oymaV0Exp θ a) * oymaV0Exp θ a) by ring, hc, mul_one]
    linear_combination -Complex.I_sq
  rw [hv_sub, hv_add, div_div_div_cancel_right₀ hz1, show (Real.sin (oymaDelta θ a) : ℂ) *
      (2 * oymaW1Exp θ a z) / ((Real.sin (oymaDelta θ a) : ℂ) * 2) = oymaW1Exp θ a z by
        field_simp [hs_ne], oymaW1Exp, ← mul_assoc, hu_conj, one_mul]

private lemma oymaPsiDomainExp_open_diff_inj {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    IsOpen (oymaPsiDomainExp θ a) ∧
      DifferentiableOn ℂ (oymaBasePsi θ a) (oymaPsiDomainExp θ a) ∧
      InjOn (oymaBasePsi θ a) (oymaPsiDomainExp θ a) := by
  have hU₁_open : IsOpen {z : ℂ | 1 - oymaW1Exp θ a z ≠ 0} :=
    isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
  have hv_diff₁ : DifferentiableOn ℂ (oymaVInvExp θ a) {z : ℂ | 1 - oymaW1Exp θ a z ≠ 0} :=
    fun z hz ↦ by
      have hw1 : DifferentiableAt ℂ (oymaW1Exp θ a) z := differentiableAt_id.const_mul _
      exact ((((hw1.const_add 1).div (hw1.const_sub 1) hz).const_mul _).add_const
        _).differentiableWithinAt
  let U₂ : Set ℂ := {z : ℂ | 1 - oymaW1Exp θ a z ≠ 0} ∩ oymaVInvExp θ a ⁻¹'
      (Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo (-(π / oymaAlpha θ)) (π / oymaAlpha θ))
  have hU₂_open : IsOpen U₂ := hv_diff₁.continuousOn.isOpen_inter_preimage hU₁_open
      (Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Ioo)
  have hm_diff₂ : DifferentiableOn ℂ (oymaMInvExp θ a) U₂ :=
    ((hv_diff₁.mono inter_subset_left).cpow_const
      fun _ (hz : _ ∈ U₂) ↦ (mem_inter_iff _ _ _).mp hz.2 |>.1).const_mul _
  have hΩ_open : IsOpen (oymaPsiDomainExp θ a) :=
    ((continuousOn_const.sub hm_diff₂.continuousOn).add (continuousOn_const.mul
      (continuousOn_const.add hm_diff₂.continuousOn))).isOpen_inter_preimage hU₂_open
      isOpen_compl_singleton
  have hpsi_diff : DifferentiableOn ℂ (oymaBasePsi θ a) (oymaPsiDomainExp θ a) := by
    have hm_Ω : DifferentiableOn ℂ (oymaMInvExp θ a) (oymaPsiDomainExp θ a) :=
      hm_diff₂.mono inter_subset_left
    exact (((hm_Ω.const_add 1 |>.const_mul _).sub (hm_Ω.const_sub 1)).div
      ((hm_Ω.const_sub 1).add (hm_Ω.const_add 1 |>.const_mul _)) fun _ hz ↦ hz.2).congr
        fun z _ ↦ oymaBasePsi_eq_exp θ a z
  have hpsi_inj : InjOn (oymaBasePsi θ a) (oymaPsiDomainExp θ a) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [← oymaBaseG_oymaBasePsi_of_mem hθ ha hz₁, ← oymaBaseG_oymaBasePsi_of_mem hθ ha hz₂, heq]
  exact ⟨hΩ_open, hpsi_diff, hpsi_inj⟩

private lemma oymaVInvExp_of_mem_ball {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - oymaW1Exp θ a z ≠ 0 ∧ 0 < (oymaVInvExp θ a z).re ∧
      oymaVInvExp θ a z ∈ Complex.slitPlane ∧ |(oymaVInvExp θ a z).arg| < π / 2 := by
  obtain ⟨_, _, hsinδ_pos⟩ := oymaDelta_pos_lt hθ ha; let u : ℂ := oymaW1Exp θ a z
  have hu_lt : ‖u‖ < 1 := by
    dsimp [u, oymaW1Exp]; rw [norm_mul, norm_mul, Complex.norm_I, norm_oymaV0Exp θ a, one_mul,
      one_mul]; exact mem_ball_zero_iff.mp hz
  have h1w_ne : 1 - u ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by rw [← h1, norm_one] at hu_lt; linarith
  have hre_cay : 0 < ((1 + u) / (1 - u)).re := by
    have hdiv : (1 + u) / (1 - u) =
        (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) + I * ((2 * u.im : ℝ) : ℂ)) * (((‖1 - u‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      have hmul : (1 + u) * starRingEnd ℂ (1 - u) =
          ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) + I * ((2 * u.im : ℝ) : ℂ) := by
        simp only [Complex.sq_norm, Complex.normSq_apply]
        refine Complex.ext ?_ ?_ <;> simp <;> ring
      rw [← mul_div_mul_right _ _ (conj_ne0 h1w_ne), hmul, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, div_eq_mul_inv, Complex.ofReal_inv]
    rw [hdiv]; simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
      sub_zero, add_im, mul_im, mul_zero, add_zero]
    exact mul_pos (by nlinarith [norm_nonneg u])
      (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr h1w_ne)))
  have hre_v : 0 < (oymaVInvExp θ a z).re := by
    have h : (oymaVInvExp θ a z).re = Real.sin (oymaDelta θ a) * ((1 + u) / (1 - u)).re := by
      dsimp [oymaVInvExp, u]; simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re,
        I_im, one_mul, add_zero]
    exact h ▸ mul_pos hsinδ_pos hre_cay
  exact ⟨h1w_ne, hre_v, Complex.mem_slitPlane_iff.mpr (Or.inl hre_v),
    abs_lt.mpr ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre_v),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_v)⟩⟩

private lemma oymaMInvExp_denom_ne_zero_of_mem_ball {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2))
    (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - oymaMInvExp θ a z) + I * (a : ℂ) * (1 + oymaMInvExp θ a z) ≠ 0 := by
  obtain ⟨_, hre_v, _, harg_v⟩ := oymaVInvExp_of_mem_ball hθ ha hz
  have hv_ne : oymaVInvExp θ a z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre_v; linarith
  have hαpos := (oymaAlpha_pos_lt hθ).1
  have hγ_lt : |oymaAlpha θ * (oymaVInvExp θ a z).arg| < π - θ / 2 := by
    rw [abs_mul, abs_of_pos hαpos, ← oymaAlpha_mul_pi_div_two θ]
    exact mul_lt_mul_of_pos_left harg_v hαpos
  let r : ℝ := ‖oymaVInvExp θ a z‖ ^ oymaAlpha θ
  have hr : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hv_ne) _
  let ψ : ℝ := oymaAlpha θ * (oymaVInvExp θ a z).arg - (π - θ / 2)
  have hψ_bounds : ψ ∈ Ioo (-2 * π + θ) 0 :=
    ⟨by dsimp [ψ]; linarith [(abs_lt.mp hγ_lt).1], by dsimp [ψ]; linarith [(abs_lt.mp hγ_lt).2]⟩
  let m : ℂ := oymaMInvExp θ a z
  have hm_polar : m = (r : ℂ) * Complex.exp (I * (ψ : ℂ)) := by
    dsimp [m, oymaMInvExp, oymaPInvExp, r, ψ]
    rw [cpow_ofReal_eq_norm_rpow_mul_exp hv_ne, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rcases lt_or_ge (-π) ψ with hψ_gt | hψ_le
  · have hm_im : m.im < 0 := by
      rw [hm_polar, show ((r : ℂ) * Complex.exp (I * (ψ : ℂ))).im = r * Real.sin ψ by
        rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [mul_im, ofReal_re, ofReal_im, add_re, add_im, mul_re, I_re, I_im]; ring]
      have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hψ_bounds.2) (by linarith)
      rw [Real.sin_neg, neg_pos] at hpos; exact mul_neg_of_pos_of_neg hr hpos
    let Q : ℂ := I * (a : ℂ) * (1 + m); let R : ℂ := 1 - m
    have hdiff_sq : ‖R + Q‖ ^ 2 - ‖Q - R‖ ^ 2 = -8 * a * m.im := by
      dsimp [Q, R]; simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    exact norm_pos_iff.mp (by
      nlinarith [lt_of_le_of_lt (sq_nonneg ‖Q - R‖) (by nlinarith : ‖Q - R‖ ^ 2 < ‖R + Q‖ ^ 2),
        norm_nonneg (R + Q)])
  · let φ' : ℝ := ψ + 2 * π
    have hφ'_bounds : θ < φ' ∧ φ' ≤ π := ⟨by dsimp [φ']; linarith [hψ_bounds.1], by linarith⟩
    have hm_φ' : m = (r : ℂ) * ((Real.cos φ' : ℂ) + (Real.sin φ' : ℂ) * I) := by
      rw [hm_polar]; congr 1
      rw [show Complex.exp (I * (ψ : ℂ)) = Complex.exp (I * (φ' : ℂ)) by
        rw [show I * (φ' : ℂ) = I * (ψ : ℂ) + (2 * π : ℂ) * I by dsimp [φ']; push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one],
        mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos_le : Real.cos φ' ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [hθ.1, hφ'_bounds.1]) hφ'_bounds.2 hφ'_bounds.1.le
    have hθ2_mem : θ / 2 ∈ Ioo 0 (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hsin2 := Real.sin_pos_of_pos_of_lt_pi hθ2_mem.1 (by linarith [hθ2_mem.2, Real.pi_pos])
    have hcos2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2_mem.1, Real.pi_pos], hθ2_mem.2⟩
    have h1m_sq : ‖1 - m‖ ^ 2 = 1 - 2 * r * Real.cos φ' + r ^ 2 := by
      rw [hm_φ']; have hsc := Real.sin_sq_add_cos_sq φ'
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im, mul_re,
        mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one,
        sub_zero, add_zero, zero_sub]; nlinarith
    have h1p_sq : ‖1 + m‖ ^ 2 = 1 + 2 * r * Real.cos φ' + r ^ 2 := by
      rw [hm_φ']; have hsc := Real.sin_sq_add_cos_sq φ'
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, one_re, one_im, mul_re,
        mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one, sub_zero,
        add_zero]; nlinarith
    have hcot_sq : (Real.sin (θ / 2) * ‖1 + m‖) ^ 2 ≤ (Real.cos (θ / 2) * ‖1 - m‖) ^ 2 := by
      rw [mul_pow, mul_pow, h1p_sq, h1m_sq]
      have hc2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2); have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h; linarith
      have hcosθ_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hdiff : Real.cos (θ / 2) ^ 2 * (1 - 2 * r * Real.cos φ' + r ^ 2) -
          Real.sin (θ / 2) ^ 2 * (1 + 2 * r * Real.cos φ' + r ^ 2) =
          Real.cos θ * (1 + r ^ 2) - 2 * r * Real.cos φ' := by
        linear_combination
          (1 + r ^ 2) * hc2.symm - 2 * r * Real.cos φ' * Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith [show 0 ≤ Real.cos θ * (1 - r) ^ 2 by positivity,
        show Real.cos θ * (1 - r) ^ 2 = Real.cos θ * (1 + r ^ 2) - 2 * r * Real.cos θ by ring]
    have h1p_le : ‖1 + m‖ ≤ ‖1 - m‖ / Real.tan (θ / 2) := by
      rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, le_div_iff₀ hsin2]
      linarith [le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hcos2.le (norm_nonneg _)) hcot_sq]
    have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hθ2_mem.1 hθ2_mem.2
    have ha_mul_le : a * ‖1 + m‖ ≤ ‖1 - m‖ / 2 :=
      (mul_le_mul ha_le h1p_le (norm_nonneg _) (div_nonneg htan_pos.le zero_le_two)).trans_eq
        (by field_simp [htan_pos.ne'])
    have htri := norm_sub_norm_le (1 - m) (-(I * (a : ℂ) * (1 + m)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg ha.le] at htri
    exact norm_pos_iff.mp (by
      have : 0 < ‖1 - m‖ := lt_of_lt_of_le (by
        have hsinθ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
        have hsc := Real.sin_sq_add_cos_sq θ
        have hlb : Real.sin θ ^ 2 ≤ ‖1 - m‖ ^ 2 := by
          rw [h1m_sq]; nlinarith [sq_nonneg (r - Real.cos θ),
            show 2 * r * Real.cos φ' ≤ 2 * r * Real.cos θ by nlinarith]
        nlinarith [sq_pos_of_pos hsinθ, norm_nonneg (1 - m)]) le_rfl
      linarith)

private lemma oymaVInvExp_on_baseNewArc {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {ξ : Circle} (hξ : ξ ∈ oymaBaseNewArc θ a) :
    1 - oymaW1Exp θ a (ξ : ℂ) ≠ 0 ∧ oymaVInvExp θ a (ξ : ℂ) ∈ Complex.slitPlane ∧
      (oymaVInvExp θ a (ξ : ℂ)).arg = π / 2 ∧
      (∃ y : ℝ, 0 < y ∧ oymaVInvExp θ a (ξ : ℂ) = (y : ℂ) * I ∧
        y * ‖1 - oymaW1Exp θ a (ξ : ℂ)‖ ^ 2 = 2 * ((ξ : ℂ).re + Real.cos (oymaDelta θ a))) ∧
      oymaMInvExp θ a (ξ : ℂ) = ((‖oymaVInvExp θ a (ξ : ℂ)‖ ^ oymaAlpha θ : ℝ) : ℂ) := by
  obtain ⟨hδpos, hδlt, _⟩ := oymaDelta_pos_lt hθ ha; let δ := oymaDelta θ a
  have hcos_sub := one_sub_cos_eq δ; have hz_sq := norm_circle_sq_eq ξ
  have h1z_gt : 4 * Real.sin (δ / 2) ^ 2 < ‖1 + (ξ : ℂ)‖ ^ 2 := by
    rw [oymaBaseNewArc_def, mem_ofPred_eq] at hξ
    have hp := pow_lt_pow_left₀ hξ (mul_nonneg zero_le_two
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))) two_ne_zero
    rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
  have hz_re_cos : 0 < (ξ : ℂ).re + Real.cos δ := by
    have h1z_sq : ‖1 + (ξ : ℂ)‖ ^ 2 = 2 + 2 * (ξ : ℂ).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hz_sq]
    nlinarith [hcos_sub]
  let u := oymaW1Exp θ a (ξ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u, oymaW1Exp]
    rw [norm_mul, norm_mul, Complex.norm_I, norm_oymaV0Exp θ a, one_mul, one_mul, Circle.norm_coe]
  have husq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
    have hconj : starRingEnd ℂ (oymaV0Exp θ a) * oymaV0Exp θ a = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_oymaV0Exp]; simp
    have hnegI : (-I * starRingEnd ℂ (oymaV0Exp θ a)) * (I * oymaV0Exp θ a) = 1 := by
      rw [show (-I * starRingEnd ℂ (oymaV0Exp θ a)) * (I * oymaV0Exp θ a) =
        (-I * I) * (starRingEnd ℂ (oymaV0Exp θ a) * oymaV0Exp θ a) by ring, hconj, mul_one]
      linear_combination -Complex.I_sq
    have hξ_eq : (ξ : ℂ) = -I * starRingEnd ℂ (oymaV0Exp θ a) := by
      calc (ξ : ℂ) = ((-I * starRingEnd ℂ (oymaV0Exp θ a)) * (I * oymaV0Exp θ a)) * (ξ : ℂ) := by
            rw [hnegI, one_mul]
        _ = (-I * starRingEnd ℂ (oymaV0Exp θ a)) * u := by dsimp [u, oymaW1Exp]; ring
        _ = -I * starRingEnd ℂ (oymaV0Exp θ a) := by rw [← h1, mul_one]
    have hre := congrArg Complex.re hξ_eq
    have hre_rhs : (-I * starRingEnd ℂ (oymaV0Exp θ a)).re = -Real.cos (oymaDelta θ a) := by
      dsimp [oymaV0Exp]; simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re, conj_im,
        add_re, add_im, ofReal_re, ofReal_im]; ring
    rw [hre_rhs] at hre; linarith
  have hcay_im : (1 + u) / (1 - u) = I * ((2 * u.im / ‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : (1 + u) * starRingEnd ℂ (1 - u) = I * ((2 * u.im : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp <;> nlinarith [husq]
    have hden : (1 - u) * starRingEnd ℂ (1 - u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_div_mul_right _ _ (conj_ne0 h1u_ne), hmul, hden, mul_div_assoc, Complex.ofReal_div]
  let y : ℝ := Real.sin δ * (2 * u.im / ‖1 - u‖ ^ 2) + Real.cos δ
  have hv_eq : oymaVInvExp θ a (ξ : ℂ) = (y : ℂ) * I := by
    dsimp [oymaVInvExp, y, δ]; rw [show oymaW1Exp θ a (ξ : ℂ) = u from rfl, hcay_im]; push_cast
    ring
  have hden_pos : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1u_ne)
  have h1u_sq : ‖1 - u‖ ^ 2 = 2 - 2 * u.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [husq]
  have hnum_eq : Real.sin δ * (2 * u.im) + Real.cos δ * ‖1 - u‖ ^ 2 =
      2 * ((ξ : ℂ).re + Real.cos δ) := by
    rw [h1u_sq]; have hsc := Real.sin_sq_add_cos_sq (oymaDelta θ a)
    dsimp [u, oymaW1Exp, oymaV0Exp, δ]
    simp only [mul_re, mul_im, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im]
    linear_combination 2 * (ξ : ℂ).re * hsc
  have hy_mul : y * ‖1 - u‖ ^ 2 = 2 * ((ξ : ℂ).re + Real.cos δ) := by
    dsimp [y]; field_simp [hden_pos.ne']; linarith [hnum_eq]
  have hy_pos : 0 < y := by nlinarith
  have hv_arg : (oymaVInvExp θ a (ξ : ℂ)).arg = π / 2 := by
    have hv_cs : oymaVInvExp θ a (ξ : ℂ) =
        (y : ℂ) * (Complex.cos ((π / 2 : ℝ) : ℂ) + Complex.sin ((π / 2 : ℝ) : ℂ) * I) := by
      rw [hv_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    exact hv_cs ▸ Complex.arg_mul_cos_add_sin_mul_I hy_pos
      ⟨by linarith [Real.pi_pos], by linarith⟩
  have hv_slit : oymaVInvExp θ a (ξ : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hv_eq]; simp [hy_pos.ne']))
  refine ⟨h1u_ne, hv_slit, hv_arg, ⟨y, hy_pos, hv_eq, hy_mul⟩, ?_⟩
  dsimp [oymaMInvExp, oymaPInvExp]
  rw [cpow_ofReal_eq_norm_rpow_mul_exp (Complex.slitPlane_ne_zero hv_slit), hv_arg,
    oymaAlpha_mul_pi_div_two, mul_left_comm, ← Complex.exp_add,
    show -I * ((π - θ / 2 : ℝ) : ℂ) + I * ((π - θ / 2 : ℝ) : ℂ) = 0 by ring,
    Complex.exp_zero, mul_one]

private lemma oymaPsiDomainExp_contains_ball_union_newArc {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2))
    (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2) :
    ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) ⊆ oymaPsiDomainExp θ a := by
  obtain ⟨_, _, hpi_div_α_gt⟩ := oymaAlpha_pos_lt hθ
  rintro z (hz_b | ⟨ξ, hξ, rfl⟩)
  · obtain ⟨h1w, _, hslit, harg_lt⟩ := oymaVInvExp_of_mem_ball hθ ha hz_b
    exact ⟨⟨h1w, hslit, abs_lt.mp (harg_lt.trans hpi_div_α_gt)⟩,
      oymaMInvExp_denom_ne_zero_of_mem_ball hθ ha ha_le hz_b⟩
  · obtain ⟨h1u_ne, hv_slit, hv_arg, ⟨y, hy_pos, hv_eq, _⟩, hm_eq⟩ :=
      oymaVInvExp_on_baseNewArc hθ ha hξ
    have hv_norm : 0 < ‖oymaVInvExp θ a (ξ : ℂ)‖ := by
      rw [hv_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hy_pos.le]; exact hy_pos
    refine ⟨⟨h1u_ne, hv_slit, abs_lt.mp (by
      rw [hv_arg, abs_of_pos (half_pos Real.pi_pos)]; exact hpi_div_α_gt)⟩, ?_⟩
    change (1 - oymaMInvExp θ a (ξ : ℂ)) + I * (a : ℂ) * (1 + oymaMInvExp θ a (ξ : ℂ)) ≠ 0
    rw [hm_eq]; intro h0; have him := congrArg Complex.im h0
    have hs_pos : 0 < ‖oymaVInvExp θ a (ξ : ℂ)‖ ^ oymaAlpha θ := Real.rpow_pos_of_pos hv_norm _
    simp only [add_im, sub_im, one_im, mul_im, mul_re, I_re, I_im, ofReal_re,
      ofReal_im, one_mul, zero_mul, add_zero, sub_zero, add_re, one_re, zero_im] at him
    nlinarith only [ha, hs_pos, him]

private lemma oymaDelta_small_bounds {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 4)) (ha : 0 < a) :
    θ ∈ Ioo 0 (π / 2) ∧ θ < 1 ∧ oymaBeta θ < 2 / 3 ∧ Real.arctan a ≤ a ∧
      0 < oymaDelta θ a ∧ oymaDelta θ a ≤ 4 / 3 * a := by
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ.1, by linarith only [hθ.2, Real.pi_pos]⟩
  have hβ2 : oymaBeta θ < 2 / 3 := by
    rw [oymaBeta_def, div_lt_div_iff₀ (by linarith only [hθ2.2, Real.pi_pos]) (by norm_num)]
    linarith only [hθ2.2]
  have harc_le : Real.arctan a ≤ a := Real.arctan_le_self ha.le
  exact ⟨hθ2, by linarith only [hθ.2, Real.pi_lt_four], hβ2, harc_le,
    (oymaDelta_pos_lt hθ2 ha).1, by
      have : oymaDelta θ a = 2 * oymaBeta θ * Real.arctan a := oymaDelta_def θ a
      nlinarith only [this, hβ2, harc_le, Real.arctan_pos.mpr ha]⟩

private lemma oymaMInvExp_polar_eq {θ : ℝ} {v : ℂ} (hv : v ≠ 0) :
    let ψ := oymaAlpha θ * v.arg - (π - θ / 2)
    Complex.exp (-I * ((π - θ / 2 : ℝ) : ℂ)) * v ^ ((oymaAlpha θ : ℝ) : ℂ) =
      ((‖v‖ ^ oymaAlpha θ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I) ∧
      Complex.exp ((ψ : ℂ) * I) = (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I := by
  intro ψ; refine ⟨?_, by rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]⟩
  rw [cpow_ofReal_eq_norm_rpow_mul_exp hv,
    show Complex.exp (-I * ((π - θ / 2 : ℝ) : ℂ)) * (((‖v‖ ^ oymaAlpha θ : ℝ) : ℂ) *
      Complex.exp (I * ((oymaAlpha θ * v.arg : ℝ) : ℂ))) = ((‖v‖ ^ oymaAlpha θ : ℝ) : ℂ) *
      (Complex.exp (I * ((oymaAlpha θ * v.arg : ℝ) : ℂ)) *
        Complex.exp (-I * ((π - θ / 2 : ℝ) : ℂ))) by ring, ← Complex.exp_add]
  congr 2; dsimp [ψ]; push_cast; ring

private lemma oymaVInvExp_pert_on_closedBall {θ a d : ℝ} (hθ : θ ∈ Ioo 0 (π / 4)) (hd0 : 0 < d)
    (ha : 0 < a) (ha_le : a ≤ (θ / 1024) * d) {ξ : Circle} (hdξ : d ≤ ‖1 + (ξ : ℂ)‖) :
    let r_b := (θ / 512) * d; let s := ‖1 + (ξ : ℂ)‖; let δ := oymaDelta θ a
    ∃ y : ℝ, 1 / 3 < y ∧ |y - 1| ≤ 4 * a / s ∧
      y * ‖1 - oymaW1Exp θ a (ξ : ℂ)‖ ^ 2 = 2 * ((ξ : ℂ).re + Real.cos δ) ∧
      ‖1 - oymaW1Exp θ a (ξ : ℂ)‖ ≤ (193 / 192) * s ∧ 2 + 2 * (ξ : ℂ).re = s ^ 2 ∧
      ‖1 - oymaW1Exp θ a (ξ : ℂ)‖ ^ 2 * (y - 1) = -4 * Real.sin (δ / 2) *
        (Real.sin (δ / 2) * (1 - (ξ : ℂ).re) + Real.cos (δ / 2) * (ξ : ℂ).im) ∧
      ∀ w ∈ closedBall (ξ : ℂ) r_b,
        1 - oymaW1Exp θ a w ≠ 0 ∧ (3 / 4) * s ≤ ‖1 - oymaW1Exp θ a w‖ ∧
        ‖oymaVInvExp θ a w - (y : ℂ) * I‖ ≤ (32 / 9) * Real.sin δ * r_b / s ^ 2 ∧
        ‖oymaVInvExp θ a w - (y : ℂ) * I‖ ≤ θ / 10000 ∧
        ‖oymaVInvExp θ a w - (y : ℂ) * I‖ ≤ a / s ∧ 0 < (oymaVInvExp θ a w).im ∧
        oymaVInvExp θ a w ∈ Complex.slitPlane ∧
        |(oymaVInvExp θ a w).arg - π / 2| ≤ 2 * π * |(oymaVInvExp θ a w).re| ∧
        |(oymaVInvExp θ a w).arg - π / 2| < θ / 4 ∧
        (oymaVInvExp θ a w).arg ∈ Ioo (-(π / oymaAlpha θ)) (π / oymaAlpha θ) := by
  intro r_b s δ
  have hrb_eq : (θ / 512) * d = r_b := rfl; have hs_eq : ‖1 + (ξ : ℂ)‖ = s := rfl
  have hδ_eq : oymaDelta θ a = δ := rfl
  obtain ⟨hθ2, hθ1, _, _, hδ_pos, hδ_le_a⟩ := oymaDelta_small_bounds hθ ha
  rw [hs_eq] at hdξ; rw [hδ_eq] at hδ_pos hδ_le_a
  have hs_pos : 0 < s := hd0.trans_le hdξ
  have hs_le : s ≤ 2 := (norm_add_le (1 : ℂ) (ξ : ℂ)).trans_eq
    (by rw [norm_one, Circle.norm_coe]; norm_num)
  have has : a ≤ s / 1024 := by nlinarith only [ha, ha_le, hdξ, hθ.1, hθ1, hd0]
  have hδ_le_s : δ ≤ s / 192 := by linarith only [hδ_le_a, has, hs_pos]
  have hsin_le_half : 2 * Real.sin (δ / 2) ≤ δ := by
    linarith only [Real.sin_le (show 0 ≤ δ / 2 by positivity)]
  have hnewArc : ξ ∈ oymaBaseNewArc θ a := by
    rw [oymaBaseNewArc_def, mem_ofPred_eq]; change 2 * Real.sin (δ / 2) < s
    linarith only [hsin_le_half, hδ_le_s, hs_pos]
  obtain ⟨h1u_ne, _, _, ⟨y, _, hvξ_eq, hy_mul⟩, _⟩ := oymaVInvExp_on_baseNewArc hθ2 ha hnewArc
  rw [hδ_eq] at hy_mul; have hcos_sub := one_sub_cos_eq δ
  have hsin_half_nn : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith only [hδ_le_s, hs_le, Real.pi_gt_three])
  set u := oymaW1Exp θ a (ξ : ℂ)
  have hIv0_sub : ‖I * oymaV0Exp θ a + 1‖ ≤ δ := by
    have heq : I * oymaV0Exp θ a + 1 = ((1 - Real.cos δ : ℝ) : ℂ) + I * (Real.sin δ : ℂ) := by
      dsimp [oymaV0Exp, δ]; refine Complex.ext ?_ ?_ <;> simp; ring
    have hsq : ‖I * oymaV0Exp θ a + 1‖ ^ 2 = (2 * Real.sin (δ / 2)) ^ 2 := by
      rw [heq]; have hsc := Real.sin_sq_add_cos_sq δ
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, I_re, I_im]; nlinarith only [hcos_sub, hsc]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (hsq.trans_le (pow_le_pow_left₀ (by positivity) hsin_le_half 2))
  have h1u_lo : (191 / 192) * s ≤ ‖1 - u‖ := by
    have htri := norm_add_le (1 - u) ((I * oymaV0Exp θ a + 1) * (ξ : ℂ))
    rw [show (1 - u) + (I * oymaV0Exp θ a + 1) * (ξ : ℂ) = 1 + (ξ : ℂ) by
      dsimp [u, oymaW1Exp]; ring, norm_mul, Circle.norm_coe, mul_one, hs_eq] at htri
    linarith only [htri, hIv0_sub, hδ_le_s]
  have h1u_hi : ‖1 - u‖ ≤ (193 / 192) * s := by
    have htri := norm_sub_le (1 + (ξ : ℂ)) ((I * oymaV0Exp θ a + 1) * (ξ : ℂ))
    rw [show (1 + (ξ : ℂ)) - (I * oymaV0Exp θ a + 1) * (ξ : ℂ) = 1 - u by
      dsimp [u, oymaW1Exp]; ring, norm_mul, Circle.norm_coe, mul_one, hs_eq] at htri
    linarith only [htri, hIv0_sub, hδ_le_s]
  have hξsq_norm := norm_circle_sq_eq ξ
  have hs_sq : 2 + 2 * (ξ : ℂ).re = s ^ 2 := by
    dsimp [s]; simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im,
      zero_add]; nlinarith only [hξsq_norm]
  have hsin_double : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    have := Real.sin_two_mul (δ / 2); rwa [show 2 * (δ / 2) = δ by ring] at this
  have h1u_re_eq : u.re = -Real.cos δ * (ξ : ℂ).re - Real.sin δ * (ξ : ℂ).im := by
    dsimp [u, oymaW1Exp, oymaV0Exp]
    simp only [mul_re, mul_im, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  have h1u_sq_eq : ‖1 - u‖ ^ 2 = 2 - 2 * u.re := by
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [show u = oymaW1Exp θ a (ξ : ℂ) from rfl, oymaW1Exp, norm_mul, norm_mul, Complex.norm_I,
        norm_oymaV0Exp, one_mul, one_mul, Circle.norm_coe, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at hu_sq ⊢; simp; linarith only [hu_sq]
  have hy_sub_one : ‖1 - u‖ ^ 2 * (y - 1) = -4 * Real.sin (δ / 2) *
      (Real.sin (δ / 2) * (1 - (ξ : ℂ).re) + Real.cos (δ / 2) * (ξ : ℂ).im) := by
    rw [show ‖1 - u‖ ^ 2 * (y - 1) = y * ‖1 - u‖ ^ 2 - ‖1 - u‖ ^ 2 by ring,
      hy_mul, h1u_sq_eq, h1u_re_eq]
    linear_combination -2 * (1 - (ξ : ℂ).re) * hcos_sub - 2 * (ξ : ℂ).im * hsin_double
  have hy_err : |y - 1| ≤ 4 * a / s := by
    have hξre_le : |(ξ : ℂ).re| ≤ 1 :=
      (Complex.abs_re_le_norm (ξ : ℂ)).trans_eq (Circle.norm_coe ξ)
    have hξim_le : |(ξ : ℂ).im| ≤ s := le_of_pow_le_pow_left₀ two_ne_zero hs_pos.le
      (by rw [sq_abs]; nlinarith only [hξsq_norm, hs_sq, sq_nonneg (1 - (ξ : ℂ).re)])
    have h1 : |Real.sin (δ / 2) * (1 - (ξ : ℂ).re)| ≤ s / 768 := by
      rw [abs_mul, abs_of_nonneg hsin_half_nn,
        abs_of_nonneg (by linarith only [(abs_le.mp hξre_le).2])]
      have hs' : Real.sin (δ / 2) ≤ s / 1536 := by
        linarith only [Real.sin_le (show 0 ≤ δ / 2 by positivity), hδ_le_a, has]
      nlinarith only [hs', (abs_le.mp hξre_le).1, hsin_half_nn, (abs_le.mp hξre_le).2]
    have h2 : |Real.cos (δ / 2) * (ξ : ℂ).im| ≤ s := by
      rw [abs_mul]; nlinarith only [Real.abs_cos_le_one (δ / 2), hξim_le, abs_nonneg (ξ : ℂ).im]
    have hfac : |Real.sin (δ / 2) * (1 - (ξ : ℂ).re) + Real.cos (δ / 2) * (ξ : ℂ).im| ≤
        (513 / 512) * s := (abs_add_le _ _).trans (by linarith only [h1, h2, hs_pos])
    have hprod := mul_le_mul (by linarith only [hsin_le_half, hδ_le_a] :
      4 * Real.sin (δ / 2) ≤ 8 / 3 * a) hfac (abs_nonneg _) (by positivity)
    have hden_ge : (3 / 4) * s ^ 2 ≤ ‖1 - u‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1u_lo 2; nlinarith only [this, sq_nonneg s]
    have hmul_abs : ‖1 - u‖ ^ 2 * |y - 1| = 4 * Real.sin (δ / 2) *
        |Real.sin (δ / 2) * (1 - (ξ : ℂ).re) + Real.cos (δ / 2) * (ξ : ℂ).im| := by
      have h := congrArg abs hy_sub_one
      simpa [abs_mul, abs_of_nonneg hsin_half_nn] using h
    have hstep1 : (3 / 4) * s ^ 2 * |y - 1| ≤ 3 * a * s := by
      nlinarith only [mul_le_mul_of_nonneg_right hden_ge (abs_nonneg (y - 1)), hmul_abs,
        hprod, mul_pos ha hs_pos]
    rw [le_div_iff₀ hs_pos]; nlinarith only [hstep1, hs_pos]
  have hy_lo : 1 / 3 < y := by
    have h4as : 4 * a / s ≤ 1 / 256 := by rw [div_le_iff₀ hs_pos]; linarith only [has]
    linarith only [(abs_le.mp hy_err).1, hy_err, h4as]
  have hrb_nn : 0 ≤ r_b := hrb_eq ▸ mul_nonneg (by linarith only [hθ.1]) hd0.le
  have hrb_le_s : r_b ≤ (θ / 512) * s :=
    hrb_eq ▸ mul_le_mul_of_nonneg_left hdξ (by linarith only [hθ.1])
  have hrb_lt : r_b ≤ s / 512 := by nlinarith only [hrb_le_s, hθ1, hs_pos]
  have hsinδ_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le
    (by linarith only [hδ_le_s, hs_le, Real.pi_gt_three])
  have hsinδ_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
  refine ⟨y, hy_lo, hy_err, hy_mul, h1u_hi, hs_sq, hy_sub_one, fun w hw ↦ ?_⟩
  set uw := oymaW1Exp θ a w; set vw := oymaVInvExp θ a w
  have hw_dist : ‖w - (ξ : ℂ)‖ ≤ r_b := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
  have hw1_diff : ‖uw - u‖ = ‖w - (ξ : ℂ)‖ := by
    rw [show uw - u = I * oymaV0Exp θ a * (w - (ξ : ℂ)) by dsimp [uw, u, oymaW1Exp]; ring,
      norm_mul, norm_mul, Complex.norm_I, norm_oymaV0Exp, one_mul, one_mul]
  have h1w_lo : (3 / 4) * s ≤ ‖1 - uw‖ := by
    have htri := norm_add_le (1 - uw) (uw - u)
    rw [show (1 - uw) + (uw - u) = 1 - u by ring, hw1_diff] at htri
    linarith only [htri, h1u_lo, hw_dist, hrb_lt, hs_pos]
  have h1w_ne : 1 - uw ≠ 0 := norm_pos_iff.mp (by linarith only [h1w_lo, hs_pos])
  have hv_pert : ‖vw - (y : ℂ) * I‖ ≤ (32 / 9) * Real.sin δ * r_b / s ^ 2 := by
    have hv_sub : vw - oymaVInvExp θ a (ξ : ℂ) =
        (Real.sin δ : ℂ) * (2 * (uw - u) / ((1 - uw) * (1 - u))) := by
      have hsub : (1 + uw) / (1 - uw) - (1 + u) / (1 - u) =
          2 * (uw - u) / ((1 - uw) * (1 - u)) := by
        field_simp [h1w_ne, h1u_ne]; ring
      change (Real.sin δ : ℂ) * ((1 + uw) / (1 - uw)) + I * (Real.cos δ : ℂ) -
        ((Real.sin δ : ℂ) * ((1 + u) / (1 - u)) + I * (Real.cos δ : ℂ)) = _
      linear_combination (Real.sin δ : ℂ) * hsub
    rw [← hvξ_eq, hv_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsinδ_nn, norm_div,
      norm_mul, Complex.norm_ofNat, norm_mul, hw1_diff, ← mul_div_assoc]
    have hprod_ge : (9 / 16) * s ^ 2 ≤ ‖1 - uw‖ * ‖1 - u‖ := by
      nlinarith only [mul_le_mul h1w_lo (by linarith only [h1u_lo, hs_pos] :
        (3 / 4) * s ≤ ‖1 - u‖) (by positivity) (norm_nonneg _)]
    rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h1w_ne) (norm_pos_iff.mpr h1u_ne))
      (sq_pos_of_pos hs_pos)]
    have hnum := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw_dist zero_le_two) hsinδ_nn) (sq_nonneg s)
    linarith only [hnum, mul_le_mul_of_nonneg_left hprod_ge
      (by positivity : 0 ≤ (32 / 9) * Real.sin δ * r_b)]
  have hv_pert_θ : ‖vw - (y : ℂ) * I‖ ≤ θ / 10000 := hv_pert.trans (by
    have h1 := mul_le_mul (hsinδ_le.trans hδ_le_s) hrb_le_s hrb_nn (by positivity)
    rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]; nlinarith only [h1, hθ.1, sq_nonneg s])
  have hv_pert_as : ‖vw - (y : ℂ) * I‖ ≤ a / s := hv_pert.trans (by
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (hsinδ_le.trans hδ_le_a) hrb_lt hrb_nn
      (mul_nonneg (by norm_num) ha.le)) hs_pos.le
    rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
    linarith only [h2, mul_nonneg ha.le (sq_nonneg s)])
  have hv_im_gt : 1 / 4 < vw.im := by
    have him := (Complex.abs_im_le_norm (vw - (y : ℂ) * I)).trans hv_pert_θ
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
      add_zero] at him; linarith only [(abs_le.mp him).1, hy_lo, hθ1]
  have hv_im_pos : 0 < vw.im := by linarith only [hv_im_gt]
  have hv_re_bd : |vw.re| ≤ ‖vw - (y : ℂ) * I‖ := by
    simpa [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] using
      Complex.abs_re_le_norm (vw - (y : ℂ) * I)
  have hv_slit : vw ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hv_im_pos.ne')
  have hv_arg_Ioo : vw.arg ∈ Ioo 0 π := by
    have hm := Complex.arg_mem_Ioc vw
    have hsin_pos : 0 < Real.sin vw.arg := by
      have hcs := congrArg Complex.im (Complex.norm_mul_cos_add_sin_mul_I vw)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hcs
      simp only [mul_im, ofReal_re, add_im, I_re, I_im, ofReal_im, mul_zero, zero_mul,
        add_zero] at hcs
      nlinarith only [hcs, hv_im_pos, norm_pos_iff.mpr (Complex.slitPlane_ne_zero hv_slit)]
    refine ⟨?_, lt_of_le_of_ne hm.2 fun hpi ↦ by
      rw [hpi, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos⟩
    by_contra! hle
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith only [hm.1])
    rw [Real.sin_neg] at hsn; linarith only [hsn, hsin_pos]
  have harg_diff : |vw.arg - π / 2| ≤ 2 * π * |vw.re| := by
    have hre_eq : vw.re = ‖vw‖ * (-Real.sin (vw.arg - π / 2)) := by
      have hcs := congrArg Complex.re (Complex.norm_mul_cos_add_sin_mul_I vw)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hcs
      simp only [mul_re, ofReal_re, add_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
        add_zero] at hcs; rw [Real.sin_sub_pi_div_two, neg_neg]; exact hcs.symm
    have hsin_abs : |Real.sin (vw.arg - π / 2)| ≤ 4 * |vw.re| := by
      have h1 : ‖vw‖ * |Real.sin (vw.arg - π / 2)| = |vw.re| := by
        rw [hre_eq, abs_mul, abs_neg,
          abs_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hv_slit))]
      nlinarith only [h1, hv_im_gt.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _)),
        abs_nonneg (Real.sin (vw.arg - π / 2))]
    have hjor : 2 / π * |vw.arg - π / 2| ≤ |Real.sin (vw.arg - π / 2)| := by
      rcases le_or_gt 0 (vw.arg - π / 2) with hnn | hneg
      · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn
            (by linarith only [hv_arg_Ioo.2, Real.pi_pos]))]
        exact Real.mul_le_sin hnn (by linarith only [hv_arg_Ioo.2, Real.pi_pos])
      · rw [abs_of_neg hneg, ← abs_neg (Real.sin _), ← Real.sin_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hneg])
            (by linarith only [hv_arg_Ioo.1, Real.pi_pos]))]
        exact Real.mul_le_sin (by linarith only [hneg])
          (by linarith only [hv_arg_Ioo.1, Real.pi_pos])
    rw [show |vw.arg - π / 2| = (π / 2) * (2 / π * |vw.arg - π / 2|) by
      field_simp [Real.pi_ne_zero]]
    linarith only [mul_le_mul_of_nonneg_left (hjor.trans hsin_abs) (by positivity : 0 ≤ π / 2)]
  have hdiff_lt : |vw.arg - π / 2| < θ / 4 := by
    nlinarith only [harg_diff, hv_re_bd.trans hv_pert_θ, Real.pi_lt_four, Real.pi_pos, hθ.1]
  have hpi_div_α_ge : π / 2 + θ / 4 < π / oymaAlpha θ := by
    rw [oymaAlpha_def, div_div_eq_mul_div, lt_div_iff₀ (by linarith only [hθ.2, Real.pi_pos])]
    nlinarith only [Real.pi_gt_three, hθ.1, hθ.2]
  exact ⟨h1w_ne, h1w_lo, hv_pert, hv_pert_θ, hv_pert_as, hv_im_pos, hv_slit, harg_diff, hdiff_lt,
    ⟨by linarith only [hv_arg_Ioo.1, Real.pi_pos, hpi_div_α_ge, hθ.1],
     by linarith only [(abs_lt.mp hdiff_lt).2, hpi_div_α_ge]⟩⟩

private lemma oymaPsiDomainExp_contains_closedBall {θ a d : ℝ} (hθ : θ ∈ Ioo 0 (π / 4))
    (hd0 : 0 < d) (hd2 : d ≤ 2) (ha : 0 < a) (ha_le : a ≤ (θ / 1024) * d)
    {ξ : Circle} (hdξ : d ≤ ‖1 + (ξ : ℂ)‖) :
    closedBall (ξ : ℂ) ((θ / 512) * d) ⊆ oymaPsiDomainExp θ a ∧
      ∀ w ∈ closedBall (ξ : ℂ) ((θ / 512) * d), 0 < (oymaVInvExp θ a w).im := by
  obtain ⟨hθ2, hθ1, _, _, hδ_pos, hδ_le_a⟩ := oymaDelta_small_bounds hθ ha
  set r_b : ℝ := (θ / 512) * d with hrb_eq; set s : ℝ := ‖1 + (ξ : ℂ)‖ with hs_eq
  set δ : ℝ := oymaDelta θ a with hδ_eq
  have hs_pos : 0 < s := hd0.trans_le hdξ
  have hs_le : s ≤ 2 := (norm_add_le (1 : ℂ) (ξ : ℂ)).trans_eq
    (by rw [norm_one, Circle.norm_coe]; norm_num)
  have has : a ≤ s / 1024 := by nlinarith only [ha, ha_le, hdξ, hθ.1, hθ1, hd0]
  have hδ_le_s : δ ≤ s / 192 := by linarith only [hδ_le_a, has, hs_pos]
  have hrb_nn : 0 ≤ r_b := hrb_eq ▸ mul_nonneg (by linarith only [hθ.1]) hd0.le
  have hrb_lt : r_b ≤ s / 512 := by
    have := hrb_eq ▸ mul_le_mul_of_nonneg_left hdξ (by linarith only [hθ.1])
    nlinarith only [this, hθ1, hs_pos]
  have hsinδ_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le
    (by linarith only [hδ_le_s, hs_le, Real.pi_gt_three])
  have hsinδ_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
  obtain ⟨y, hy_lo, _, _, h1u_hi, hξsq, hy_sub_one, hpert⟩ :=
    oymaVInvExp_pert_on_closedBall hθ hd0 ha ha_le (hs_eq ▸ hdξ)
  rw [← hs_eq] at h1u_hi hξsq; rw [← hδ_eq] at hy_sub_one
  have hα_pos : 0 < oymaAlpha θ := (oymaAlpha_pos_lt hθ2).1
  have hmain : ∀ w ∈ closedBall (ξ : ℂ) r_b,
      w ∈ oymaPsiDomainExp θ a ∧ 0 < (oymaVInvExp θ a w).im := fun w hw ↦ by
    obtain ⟨h1w_ne, _, hv_pert, _, _, hv_im, hv_slit, harg_diff, _, hv_arg_mem⟩ :=
      hpert w (hrb_eq ▸ hw)
    rw [← hδ_eq, ← hrb_eq, ← hs_eq] at hv_pert
    set vw := oymaVInvExp θ a w; set mw := oymaMInvExp θ a w
    have hm_denom_ne : (1 - mw) + I * (a : ℂ) * (1 + mw) ≠ 0 := by
      rcases le_or_gt s 1 with hs1 | hs1
      · have hξim_ge : 3 / 4 * s ≤ |(ξ : ℂ).im| :=
          le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _)
            (by rw [sq_abs]; nlinarith only [norm_circle_sq_eq ξ, hξsq,
              (show s ^ 2 ≤ 1 by nlinarith only [hs1, hs_pos]), sq_nonneg s])
        have hcos_half : 99 / 100 ≤ Real.cos (δ / 2) := by
          nlinarith only [Real.one_sub_sq_div_two_le_cos (x := δ / 2),
            (show δ ≤ 1 / 96 by linarith only [hδ_le_s, hs_le]), hδ_pos]
        have hsin_half_nn : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by positivity) (by linarith only [hδ_le_s, hs_le, Real.pi_gt_three])
        have hsin_double : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
          have := Real.sin_two_mul (δ / 2); rwa [show 2 * (δ / 2) = δ by ring] at this
        have hterm1 : |Real.sin (δ / 2) * (1 - (ξ : ℂ).re)| ≤ δ := by
          have hξre := (Complex.abs_re_le_norm (ξ : ℂ)).trans_eq (Circle.norm_coe ξ)
          rw [abs_mul, abs_of_nonneg hsin_half_nn,
            abs_of_nonneg (by linarith only [(abs_le.mp hξre).2])]
          nlinarith only [Real.sin_le (show 0 ≤ δ / 2 by positivity), hsin_half_nn,
            (abs_le.mp hξre).1, hδ_pos]
        have hterm2 : 1 / 2 * s ≤ |Real.cos (δ / 2) * (ξ : ℂ).im| := by
          rw [abs_mul, abs_of_nonneg (by linarith only [hcos_half])]
          nlinarith only [hcos_half, hξim_ge, hs_pos]
        have hsum_abs : 1 / 3 * s ≤
            |Real.sin (δ / 2) * (1 - (ξ : ℂ).re) + Real.cos (δ / 2) * (ξ : ℂ).im| := by
          have htri := abs_sub_abs_le_abs_sub (Real.cos (δ / 2) * (ξ : ℂ).im)
            (-(Real.sin (δ / 2) * (1 - (ξ : ℂ).re)))
          rw [sub_neg_eq_add, abs_neg, add_comm] at htri
          linarith only [htri, hterm1, hterm2, hδ_le_s, hs_pos, le_abs_self
            (Real.sin (δ / 2) * (1 - (ξ : ℂ).re) + Real.cos (δ / 2) * (ξ : ℂ).im)]
        have hy_sub_ge : (3 / 4) * Real.sin (δ / 2) / s ≤ |y - 1| := by
          have h1u_le : ‖1 - oymaW1Exp θ a (ξ : ℂ)‖ ≤ (4 / 3) * s := by
            linarith only [h1u_hi, hs_pos]
          have h1u_sq_le : ‖1 - oymaW1Exp θ a (ξ : ℂ)‖ ^ 2 ≤ (16 / 9) * s ^ 2 := by
            nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1u_le 2]
          have hmul_abs : ‖1 - oymaW1Exp θ a (ξ : ℂ)‖ ^ 2 * |y - 1| = 4 * Real.sin (δ / 2) *
              |Real.sin (δ / 2) * (1 - (ξ : ℂ).re) + Real.cos (δ / 2) * (ξ : ℂ).im| := by
            have h := congrArg abs hy_sub_one; simpa [abs_mul, abs_of_nonneg hsin_half_nn] using h
          have h1 : 4 * Real.sin (δ / 2) * (1 / 3 * s) ≤
              ‖1 - oymaW1Exp θ a (ξ : ℂ)‖ ^ 2 * |y - 1| :=
            hmul_abs ▸ mul_le_mul_of_nonneg_left hsum_abs (by positivity)
          rw [div_le_iff₀' hs_pos]
          nlinarith only [h1, mul_le_mul_of_nonneg_right h1u_sq_le (abs_nonneg (y - 1)), hs_pos]
        have hv_pert_sin : ‖vw - (y : ℂ) * I‖ < |y - 1| / 2 := by
          have hsin_lt : ‖vw - (y : ℂ) * I‖ ≤ (64 / 9) * Real.sin (δ / 2) * r_b / s ^ 2 :=
            hv_pert.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
              have : Real.sin δ ≤ 2 * Real.sin (δ / 2) := by
                rw [hsin_double]; nlinarith only [Real.cos_le_one (δ / 2), hsin_half_nn]
              linarith only [this]) hrb_nn) (sq_nonneg s))
          have h512 : (64 / 9) * Real.sin (δ / 2) * r_b / s ^ 2 ≤
              (1 / 72) * (Real.sin (δ / 2) / s) := by
            rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
            have h1 := mul_le_mul_of_nonneg_left hrb_lt
              (by positivity : 0 ≤ (64 / 9) * Real.sin (δ / 2))
            have h2 : (1 / 72) * (Real.sin (δ / 2) / s) * s ^ 2 =
                (1 / 72) * Real.sin (δ / 2) * s := by field_simp [hs_pos.ne']
            linarith only [h1, h2]
          have hsin_pos2 := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos)
            (by linarith only [hδ_le_s, hs_le, Real.pi_gt_three])
          linarith only [hsin_lt, h512, show (3 / 4) * (Real.sin (δ / 2) / s) ≤ |y - 1| by
            simpa [mul_div_assoc] using hy_sub_ge, div_pos hsin_pos2 hs_pos]
        have hv_norm_ne : ‖vw‖ ≠ 1 := by
          have htri := abs_norm_sub_norm_le vw ((y : ℂ) * I)
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith only [hy_lo])] at htri
          intro h1; rw [h1, abs_sub_comm] at htri
          linarith only [htri, hv_pert_sin, abs_nonneg (y - 1)]
        have hm_norm_ne : ‖mw‖ ≠ 1 := by
          obtain ⟨hm_p, _⟩ := oymaMInvExp_polar_eq (θ := θ) (Complex.slitPlane_ne_zero hv_slit)
          have hm_norm : ‖mw‖ = ‖vw‖ ^ oymaAlpha θ := by
            dsimp [mw, oymaMInvExp, oymaPInvExp]
            rw [hm_p, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          intro h1; rw [hm_norm] at h1
          rcases lt_trichotomy ‖vw‖ 1 with hlt | heq | hgt
          · exact (Real.rpow_lt_one (norm_nonneg _) hlt hα_pos).ne h1
          · exact hv_norm_ne heq
          · exact (Real.one_lt_rpow hgt hα_pos).ne' h1
        intro h0
        have hnorm := congrArg norm
          (show (1 - I * (a : ℂ)) * mw = 1 + I * (a : ℂ) by linear_combination -h0)
        rw [show (1 : ℂ) - I * (a : ℂ) = starRingEnd ℂ ((1 : ℂ) + I * (a : ℂ)) by
            simp [sub_eq_add_neg], norm_mul, Complex.norm_conj, mul_comm _ ‖mw‖] at hnorm
        have hpos : 0 < ‖(1 : ℂ) + I * (a : ℂ)‖ := norm_pos_iff.mpr fun h ↦ by
          have hre := congrArg Complex.re h; simp at hre
        exact hm_norm_ne (mul_right_cancel₀ hpos.ne' (hnorm.trans (one_mul _).symm))
      · have hre_a : |vw.re| ≤ a / 24 := by
          have h2 : (32 / 9) * Real.sin δ * r_b / s ^ 2 ≤ 8 * Real.sin δ * r_b := by
            rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
            nlinarith only [(show 1 ≤ s ^ 2 by nlinarith only [hs1]), mul_nonneg hsinδ_nn hrb_nn]
          have h3 := mul_le_mul (by linarith only [hsinδ_le.trans hδ_le_a] : 8 * Real.sin δ ≤
            8 * (4 / 3 * a)) (by nlinarith only [hrb_eq, hθ1, hd2, hd0] : r_b ≤ 1 / 256) hrb_nn
            (by positivity)
          have hre' : |vw.re| ≤ ‖vw - (y : ℂ) * I‖ := by
            simpa [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] using
              Complex.abs_re_le_norm (vw - (y : ℂ) * I)
          linarith only [hre', hv_pert, h2, h3]
        set ψ : ℝ := oymaAlpha θ * vw.arg - (π - θ / 2)
        have hψ_lt : |ψ| ≤ 2 / 3 * a := by
          have harg_le := harg_diff.trans (mul_le_mul_of_nonneg_left hre_a (by positivity))
          rw [show ψ = oymaAlpha θ * (vw.arg - π / 2) by
            dsimp [ψ]; rw [mul_sub, oymaAlpha_mul_pi_div_two], abs_mul, abs_of_pos hα_pos]
          nlinarith only [mul_le_mul (oymaAlpha_pos_lt hθ2).2.1.le harg_le (abs_nonneg _)
            zero_le_two, Real.pi_lt_four, ha]
        set r_m : ℝ := ‖vw‖ ^ oymaAlpha θ; have hv_ne := Complex.slitPlane_ne_zero hv_slit
        have hrm_pos : 0 < r_m := Real.rpow_pos_of_pos (norm_pos_iff.mpr hv_ne) _
        obtain ⟨hm_p, hm_c⟩ := oymaMInvExp_polar_eq (θ := θ) hv_ne
        have hm_eq : mw = (r_m : ℂ) * ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I) := by
          dsimp [mw, oymaMInvExp, oymaPInvExp, r_m, ψ]; rw [hm_p, hm_c]
        have ha_small : a < 1 / 500 := by nlinarith only [ha_le, hθ1, hd2, hd0]
        have hm_re : 9 / 10 * r_m ≤ mw.re := by
          have hcos : 9 / 10 ≤ Real.cos ψ := by
            have hψ_sq : ψ ^ 2 ≤ (1 / 500) ^ 2 := by
              rw [← sq_abs ψ]
              exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hψ_lt, ha_small]) 2
            linarith only [Real.one_sub_sq_div_two_le_cos (x := ψ), hψ_sq]
          rw [hm_eq]; simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
            sub_zero, add_zero, zero_mul]
          linarith only [mul_le_mul_of_nonneg_left hcos hrm_pos.le]
        have hm_im : mw.im ≤ 2 / 3 * a * r_m := by
          have him : mw.im = r_m * Real.sin ψ := by
            rw [hm_eq]; simp only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
              zero_add, add_zero, zero_mul, mul_one]
          rw [him, mul_comm (2 / 3 * a) r_m]
          exact mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (Real.abs_sin_le_abs.trans hψ_lt)) hrm_pos.le
        intro h0; have him := congrArg Complex.im h0
        simp only [add_im, sub_im, one_im, mul_im, mul_re, I_re, I_im, ofReal_re,
          ofReal_im, one_mul, zero_mul, sub_zero, add_re, one_re, zero_im] at him
        nlinarith only [him, ha, ha_small, hm_re, hm_im, hrm_pos]
    exact ⟨⟨⟨h1w_ne, hv_slit, hv_arg_mem⟩, hm_denom_ne⟩, hv_im⟩
  exact ⟨fun w hw ↦ (hmain w hw).1, fun w hw ↦ (hmain w hw).2⟩

private lemma oymaBasePsi_reflection {θ a : ℝ} {w : ℂ} (hw0 : w ≠ 0)
    (hw1 : 1 - oymaW1Exp θ a w ≠ 0) (hz1 : 1 - oymaW1Exp θ a ((starRingEnd ℂ w)⁻¹) ≠ 0)
    (hw_im : 0 < (oymaVInvExp θ a w).im)
    (hDw : (1 - oymaMInvExp θ a w) + I * (a : ℂ) * (1 + oymaMInvExp θ a w) ≠ 0)
    (hDz : (1 - oymaMInvExp θ a ((starRingEnd ℂ w)⁻¹)) +
      I * (a : ℂ) * (1 + oymaMInvExp θ a ((starRingEnd ℂ w)⁻¹)) ≠ 0) :
    let z := (starRingEnd ℂ w)⁻¹
    oymaBasePsi θ a z ≠ 0 ∧ oymaBasePsi θ a w = (starRingEnd ℂ (oymaBasePsi θ a z))⁻¹ := by
  intro z
  have hu0_conj : starRingEnd ℂ (I * oymaV0Exp θ a) * (I * oymaV0Exp θ a) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_I,
      norm_oymaV0Exp, one_mul]; simp
  have hw1_prod : oymaW1Exp θ a w * starRingEnd ℂ (oymaW1Exp θ a z) = 1 := by
    dsimp [oymaW1Exp, z]; simp only [map_mul, map_inv₀, starRingEnd_self_apply]
    rw [show (I * oymaV0Exp θ a * w) * (starRingEnd ℂ I * starRingEnd ℂ (oymaV0Exp θ a) * w⁻¹) =
      (starRingEnd ℂ (I * oymaV0Exp θ a) * (I * oymaV0Exp θ a)) * (w * w⁻¹) by
        simp only [map_mul]; ring, hu0_conj, mul_inv_cancel₀ hw0, mul_one]
  have hconj_hz1 : 1 - starRingEnd ℂ (oymaW1Exp θ a z) ≠ 0 := by
    rw [show 1 - starRingEnd ℂ (oymaW1Exp θ a z) = starRingEnd ℂ (1 - oymaW1Exp θ a z) by simp]
    exact conj_ne0 hz1
  have hcay_conj : starRingEnd ℂ ((1 + oymaW1Exp θ a z) / (1 - oymaW1Exp θ a z)) =
      -((1 + oymaW1Exp θ a w) / (1 - oymaW1Exp θ a w)) := by
    simp only [map_div₀, map_add, map_sub, map_one]
    rw [← neg_div, div_eq_div_iff hconj_hz1 hw1]; linear_combination -2 * hw1_prod
  have hvw_eq : oymaVInvExp θ a w = -starRingEnd ℂ (oymaVInvExp θ a z) := by
    dsimp [oymaVInvExp]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hcay_conj]; ring
  have hvz_im : 0 < (oymaVInvExp θ a z).im := by
    have him := congrArg Complex.im hvw_eq; simp only [neg_im, conj_im, neg_neg] at him
    exact him ▸ hw_im
  have hvz_ne : oymaVInvExp θ a z ≠ 0 := fun h ↦ by rw [h, zero_im] at hvz_im; linarith
  have hvw_ne : oymaVInvExp θ a w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw_im; linarith
  have hvw_norm : ‖oymaVInvExp θ a w‖ = ‖oymaVInvExp θ a z‖ := by
    rw [hvw_eq, norm_neg, Complex.norm_conj]
  have hvw_arg : (oymaVInvExp θ a w).arg = π - (oymaVInvExp θ a z).arg := by
    have hre := congrArg Complex.re hvw_eq; simp only [neg_re, conj_re] at hre
    rw [Complex.arg_of_im_pos hw_im, Complex.arg_of_im_pos hvz_im, hre, hvw_norm, neg_div,
      Real.arccos_neg]
  have hm_conj : oymaMInvExp θ a w = starRingEnd ℂ (oymaMInvExp θ a z) := by
    obtain ⟨hmw_p, hmw_c⟩ := oymaMInvExp_polar_eq (θ := θ) hvw_ne
    obtain ⟨hmz_p, hmz_c⟩ := oymaMInvExp_polar_eq (θ := θ) hvz_ne
    have hψ : oymaAlpha θ * (oymaVInvExp θ a w).arg - (π - θ / 2) =
        -(oymaAlpha θ * (oymaVInvExp θ a z).arg - (π - θ / 2)) := by
      have hαπ : oymaAlpha θ * π = 2 * π - θ := by
        rw [oymaAlpha_def]; field_simp [Real.pi_ne_zero]
      rw [hvw_arg, mul_sub, hαπ]; ring
    dsimp [oymaMInvExp, oymaPInvExp]
    rw [hmw_p, hmw_c, hmz_p, hmz_c, hvw_norm, hψ, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    simp only [map_mul, Complex.conj_ofReal, map_add, Complex.conj_I]; ring
  set mz := oymaMInvExp θ a z; set mw := oymaMInvExp θ a w
  set Nz := I * (a : ℂ) * (1 + mz) - (1 - mz); set Dz := (1 - mz) + I * (a : ℂ) * (1 + mz)
  set Nw := I * (a : ℂ) * (1 + mw) - (1 - mw); set Dw := (1 - mw) + I * (a : ℂ) * (1 + mw)
  have hNz_conj : starRingEnd ℂ Nz = -Dw := by
    dsimp [Nz, Dw]; rw [hm_conj]
    simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]; ring
  have hDz_conj : starRingEnd ℂ Dz = -Nw := by
    dsimp [Dz, Nw]; rw [hm_conj]
    simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]; ring
  have hNz_ne : Nz ≠ 0 := fun h ↦ hDw (neg_eq_zero.mp (by
    have h1 := congrArg (starRingEnd ℂ) h; rw [hNz_conj, map_zero] at h1; exact h1))
  refine ⟨by rw [oymaBasePsi_eq_exp]; exact div_ne_zero hNz_ne hDz, ?_⟩
  rw [oymaBasePsi_eq_exp, oymaBasePsi_eq_exp]; change Nw / Dw = (starRingEnd ℂ (Nz / Dz))⁻¹
  rw [map_div₀, hNz_conj, hDz_conj, neg_div_neg_eq, inv_div]

private lemma oymaBasePsi_norm_sub_le_in_ball {θ a d : ℝ} (hθ : θ ∈ Ioo 0 (π / 4))
    (hd0 : 0 < d) (hd2 : d ≤ 2) (ha : 0 < a) (ha_le : a ≤ (θ / 1024) * d)
    {ξ : Circle} (hdξ : d ≤ ‖1 + (ξ : ℂ)‖) :
    ∀ z ∈ ball (0 : ℂ) 1 ∩ closedBall (ξ : ℂ) ((θ / 512) * d),
      ‖oymaBasePsi θ a z - z‖ ≤ 16 * a ^ 2 / d := by
  obtain ⟨hθ2, hθ1, _, _, _, _⟩ := oymaDelta_small_bounds hθ ha
  obtain ⟨hα_pos, hα_lt2, _⟩ := oymaAlpha_pos_lt hθ2
  have hα_ge1 : 1 ≤ oymaAlpha θ := by
    rw [oymaAlpha_def, one_le_div Real.pi_pos]; linarith only [hθ.2, Real.pi_pos]
  have ha_tan : a ≤ Real.tan (θ / 2) / 2 := by
    nlinarith only [ha_le, oymaTan_half_ge hθ, hd2, hθ.1]
  have ha_half : a ≤ 1 / 2 := by nlinarith only [ha_le, hθ1, hd2, hd0]
  set r_b : ℝ := (θ / 512) * d; set s : ℝ := ‖1 + (ξ : ℂ)‖
  have hs_pos : 0 < s := hd0.trans_le hdξ
  have hs_le : s ≤ 2 := (norm_add_le (1 : ℂ) (ξ : ℂ)).trans_eq
    (by rw [norm_one, Circle.norm_coe]; norm_num)
  have has : a ≤ s / 1024 := by nlinarith only [ha, ha_le, hdξ, hθ.1, hθ1, hd0]
  have hrb_le_d : r_b ≤ d / 512 := by dsimp [r_b]; nlinarith only [hθ1, hd0]
  obtain ⟨hsub_dom, _⟩ := oymaPsiDomainExp_contains_closedBall hθ hd0 hd2 ha ha_le hdξ
  obtain ⟨y, _, hy_err, _, _, _, _, hpert⟩ := oymaVInvExp_pert_on_closedBall hθ hd0 ha ha_le hdξ
  intro z hz
  obtain ⟨_, _, _, _, hv_pert_as, _, hv_slit, harg_diff, _, _⟩ := hpert z hz.2
  obtain ⟨_, _, _, hv_arg_lt⟩ := oymaVInvExp_of_mem_ball hθ2 ha hz.1
  set v := oymaVInvExp θ a z; set m := oymaMInvExp θ a z; set pz := oymaBasePsi θ a z
  have hv_ne := Complex.slitPlane_ne_zero hv_slit
  have hv_I : ‖v - I‖ ≤ 5 * a / s := by
    have h1 : ‖(y : ℂ) * I - I‖ = |y - 1| := by
      rw [show (y : ℂ) * I - I = ((y - 1 : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have htri := norm_add_le (v - (y : ℂ) * I) ((y : ℂ) * I - I)
    rw [sub_add_sub_cancel] at htri
    change ‖v - (y : ℂ) * I‖ ≤ a / s at hv_pert_as; change |y - 1| ≤ 4 * a / s at hy_err
    linarith only [htri, hv_pert_as, h1, hy_err, show a / s + 4 * a / s = 5 * a / s by ring]
  have hv_re_le : |v.re| ≤ a / s :=
    (by simpa [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] using
      Complex.abs_re_le_norm (v - (y : ℂ) * I) : |v.re| ≤ ‖v - (y : ℂ) * I‖).trans hv_pert_as
  set ψ : ℝ := oymaAlpha θ * v.arg - (π - θ / 2)
  have hψ_mul : ψ = oymaAlpha θ * (v.arg - π / 2) := by
    dsimp [ψ]; rw [mul_sub, oymaAlpha_mul_pi_div_two]
  have hψ_neg : ψ < 0 := hψ_mul ▸
    mul_neg_of_pos_of_neg hα_pos (sub_neg.mpr (abs_lt.mp hv_arg_lt).2)
  have hψ_abs : |ψ| ≤ 16 * a / s := by
    rw [hψ_mul, abs_mul, abs_of_pos hα_pos]
    have h2 := mul_le_mul hα_lt2.le (harg_diff.trans (mul_le_mul_of_nonneg_left hv_re_le
      (by positivity))) (abs_nonneg _) zero_le_two
    have h16 : 2 * (2 * π * (a / s)) ≤ 16 * a / s := by
      rw [le_div_iff₀ hs_pos]
      have : 2 * (2 * π * (a / s)) * s = 4 * π * a := by field_simp [hs_pos.ne']; ring
      nlinarith only [this, Real.pi_lt_four, ha]
    exact h2.trans h16
  have hψ_gt : -π < ψ := by
    have h1 : 16 * a / s ≤ 1 / 64 := by rw [div_le_iff₀ hs_pos]; linarith only [has]
    linarith only [(abs_le.mp hψ_abs).1, h1, Real.pi_gt_three]
  have hv_norm_diff : |‖v‖ - 1| ≤ 5 * a / s := by
    rw [← Complex.norm_I]; exact (abs_norm_sub_norm_le v I).trans hv_I
  have hv_norm_bd : 1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 3 / 2 := by
    have h1 : 5 * a / s ≤ 5 / 1024 := by rw [div_le_iff₀ hs_pos]; linarith only [has]
    exact ⟨by linarith only [(abs_le.mp hv_norm_diff).1, h1],
      by linarith only [(abs_le.mp hv_norm_diff).2, h1]⟩
  have hrpow_diff : |‖v‖ ^ oymaAlpha θ - 1| ≤ 15 * a / s := by
    rcases le_or_gt ‖v‖ 1 with hv1 | hv1
    · have hle1 : ‖v‖ ^ oymaAlpha θ ≤ ‖v‖ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by linarith only [hv_norm_bd.1]) hv1 hα_ge1
      have hge2 : ‖v‖ ^ 2 ≤ ‖v‖ ^ oymaAlpha θ := by
        simpa using
          Real.rpow_le_rpow_of_exponent_ge (by linarith only [hv_norm_bd.1]) hv1 hα_lt2.le
      rw [abs_of_nonpos (by linarith only [hle1, hv1])]
      have hmul := mul_le_mul (by linarith only [hv1] : 1 + ‖v‖ ≤ 2)
        (by linarith only [(abs_le.mp hv_norm_diff).1] : 1 - ‖v‖ ≤ 5 * a / s)
        (by linarith) zero_le_two
      have h2 : 2 * (5 * a / s) ≤ 15 * a / s := by
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right hs_pos]; linarith only [ha]
      linarith only [hge2, hmul, h2]
    · have hge1 : ‖v‖ ≤ ‖v‖ ^ oymaAlpha θ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hv1.le hα_ge1
      have hle2 : ‖v‖ ^ oymaAlpha θ ≤ ‖v‖ ^ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hv1.le hα_lt2.le
      rw [abs_of_nonneg (by linarith only [hge1, hv1])]
      have hmul := mul_le_mul (by linarith only [hv_norm_bd.2] : ‖v‖ + 1 ≤ 3)
        (abs_le.mp hv_norm_diff).2 (by linarith only [hv1]) zero_le_three
      linarith only [hle2, hmul, show 3 * (5 * a / s) = 15 * a / s by ring]
  have hrpow_le2 : ‖v‖ ^ oymaAlpha θ ≤ 2 := by
    have h1 : 15 * a / s ≤ 15 / 1024 := by rw [div_le_iff₀ hs_pos]; linarith only [has]
    linarith only [(abs_le.mp hrpow_diff).2, h1]
  have hexp_diff : ‖Complex.exp ((ψ : ℂ) * I) - 1‖ ≤ |ψ| := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg ψ) ?_
    have hsq : ‖Complex.exp ((ψ : ℂ) * I) - 1‖ ^ 2 = (2 * Real.sin (ψ / 2)) ^ 2 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos := one_sub_cos_eq ψ; have hsc := Real.sin_sq_add_cos_sq ψ
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, add_re, ofReal_re, mul_re,
        ofReal_im, I_re, I_im, one_re, sub_im, add_im, mul_im, one_im]; nlinarith only [hcos, hsc]
    rw [hsq, ← sq_abs (2 * Real.sin (ψ / 2))]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_two]
    have hsin := Real.abs_sin_le_abs (x := ψ / 2); rw [abs_div, abs_two] at hsin
    linarith only [hsin]
  obtain ⟨hm_p, hm_c⟩ := oymaMInvExp_polar_eq (θ := θ) hv_ne
  have hm_eq : m = ((‖v‖ ^ oymaAlpha θ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I) := hm_p
  have hm_sub1 : ‖m - 1‖ ≤ 48 * a / s := by
    have h1 : m - 1 = ((‖v‖ ^ oymaAlpha θ : ℝ) : ℂ) * (Complex.exp ((ψ : ℂ) * I) - 1) +
        (((‖v‖ ^ oymaAlpha θ - 1 : ℝ) : ℂ)) := by rw [hm_eq]; push_cast; ring
    have htri := norm_add_le (((‖v‖ ^ oymaAlpha θ : ℝ) : ℂ) * (Complex.exp ((ψ : ℂ) * I) - 1))
      (((‖v‖ ^ oymaAlpha θ - 1 : ℝ) : ℂ))
    rw [← h1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Complex.norm_real, Real.norm_eq_abs] at htri
    have hmul := (mul_le_mul hrpow_le2 (hexp_diff.trans hψ_abs) (norm_nonneg _)
      zero_le_two).trans_eq (by ring : 2 * (16 * a / s) = 32 * a / s)
    have h48 : 32 * a / s + 15 * a / s ≤ 48 * a / s := by
      rw [← add_div, div_le_div_iff_of_pos_right hs_pos]; linarith only [ha]
    linarith only [htri, hmul, hrpow_diff, h48]
  have hm_sub_half : ‖m - 1‖ ≤ 1 / 2 :=
    hm_sub1.trans (by rw [div_le_iff₀ hs_pos]; linarith only [has, hs_pos])
  have hm_im_neg : m.im < 0 := by
    have him : m.im = ‖v‖ ^ oymaAlpha θ * Real.sin ψ := by
      rw [hm_eq, hm_c]; dsimp [ψ]; simp only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, zero_add, add_zero, zero_mul, mul_one]
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hψ_neg) (by linarith only [hψ_gt])
    rw [Real.sin_neg, neg_pos] at hsin_pos
    exact him ▸ mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv_ne) _) hsin_pos
  have hpsi_ball : ‖pz‖ < 1 := by
    let R : ℂ := 1 - m; let Q : ℂ := I * (a : ℂ) * (1 + m)
    have hdiff_sq : ‖R + Q‖ ^ 2 - ‖Q - R‖ ^ 2 = -8 * a * m.im := by
      dsimp [R, Q]; simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hlt_sq : ‖Q - R‖ ^ 2 < ‖R + Q‖ ^ 2 := by nlinarith only [hdiff_sq, ha, hm_im_neg]
    have hRQ_pos : 0 < ‖R + Q‖ := by
      nlinarith only [lt_of_le_of_lt (sq_nonneg ‖Q - R‖) hlt_sq, norm_nonneg (R + Q)]
    dsimp only [R, Q, m] at hlt_sq hRQ_pos; dsimp [pz]; rw [oymaBasePsi_eq_exp, norm_div]
    exact (div_lt_one hRQ_pos).mpr (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt_sq)
  have h1pm_bd : 3 / 2 ≤ ‖1 + m‖ ∧ ‖1 + m‖ ≤ 5 / 2 := by
    have h1 := norm_sub_norm_le (2 : ℂ) (1 - m); have h2 := norm_add_le (2 : ℂ) (m - 1)
    rw [show (2 : ℂ) - (1 - m) = 1 + m by ring, Complex.norm_ofNat, norm_sub_rev] at h1
    rw [show (2 : ℂ) + (m - 1) = 1 + m by ring, Complex.norm_ofNat] at h2
    exact ⟨by linarith only [h1, hm_sub_half], by linarith only [h2, hm_sub_half]⟩
  have h1p_psi_lb : d / 20 ≤ ‖1 + pz‖ := by
    have hDm_ne := (hsub_dom hz.2).2
    have hadd1 : 1 + pz =
        (2 * I * (a : ℂ) * (1 + m)) / ((1 - m) + I * (a : ℂ) * (1 + m)) := by
      dsimp [pz]; rw [oymaBasePsi_eq_exp, one_add_div hDm_ne]; congr 1; ring
    have hnum_ge : 3 * a ≤ ‖2 * I * (a : ℂ) * (1 + m)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ha.le]; nlinarith only [h1pm_bd.1, ha]
    have hden_le : ‖(1 - m) + I * (a : ℂ) * (1 + m)‖ ≤ 53 * a / s := by
      have htri := norm_add_le (1 - m) (I * (a : ℂ) * (1 + m))
      rw [norm_sub_rev, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ha.le] at htri
      have ha52 : a * ‖1 + m‖ ≤ 5 * a / s := by
        rw [le_div_iff₀ hs_pos]
        nlinarith only [show ‖1 + m‖ * s ≤ 5 by nlinarith only [h1pm_bd.2, hs_le, hs_pos], ha]
      linarith only [htri, hm_sub1, ha52, show 48 * a / s + 5 * a / s = 53 * a / s by ring]
    rw [hadd1, norm_div, le_div_iff₀ (norm_pos_iff.mpr hDm_ne)]
    have h1 : (d / 20) * (53 * a / s) ≤ 3 * a := by
      rw [mul_div_assoc', div_le_iff₀ hs_pos,
        show (d / 20) * (53 * a) = (53 / 20 * d) * a by ring, mul_comm (3 * a) s, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hdξ, hd0]) ha.le
    nlinarith only [h1, mul_le_mul_of_nonneg_left hden_le (by positivity : 0 ≤ d / 20), hnum_ge]
  have hinv : oymaBaseG θ a pz = z := oymaBaseG_oymaBasePsi_of_mem hθ2 ha (hsub_dom hz.2)
  have h4a_d20 : 4 * a ≤ d / 20 := by nlinarith only [ha_le, hθ1, hd0]
  have hbd1 : ‖z - pz‖ ≤ 160 * a ^ 2 / d := by
    have hstab := (oymaBaseG_c1_stability hθ2 ha ha_tan ha_half
      (by linarith only [hd0] : 0 < d / 20) h4a_d20 hpsi_ball.le h1p_psi_lb).1
    rw [hinv] at hstab; exact hstab.trans_eq (by ring)
  have h1p_psi_d2 : d / 2 ≤ ‖1 + pz‖ := by
    have h1z : (511 / 512) * d ≤ ‖1 + z‖ := by
      have htri := norm_add_le (1 + z) ((ξ : ℂ) - z)
      rw [show (1 + z) + ((ξ : ℂ) - z) = 1 + (ξ : ℂ) by ring, norm_sub_rev] at htri
      have hz_d : ‖z - (ξ : ℂ)‖ ≤ r_b := by
        simpa [Metric.mem_closedBall, Complex.dist_eq] using hz.2
      linarith only [htri, hdξ, hz_d, hrb_le_d]
    have htri := norm_add_le (1 + pz) (z - pz)
    rw [show (1 + pz) + (z - pz) = 1 + z by ring] at htri
    have h160 : 160 * a ^ 2 / d ≤ d / 100 := by
      rw [div_le_iff₀ hd0]; have ha1 : a ≤ d / 1024 := by nlinarith only [ha_le, hθ1, hd0]
      nlinarith only [mul_le_mul ha1 ha1 ha.le (by positivity : 0 ≤ d / 1024), hd0]
    linarith only [htri, h1z, hbd1, h160, hd0]
  have hbd2 := (oymaBaseG_c1_stability hθ2 ha ha_tan ha_half (half_pos hd0)
    (by linarith only [h4a_d20, hd0]) hpsi_ball.le h1p_psi_d2).1
  rw [hinv, norm_sub_rev] at hbd2; exact hbd2.trans_eq (by ring)

private lemma oymaBasePsi_norm_sub_le_on_ball {θ a d : ℝ} (hθ : θ ∈ Ioo 0 (π / 4))
    (hd0 : 0 < d) (hd2 : d ≤ 2) (ha : 0 < a) (ha_le : a ≤ (θ / 1024) * d)
    {ξ : Circle} (hdξ : d ≤ ‖1 + (ξ : ℂ)‖) :
    ∀ w ∈ closedBall (ξ : ℂ) ((θ / 512) * d), ‖oymaBasePsi θ a w - w‖ ≤ 64 * a ^ 2 / d := by
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ.1, by linarith only [hθ.2, Real.pi_pos]⟩
  have hθ1 : θ < 1 := by linarith only [hθ.2, Real.pi_lt_four]
  set r_b : ℝ := (θ / 512) * d
  have hrb_le_d : r_b ≤ d / 512 := by dsimp [r_b]; nlinarith only [hθ1, hd0]
  obtain ⟨hsub_dom, h_im⟩ := oymaPsiDomainExp_contains_closedBall hθ hd0 hd2 ha ha_le hdξ
  have h_ball := oymaBasePsi_norm_sub_le_in_ball hθ hd0 hd2 ha ha_le hdξ
  intro w hw
  have hw_dist : ‖w - (ξ : ℂ)‖ ≤ r_b := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
  rcases lt_trichotomy ‖w‖ 1 with hw_lt | hw_eq | hw_gt
  · exact (h_ball w ⟨mem_ball_zero_iff.mpr hw_lt, hw⟩).trans
      (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg a]) hd0.le)
  · set γ : ℝ → ℂ := fun t ↦
      ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * (((1 - r_b / 2 : ℝ) : ℂ) * (ξ : ℂ))
    have hrb_lt1 : r_b < 1 := by nlinarith only [hrb_le_d, hd2]
    have hrb_pos : 0 < r_b := mul_pos (div_pos hθ.1 (by norm_num)) hd0
    have hγ_mem : ∀ t ∈ Ioo (0 : ℝ) 1,
        γ t ∈ ball (0 : ℂ) 1 ∩ closedBall (ξ : ℂ) r_b := fun t ht ↦ ⟨by
      rw [mem_ball_zero_iff]; dsimp [γ]
      have htri := norm_add_le (((1 - t : ℝ) : ℂ) * w)
        ((t : ℂ) * (((1 - r_b / 2 : ℝ) : ℂ) * (ξ : ℂ)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [ht.2]), hw_eq,
        mul_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        Complex.norm_real, Real.norm_of_nonneg (by linarith only [hrb_lt1]), Circle.norm_coe,
        mul_one] at htri; nlinarith only [htri, ht.1, hrb_pos], by
      rw [Metric.mem_closedBall, Complex.dist_eq]; dsimp [γ]
      have hid : ((1 - t : ℝ) : ℂ) * w +
            (t : ℂ) * (((1 - r_b / 2 : ℝ) : ℂ) * (ξ : ℂ)) - (ξ : ℂ) =
          ((1 - t : ℝ) : ℂ) * (w - (ξ : ℂ)) - ((t * (r_b / 2) : ℝ) : ℂ) * (ξ : ℂ) := by
        push_cast; ring
      have htri := norm_sub_le (((1 - t : ℝ) : ℂ) * (w - (ξ : ℂ)))
        (((t * (r_b / 2) : ℝ) : ℂ) * (ξ : ℂ))
      rw [← hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [ht.2]),
        norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg ht.1.le (half_pos hrb_pos).le),
        Circle.norm_coe, mul_one] at htri; nlinarith only [htri, hw_dist, ht.1, ht.2, hrb_pos]⟩
    have hpsi_cont : ContinuousAt (fun x : ℂ ↦ ‖oymaBasePsi θ a x - x‖) w :=
      (((oymaPsiDomainExp_open_diff_inj hθ2 ha).2.1.continuousOn.continuousAt
        ((oymaPsiDomainExp_open_diff_inj hθ2 ha).1.mem_nhds (hsub_dom hw))).sub
        continuousAt_id).norm
    have hγ0 : γ 0 = w := by simp [γ]
    have htend : Tendsto (fun t : ℝ ↦ ‖oymaBasePsi θ a (γ t) - γ t‖) (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 ‖oymaBasePsi θ a w - w‖) := by
      simpa only [Function.comp_def, hγ0] using
        (hpsi_cont.comp_of_eq (by fun_prop : Continuous γ).continuousAt hγ0).mono_left
          nhdsWithin_le_nhds
    have hne : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact left_mem_Icc.mpr zero_le_one
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦
      (h_ball (γ t) (hγ_mem t ht)).trans
        (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg a]) hd0.le))
  · set z : ℂ := (starRingEnd ℂ w)⁻¹
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith only [hw_gt])
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp [z]; rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ hw_gt
    have hz_cb : z ∈ closedBall (ξ : ℂ) r_b := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hξ0 : starRingEnd ℂ (ξ : ℂ) ≠ 0 :=
        conj_ne0 (by rw [← norm_ne_zero_iff, Circle.norm_coe]; exact one_ne_zero)
      have hξ_inv : (starRingEnd ℂ (ξ : ℂ))⁻¹ = (ξ : ℂ) :=
        inv_eq_of_mul_eq_one_right (by rw [Complex.conj_mul', Circle.norm_coe]; simp)
      have hsub : z - (ξ : ℂ) = starRingEnd ℂ ((ξ : ℂ) - w) /
          (starRingEnd ℂ w * starRingEnd ℂ (ξ : ℂ)) := by
        dsimp [z]; conv_lhs => rw [← hξ_inv]
        rw [inv_sub_inv (conj_ne0 hw0) hξ0]; simp only [map_sub]
      rw [hsub, norm_div, Complex.norm_conj, norm_mul, Complex.norm_conj, Complex.norm_conj,
        Circle.norm_coe, mul_one, norm_sub_rev]
      exact (div_le_self (norm_nonneg _) hw_gt.le).trans hw_dist
    have hz_bd := h_ball z ⟨hz_ball, hz_cb⟩
    have hw_le : ‖w‖ ≤ 3 / 2 := by
      have h1 := norm_add_le (ξ : ℂ) (w - (ξ : ℂ)); rw [add_sub_cancel, Circle.norm_coe] at h1
      linarith only [h1, hw_dist, hrb_le_d, hd2]
    have hz_ge : 2 / 3 ≤ ‖z‖ := by
      dsimp [z]; rw [norm_inv, Complex.norm_conj]
      exact (le_inv_comm₀ (by norm_num) (by linarith only [hw_gt])).mpr
        (hw_le.trans_eq (by norm_num))
    have hpsi_ge : 1 / 2 ≤ ‖oymaBasePsi θ a z‖ := by
      have h16 : 16 * a ^ 2 / d ≤ 1 / 6 := by
        rw [div_le_iff₀ hd0]; have ha1 : a ≤ d / 1024 := by nlinarith only [ha_le, hθ1, hd0]
        nlinarith only [mul_le_mul ha1 ha1 ha.le (by positivity : 0 ≤ d / 1024), hd2, hd0]
      have htri := norm_sub_norm_le z (oymaBasePsi θ a z); rw [norm_sub_rev] at htri
      linarith only [htri, hz_ge, hz_bd, h16]
    have hdom_z := hsub_dom hz_cb; have hdom_w := hsub_dom hw
    obtain ⟨_, hrefl⟩ :=
      oymaBasePsi_reflection hw0 hdom_w.1.1 hdom_z.1.1 (h_im w hw) hdom_w.2 hdom_z.2
    have hpsi0 : oymaBasePsi θ a z ≠ 0 := norm_pos_iff.mp (by linarith only [hpsi_ge])
    have hw_refl : w = (starRingEnd ℂ z)⁻¹ := by dsimp [z]; simp
    have hsub_refl : oymaBasePsi θ a w - w = starRingEnd ℂ (z - oymaBasePsi θ a z) /
        (starRingEnd ℂ (oymaBasePsi θ a z) * starRingEnd ℂ z) := by
      have hrefl' : oymaBasePsi θ a w = (starRingEnd ℂ (oymaBasePsi θ a z))⁻¹ := hrefl
      rw [congrArg₂ (· - ·) hrefl' hw_refl, inv_sub_inv (conj_ne0 hpsi0)
        (conj_ne0 (norm_pos_iff.mp (by linarith only [hz_ge] : 0 < ‖z‖)))]; simp only [map_sub]
    rw [hsub_refl, norm_div, Complex.norm_conj, norm_mul, Complex.norm_conj, Complex.norm_conj,
      norm_sub_rev, div_le_iff₀ (mul_pos (by linarith only [hpsi_ge]) (by linarith only [hz_ge]))]
    have hprod_ge : 1 / 4 ≤ ‖oymaBasePsi θ a z‖ * ‖z‖ := by nlinarith only [hpsi_ge, hz_ge]
    calc ‖oymaBasePsi θ a z - z‖ ≤ (64 * a ^ 2 / d) * (1 / 4) := hz_bd.trans_eq (by ring)
      _ ≤ (64 * a ^ 2 / d) * (‖oymaBasePsi θ a z‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)

/-- Explicit off-cap holomorphic/injective domain and quantitative $C^1$ stability bound for
`oymaBasePsi θ a` on closed balls centered at `Circle` points at distance `d` from `-1`. -/
theorem oymaBasePsi_explicit_domain_and_c1 {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 4))
    (ha : 0 < a) (ha_two : a ≤ (θ / 1024) * 2) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧
      ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) ⊆ Ω ∧
      DifferentiableOn ℂ (oymaBasePsi θ a) Ω ∧ InjOn (oymaBasePsi θ a) Ω ∧
      ∀ {d : ℝ} {ξ : Circle}, 0 < d → d ≤ 2 → a ≤ (θ / 1024) * d → d ≤ ‖1 + (ξ : ℂ)‖ →
        closedBall (ξ : ℂ) ((θ / 1024) * d) ⊆ Ω ∧
        ∀ w ∈ closedBall (ξ : ℂ) ((θ / 1024) * d),
          ‖oymaBasePsi θ a w - w‖ ≤ 64 * a ^ 2 / d ∧
            ‖deriv (oymaBasePsi θ a) w - 1‖ ≤ 64 * a ^ 2 / ((θ / 1024) * d ^ 2) := by
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ.1, by linarith only [hθ.2, Real.pi_pos]⟩
  have ha_tan : a ≤ Real.tan (θ / 2) / 2 := by
    nlinarith only [ha_two, oymaTan_half_ge hθ, hθ.1]
  obtain ⟨hΩ_open, hpsi_diff, hpsi_inj⟩ := oymaPsiDomainExp_open_diff_inj hθ2 ha
  refine ⟨oymaPsiDomainExp θ a, hΩ_open,
    oymaPsiDomainExp_contains_ball_union_newArc hθ2 ha ha_tan, hpsi_diff, hpsi_inj,
    fun {d} {ξ} hd0 hd2 ha_le hdξ ↦ ?_⟩
  obtain ⟨hsub_rb, _⟩ := oymaPsiDomainExp_contains_closedBall hθ hd0 hd2 ha ha_le hdξ
  set r_c : ℝ := (θ / 1024) * d; set r_b : ℝ := (θ / 512) * d
  have hrc_pos : 0 < r_c := mul_pos (div_pos hθ.1 (by norm_num)) hd0
  have hrc_le_rb : r_c ≤ r_b := by dsimp [r_c, r_b]; nlinarith only [hθ.1, hd0]
  have hrc_sub : closedBall (ξ : ℂ) r_c ⊆ oymaPsiDomainExp θ a :=
    (Metric.closedBall_subset_closedBall hrc_le_rb).trans hsub_rb
  refine ⟨hrc_sub, fun w hw ↦ ⟨oymaBasePsi_norm_sub_le_on_ball hθ hd0 hd2 ha ha_le hdξ
    w ((Metric.closedBall_subset_closedBall hrc_le_rb) hw), ?_⟩⟩
  have hcb_w : closedBall w r_c ⊆ closedBall (ξ : ℂ) r_b := fun z hz ↦ by
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw hz ⊢
    have htri := norm_add_le (z - w) (w - (ξ : ℂ)); rw [sub_add_sub_cancel] at htri
    dsimp [r_c, r_b] at hw hz ⊢; nlinarith only [htri, hz, hw]
  let g : ℂ → ℂ := fun z ↦ oymaBasePsi θ a z - z
  have hg_diff : DifferentiableOn ℂ g (closedBall w r_c) :=
    (hpsi_diff.mono (hcb_w.trans hsub_rb)).sub differentiableOn_id
  have hderiv_eq : deriv g w = (2 * π * I : ℂ)⁻¹ • ∮ z in C(w, r_c), (1 / (z - w) ^ 2) • g z := by
    rw [hg_diff.deriv_eq_smul_circleIntegral hrc_pos, inv_smul_smul₀ (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)]
  have hbd_sph : ∀ z ∈ sphere w r_c, ‖(1 / (z - w) ^ 2) • g z‖ ≤ (64 * a ^ 2 / d) / r_c ^ 2 :=
    fun z hz ↦ by
      have hzd : ‖z - w‖ = r_c := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
      have hg_z := oymaBasePsi_norm_sub_le_on_ball hθ hd0 hd2 ha ha_le hdξ z
        (hcb_w (Metric.sphere_subset_closedBall hz))
      rw [norm_smul, norm_div, norm_one, norm_pow, hzd, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hg_z (sq_nonneg r_c)
  have hnorm_deriv := hderiv_eq ▸
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hrc_pos.le hbd_sph
  have hg_at_w : deriv g w = deriv (oymaBasePsi θ a) w - 1 :=
    (((hpsi_diff w (hrc_sub hw)).differentiableAt (hΩ_open.mem_nhds
      (hrc_sub hw))).hasDerivAt.sub (hasDerivAt_id w)).deriv
  rw [hg_at_w] at hnorm_deriv
  refine hnorm_deriv.trans_eq ?_; dsimp [r_c]; field_simp [hrc_pos.ne', hd0.ne', hθ.1.ne']

end Papers.arxiv_2608_12844
