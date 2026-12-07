module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Alexandrov, "Duck hunting with
   quantum mechanics", arXiv:2608.00579 (v3), https://arxiv.org/abs/2608.00579v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00579.Defs
public import Papers.arxiv_2608_00579.EllipticModuliAndDualities

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic


/-!
# Complex Contour Helpers for the Single-Fold Modified Phase Identity

This module provides slit-plane complex square-root branch identities, continuity criteria,
and real turning-point square-root factorization lemmas used in the proof of the single-fold
modified phase identity (`Papers.arxiv_2608_00579.SfpModifiedPhase`).

## Main declarations

* `Papers.arxiv_2608_00579.slitPlane_of_re_pos`,
  `Papers.arxiv_2608_00579.cpow_half_ofReal_mul_exp`,
  `Papers.arxiv_2608_00579.cpow_half_mul_of_re_pos`,
  `Papers.arxiv_2608_00579.cpow_half_mul_exp_of_re_pos`,
  `Papers.arxiv_2608_00579.one_sub_exp_I_cpow_half_pos`,
  `Papers.arxiv_2608_00579.one_sub_exp_I_cpow_half_neg`,
  `Papers.arxiv_2608_00579.cpow_half_ofReal_neg_mul_I`,
  `Papers.arxiv_2608_00579.cpow_half_ofReal_pos_mul_I`: principal-branch square-root
  factorization and boundary-value identities on `ℂ`.
* `Papers.arxiv_2608_00579.continuousOn_sqrt_slitPlane_or_zero`,
  `Papers.arxiv_2608_00579.rect_factor_re_pos`,
  `Papers.arxiv_2608_00579.rect_factor_slit_or_zero`,
  `Papers.arxiv_2608_00579.rect_z4_re_pos`,
  `Papers.arxiv_2608_00579.rect_h3_re_pos`,
  `Papers.arxiv_2608_00579.rect_h3_slit_or_zero`: slit-plane continuity and positivity
  on the rectangular contour.
* `Papers.arxiv_2608_00579.real_sqrt_product_sfp`,
  `Papers.arxiv_2608_00579.vert_sqrt_product_sfp`: real integrand factorizations along the
  bottom and vertical edges.

## Source correspondence

* `main.tex` (Appendix E `\label{app:ddp}`, line 1050).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open Complex Filter MeasureTheory Metric Set intervalIntegral
open scoped Real Topology Interval

private lemma one_sub_exp_I_eq_pos' (θ : ℝ) :
    1 - Complex.exp (Complex.I * (θ : ℂ)) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((θ - π) / 2 : ℝ) : ℂ)) := by
  have hsin : ((2 * Real.sin (θ / 2) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) / Complex.I := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
    have h1 : -((θ / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((θ / 2 : ℝ) : ℂ) := by ring
    have h2 : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have hexp_pi : Complex.exp (Complex.I * (-((π / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [show Complex.I * (-((π / 2 : ℝ) : ℂ)) = (((-(π / 2) : ℝ) : ℂ)) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hsplit : Complex.exp (Complex.I * (((θ - π) / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (-Complex.I) := by
    rw [← hexp_pi, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hsin, hsplit]
  have hmul : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hsq : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hc : ((Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) / Complex.I) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (-Complex.I)) =
      -(Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    field_simp [Complex.I_ne_zero]
  rw [hc]
  linear_combination hsq - hmul

lemma cpow_half_ofReal_mul_exp' {r : ℝ} (hr : 0 < r) {φ : ℝ}
    (hφ1 : -π < φ) (hφ2 : φ ≤ π) :
    ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hne : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
    mul_ne_zero hr_ne (Complex.exp_ne_zero _)
  have hexp : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
      Complex.exp ((Real.log r : ℂ) + Complex.I * (φ : ℂ)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have him1 : -π < ((Real.log r : ℂ) + Complex.I * (φ : ℂ)).im := by
    simpa [Complex.add_im, Complex.mul_im] using hφ1
  have him2 : ((Real.log r : ℂ) + Complex.I * (φ : ℂ)).im ≤ π := by
    simpa [Complex.add_im, Complex.mul_im] using hφ2
  rw [Complex.cpow_def_of_ne_zero hne, hexp, Complex.log_exp him1 him2, add_mul, Complex.exp_add]
  have hrp : Complex.exp ((Real.log r : ℂ) * (1 / 2 : ℂ)) = (Real.sqrt r : ℂ) := by
    rw [show ((Real.log r : ℂ) * (1 / 2 : ℂ)) = ((Real.log r * (1 / 2) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr, ← Real.sqrt_eq_rpow]
  rw [hrp]
  congr 2
  push_cast
  ring

lemma one_sub_exp_I_cpow_half_pos {θ : ℝ} (h0 : 0 < θ) (h2π : θ < 2 * π) :
    (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.sin (θ / 2)) : ℂ) *
        Complex.exp (Complex.I * (((θ - π) / 4 : ℝ) : ℂ)) := by
  rw [one_sub_exp_I_eq_pos']
  have hsin : 0 < 2 * Real.sin (θ / 2) :=
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have h := cpow_half_ofReal_mul_exp' hsin (by linarith : -π < (θ - π) / 2)
    (by linarith : (θ - π) / 2 ≤ π)
  rwa [show ((θ - π) / 2) / 2 = (θ - π) / 4 by ring] at h

lemma one_sub_exp_I_cpow_half_neg {θ : ℝ} (h2π : -2 * π < θ) (h0 : θ < 0) :
    (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.sin (-θ / 2)) : ℂ) *
        Complex.exp (Complex.I * (((θ + π) / 4 : ℝ) : ℂ)) := by
  have heq : 1 - Complex.exp (Complex.I * (θ : ℂ)) =
      ((2 * Real.sin (-θ / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((θ + π) / 2 : ℝ) : ℂ)) := by
    have h1 := one_sub_exp_I_eq_pos' θ
    have hpi : Complex.exp (Complex.I * (π : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
    have hadd : Complex.exp (Complex.I * (((θ + π) / 2 : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (((θ - π) / 2 : ℝ) : ℂ)) := by
      have hexp : Complex.exp (Complex.I * (((θ + π) / 2 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((θ - π) / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (π : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, hpi]; ring
    rw [hadd, show (-θ / 2 : ℝ) = -(θ / 2) by ring, Real.sin_neg]
    push_cast at h1 ⊢
    linear_combination h1
  rw [heq]
  have hsin : 0 < 2 * Real.sin (-θ / 2) :=
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have h := cpow_half_ofReal_mul_exp' hsin (by linarith : -π < (θ + π) / 2)
    (by linarith : (θ + π) / 2 ≤ π)
  rwa [show ((θ + π) / 2) / 2 = (θ + π) / 4 by ring] at h

lemma slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

private lemma slitPlane_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr hz)

lemma cpow_half_mul_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    (a * b) ^ (1 / 2 : ℂ) = a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ) := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at ha
  have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at hb
  have ha_arg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hb_arg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hadd1 : -π < a.arg + b.arg := by linarith [(abs_lt.mp ha_arg).1, (abs_lt.mp hb_arg).1]
  have hadd2 : a.arg + b.arg ≤ π := by linarith [(abs_lt.mp ha_arg).2, (abs_lt.mp hb_arg).2]
  have hlog : Complex.log (a * b) = Complex.log a + Complex.log b :=
    Complex.log_mul ha_ne hb_ne ⟨hadd1, hadd2⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hb_ne),
    Complex.cpow_def_of_ne_zero ha_ne, Complex.cpow_def_of_ne_zero hb_ne,
    hlog, add_mul, Complex.exp_add]

lemma cpow_half_mul_exp_of_re_pos {a : ℂ} (ha : 0 < a.re) {φ : ℝ}
    (hφ1 : -(π / 2) < φ) (hφ2 : φ < π / 2) :
    (Complex.exp (Complex.I * (φ : ℂ)) * a) ^ (1 / 2 : ℂ) =
      Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * a ^ (1 / 2 : ℂ) := by
  have hexp_re : 0 < (Complex.exp (Complex.I * (φ : ℂ))).re := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    simpa using Real.cos_pos_of_mem_Ioo ⟨hφ1, hφ2⟩
  rw [cpow_half_mul_of_re_pos hexp_re ha]
  congr 1
  have h1 : Complex.exp (Complex.I * (φ : ℂ)) =
      ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by simp
  rw [h1, cpow_half_ofReal_mul_exp' zero_lt_one (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  simp

lemma cpow_half_ofReal_neg_mul_I {r : ℝ} (hr : 0 < r) :
    (Complex.I * ((-r : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ)) := by
  have heq : Complex.I * ((-r : ℝ) : ℂ) =
      (r : ℂ) * Complex.exp (Complex.I * ((-(π / 2) : ℝ) : ℂ)) := by
    rw [show Complex.I * ((-(π / 2) : ℝ) : ℂ) = ((-(π / 2) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp; ring
  have h := cpow_half_ofReal_mul_exp' hr (by linarith [Real.pi_pos] : -π < -(π / 2))
    (by linarith [Real.pi_pos] : -(π / 2) ≤ π)
  rw [heq, h, show -(π / 2) / 2 = -π / 4 by ring]

lemma cpow_half_ofReal_pos_mul_I {r : ℝ} (hr : 0 < r) :
    (Complex.I * (r : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) := by
  have heq : Complex.I * (r : ℂ) =
      (r : ℂ) * Complex.exp (Complex.I * ((π / 2 : ℝ) : ℂ)) := by
    rw [show Complex.I * ((π / 2 : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp; ring
  have h := cpow_half_ofReal_mul_exp' hr (by linarith [Real.pi_pos] : -π < π / 2)
    (by linarith [Real.pi_pos] : π / 2 ≤ π)
  rw [heq, h, show (π / 2) / 2 = π / 4 by ring]

lemma continuousOn_sqrt_slitPlane_or_zero {f : ℂ → ℂ} {S : Set ℂ}
    (hf_cont : ContinuousOn f S)
    (hf_slit : ∀ z ∈ S, f z ∈ Complex.slitPlane ∨ f z = 0) :
    ContinuousOn (fun z ↦ (f z) ^ (1 / 2 : ℂ)) S := by
  intro z hz
  rcases hf_slit z hz with hsl | hz0
  · exact (ContinuousAt.cpow continuousAt_id continuousAt_const hsl).comp_continuousWithinAt
      (hf_cont z hz)
  · rw [ContinuousWithinAt, hz0, Complex.zero_cpow (by norm_num)]
    have hnorm : Tendsto (fun w ↦ ‖(f w) ^ (1 / 2 : ℂ)‖) (𝓝[S] z) (𝓝 0) := by
      have ht : Tendsto (fun w ↦ ‖f w‖ ^ (1 / 2 : ℝ)) (𝓝[S] z)
          (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) := by
        refine (Real.continuous_rpow_const
          (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp ?_
        have hn : Tendsto (fun w ↦ ‖f w‖) (𝓝[S] z) (𝓝 ‖(0 : ℂ)‖) :=
          continuous_norm.continuousAt.tendsto.comp ((hf_cont z hz).tendsto.trans (by rw [hz0]))
        simpa [norm_zero] using hn
      rw [Real.zero_rpow (by norm_num)] at ht
      refine ht.congr fun w ↦ ?_
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

lemma rect_factor_re_pos {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ} (hy : 0 < z.im) :
    0 < (1 - ζ * Complex.exp (Complex.I * z)).re := by
  have hnorm : ‖Complex.exp (Complex.I * z)‖ < 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Real.exp_lt_one_iff]
    linarith
  have hmul : ‖ζ * Complex.exp (Complex.I * z)‖ < 1 := by
    rw [norm_mul, hζ, one_mul]; exact hnorm
  have hre := Complex.re_le_norm (ζ * Complex.exp (Complex.I * z))
  rw [Complex.sub_re, Complex.one_re]
  linarith

lemma rect_factor_slit_or_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ} (hy : 0 ≤ z.im) :
    1 - ζ * Complex.exp (Complex.I * z) ∈ Complex.slitPlane ∨
      1 - ζ * Complex.exp (Complex.I * z) = 0 := by
  have hnorm : ‖ζ * Complex.exp (Complex.I * z)‖ ≤ 1 := by
    rw [norm_mul, hζ, one_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Real.exp_le_one_iff]
    linarith
  by_cases him : (ζ * Complex.exp (Complex.I * z)).im = 0
  · by_cases hre1 : (ζ * Complex.exp (Complex.I * z)).re = 1
    · right
      apply sub_eq_zero.mpr
      exact (Complex.ext hre1 him).symm
    · left
      apply slitPlane_of_re_pos
      have hre := (Complex.re_le_norm _).trans hnorm
      rw [Complex.sub_re, Complex.one_re]
      exact sub_pos.mpr (lt_of_le_of_ne hre hre1)
  · left
    apply slitPlane_of_im_ne_zero
    rw [Complex.sub_im, Complex.one_im, zero_sub]
    exact neg_ne_zero.mpr him

lemma rect_z4_re_pos {ep : ℝ} (hep : 0 < ep) (hep1 : ep < 1) {z : ℂ} (hy : 0 ≤ z.im) :
    0 < (1 - (-ep : ℂ) * Complex.exp (Complex.I * z)).re := by
  have hnorm : ‖(-ep : ℂ) * Complex.exp (Complex.I * z)‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hep.le, Complex.norm_exp,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    have hexp : Real.exp (-z.im) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hre := Complex.re_le_norm ((-ep : ℂ) * Complex.exp (Complex.I * z))
  rw [Complex.sub_re, Complex.one_re]
  linarith

lemma rect_h3_re_pos {ep_inv : ℝ} (hpos : 0 < ep_inv) {z : ℂ}
    (hx1 : -π < z.re) (hx2 : z.re < π) :
    0 < (Complex.exp (-Complex.I * z / 2) +
      (ep_inv : ℂ) * Complex.exp (Complex.I * z / 2)).re := by
  have hx2_lo : -(π / 2) < z.re / 2 := by linarith
  have hx2_hi : z.re / 2 < π / 2 := by linarith
  have hcos_pos : 0 < Real.cos (z.re / 2) := Real.cos_pos_of_mem_Ioo ⟨hx2_lo, hx2_hi⟩
  have he1 : (Complex.exp (-Complex.I * z / 2)).re =
      Real.exp (z.im / 2) * Real.cos (z.re / 2) := by
    rw [Complex.exp_re]
    have hre : (-Complex.I * z / 2).re = z.im / 2 := by
      simp [div_eq_mul_inv]
    have him : (-Complex.I * z / 2).im = -(z.re / 2) := by
      simp [div_eq_mul_inv]
    rw [hre, him, Real.cos_neg]
  have he2 : ((ep_inv : ℂ) * Complex.exp (Complex.I * z / 2)).re =
      ep_inv * (Real.exp (-(z.im / 2)) * Real.cos (z.re / 2)) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
    have hre : (Complex.I * z / 2).re = -(z.im / 2) := by
      simp [div_eq_mul_inv]
    have him : (Complex.I * z / 2).im = z.re / 2 := by
      simp [div_eq_mul_inv]
    rw [hre, him]
  rw [Complex.add_re, he1, he2]
  have h1 : 0 < Real.exp (z.im / 2) * Real.cos (z.re / 2) :=
    mul_pos (Real.exp_pos _) hcos_pos
  have h2 : 0 < ep_inv * (Real.exp (-(z.im / 2)) * Real.cos (z.re / 2)) :=
    mul_pos hpos (mul_pos (Real.exp_pos _) hcos_pos)
  linarith

lemma rect_h3_slit_or_zero {ep_inv : ℝ} (hpos : 0 < ep_inv) {z : ℂ}
    (hx1 : -π ≤ z.re) (hx2 : z.re ≤ π) :
    Complex.exp (-Complex.I * z / 2) + (ep_inv : ℂ) * Complex.exp (Complex.I * z / 2) ∈
        Complex.slitPlane ∨
      Complex.exp (-Complex.I * z / 2) + (ep_inv : ℂ) * Complex.exp (Complex.I * z / 2) = 0 := by
  by_cases hlt : -π < z.re ∧ z.re < π
  · exact Or.inl (slitPlane_of_re_pos (rect_h3_re_pos hpos hlt.1 hlt.2))
  · have hre_cases : z.re = -π ∨ z.re = π := by
      rcases eq_or_lt_of_le hx1 with h1 | h1
      · left; exact h1.symm
      · right; apply le_antisymm hx2; by_contra h2; exact hlt ⟨h1, by linarith⟩
    rcases hre_cases with hx_neg | hx_pos
    · have hz_eq : z = ((-π : ℝ) : ℂ) + Complex.I * (z.im : ℂ) :=
        Complex.ext (by simp [hx_neg]) (by simp)
      rw [hz_eq]
      have hval : Complex.exp (-Complex.I * (((-π : ℝ) : ℂ) + Complex.I * (z.im : ℂ)) / 2) +
          (ep_inv : ℂ) * Complex.exp (Complex.I * (((-π : ℝ) : ℂ) + Complex.I * (z.im : ℂ)) / 2) =
          Complex.I * ((Real.exp (z.im / 2) - ep_inv * Real.exp (-(z.im / 2)) : ℝ) : ℂ) := by
        have he1 : -Complex.I * (((-π : ℝ) : ℂ) + Complex.I * (z.im : ℂ)) / 2 =
            ((z.im / 2 : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [div_eq_mul_inv]
          · simp [div_eq_mul_inv]
        have he2 : Complex.I * (((-π : ℝ) : ℂ) + Complex.I * (z.im : ℂ)) / 2 =
            ((-(z.im / 2) : ℝ) : ℂ) + ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [div_eq_mul_inv]
          · simp [div_eq_mul_inv]
        rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [hval]
      by_cases hd : Real.exp (z.im / 2) - ep_inv * Real.exp (-(z.im / 2)) = 0
      · right; simp [hd]
      · left; apply slitPlane_of_im_ne_zero
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul]
        simpa using hd
    · have hz_eq : z = (π : ℂ) + Complex.I * (z.im : ℂ) :=
        Complex.ext (by simp [hx_pos]) (by simp)
      rw [hz_eq]
      have hval : Complex.exp (-Complex.I * ((π : ℂ) + Complex.I * (z.im : ℂ)) / 2) +
          (ep_inv : ℂ) * Complex.exp (Complex.I * ((π : ℂ) + Complex.I * (z.im : ℂ)) / 2) =
          Complex.I * ((ep_inv * Real.exp (-(z.im / 2)) - Real.exp (z.im / 2) : ℝ) : ℂ) := by
        have he1 : -Complex.I * ((π : ℂ) + Complex.I * (z.im : ℂ)) / 2 =
            ((z.im / 2 : ℝ) : ℂ) + ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [div_eq_mul_inv]
          · simp [div_eq_mul_inv]
        have he2 : Complex.I * ((π : ℂ) + Complex.I * (z.im : ℂ)) / 2 =
            ((-(z.im / 2) : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [div_eq_mul_inv]
          · simp [div_eq_mul_inv]
        rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [hval]
      by_cases hd : ep_inv * Real.exp (-(z.im / 2)) - Real.exp (z.im / 2) = 0
      · right; simp [hd]
      · left; apply slitPlane_of_im_ne_zero
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul]
        simpa using hd

private lemma two_sin_sum_half_mul_two_sin_sub_half' (x y : ℝ) :
    (2 * Real.sin ((x + y) / 2)) * (2 * Real.sin ((x - y) / 2)) =
      2 * (Real.cos y - Real.cos x) := by
  rw [Real.cos_sub_cos y x]
  have h1 : (y + x) / 2 = (x + y) / 2 := by ring
  have h2 : (y - x) / 2 = -((x - y) / 2) := by ring
  rw [h1, h2, Real.sin_neg]
  ring

lemma real_sqrt_product_sfp {A B x : ℝ} (hAp : 0 < A) (h1BA : 1 + B > A)
    (hm_abs : |(1 - B) / A| < 1) (hx1 : -rsjFoldMinus A B < x) (hx2 : x < rsjFoldMinus A B) :
    let τm := rsjFoldMinus A B
    (A / 2) * Real.sqrt (2 * Real.sin ((τm - x) / 2)) * Real.sqrt (2 * Real.sin ((x + τm) / 2)) *
        Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) =
      Real.sqrt ((B + A * Real.cos x) ^ 2 - 1) := by
  intro τm
  have hm_lt := abs_lt.mp hm_abs
  have h0m : 0 < τm := by dsimp [τm]; rw [rsjFoldMinus_def]; exact Real.arccos_pos.mpr hm_lt.2
  have hmπ : τm < π := by dsimp [τm]; rw [rsjFoldMinus_def]; exact Real.arccos_lt_pi.mpr hm_lt.1
  have hcosm : Real.cos τm = (1 - B) / A := by
    dsimp [τm]; rw [rsjFoldMinus_def]; exact Real.cos_arccos hm_lt.1.le hm_lt.2.le
  have hs1 : 0 ≤ 2 * Real.sin ((τm - x) / 2) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hs2 : 0 ≤ 2 * Real.sin ((x + τm) / 2) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hprod : (2 * Real.sin ((τm - x) / 2)) * (2 * Real.sin ((x + τm) / 2)) *
      (2 * (1 + B) / A + 2 * Real.cos x) =
      4 * ((B + A * Real.cos x) ^ 2 - 1) / A ^ 2 := by
    have hm12 : (2 * Real.sin ((x + τm) / 2)) * (2 * Real.sin ((τm - x) / 2)) =
        2 * (Real.cos x - Real.cos τm) := by
      rw [show (x + τm) / 2 = (τm + x) / 2 by ring]
      exact two_sin_sum_half_mul_two_sin_sub_half' τm x
    calc (2 * Real.sin ((τm - x) / 2)) * (2 * Real.sin ((x + τm) / 2)) *
          (2 * (1 + B) / A + 2 * Real.cos x)
        = ((2 * Real.sin ((x + τm) / 2)) * (2 * Real.sin ((τm - x) / 2))) *
            (2 * (1 + B) / A + 2 * Real.cos x) := by ring
      _ = (2 * (Real.cos x - Real.cos τm)) * (2 * (1 + B) / A + 2 * Real.cos x) := by rw [hm12]
      _ = 4 * ((B + A * Real.cos x) ^ 2 - 1) / A ^ 2 := by
          rw [hcosm]; field_simp [hAp.ne']; ring
  have hnum_nn : 0 ≤ 4 * ((B + A * Real.cos x) ^ 2 - 1) := by
    have hpos : 0 ≤ 4 * ((B + A * Real.cos x) ^ 2 - 1) / A ^ 2 := by
      rw [← hprod]
      have hdiv : 1 < (1 + B) / A := (one_lt_div hAp).mpr h1BA
      have h3 : 0 ≤ 2 * (1 + B) / A + 2 * Real.cos x := by
        have hcos := Real.neg_one_le_cos x
        have hdiv2 : 2 < 2 * (1 + B) / A := by
          rw [lt_div_iff₀ hAp]; linarith
        linarith
      exact mul_nonneg (mul_nonneg hs1 hs2) h3
    exact (div_nonneg_iff.mp hpos).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le.mpr (sq_pos_of_pos hAp)))
  have hsq : Real.sqrt (2 * Real.sin ((τm - x) / 2)) *
      Real.sqrt (2 * Real.sin ((x + τm) / 2)) *
      Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) =
      Real.sqrt (4 * ((B + A * Real.cos x) ^ 2 - 1) / A ^ 2) := by
    rw [← Real.sqrt_mul hs1, ← Real.sqrt_mul (mul_nonneg hs1 hs2), hprod]
  rw [mul_assoc (A / 2), mul_assoc (A / 2), hsq, Real.sqrt_div hnum_nn,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hAp.le,
    show Real.sqrt 4 = 2 by norm_num]
  field_simp [hAp.ne']

lemma vert_sqrt_product_sfp {A B y : ℝ} (hAp : 0 < A) (h1BA : 1 + B > A)
    (hm_lt1 : B - 1 < A)
    (hy0 : 0 ≤ y) (hy_lt : y < Real.arcosh ((1 + B) / A)) :
    let yp := Real.arcosh ((1 + B) / A)
    let ep := Real.exp (-yp)
    let ep_inv := Real.exp yp
    (A / 2) * Real.exp (3 * y / 4) *
        Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) *
        Real.sqrt (1 - ep * Real.exp (-y)) *
        Real.sqrt (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) =
      Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) := by
  intro yp ep ep_inv
  have h1BA' : 1 < (1 + B) / A := (one_lt_div hAp).mpr h1BA
  have hcosh_yp : Real.cosh yp = (1 + B) / A := Real.cosh_arcosh h1BA'.le
  have hep_eq : ep_inv * ep = 1 := by
    dsimp [ep_inv, ep]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hch_lt : Real.cosh y < Real.cosh yp :=
    Real.strictMonoOn_cosh_Ici (Set.mem_Ici.mpr hy0) (Set.mem_Ici.mpr (hy0.trans hy_lt.le)) hy_lt
  have hch_ge : 1 ≤ Real.cosh y := Real.one_le_cosh y
  have hs1 : 0 ≤ Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A)) := by
    have : 2 * Real.cosh y + 2 * ((1 - B) / A) = 2 * ((A * Real.cosh y + 1 - B) / A) := by
      field_simp [hAp.ne']; ring
    rw [this]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (div_nonneg (by nlinarith) hAp.le))
  have hs2 : 0 ≤ 1 - ep * Real.exp (-y) := by
    have : ep * Real.exp (-y) ≤ 1 := by
      dsimp [ep]; rw [← Real.exp_add, Real.exp_le_one_iff]; linarith [hy_lt]
    linarith
  have hs3 : 0 ≤ ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2) := by
    have hlt_e : Real.exp y < Real.exp yp := Real.exp_lt_exp.mpr hy_lt
    have hmul_m : Real.exp (-(y / 2)) * Real.exp (y / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul_e : Real.exp (y / 2) = Real.exp y * Real.exp (-(y / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiff : ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2) =
        (ep_inv - Real.exp y) * Real.exp (-(y / 2)) := by
      rw [hmul_e]; ring
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hlt_e.le) (Real.exp_pos _).le
  have hexp_sq : Real.exp (3 * y / 4) = Real.sqrt (Real.exp (3 * y / 2)) := by
    rw [← Real.sqrt_sq (Real.exp_pos (3 * y / 4)).le, sq, ← Real.exp_add]
    congr 2; ring
  have hexp_combine : Real.exp (3 * y / 2) * Real.exp (-y) *
      ((1 - ep * Real.exp (-y)) * (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2))) =
      2 * ((1 + B) / A - Real.cosh y) := by
    have h_sum : ep + ep_inv = 2 * ((1 + B) / A) := by
      dsimp [ep, ep_inv]; linarith [Real.cosh_eq yp, hcosh_yp]
    have h_ch : Real.exp y + Real.exp (-y) = 2 * Real.cosh y := by
      linarith [Real.cosh_eq y]
    have h32m : Real.exp (3 * y / 2) * Real.exp (-y) = Real.exp (y / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he2 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : ep_inv * ep = 1 := hep_eq
    rw [h32m]
    calc Real.exp (y / 2) * ((1 - ep * Real.exp (-y)) *
          (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)))
        = (1 - ep * Real.exp (-y)) *
            (ep_inv * (Real.exp (y / 2) * Real.exp (-(y / 2))) -
              Real.exp (y / 2) * Real.exp (y / 2)) := by ring
      _ = (1 - ep * Real.exp (-y)) * (ep_inv * 1 - Real.exp y) := by rw [he1, he2]
      _ = ep_inv - Real.exp y - (ep_inv * ep) * Real.exp (-y) +
            ep * (Real.exp y * Real.exp (-y)) := by ring
      _ = ep_inv - Real.exp y - 1 * Real.exp (-y) + ep * 1 := by
          rw [he3, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = (ep + ep_inv) - (Real.exp y + Real.exp (-y)) := by ring
      _ = 2 * ((1 + B) / A - Real.cosh y) := by rw [h_sum, h_ch]; ring
  have hprod : Real.exp (3 * y / 2) * (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) *
      (1 - ep * Real.exp (-y)) * (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) =
      4 * (1 - (B - A * Real.cosh y) ^ 2) / A ^ 2 := by
    calc Real.exp (3 * y / 2) * (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) *
          (1 - ep * Real.exp (-y)) * (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2))
        = (Real.exp (3 * y / 2) * Real.exp (-y) *
            ((1 - ep * Real.exp (-y)) * (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)))) *
            (2 * Real.cosh y + 2 * ((1 - B) / A)) := by ring
      _ = (2 * ((1 + B) / A - Real.cosh y)) * (2 * Real.cosh y + 2 * ((1 - B) / A)) := by
          rw [hexp_combine]
      _ = 4 * (1 - (B - A * Real.cosh y) ^ 2) / A ^ 2 := by field_simp [hAp.ne']; ring
  have hnum_nn : 0 ≤ 4 * (1 - (B - A * Real.cosh y) ^ 2) := by
    have hpos : 0 ≤ 4 * (1 - (B - A * Real.cosh y) ^ 2) / A ^ 2 := by
      rw [← hprod]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hs1) hs2) hs3
    exact (div_nonneg_iff.mp hpos).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le.mpr (sq_pos_of_pos hAp)))
  have hsq : Real.sqrt (Real.exp (3 * y / 2)) *
      Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) *
      Real.sqrt (1 - ep * Real.exp (-y)) *
      Real.sqrt (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) =
      Real.sqrt (4 * (1 - (B - A * Real.cosh y) ^ 2) / A ^ 2) := by
    rw [← Real.sqrt_mul (Real.exp_pos _).le,
      ← Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le hs1),
      ← Real.sqrt_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le hs1) hs2), hprod]
  rw [hexp_sq, mul_assoc (A / 2), mul_assoc (A / 2), mul_assoc (A / 2), hsq,
    Real.sqrt_div hnum_nn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hAp.le,
    show Real.sqrt 4 = 2 by norm_num]
  field_simp [hAp.ne']


end Papers.arxiv_2608_00579

end
