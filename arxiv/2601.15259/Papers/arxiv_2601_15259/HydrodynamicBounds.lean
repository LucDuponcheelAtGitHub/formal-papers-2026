module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.HydrodynamicBromwich

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Uniform Small-Knudsen Real-Axis Bounds for BGK Remainder Integrals

Uniform $\mathcal{O}(\tau^{-1})$ real-axis bounds as $\tau \to 0^+$ for the $W_1^+$ and
regularized $W_2^+$ oscillatory integrals appearing in Section 5.1 of `arXiv:2601.15259v1`,
splitting the real axis at $|x| \le 1$, $1 \le |x| \le 3$, $3 \le |x| \le 12/(\tau r)$, and
$12/(\tau r) \le |x|$, and bounding the Cauchy principal-value tail via the sine integral
`TauCeti.Contour.tendsto_integral_sin_mul_div_atTop`.

## Main declarations

* `Papers.arxiv_2601_15259.norm_integral_bgkW1BranchPos_cexp_le_of_pos`:
  uniform $\mathcal{O}(\tau^{-1})$ bound on
  $\bigl\|\int_{\mathbb{R}} W_1^+(\tau r, x) e^{-\mathrm{i} r t x}\,dx\bigr\|$.
* `Papers.arxiv_2601_15259.norm_integral_bgkW2BranchPos_cexp_le_of_pos`:
  uniform $\mathcal{O}(\tau^{-1})$ bound on the regularized $W_2^+$ integral.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 5.1
  (`\label{expressiondeltarho}`, lines 505--537).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

/-! ### 1. Uniform Small-$\beta$ Real-Axis Bounds and Tail Integrals -/

private lemma quarter_lt_sqrt_pi_div_two : (1 / 4 : ℝ) < Real.sqrt (Real.pi / 2) := by
  have h1 : (1 / 16 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ < Real.sqrt (Real.pi / 2) := Real.sqrt_lt_sqrt (by norm_num) h1

private lemma one_le_sqrt_pi_div_two : (1 : ℝ) ≤ Real.sqrt (Real.pi / 2) := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])

private lemma exp_neg_half_gt_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
  linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]

private lemma norm_sub_plasmaDispersionBranchPos_ge_of_abs_le_one {β x : ℝ} (hβ : β ≤ 1 / 4)
    (hx : |x| ≤ 1) :
    (1 / 4 : ℝ) ≤ ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := by
  have hx2 : -x ^ 2 / 2 ≥ -(1 / 2 : ℝ) := by
    have : x ^ 2 ≤ 1 := by simpa [sq_abs] using sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    linarith
  have him_ge : (1 / 2 : ℝ) < (plasmaDispersionBranchPos (x : ℂ)).im := by
    rw [im_plasmaDispersionBranchPos_ofReal]
    have h1 := one_le_sqrt_pi_div_two
    have h2 : (1 / 2 : ℝ) < Real.exp (-x ^ 2 / 2) :=
      lt_of_lt_of_le exp_neg_half_gt_half (Real.exp_le_exp.mpr hx2)
    nlinarith
  have him_diff : (Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)).im =
      β - (plasmaDispersionBranchPos (x : ℂ)).im := by simp
  have habs : (1 / 4 : ℝ) ≤ |(Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)).im| := by
    rw [him_diff, abs_of_neg (by linarith)]; linarith
  exact habs.trans (Complex.abs_im_le_norm _)

private lemma norm_sub_plasmaDispersionBranchPos_ge_of_abs_ge_one_le_three (β : ℝ) {x : ℝ}
    (hx1 : 1 ≤ |x|) (hx3 : |x| ≤ 3) :
    Real.exp (-9 / 2) ≤ ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := by
  have hx2 : x ^ 2 ≤ 9 := by
    have : |x| ^ 2 ≤ 9 := by nlinarith
    simpa [sq_abs] using this
  have hre : (Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)).re =
      -(plasmaDispersionBranchPos (x : ℂ)).re := by simp
  calc Real.exp (-9 / 2) = 1 * Real.exp (-9 / 2) := (one_mul _).symm
    _ ≤ |x| * Real.exp (-x ^ 2 / 2) :=
        mul_le_mul hx1 (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    _ ≤ |(plasmaDispersionBranchPos (x : ℂ)).re| := abs_re_plasmaDispersionBranchPos_ofReal_ge x
    _ = |(Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)).re| := by rw [hre, abs_neg]
    _ ≤ ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := Complex.abs_re_le_norm _

private lemma norm_bgkW_le_of_abs_le_three {β x : ℝ} (hβ : β ≤ 1 / 4) (hx : |x| ≤ 3) :
    ‖bgkW1BranchPos β (x : ℂ)‖ ≤
        max (4 * (Real.sqrt (Real.pi / 2) + 1))
          ((3 * Real.sqrt (Real.pi / 2) + 1) * Real.exp (9 / 2)) ∧
      ‖bgkW2BranchPos β (x : ℂ)‖ ≤
        max (4 * Real.sqrt (Real.pi / 2)) (Real.sqrt (Real.pi / 2) * Real.exp (9 / 2)) := by
  have hZ : ‖plasmaDispersionBranchPos (x : ℂ)‖ ≤ Real.sqrt (Real.pi / 2) := by
    simpa using norm_plasmaDispersionBranchPos_le (x : ℂ)
  have hnum_abs : ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖ ≤
      |x| * Real.sqrt (Real.pi / 2) + 1 := by
    calc ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖
        ≤ ‖(x : ℂ)‖ * ‖plasmaDispersionBranchPos (x : ℂ)‖ + ‖(1 : ℂ)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ = |x| * ‖plasmaDispersionBranchPos (x : ℂ)‖ + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_one]
      _ ≤ |x| * Real.sqrt (Real.pi / 2) + 1 := by gcongr
  rcases le_or_gt |x| 1 with hx1 | hx1
  · have hden := norm_sub_plasmaDispersionBranchPos_ge_of_abs_le_one hβ hx1
    have hnum1 : ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖ ≤
        Real.sqrt (Real.pi / 2) + 1 :=
      hnum_abs.trans (by nlinarith [Real.sqrt_nonneg (Real.pi / 2)])
    have h1 : ‖bgkW1BranchPos β (x : ℂ)‖ ≤ 4 * (Real.sqrt (Real.pi / 2) + 1) := by
      rw [bgkW1BranchPos_apply, norm_div, div_le_iff₀ (by linarith)]
      calc ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖
          ≤ Real.sqrt (Real.pi / 2) + 1 := hnum1
        _ = 4 * (Real.sqrt (Real.pi / 2) + 1) * (1 / 4) := by ring
        _ ≤ 4 * (Real.sqrt (Real.pi / 2) + 1) *
              ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := by gcongr
    have h2 : ‖bgkW2BranchPos β (x : ℂ)‖ ≤ 4 * Real.sqrt (Real.pi / 2) := by
      rw [bgkW2BranchPos_apply, norm_div, div_le_iff₀ (by linarith)]
      calc ‖plasmaDispersionBranchPos (x : ℂ)‖ ≤ Real.sqrt (Real.pi / 2) := hZ
        _ = 4 * Real.sqrt (Real.pi / 2) * (1 / 4) := by ring
        _ ≤ 4 * Real.sqrt (Real.pi / 2) *
              ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := by gcongr
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
  · have hden := norm_sub_plasmaDispersionBranchPos_ge_of_abs_ge_one_le_three β hx1.le hx
    have hnum3 : ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖ ≤
        3 * Real.sqrt (Real.pi / 2) + 1 := hnum_abs.trans (by gcongr)
    have h1 : ‖bgkW1BranchPos β (x : ℂ)‖ ≤
        (3 * Real.sqrt (Real.pi / 2) + 1) * Real.exp (9 / 2) := by
      rw [bgkW1BranchPos_apply, norm_div, div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hden)]
      calc ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖
          ≤ 3 * Real.sqrt (Real.pi / 2) + 1 := hnum3
        _ = (3 * Real.sqrt (Real.pi / 2) + 1) * Real.exp (9 / 2) * Real.exp (-9 / 2) := by
            rw [mul_assoc, ← Real.exp_add, show (9 / 2 : ℝ) + -9 / 2 = 0 by ring, Real.exp_zero,
              mul_one]
        _ ≤ _ := by gcongr
    have h2 : ‖bgkW2BranchPos β (x : ℂ)‖ ≤ Real.sqrt (Real.pi / 2) * Real.exp (9 / 2) := by
      rw [bgkW2BranchPos_apply, norm_div, div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hden)]
      calc ‖plasmaDispersionBranchPos (x : ℂ)‖ ≤ Real.sqrt (Real.pi / 2) := hZ
        _ = Real.sqrt (Real.pi / 2) * Real.exp (9 / 2) * Real.exp (-9 / 2) := by
            rw [mul_assoc, ← Real.exp_add, show (9 / 2 : ℝ) + -9 / 2 = 0 by ring, Real.exp_zero,
              mul_one]
        _ ≤ _ := by gcongr
    exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩

private lemma norm_sub_plasmaDispersionBranchPos_ge_of_three_le_abs (β : ℝ) {x : ℝ}
    (hx : 3 ≤ |x|) :
    (3 * |x|)⁻¹ ≤ ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hadd := norm_plasmaDispersionBranchPos_add_inv_le_of_im_nonneg hxc (by simp)
  rw [Complex.norm_real, Real.norm_eq_abs] at hadd
  have hre_add : |(plasmaDispersionBranchPos (x : ℂ) + 1 / (x : ℂ)).re| ≤ 6 * |x|⁻¹ ^ 3 :=
    (Complex.abs_re_le_norm _).trans hadd
  have hinv_re : (1 / (x : ℂ)).re = x⁻¹ := by simp
  have hre_split : (plasmaDispersionBranchPos (x : ℂ)).re =
      (plasmaDispersionBranchPos (x : ℂ) + 1 / (x : ℂ)).re - x⁻¹ := by
    rw [Complex.add_re, hinv_re]; ring
  have htri : |x|⁻¹ - 6 * |x|⁻¹ ^ 3 ≤ |(plasmaDispersionBranchPos (x : ℂ)).re| := by
    have h1 : |x⁻¹| - |(plasmaDispersionBranchPos (x : ℂ) + 1 / (x : ℂ)).re| ≤
        |(plasmaDispersionBranchPos (x : ℂ)).re| := by
      have := abs_sub_abs_le_abs_sub x⁻¹ (plasmaDispersionBranchPos (x : ℂ) + 1 / (x : ℂ)).re
      simpa [← hre_split, abs_neg] using this
    rw [abs_inv] at h1; linarith
  have h9 : 9 ≤ |x| ^ 2 := by nlinarith
  have hinv2 : |x|⁻¹ ^ 2 ≤ 1 / 9 := by
    rw [inv_pow, show (1 / 9 : ℝ) = 9⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h9
  have hlow : (3 * |x|)⁻¹ ≤ |x|⁻¹ - 6 * |x|⁻¹ ^ 3 := by
    have hfac : |x|⁻¹ - 6 * |x|⁻¹ ^ 3 = |x|⁻¹ * (1 - 6 * |x|⁻¹ ^ 2) := by ring
    rw [hfac, mul_inv, mul_comm (3⁻¹ : ℝ) |x|⁻¹]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (abs_nonneg _))
  have hre : (Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)).re =
      -(plasmaDispersionBranchPos (x : ℂ)).re := by simp
  calc (3 * |x|)⁻¹ ≤ |(plasmaDispersionBranchPos (x : ℂ)).re| := hlow.trans htri
    _ = |(Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)).re| := by rw [hre, abs_neg]
    _ ≤ ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := Complex.abs_re_le_norm _

private lemma norm_bgkW_le_six_of_three_le_abs (β : ℝ) {x : ℝ} (hx : 3 ≤ |x|) :
    ‖bgkW1BranchPos β (x : ℂ)‖ ≤ 6 ∧ ‖bgkW2BranchPos β (x : ℂ)‖ ≤ 6 := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hden := norm_sub_plasmaDispersionBranchPos_ge_of_three_le_abs β hx
  have hden_pos : 0 < ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ :=
    lt_of_lt_of_le (by positivity) hden
  have hZ0 := norm_plasmaDispersionBranchPos_le_of_im_nonneg hxc (by simp)
  have hZ1 := norm_plasmaDispersionBranchPos_add_inv_le_of_im_nonneg hxc (by simp)
  rw [Complex.norm_real, Real.norm_eq_abs] at hZ0 hZ1
  have hnum1 : ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖ ≤ 6 * |x|⁻¹ ^ 2 := by
    rw [show (x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1 =
        (x : ℂ) * (plasmaDispersionBranchPos (x : ℂ) + 1 / (x : ℂ)) by field_simp [hxc],
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |x| * ‖plasmaDispersionBranchPos (x : ℂ) + 1 / (x : ℂ)‖
        ≤ |x| * (6 * |x|⁻¹ ^ 3) := by gcongr
      _ = 6 * |x|⁻¹ ^ 2 := by simp only [inv_pow]; field_simp [abs_ne_zero.mpr hx0]
  have h1 : ‖bgkW1BranchPos β (x : ℂ)‖ ≤ 6 := by
    rw [bgkW1BranchPos_apply, norm_div, div_le_iff₀ hden_pos]
    calc ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖ ≤ 6 * |x|⁻¹ ^ 2 := hnum1
      _ = (18 * |x|⁻¹) * (3 * |x|)⁻¹ := by
          simp only [inv_pow]; field_simp [abs_ne_zero.mpr hx0]; norm_num
      _ ≤ 6 * (3 * |x|)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
      _ ≤ 6 * ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := by gcongr
  have h2 : ‖bgkW2BranchPos β (x : ℂ)‖ ≤ 6 := by
    rw [bgkW2BranchPos_apply, norm_div, div_le_iff₀ hden_pos]
    calc ‖plasmaDispersionBranchPos (x : ℂ)‖ ≤ 2 * |x|⁻¹ := hZ0
      _ = 6 * (3 * |x|)⁻¹ := by field_simp [abs_ne_zero.mpr hx0]; ring
      _ ≤ 6 * ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := by gcongr
  exact ⟨h1, h2⟩

private lemma norm_bgkW_tail_le {β x : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 4) (hx : 12 / β ≤ |x|) :
    ‖bgkW1BranchPos β (x : ℂ)‖ ≤ (12 * β⁻¹) * (x ^ 2)⁻¹ ∧
      ‖bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹‖ ≤
        (1 + 4 * (β ^ 2)⁻¹ + β⁻¹) * (x ^ 2)⁻¹ := by
  have hx48 : 48 ≤ |x| := by
    have : 48 ≤ 12 / β := by rw [le_div_iff₀ hβ0]; linarith
    exact this.trans hx
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx48; linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hZ0 := norm_plasmaDispersionBranchPos_le_of_im_nonneg hxc (by simp)
  have hZ1 := norm_plasmaDispersionBranchPos_add_inv_le_of_im_nonneg hxc (by simp)
  rw [Complex.norm_real, Real.norm_eq_abs] at hZ0 hZ1
  have hxinv_le : |x|⁻¹ ≤ β / 12 := by
    simpa [inv_div] using inv_anti₀ (div_pos (by norm_num) hβ0) hx
  have hZ_half : ‖plasmaDispersionBranchPos (x : ℂ)‖ ≤ β / 2 := by
    calc ‖plasmaDispersionBranchPos (x : ℂ)‖ ≤ 2 * |x|⁻¹ := hZ0
      _ ≤ 2 * (β / 12) := by gcongr
      _ ≤ β / 2 := by linarith
  have hIβ : ‖Complex.I * (β : ℂ)‖ = β := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
  have hden : β / 2 ≤ ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ := by
    linarith [norm_sub_norm_le (Complex.I * (β : ℂ)) (plasmaDispersionBranchPos (x : ℂ))]
  have hden_ne : Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith)
  have hnum1 : ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖ ≤ 6 * (x ^ 2)⁻¹ := by
    rw [show (x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1 =
        (x : ℂ) * (plasmaDispersionBranchPos (x : ℂ) + 1 / (x : ℂ)) by field_simp [hxc],
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |x| * ‖plasmaDispersionBranchPos (x : ℂ) + 1 / (x : ℂ)‖
        ≤ |x| * (6 * |x|⁻¹ ^ 3) := by gcongr
      _ = 6 * (x ^ 2)⁻¹ := by
          rw [← sq_abs x]; simp only [inv_pow]; field_simp [abs_ne_zero.mpr hx0]
  have h1 : ‖bgkW1BranchPos β (x : ℂ)‖ ≤ (12 * β⁻¹) * (x ^ 2)⁻¹ := by
    rw [bgkW1BranchPos_apply, norm_div, div_le_iff₀ (by linarith)]
    calc ‖(x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1‖ ≤ 6 * (x ^ 2)⁻¹ := hnum1
      _ = (12 * β⁻¹) * (x ^ 2)⁻¹ * (β / 2) := by field_simp [hβ0.ne']; norm_num
      _ ≤ _ := by gcongr
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have hxI : (x : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.im h0
  have hid1 : bgkW2BranchPos β (x : ℂ) + 1 / (Complex.I * (β : ℂ) * (x : ℂ)) =
      (Complex.I * (β : ℂ) * ((x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1) -
        plasmaDispersionBranchPos (x : ℂ)) /
        ((Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)) *
          (Complex.I * (β : ℂ) * (x : ℂ))) := by
    rw [bgkW2BranchPos_apply]; field_simp [hden_ne, Complex.I_ne_zero, hβc, hxc]; ring
  have hid2 : (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ -
      1 / (Complex.I * (β : ℂ) * (x : ℂ)) =
      1 / ((β : ℂ) * (x : ℂ) * ((x : ℂ) - Complex.I)) := by
    field_simp [Complex.I_ne_zero, hβc, hxc, hxI]; ring
  have hw2_1 : ‖bgkW2BranchPos β (x : ℂ) + 1 / (Complex.I * (β : ℂ) * (x : ℂ))‖ ≤
      (1 + 4 * (β ^ 2)⁻¹) * (x ^ 2)⁻¹ := by
    rw [hid1, norm_div, norm_mul, norm_mul, hIβ, Complex.norm_real, Real.norm_eq_abs]
    have hnum_direct : ‖Complex.I * (β : ℂ) *
        ((x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1) -
        plasmaDispersionBranchPos (x : ℂ)‖ ≤ (β ^ 2 / 2 + 2) * |x|⁻¹ := by
      calc ‖_ - _‖
          ≤ ‖Complex.I * (β : ℂ) * ((x : ℂ) * plasmaDispersionBranchPos (x : ℂ) + 1)‖ +
              ‖plasmaDispersionBranchPos (x : ℂ)‖ := norm_sub_le _ _
        _ ≤ β * (6 * (x ^ 2)⁻¹) + 2 * |x|⁻¹ := by rw [norm_mul, hIβ]; gcongr
        _ = (6 * β * |x|⁻¹ + 2) * |x|⁻¹ := by
            rw [← sq_abs x]; field_simp [abs_ne_zero.mpr hx0]
        _ ≤ (6 * β * (β / 12) + 2) * |x|⁻¹ := by gcongr
        _ = (β ^ 2 / 2 + 2) * |x|⁻¹ := by ring
    have hlow_d : (β / 2) * (β * |x|) ≤
        ‖Complex.I * (β : ℂ) - plasmaDispersionBranchPos (x : ℂ)‖ * (β * |x|) := by gcongr
    rw [div_le_iff₀ (by positivity)]
    calc ‖_ - _‖ ≤ (β ^ 2 / 2 + 2) * |x|⁻¹ := hnum_direct
      _ = (1 + 4 * (β ^ 2)⁻¹) * (x ^ 2)⁻¹ * ((β / 2) * (β * |x|)) := by
          rw [← sq_abs x]; field_simp [hβ0.ne', abs_ne_zero.mpr hx0]; ring
      _ ≤ _ := by gcongr
  have hw2_2 : ‖(Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ -
      1 / (Complex.I * (β : ℂ) * (x : ℂ))‖ ≤ β⁻¹ * (x ^ 2)⁻¹ := by
    rw [hid2, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ0.le, Complex.norm_real, Real.norm_eq_abs]
    have hx_sub : |x| ≤ ‖(x : ℂ) - Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) - Complex.I)
    calc (β * |x| * ‖(x : ℂ) - Complex.I‖)⁻¹
        ≤ (β * |x| * |x|)⁻¹ := inv_anti₀ (mul_pos (mul_pos hβ0 (by linarith)) (by linarith))
            (mul_le_mul_of_nonneg_left hx_sub (mul_nonneg hβ0.le (abs_nonneg x)))
      _ = β⁻¹ * (x ^ 2)⁻¹ := by rw [mul_assoc, ← sq, sq_abs, mul_inv]
  have hsplit : bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ =
      (bgkW2BranchPos β (x : ℂ) + 1 / (Complex.I * (β : ℂ) * (x : ℂ))) +
      ((Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ -
        1 / (Complex.I * (β : ℂ) * (x : ℂ))) := by ring
  refine ⟨h1, ?_⟩
  rw [hsplit]
  calc ‖_ + _‖
      ≤ ‖bgkW2BranchPos β (x : ℂ) + 1 / (Complex.I * (β : ℂ) * (x : ℂ))‖ +
        ‖(Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ -
          1 / (Complex.I * (β : ℂ) * (x : ℂ))‖ := norm_add_le _ _
    _ ≤ (1 + 4 * (β ^ 2)⁻¹) * (x ^ 2)⁻¹ + β⁻¹ * (x ^ 2)⁻¹ := add_le_add hw2_1 hw2_2
    _ = (1 + 4 * (β ^ 2)⁻¹ + β⁻¹) * (x ^ 2)⁻¹ := by ring

private lemma integrableOn_inv_sq_of_one_le {s : Set ℝ} (hs : MeasurableSet s)
    (h1 : ∀ x ∈ s, 1 ≤ |x|) : IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) s := by
  refine (integrable_inv_one_add_sq.const_mul 2).integrableOn.mono'
    ((measurable_id.pow_const 2).inv.aestronglyMeasurable)
    (ae_restrict_of_forall_mem hs fun x hx ↦ ?_)
  have hax : 1 ≤ |x| := h1 x hx
  have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos (by linarith)
  have hsq : 1 + x ^ 2 ≤ 2 * x ^ 2 := by
    have : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  calc (x ^ 2)⁻¹ = (x ^ 2)⁻¹ * (1 + x ^ 2) * (1 + x ^ 2)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ (x ^ 2)⁻¹ * (2 * x ^ 2) * (1 + x ^ 2)⁻¹ := by gcongr
    _ = 2 * (1 + x ^ 2)⁻¹ := by
        rw [mul_comm (2 : ℝ) (x ^ 2), ← mul_assoc, inv_mul_cancel₀ hx2.ne', one_mul, mul_comm]

private lemma integral_Ioi_inv_sq {R : ℝ} (hR : 1 ≤ R) :
    IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Ioi R) ∧
      (∫ x in Ioi R, (x ^ 2)⁻¹) = R⁻¹ := by
  have hint := integrableOn_inv_sq_of_one_le measurableSet_Ioi fun x hx ↦
    (hR.trans (Set.mem_Ioi.mp hx).le).trans (le_abs_self x)
  have hderiv : ∀ x ∈ Ici R, HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((x ^ 2)⁻¹) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hR, Set.mem_Ici.mp hx]
    simpa using (hasDerivAt_inv hx0).fun_neg
  have htend : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [zero_sub, neg_neg] at heval
  exact ⟨hint, heval⟩

private lemma integral_Iic_neg_inv_sq {R : ℝ} (hR : 1 ≤ R) :
    IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Iic (-R)) ∧
      (∫ x in Iic (-R), (x ^ 2)⁻¹) = R⁻¹ := by
  obtain ⟨_, heval⟩ := integral_Ioi_inv_sq hR
  have hint_neg : IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Iic (-R)) :=
    integrableOn_inv_sq_of_one_le measurableSet_Iic fun x hx ↦ by
      have hx1 : x ≤ -1 := by linarith [Set.mem_Iic.mp hx]
      rw [abs_of_neg (by linarith)]; linarith
  have hcomp := integral_comp_neg_Iic (-R) (fun x : ℝ ↦ (x ^ 2)⁻¹)
  simp only [neg_sq, neg_neg] at hcomp
  exact ⟨hint_neg, hcomp.trans heval⟩

private lemma split_integral_symm (g : ℝ → ℂ) (hg : Integrable g) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x : ℝ, g x) =
      (∫ x in Iic (-R), g x) + (∫ x in (-R)..R, g x) + (∫ x in Ioi R, g x) := by
  have h1 := integral_add_compl measurableSet_Iic hg (s := Iic R)
  rw [Set.compl_Iic] at h1
  have hunion : Iic (-R) ∪ Ioc (-R) R = Iic R := by
    ext x; simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (h | ⟨_, h⟩) <;> linarith
    · intro h; rcases le_or_gt x (-R) with hx | hx <;> [exact Or.inl hx; exact Or.inr ⟨hx, h⟩]
  have hdisj : Disjoint (Iic (-R)) (Ioc (-R) R) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, h2.1]
  have h2 := setIntegral_union hdisj measurableSet_Ioc hg.integrableOn hg.integrableOn
  rw [hunion, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)] at h2
  rw [← h1, h2]

private lemma exists_bound_integral_sin_mul_div {a : ℝ} (ha : 0 < a) :
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ M : ℝ, 3 ≤ M →
      |∫ x in (3 : ℝ)..M, Real.sin (a * x) / x| ≤ S₀ := by
  let f : ℝ → ℝ := fun x ↦ a * Real.sinc (a * x)
  have hf_cont : Continuous f := continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul continuous_id))
  let G : ℝ → ℝ := fun R ↦ ∫ x in (0 : ℝ)..R, f x
  have hG_cont : Continuous G := intervalIntegral.continuous_primitive
    (fun b c ↦ hf_cont.intervalIntegrable b c) 0
  have h_eq : ∀ u v : ℝ, (∫ x in u..v, Real.sin (a * x) / x) = ∫ x in u..v, f x :=
    fun u v ↦ by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx _
      have hx0 : x ≠ 0 := by simpa using hx
      dsimp only [f]
      rw [Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hx0)]
      field_simp [ha.ne']
  have hG_lim : Tendsto G atTop (𝓝 (Real.pi / 2)) :=
    (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha).congr fun R ↦ h_eq 0 R
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hG_lim.eventually
    (Metric.ball_mem_nhds (Real.pi / 2) one_pos))
  let R_top : ℝ := max R₁ 0
  obtain ⟨x₀, _, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R_top)).exists_isMaxOn
    ⟨0, by simp [R_top]⟩ hG_cont.abs.continuousOn
  let B : ℝ := max (|G x₀|) (Real.pi / 2 + 1)
  have hB : ∀ R : ℝ, 0 ≤ R → |G R| ≤ B := fun R hR ↦ by
    rcases le_or_gt R R_top with hle | hgt
    · exact (hmax ⟨hR, hle⟩).trans (le_max_left _ _)
    · have hball := hR₁ R ((le_max_left R₁ 0).trans hgt.le)
      rw [Real.dist_eq] at hball
      have h1 : |G R| ≤ |Real.pi / 2| + 1 := by
        linarith [abs_sub_abs_le_abs_sub (G R) (Real.pi / 2)]
      rw [abs_of_pos (half_pos Real.pi_pos)] at h1
      exact h1.trans (le_max_right _ _)
  refine ⟨2 * B, by positivity, fun M hM ↦ ?_⟩
  have h3M : (∫ x in (3 : ℝ)..M, Real.sin (a * x) / x) = G M - G 3 := by
    rw [h_eq 3 M, eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 3) (hf_cont.intervalIntegrable 3 M)]
  rw [h3M]
  calc |G M - G 3| ≤ |G M| + |G 3| := abs_sub _ _
    _ ≤ B + B := add_le_add (hB M (by linarith)) (hB 3 (by norm_num))
    _ = 2 * B := by ring

private lemma norm_cexp_neg_I_mul_ofReal_scale (a x : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (a : ℂ) * (x : ℂ)).re = 0 := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, neg_zero]
  rw [hre, Real.exp_zero]

private lemma norm_integral_inv_sub_I_cexp_interval {β a : ℝ} (hβ0 : 0 < β)
    (hR3 : 3 ≤ 12 / β) (S₀ : ℝ)
    (hS₀ : ∀ M : ℝ, 3 ≤ M → |∫ x in (3 : ℝ)..M, Real.sin (a * x) / x| ≤ S₀) :
    ‖∫ x in (-(12 / β))..(12 / β),
      (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ *
        Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))‖ ≤ (6 + 2 / 3 + 2 * S₀) * β⁻¹ := by
  let R : ℝ := 12 / β
  let g : ℝ → ℂ := fun x ↦
    (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ *
      Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))
  have hg_cont : Continuous g := by
    refine ((continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).inv₀
      fun x h0 ↦ ?_).mul (by fun_prop)
    have hne : (x : ℂ) - Complex.I ≠ 0 := fun hx ↦ by simpa using congrArg Complex.im hx
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ0.ne')) hne h0
  have hsplit : ∫ x in (-R)..R, g x =
      (∫ x in (-R)..(-3), g x) + (∫ x in (-3 : ℝ)..3, g x) + (∫ x in (3 : ℝ)..R, g x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-R) 3) (hg_cont.intervalIntegrable 3 R),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-R) (-3)) (hg_cont.intervalIntegrable (-3) 3)]
  have hmid : ‖∫ x in (-3 : ℝ)..3, g x‖ ≤ 6 * β⁻¹ := by
    have hbd : ∀ x ∈ Set.uIoc (-3 : ℝ) 3, ‖g x‖ ≤ β⁻¹ := fun x _ ↦ by
      dsimp only [g]
      rw [norm_mul, norm_cexp_neg_I_mul_ofReal_scale, mul_one, norm_inv, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
      have hsub : 1 ≤ ‖(x : ℂ) - Complex.I‖ := by
        simpa using Complex.abs_im_le_norm ((x : ℂ) - Complex.I)
      calc (β * ‖(x : ℂ) - Complex.I‖)⁻¹
          ≤ (β * 1)⁻¹ := inv_anti₀ (mul_pos hβ0 one_pos) (mul_le_mul_of_nonneg_left hsub hβ0.le)
        _ = β⁻¹ := by rw [mul_one]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [show |(3 : ℝ) - (-3)| = 6 by norm_num, mul_comm] at hle
    exact hle
  let d : ℝ → ℂ := fun x ↦
    ((β : ℂ) * (x : ℂ) * ((x : ℂ) - Complex.I))⁻¹ *
      Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))
  let p : ℝ → ℂ := fun x ↦
    (Complex.I * (β : ℂ))⁻¹ * ((x : ℂ)⁻¹ * Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)))
  have hpt : ∀ x : ℝ, x ≠ 0 → g x = p x + d x := fun x hx ↦ by
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
    have hxI : (x : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.im h0
    dsimp only [g, p, d]
    rw [← mul_assoc ((Complex.I * (β : ℂ))⁻¹), ← add_mul]
    congr 1; field_simp [Complex.I_ne_zero, hβc, hxc, hxI]; ring
  have hd_cont : ∀ s : Set ℝ, (∀ x ∈ s, x ≠ 0) → ContinuousOn d s := fun s hs ↦ by
    refine ((continuous_const.mul Complex.continuous_ofReal |>.mul
      (Complex.continuous_ofReal.sub continuous_const)).continuousOn.inv₀ fun x hx ↦ ?_).mul
      (Continuous.continuousOn (by fun_prop))
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs x hx)
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
    have hxI : (x : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.im h0
    exact mul_ne_zero (mul_ne_zero hβc hxc) hxI
  have hd_cont_pos := hd_cont (uIcc 3 R) fun x hx ↦ by rw [uIcc_of_le hR3] at hx; linarith [hx.1]
  have hd_cont_neg := hd_cont (uIcc (-R) (-3)) fun x hx ↦ by
    rw [uIcc_of_le (by linarith : -R ≤ -3)] at hx; linarith [hx.2]
  have hp_cont_pos : ContinuousOn p (uIcc 3 R) := by
    refine continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn.inv₀ fun x hx ↦ ?_).mul
      (Continuous.continuousOn (by fun_prop)))
    rw [uIcc_of_le hR3] at hx; exact Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
  have hp_cont_neg : ContinuousOn p (uIcc (-R) (-3)) := by
    refine continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn.inv₀ fun x hx ↦ ?_).mul
      (Continuous.continuousOn (by fun_prop)))
    rw [uIcc_of_le (by linarith : -R ≤ -3)] at hx
    exact Complex.ofReal_ne_zero.mpr (by linarith [hx.2])
  have hinv2_int : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume 3 R := by
    refine (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun x hx ↦ ?_)
      |>.intervalIntegrable
    rw [uIcc_of_le hR3] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    positivity
  have hinv2_val : (∫ x in (3 : ℝ)..R, (x ^ 2)⁻¹) ≤ 1 / 3 := by
    have hderiv : ∀ x ∈ uIcc (3 : ℝ) R, HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((x ^ 2)⁻¹) x :=
      fun x hx ↦ by
        rw [uIcc_of_le hR3] at hx
        simpa using (hasDerivAt_inv (by linarith [hx.1] : x ≠ 0)).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv2_int]
    have : 0 < R⁻¹ := by positivity
    linarith
  have hd_bd_of : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x in (3 : ℝ)..R, d (s * x)‖ ≤ (1 / 3) * β⁻¹ := fun s hs ↦ by
    have hbd : ∀ x ∈ Ioc (3 : ℝ) R, ‖d (s * x)‖ ≤ β⁻¹ * (x ^ 2)⁻¹ := fun x hx ↦ by
      have hxpos : 0 < x := by linarith [hx.1]
      have hsx : |s * x| = x := by
        rcases hs with rfl | rfl <;> simp [abs_of_pos hxpos]
      dsimp only [d]
      rw [norm_mul, norm_cexp_neg_I_mul_ofReal_scale, mul_one, norm_inv, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hβ0.le, Complex.norm_real, Real.norm_eq_abs, hsx]
      have hx_sub : x ≤ ‖((s * x : ℝ) : ℂ) - Complex.I‖ := by
        simpa [hsx] using Complex.abs_re_le_norm (((s * x : ℝ) : ℂ) - Complex.I)
      calc (β * x * ‖((s * x : ℝ) : ℂ) - Complex.I‖)⁻¹
          ≤ (β * x * x)⁻¹ := inv_anti₀ (mul_pos (mul_pos hβ0 hxpos) hxpos)
              (mul_le_mul_of_nonneg_left hx_sub (mul_nonneg hβ0.le hxpos.le))
        _ = β⁻¹ * (x ^ 2)⁻¹ := by rw [mul_assoc, ← sq, mul_inv]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hR3 (Eventually.of_forall hbd)
      (hinv2_int.const_mul β⁻¹)
    rw [intervalIntegral.integral_const_mul] at hle
    calc ‖∫ x in (3 : ℝ)..R, d (s * x)‖ ≤ β⁻¹ * ∫ x in (3 : ℝ)..R, (x ^ 2)⁻¹ := hle
      _ ≤ β⁻¹ * (1 / 3) := mul_le_mul_of_nonneg_left hinv2_val (by positivity)
      _ = (1 / 3) * β⁻¹ := mul_comm _ _
  have hd_pos_bd : ‖∫ x in (3 : ℝ)..R, d x‖ ≤ (1 / 3) * β⁻¹ := by
    simpa using hd_bd_of 1 (Or.inl rfl)
  have hd_neg_bd : ‖∫ x in (-R)..(-3), d x‖ ≤ (1 / 3) * β⁻¹ := by
    rw [← intervalIntegral.integral_comp_neg d (a := (3 : ℝ)) (b := R)]
    simpa [neg_one_mul] using hd_bd_of (-1) (Or.inr rfl)
  have hp_sum_bd : ‖(∫ x in (-R)..(-3), p x) + (∫ x in (3 : ℝ)..R, p x)‖ ≤ 2 * S₀ * β⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_neg p (a := (3 : ℝ)) (b := R)
    have hp_neg_int : IntervalIntegrable (fun x : ℝ ↦ p (-x)) volume 3 R :=
      (hp_cont_neg.comp continuous_neg.continuousOn fun x hx ↦ by
        rw [uIcc_of_le hR3] at hx; rw [uIcc_of_le (by linarith : -R ≤ -3)]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩).intervalIntegrable
    rw [← hcomp, ← intervalIntegral.integral_add hp_neg_int hp_cont_pos.intervalIntegrable]
    have hadd_eq : ∀ x ∈ uIcc (3 : ℝ) R, p (-x) + p x =
        (Complex.I * (β : ℂ))⁻¹ * (-2 * Complex.I) * ((Real.sin (a * x) / x : ℝ) : ℂ) := by
      intro x hx
      rw [uIcc_of_le hR3] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      dsimp only [p]
      have hexp : Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)) -
          Complex.exp (-Complex.I * (a : ℂ) * ((-x : ℝ) : ℂ)) =
          -2 * Complex.I * (Real.sin (a * x) : ℂ) := by
        rw [show -Complex.I * (a : ℂ) * (x : ℂ) = (-((a * x : ℝ) : ℂ)) * Complex.I by
            push_cast; ring,
          show -Complex.I * (a : ℂ) * ((-x : ℝ) : ℂ) = ((a * x : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
          Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      calc (Complex.I * (β : ℂ))⁻¹ * (((-x : ℝ) : ℂ)⁻¹ *
              Complex.exp (-Complex.I * (a : ℂ) * ((-x : ℝ) : ℂ))) +
            (Complex.I * (β : ℂ))⁻¹ * ((x : ℂ)⁻¹ *
              Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)))
          = (Complex.I * (β : ℂ))⁻¹ * ((x : ℂ)⁻¹ *
              (Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ)) -
                Complex.exp (-Complex.I * (a : ℂ) * ((-x : ℝ) : ℂ)))) := by
            push_cast; ring
        _ = (Complex.I * (β : ℂ))⁻¹ * (-2 * Complex.I) *
              ((Real.sin (a * x) / x : ℝ) : ℂ) := by
            rw [hexp]; push_cast; field_simp [hx0]
    rw [intervalIntegral.integral_congr hadd_eq, intervalIntegral.integral_const_mul]
    have hsinc_int : IntervalIntegrable (fun x : ℝ ↦ Real.sin (a * x) / x) volume 3 R := by
      refine (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        continuousOn_id fun x hx h0 ↦ ?_).intervalIntegrable
      rw [uIcc_of_le hR3] at hx; simp only [id_eq] at h0; linarith [hx.1]
    have hofReal : (∫ x in (3 : ℝ)..R, ((Real.sin (a * x) / x : ℝ) : ℂ)) =
        ((∫ x in (3 : ℝ)..R, Real.sin (a * x) / x : ℝ) : ℂ) := by
      simp_rw [← Complex.ofRealCLM_apply]
      exact Complex.ofRealCLM.intervalIntegral_comp_comm hsinc_int
    rw [hofReal]
    simp only [norm_mul, norm_inv, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, mul_one, one_mul, abs_of_pos hβ0]
    calc β⁻¹ * 2 * |∫ x in (3 : ℝ)..R, Real.sin (a * x) / x|
        ≤ β⁻¹ * 2 * S₀ := by gcongr; exact hS₀ R hR3
      _ = 2 * S₀ * β⁻¹ := by ring
  have hg_pos_eq : ∫ x in (3 : ℝ)..R, g x =
      (∫ x in (3 : ℝ)..R, p x) + (∫ x in (3 : ℝ)..R, d x) := by
    rw [← intervalIntegral.integral_add hp_cont_pos.intervalIntegrable
      hd_cont_pos.intervalIntegrable]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hR3] at hx; exact hpt x (by linarith [hx.1])
  have hg_neg_eq : ∫ x in (-R)..(-3), g x =
      (∫ x in (-R)..(-3), p x) + (∫ x in (-R)..(-3), d x) := by
    rw [← intervalIntegral.integral_add hp_cont_neg.intervalIntegrable
      hd_cont_neg.intervalIntegrable]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith : -R ≤ -3)] at hx; exact hpt x (by linarith [hx.2])
  rw [hsplit, hg_pos_eq, hg_neg_eq, show
    ((∫ x in (-R)..(-3), p x) + (∫ x in (-R)..(-3), d x)) + (∫ x in (-3 : ℝ)..3, g x) +
      ((∫ x in (3 : ℝ)..R, p x) + (∫ x in (3 : ℝ)..R, d x)) =
    (∫ x in (-3 : ℝ)..3, g x) + (∫ x in (-R)..(-3), d x) + (∫ x in (3 : ℝ)..R, d x) +
      ((∫ x in (-R)..(-3), p x) + (∫ x in (3 : ℝ)..R, p x)) by ring]
  calc ‖(∫ x in (-3 : ℝ)..3, g x) + (∫ x in (-R)..(-3), d x) + (∫ x in (3 : ℝ)..R, d x) +
          ((∫ x in (-R)..(-3), p x) + (∫ x in (3 : ℝ)..R, p x))‖
      ≤ ‖∫ x in (-3 : ℝ)..3, g x‖ + ‖∫ x in (-R)..(-3), d x‖ + ‖∫ x in (3 : ℝ)..R, d x‖ +
          ‖(∫ x in (-R)..(-3), p x) + (∫ x in (3 : ℝ)..R, p x)‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 6 * β⁻¹ + (1 / 3) * β⁻¹ + (1 / 3) * β⁻¹ + 2 * S₀ * β⁻¹ := by gcongr
    _ = (6 + 2 / 3 + 2 * S₀) * β⁻¹ := by ring

private lemma norm_integral_symm_band_le {β M : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    {h : ℝ → ℂ} (hcont : Continuous h)
    (hmid_bd : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ‖h x‖ ≤ M)
    (htail_bd : ∀ x : ℝ, 3 ≤ |x| → ‖h x‖ ≤ 6) :
    ‖∫ x in (-(12 / β))..(12 / β), h x‖ ≤ (144 + 6 * M) * β⁻¹ := by
  let R : ℝ := 12 / β
  have hR48 : 48 ≤ R := by rw [le_div_iff₀ hβ0]; linarith
  have hR3 : 3 ≤ R := by linarith
  have h1_le_βinv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr (by linarith)
  have hwing : ∀ a b : ℝ, a ≤ b → b - a ≤ R → (∀ x ∈ Set.Ioc a b, 3 ≤ |x|) →
      ‖∫ x in a..b, h x‖ ≤ 72 * β⁻¹ := fun a b hab hlen h3 ↦ by
    have hle : ‖∫ x in a..b, h x‖ ≤ 6 * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
        rw [Set.uIoc_of_le hab] at hx; exact htail_bd x (h3 x hx)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    calc ‖∫ x in a..b, h x‖ ≤ 6 * (b - a) := hle
      _ ≤ 6 * R := by gcongr
      _ = 72 * β⁻¹ := by dsimp only [R]; ring
  have hleft : ‖∫ x in (-R)..(-3), h x‖ ≤ 72 * β⁻¹ := hwing (-R) (-3) (by linarith)
    (by linarith) fun x hx ↦ by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
  have hright : ‖∫ x in (3 : ℝ)..R, h x‖ ≤ 72 * β⁻¹ := hwing 3 R hR3
    (by linarith) fun x hx ↦ by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
  have hmid : ‖∫ x in (-3 : ℝ)..3, h x‖ ≤ 6 * M * β⁻¹ := by
    have hle : ‖∫ x in (-3 : ℝ)..3, h x‖ ≤ M * |(3 : ℝ) - (-3)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx; exact hmid_bd x ⟨hx.1.le, hx.2⟩
    rw [show |(3 : ℝ) - (-3)| = 6 by norm_num] at hle
    have hM0 : 0 ≤ M := (norm_nonneg (h 0)).trans (hmid_bd 0 (by norm_num))
    calc ‖∫ x in (-3 : ℝ)..3, h x‖ ≤ M * 6 := hle
      _ = 6 * M * 1 := by ring
      _ ≤ 6 * M * β⁻¹ := by gcongr
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 3) (hcont.intervalIntegrable 3 R),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) (-3)) (hcont.intervalIntegrable (-3) 3)]
  calc ‖(∫ x in (-R)..(-3), h x) + (∫ x in (-3 : ℝ)..3, h x) + (∫ x in (3 : ℝ)..R, h x)‖
      ≤ ‖∫ x in (-R)..(-3), h x‖ + ‖∫ x in (-3 : ℝ)..3, h x‖ +
          ‖∫ x in (3 : ℝ)..R, h x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 72 * β⁻¹ + 6 * M * β⁻¹ + 72 * β⁻¹ := by gcongr
    _ = (144 + 6 * M) * β⁻¹ := by ring

private lemma norm_integral_tails_le {β : ℝ} (C : ℝ) {f : ℝ → ℂ}
    (hint : Integrable f) (htail : ∀ x : ℝ, 12 / β ≤ |x| → ‖f x‖ ≤ C * (x ^ 2)⁻¹)
    (hR1 : 1 ≤ 12 / β) :
    ‖∫ x in Iic (-(12 / β)), f x‖ ≤ C * (12 / β)⁻¹ ∧
      ‖∫ x in Ioi (12 / β), f x‖ ≤ C * (12 / β)⁻¹ := by
  obtain ⟨hIoi_int, hIoi_val⟩ := integral_Ioi_inv_sq hR1
  obtain ⟨hIic_int, hIic_val⟩ := integral_Iic_neg_inv_sq hR1
  have hpos : ‖∫ x in Ioi (12 / β), f x‖ ≤ C * (12 / β)⁻¹ := by
    have hle := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint.norm.integrableOn (hIoi_int.const_mul C) measurableSet_Ioi
        fun x hx ↦ htail x ((le_abs_self x).trans' (Set.mem_Ioi.mp hx).le))
    rwa [integral_const_mul, hIoi_val] at hle
  have hneg : ‖∫ x in Iic (-(12 / β)), f x‖ ≤ C * (12 / β)⁻¹ := by
    have hle := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint.norm.integrableOn (hIic_int.const_mul C) measurableSet_Iic
        fun x hx ↦ htail x (by
          rw [abs_of_neg (by linarith [Set.mem_Iic.mp hx])]; linarith [Set.mem_Iic.mp hx]))
    rwa [integral_const_mul, hIic_val] at hle
  exact ⟨hneg, hpos⟩

/-! ### 2. Uniform $\mathcal{O}(\tau^{-1})$ Real-Axis Integral Bounds -/

/-- Uniform $\mathcal{O}(\tau^{-1})$ bound on the real-axis $W_1^+$ oscillatory integral for
$\tau \in (0, r^{-1}/4]$. -/
theorem norm_integral_bgkW1BranchPos_cexp_le_of_pos {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ τ ∈ Ioc 0 (r⁻¹ * (1 / 4)), ∀ t : ℝ,
      ‖∫ x : ℝ, bgkW1BranchPos (τ * r) (x : ℂ) *
        Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))‖ ≤ C * τ⁻¹ := by
  let M₁ : ℝ := max (4 * (Real.sqrt (Real.pi / 2) + 1))
    ((3 * Real.sqrt (Real.pi / 2) + 1) * Real.exp (9 / 2))
  have hM₁ : 0 < M₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨(146 + 6 * M₁) * r⁻¹, by positivity, fun τ hτ t ↦ ?_⟩
  let β : ℝ := τ * r
  have hβ0 : 0 < β := mul_pos hτ.1 hr
  have hβ : β ≤ 1 / 4 := by
    calc β = τ * r := rfl
      _ ≤ (r⁻¹ * (1 / 4)) * r := mul_le_mul_of_nonneg_right hτ.2 hr.le
      _ = 1 / 4 := by field_simp [hr.ne']
  have hβ_ne : β ≠ Real.sqrt (Real.pi / 2) := (lt_of_le_of_lt hβ quarter_lt_sqrt_pi_div_two).ne
  have hint := integrable_bgkW1BranchPos_cexp_ofReal hβ0 hβ_ne (r * t)
  let R : ℝ := 12 / β
  have hR48 : 48 ≤ R := by rw [le_div_iff₀ hβ0]; linarith
  let f : ℝ → ℂ := fun x ↦
    bgkW1BranchPos β (x : ℂ) * Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))
  have hf_norm : ∀ x : ℝ, ‖f x‖ = ‖bgkW1BranchPos β (x : ℂ)‖ := fun x ↦ by
    dsimp only [f]; rw [norm_mul, norm_cexp_neg_I_mul_ofReal_scale, mul_one]
  have hf_cont : Continuous f := by
    simp_rw [f, bgkW1BranchPos_apply]
    refine (((Complex.continuous_ofReal.mul
        (differentiable_plasmaDispersionBranchPos.continuous.comp Complex.continuous_ofReal)).add
        continuous_const).div
      (continuous_const.sub
        (differentiable_plasmaDispersionBranchPos.continuous.comp Complex.continuous_ofReal))
      fun x h0 ↦ ?_).mul (by fun_prop)
    exact plasmaDispersionBranchPos_ofReal_ne_I_mul hβ_ne x (sub_eq_zero.mp h0).symm
  rw [split_integral_symm f hint (by linarith)]
  obtain ⟨htail_neg, htail_pos⟩ := norm_integral_tails_le (12 * β⁻¹) hint
    (fun x hx ↦ by rw [hf_norm]; exact (norm_bgkW_tail_le hβ0 hβ hx).1) (by linarith)
  have htail_one : (12 * β⁻¹) * (12 / β)⁻¹ = 1 := by field_simp [hβ0.ne']
  rw [htail_one] at htail_neg htail_pos
  have h1_le_βinv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr (by linarith)
  have hband := norm_integral_symm_band_le hβ0 hβ hf_cont
    (fun x hx ↦ by rw [hf_norm]; exact (norm_bgkW_le_of_abs_le_three hβ (abs_le.mpr hx)).1)
    (fun x hx ↦ by rw [hf_norm]; exact (norm_bgkW_le_six_of_three_le_abs β hx).1)
  calc ‖(∫ x in Iic (-R), f x) + (∫ x in (-R)..R, f x) + (∫ x in Ioi R, f x)‖
      ≤ ‖∫ x in Iic (-R), f x‖ + ‖∫ x in (-R)..R, f x‖ + ‖∫ x in Ioi R, f x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ β⁻¹ + (144 + 6 * M₁) * β⁻¹ + β⁻¹ :=
        add_le_add (add_le_add (htail_neg.trans h1_le_βinv) hband) (htail_pos.trans h1_le_βinv)
    _ = (146 + 6 * M₁) * β⁻¹ := by ring
    _ = (146 + 6 * M₁) * r⁻¹ * τ⁻¹ := by dsimp only [β]; rw [mul_inv]; ring

/-- Uniform $\mathcal{O}(\tau^{-1})$ bound on the regularized $W_2^+$ oscillatory integral for
$\tau \in (0, r^{-1}/4]$ ($r > 0$, $t > 0$). -/
theorem norm_integral_bgkW2BranchPos_cexp_le_of_pos {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ C > 0, ∀ τ ∈ Ioc 0 (r⁻¹ * (1 / 4)),
      ‖∫ x : ℝ, (bgkW2BranchPos (τ * r) (x : ℂ) +
        (Complex.I * ((τ * r : ℝ) : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
        Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))‖ ≤ C * τ⁻¹ := by
  obtain ⟨S₀, hS₀_nn, hS₀⟩ := exists_bound_integral_sin_mul_div (mul_pos hr ht)
  let M₂ : ℝ := max (4 * Real.sqrt (Real.pi / 2)) (Real.sqrt (Real.pi / 2) * Real.exp (9 / 2))
  have hM₂ : 0 < M₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨(155 + 2 / 3 + 6 * M₂ + 2 * S₀) * r⁻¹, by positivity, fun τ hτ ↦ ?_⟩
  let β : ℝ := τ * r
  have hβ0 : 0 < β := mul_pos hτ.1 hr
  have hβ : β ≤ 1 / 4 := by
    calc β = τ * r := rfl
      _ ≤ (r⁻¹ * (1 / 4)) * r := mul_le_mul_of_nonneg_right hτ.2 hr.le
      _ = 1 / 4 := by field_simp [hr.ne']
  have hβ_ne : β ≠ Real.sqrt (Real.pi / 2) := (lt_of_le_of_lt hβ quarter_lt_sqrt_pi_div_two).ne
  have hint := integrable_bgkW2BranchPos_add_inv_sub_I_cexp hβ0 hβ_ne (r * t)
  let R : ℝ := 12 / β
  have hR48 : 48 ≤ R := by rw [le_div_iff₀ hβ0]; linarith
  let f : ℝ → ℂ := fun x ↦
    (bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹) *
      Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))
  have hf_norm : ∀ x : ℝ, ‖f x‖ =
      ‖bgkW2BranchPos β (x : ℂ) + (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹‖ := fun x ↦ by
    dsimp only [f]; rw [norm_mul, norm_cexp_neg_I_mul_ofReal_scale, mul_one]
  rw [split_integral_symm f hint (by linarith)]
  have h1_le_βinv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr (by linarith)
  have htail_coeff : (1 + 4 * (β ^ 2)⁻¹ + β⁻¹) * (12 / β)⁻¹ ≤ 2 * β⁻¹ := by
    have heq : (1 + 4 * (β ^ 2)⁻¹ + β⁻¹) * (12 / β)⁻¹ = (β / 12 + 1 / 12) + (1 / 3) * β⁻¹ := by
      field_simp [hβ0.ne']; ring
    rw [heq]; linarith [h1_le_βinv, inv_pos.mpr hβ0]
  obtain ⟨htail_neg0, htail_pos0⟩ := norm_integral_tails_le (1 + 4 * (β ^ 2)⁻¹ + β⁻¹) hint
    (fun x hx ↦ by rw [hf_norm]; exact (norm_bgkW_tail_le hβ0 hβ hx).2) (by linarith)
  have htail_neg := htail_neg0.trans htail_coeff
  have htail_pos := htail_pos0.trans htail_coeff
  let f₁ : ℝ → ℂ := fun x ↦
    bgkW2BranchPos β (x : ℂ) * Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))
  let f₂ : ℝ → ℂ := fun x ↦
    (Complex.I * (β : ℂ) * ((x : ℂ) - Complex.I))⁻¹ *
      Complex.exp (-Complex.I * ((r * t : ℝ) : ℂ) * (x : ℂ))
  have hf₁_cont : Continuous f₁ := by
    simp_rw [f₁, bgkW2BranchPos_apply]
    refine ((differentiable_plasmaDispersionBranchPos.continuous.comp
      Complex.continuous_ofReal).div
      (continuous_const.sub (differentiable_plasmaDispersionBranchPos.continuous.comp
        Complex.continuous_ofReal)) fun x h0 ↦ ?_).mul (by fun_prop)
    exact plasmaDispersionBranchPos_ofReal_ne_I_mul hβ_ne x (sub_eq_zero.mp h0).symm
  have hf₂_cont : Continuous f₂ := by
    refine ((continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).inv₀
      fun x h0 ↦ ?_).mul (by fun_prop)
    have hne : (x : ℂ) - Complex.I ≠ 0 := fun hx ↦ by simpa using congrArg Complex.im hx
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ0.ne')) hne h0
  have hf_eq : ∫ x in (-R)..R, f x = (∫ x in (-R)..R, f₁ x) + (∫ x in (-R)..R, f₂ x) := by
    rw [← intervalIntegral.integral_add (hf₁_cont.intervalIntegrable (-R) R)
      (hf₂_cont.intervalIntegrable (-R) R)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [f, f₁, f₂]; ring
  have hf₁_norm : ∀ x : ℝ, ‖f₁ x‖ = ‖bgkW2BranchPos β (x : ℂ)‖ := fun x ↦ by
    dsimp only [f₁]; rw [norm_mul, norm_cexp_neg_I_mul_ofReal_scale, mul_one]
  have hf₁_bd := norm_integral_symm_band_le hβ0 hβ hf₁_cont
    (fun x hx ↦ by rw [hf₁_norm]; exact (norm_bgkW_le_of_abs_le_three hβ (abs_le.mpr hx)).2)
    (fun x hx ↦ by rw [hf₁_norm]; exact (norm_bgkW_le_six_of_three_le_abs β hx).2)
  have hf₂_bd : ‖∫ x in (-R)..R, f₂ x‖ ≤ (6 + 2 / 3 + 2 * S₀) * β⁻¹ := by
    simpa [f₂, R] using
      norm_integral_inv_sub_I_cexp_interval hβ0 (by linarith) S₀ hS₀
  calc ‖(∫ x in Iic (-R), f x) + (∫ x in (-R)..R, f x) + (∫ x in Ioi R, f x)‖
      ≤ ‖∫ x in Iic (-R), f x‖ + ‖∫ x in (-R)..R, f x‖ + ‖∫ x in Ioi R, f x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * β⁻¹ + ((144 + 6 * M₂) * β⁻¹ + (6 + 2 / 3 + 2 * S₀) * β⁻¹) + 2 * β⁻¹ := by
        rw [hf_eq]
        exact add_le_add (add_le_add htail_neg ((norm_add_le _ _).trans
          (add_le_add hf₁_bd hf₂_bd))) htail_pos
    _ ≤ (155 + 2 / 3 + 6 * M₂ + 2 * S₀) * β⁻¹ := by
        have : 0 ≤ β⁻¹ := by positivity
        linarith
    _ = (155 + 2 / 3 + 6 * M₂ + 2 * S₀) * r⁻¹ * τ⁻¹ := by dsimp only [β]; rw [mul_inv]; ring

end Papers.arxiv_2601_15259
end
end
