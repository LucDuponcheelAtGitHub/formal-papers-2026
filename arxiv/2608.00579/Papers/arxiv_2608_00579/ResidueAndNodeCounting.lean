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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_00579.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Phase-Slip Rate, Exact Residue Identity, and Double Resonance

This module formalizes Section 2.3 ("Node counting procedure") of
`main.tex` (`arXiv:2608.00579v3`).

## Main declarations

* `Papers.arxiv_2608_00579.rsjPhaseSlipIntegral_pos`,
  `Papers.arxiv_2608_00579.rsjPhaseSlipTime_well_zero`,
  `Papers.arxiv_2608_00579.rsjPhaseSlipTime_well_pi`: improper phase-slip duration integrals.
* `Papers.arxiv_2608_00579.rsjNodesZeroWell`,
  `Papers.arxiv_2608_00579.rsjNodesPiWell`,
  `Papers.arxiv_2608_00579.rsjAction_diff_exact`,
  `Papers.arxiv_2608_00579.rsjNodes_diff_exact`,
  `Papers.arxiv_2608_00579.rsjNodes_diff_exact_neg`,
  `Papers.arxiv_2608_00579.double_resonance_quantization`: node-counting action integrals,
  exact residue identity $\omega (N_> - N_<) = \pi B$, negative-$A$ symmetry, and
  double-resonance quantization $B = (n - m)\omega$.

## Source correspondence

* `main.tex` (`\label{eq:leading-order-int}`, lines 255–300).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real
open Filter MeasureTheory Metric Set

/-! ### 1. Phase-slip duration integrals (`§2.3`, `main.tex:270–275`) -/

/-- Phase-slip integral `ω ∫_{-∞}^{∞} dΦ / (α Φ² + β) = ω π / √(α β)` for `α > 0, β > 0`. -/
theorem rsjPhaseSlipIntegral_pos {α β : ℝ} (ω : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ω * ∫ Φ : ℝ, (α * Φ ^ 2 + β)⁻¹ = ω * π / Real.sqrt (α * β) := by
  set b : ℝ := Real.sqrt (α / β)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos hα hβ)
  have hb_sq : b ^ 2 = α / β := Real.sq_sqrt (div_pos hα hβ).le
  have heq : (fun Φ : ℝ ↦ (α * Φ ^ 2 + β)⁻¹) =
      fun Φ : ℝ ↦ β⁻¹ * (1 + (b * Φ) ^ 2)⁻¹ := by
    ext Φ
    have h1 : α * Φ ^ 2 + β = β * (1 + (b * Φ) ^ 2) := by
      rw [mul_pow, hb_sq]
      field_simp [hβ.ne']
      ring
    rw [h1, mul_inv]
  rw [heq, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_mul_sq b,
    abs_of_pos hb_pos]
  have hden : β * b = Real.sqrt (α * β) := by
    have hβ_sq : β = Real.sqrt β ^ 2 := (Real.sq_sqrt hβ.le).symm
    conv_lhs => lhs; rw [hβ_sq]
    rw [show b = Real.sqrt α / Real.sqrt β by exact Real.sqrt_div hα.le β,
      Real.sqrt_mul hα.le]
    have hsr : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    field_simp [hsr]
  rw [show ω * (β⁻¹ * (π / b)) = ω * π / (β * b) by ring, hden]

/-- Slow-time phase-slip duration in the `0`-centered well `[0, τ₋]` (`main.tex:270`). -/
theorem rsjPhaseSlipTime_well_zero {A B τ : ℝ} (ω : ℝ) (hA : 1 + |B| < A)
    (hτ0 : 0 ≤ τ) (hτm : τ < rsjFoldMinus A B) :
    ω * ∫ Φ : ℝ, (rsjFPlus A B τ * Φ ^ 2 + |rsjFMinus A B τ|)⁻¹ =
      ω * π / Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ) := by
  have hfp : 0 < rsjFPlus A B τ :=
    twoFold_fPlus_pos_on_Icc hA hτ0 (hτm.trans (twoFold_ordering hA).2.1)
  have hfm : rsjFMinus A B τ < 0 := twoFold_fMinus_neg_on hA hτ0 hτm
  rw [abs_of_neg hfm]
  have h := rsjPhaseSlipIntegral_pos ω hfp (neg_pos.mpr hfm)
  rwa [show rsjFPlus A B τ * -rsjFMinus A B τ = -rsjFMinus A B τ * rsjFPlus A B τ by ring] at h

/-- Slow-time phase-slip duration in the `π`-centered well `[τ₊, π]` (`main.tex:274`). -/
theorem rsjPhaseSlipTime_well_pi {A B τ : ℝ} (ω : ℝ) (hA : 1 + |B| < A)
    (hτp : rsjFoldPlus A B < τ) (hτπ : τ ≤ π) :
    ω * ∫ Φ : ℝ, (|rsjFPlus A B τ| * Φ ^ 2 + rsjFMinus A B τ)⁻¹ =
      ω * π / Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ) := by
  have hfp : rsjFPlus A B τ < 0 := twoFold_fPlus_neg_on hA hτp hτπ
  have hfm : 0 < rsjFMinus A B τ :=
    twoFold_fMinus_pos_on_Ioi hA ((twoFold_ordering hA).2.1.trans hτp) hτπ
  rw [abs_of_neg hfp]
  have h := rsjPhaseSlipIntegral_pos ω (neg_pos.mpr hfp) hfm
  rwa [show -rsjFPlus A B τ * rsjFMinus A B τ = -rsjFMinus A B τ * rsjFPlus A B τ by ring] at h

/-! ### 2. Node-counting integrals and exact residue identity (`§2.3`, `main.tex:281–297`) -/

/-- Accumulated phase in the `0`-centered well `[-τ₋, τ₋]` (`N_>(A, B)`, `main.tex:281`). -/
def rsjNodesZeroWell (A B ω : ℝ) : ℝ :=
  (2 / ω) * ∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ)

/-- Unfolding definition of `rsjNodesZeroWell`. -/
theorem rsjNodesZeroWell_def :
    rsjNodesZeroWell = fun A B ω ↦
      (2 / ω) * ∫ τ in (0 : ℝ)..rsjFoldMinus A B,
        Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ) := by
  unfold rsjNodesZeroWell; rfl

/-- Accumulated phase in the `π`-centered well `[τ₊, 2π - τ₊]` (`N_<(A, B)`, `main.tex:282`). -/
def rsjNodesPiWell (A B ω : ℝ) : ℝ :=
  (2 / ω) * ∫ τ in rsjFoldPlus A B..π, Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ)

/-- Unfolding definition of `rsjNodesPiWell`. -/
theorem rsjNodesPiWell_def :
    rsjNodesPiWell = fun A B ω ↦
      (2 / ω) * ∫ τ in rsjFoldPlus A B..π, Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ) := by
  unfold rsjNodesPiWell; rfl

private lemma two_mul_sqrt_neg_fMinus_mul_fPlus (A B τ : ℝ) :
    2 * Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ) =
      Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := by
  have h2 : (2 : ℝ) = Real.sqrt 4 := by norm_num
  rw [h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  rw [show -rsjFMinus A B τ * rsjFPlus A B τ = -(rsjFMinus A B τ * rsjFPlus A B τ) by ring,
    rsjFPlus_mul_rsjFMinus, rsjForce_apply]
  ring

theorem rsjNodesZeroWell_eq_sqrt (A B ω : ℝ) :
    rsjNodesZeroWell A B ω =
      (1 / ω) * ∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := by
  rw [rsjNodesZeroWell_def]
  simp_rw [← two_mul_sqrt_neg_fMinus_mul_fPlus A B, intervalIntegral.integral_const_mul]
  ring

theorem rsjNodesPiWell_eq_sqrt (A B ω : ℝ) :
    rsjNodesPiWell A B ω =
      (1 / ω) * ∫ τ in rsjFoldPlus A B..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) := by
  rw [rsjNodesPiWell_def]
  simp_rw [← two_mul_sqrt_neg_fMinus_mul_fPlus A B, intervalIntegral.integral_const_mul]
  ring

private lemma cpow_half_ofReal_mul_exp {r φ : ℝ} (hr : 0 < r) (hφ1 : -π < φ) (hφ2 : φ ≤ π) :
    ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) := by
  have hne : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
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

private lemma one_sub_exp_I_eq_pos (θ : ℝ) :
    1 - Complex.exp (Complex.I * (θ : ℂ)) =
      (2 * Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (((θ - π) / 2 : ℝ) : ℂ)) := by
  have hsin : (2 * (Real.sin (θ / 2) : ℂ)) =
      (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) / Complex.I := by
    rw [Complex.ofReal_sin, Complex.sin]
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
    congr 1
    push_cast
    ring
  rw [hsin, hsplit]
  have hmul : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hsq : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hc : ((Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) / Complex.I) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (-Complex.I))
      = -(Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    field_simp [Complex.I_ne_zero]
  rw [hc]
  linear_combination hsq - hmul

private lemma one_sub_exp_I_cpow_half_of_Ioo_pos {θ : ℝ} (h0 : 0 < θ) (h2π : θ < 2 * π) :
    (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.sin (θ / 2)) : ℂ) *
        Complex.exp (Complex.I * (((θ - π) / 4 : ℝ) : ℂ)) := by
  rw [one_sub_exp_I_eq_pos]
  have hsin : 0 < 2 * Real.sin (θ / 2) :=
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have h := cpow_half_ofReal_mul_exp hsin (by linarith : -π < (θ - π) / 2)
    (by linarith : (θ - π) / 2 ≤ π)
  rw [show ((θ - π) / 2) / 2 = (θ - π) / 4 by ring] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private lemma one_sub_exp_I_cpow_half_of_Ioo_neg {θ : ℝ} (h2π : -2 * π < θ) (h0 : θ < 0) :
    (1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.sin (-θ / 2)) : ℂ) *
        Complex.exp (Complex.I * (((θ + π) / 4 : ℝ) : ℂ)) := by
  have heq : 1 - Complex.exp (Complex.I * (θ : ℂ)) =
      ((2 * Real.sin (-θ / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (((θ + π) / 2 : ℝ) : ℂ)) := by
    have h1 := one_sub_exp_I_eq_pos θ
    have hpi : Complex.exp (Complex.I * (π : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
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
  have h := cpow_half_ofReal_mul_exp hsin (by linarith : -π < (θ + π) / 2)
    (by linarith : (θ + π) / 2 ≤ π)
  rw [show ((θ + π) / 2) / 2 = (θ + π) / 4 by ring] at h
  exact h

private lemma one_sub_unit_mem_slitPlane {u : ℂ} (hnorm : ‖u‖ = 1) (hne : u ≠ 1) :
    1 - u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : u.im = 0
  · left
    have hre_sq : u.re ^ 2 = 1 := by
      have hn : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hn
      exact hn
    have hre_cases : u.re = 1 ∨ u.re = -1 := sq_eq_one_iff.mp hre_sq
    rcases hre_cases with hre1 | hre1
    · exfalso; apply hne; exact Complex.ext hre1 him
    · simp [hre1]
  · right
    simp [Complex.sub_im, him]

private lemma re_pos_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

private lemma two_sin_sum_half_mul_two_sin_sub_half (x y : ℝ) :
    (2 * Real.sin ((x + y) / 2)) * (2 * Real.sin ((x - y) / 2)) =
      2 * (Real.cos y - Real.cos x) := by
  rw [Real.cos_sub_cos y x]
  have h1 : (y + x) / 2 = (x + y) / 2 := by ring
  have h2 : (y - x) / 2 = -((x - y) / 2) := by ring
  rw [h1, h2, Real.sin_neg]
  ring

private lemma exp_I_mul_ne_one {φ : ℝ} (hlo : -2 * π < φ) (hhi : φ < 2 * π) (hne : φ ≠ 0) :
    Complex.exp (Complex.I * (φ : ℂ)) ≠ 1 := by
  intro heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
  have him : φ = (n : ℝ) * (2 * π) := by
    have h := congrArg Complex.im hn
    simpa [Complex.mul_im] using h
  have hpi : 0 < π := Real.pi_pos
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt : (n : ℝ) < 1 := by nlinarith
  have hn_int : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast hn_gt, by exact_mod_cast hn_lt⟩
  have hn0 : n = 0 := by omega
  subst hn0
  simp only [Int.cast_zero, zero_mul] at him
  exact hne him

/-- Core contour-residue identity on `[0, π]` in the positive-`A` 2FP domain (`main.tex:291`):
`∫ τ in 0..τ₋, √((B + A cos τ)² - 1) - ∫ τ in τ₊..π, √((B + A cos τ)² - 1) = π B`. -/
theorem rsjAction_diff_exact {A B : ℝ} (hA : 1 + |B| < A) :
    (∫ τ in (0 : ℝ)..rsjFoldMinus A B, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1)) -
      ∫ τ in rsjFoldPlus A B..π, Real.sqrt ((B + A * Real.cos τ) ^ 2 - 1) = π * B := by
  set τm := rsjFoldMinus A B
  set τp := rsjFoldPlus A B
  obtain ⟨h0m, hmp, hpp⟩ := twoFold_ordering hA
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hm_abs : |(1 - B) / A| ≤ 1 := by
    rw [abs_div, abs_of_pos hAp, div_le_one hAp]
    have h1 := abs_sub_le (1 : ℝ) 0 B
    simp only [sub_zero, zero_sub, abs_neg, abs_one] at h1
    linarith
  have hp_abs : |(-1 - B) / A| ≤ 1 := by
    rw [abs_div, abs_of_pos hAp, div_le_one hAp]
    have h1 : |-1 - B| = |1 + B| := by rw [← abs_neg]; ring_nf
    have h2 := abs_add_le (1 : ℝ) B
    simp only [abs_one] at h2
    linarith
  have hcosm : Real.cos τm = (1 - B) / A := by
    change Real.cos (rsjFoldMinus A B) = (1 - B) / A
    rw [rsjFoldMinus_def]
    exact Real.cos_arccos (abs_le.mp hm_abs).1 (abs_le.mp hm_abs).2
  have hcosp : Real.cos τp = (-1 - B) / A := by
    change Real.cos (rsjFoldPlus A B) = (-1 - B) / A
    rw [rsjFoldPlus_def]
    exact Real.cos_arccos (abs_le.mp hp_abs).1 (abs_le.mp hp_abs).2
  set ζ₁ : ℂ := Complex.exp (Complex.I * (τm : ℂ))
  set ζ₂ : ℂ := Complex.exp (-Complex.I * (τm : ℂ))
  set ζ₃ : ℂ := Complex.exp (Complex.I * (τp : ℂ))
  set ζ₄ : ℂ := Complex.exp (-Complex.I * (τp : ℂ))
  have hnorm_ζ : ∀ ζ : ℂ, (∃ t : ℝ, ζ = Complex.exp (Complex.I * (t : ℂ))) → ‖ζ‖ = 1 := by
    rintro ζ ⟨t, rfl⟩
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hζ₁ : ‖ζ₁‖ = 1 := hnorm_ζ ζ₁ ⟨τm, rfl⟩
  have hζ₂ : ‖ζ₂‖ = 1 := hnorm_ζ ζ₂ ⟨-τm, by dsimp [ζ₂]; congr 1; push_cast; ring⟩
  have hζ₃ : ‖ζ₃‖ = 1 := hnorm_ζ ζ₃ ⟨τp, rfl⟩
  have hζ₄ : ‖ζ₄‖ = 1 := hnorm_ζ ζ₄ ⟨-τp, by dsimp [ζ₄]; congr 1; push_cast; ring⟩
  let g : ℂ → ℂ := fun w ↦
    (1 - ζ₁ * w) ^ (1 / 2 : ℂ) * (1 - ζ₂ * w) ^ (1 / 2 : ℂ) *
      (1 - ζ₃ * w) ^ (1 / 2 : ℂ) * (1 - ζ₄ * w) ^ (1 / 2 : ℂ)
  have hslit_ball : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ w ∈ ball (0 : ℂ) 1, 1 - ζ * w ∈ Complex.slitPlane := by
    intro ζ hζ w hw
    apply re_pos_mem_slitPlane
    have hnw : ‖ζ * w‖ < 1 := by
      rw [norm_mul, hζ, one_mul]
      simpa [mem_ball, dist_zero_right] using hw
    have hre : (ζ * w).re ≤ ‖ζ * w‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hfac_deriv : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ w ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun z ↦ (1 - ζ * z) ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * (1 - ζ * w) ^ ((1 / 2 : ℂ) - 1) * (-ζ)) w := by
    intro ζ hζ w hw
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - ζ * z) (-ζ) w :=
      ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul ζ)).congr_deriv (by ring)
    exact hlin.cpow_const (hslit_ball ζ hζ w hw)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    intro w hw
    refine (((((hfac_deriv ζ₁ hζ₁ w hw).differentiableAt).mul
      ((hfac_deriv ζ₂ hζ₂ w hw).differentiableAt)).mul
      ((hfac_deriv ζ₃ hζ₃ w hw).differentiableAt)).mul
      ((hfac_deriv ζ₄ hζ₄ w hw).differentiableAt)).differentiableWithinAt
  have hg_deriv0 : HasDerivAt g (-(ζ₁ + ζ₂ + ζ₃ + ζ₄) / 2) 0 := by
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have d1 : HasDerivAt (fun z ↦ (1 - ζ₁ * z) ^ (1 / 2 : ℂ)) (-ζ₁ / 2) 0 :=
      (hfac_deriv ζ₁ hζ₁ 0 h0mem).congr_deriv (by
        simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]; ring)
    have d2 : HasDerivAt (fun z ↦ (1 - ζ₂ * z) ^ (1 / 2 : ℂ)) (-ζ₂ / 2) 0 :=
      (hfac_deriv ζ₂ hζ₂ 0 h0mem).congr_deriv (by
        simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]; ring)
    have d3 : HasDerivAt (fun z ↦ (1 - ζ₃ * z) ^ (1 / 2 : ℂ)) (-ζ₃ / 2) 0 :=
      (hfac_deriv ζ₃ hζ₃ 0 h0mem).congr_deriv (by
        simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]; ring)
    have d4 : HasDerivAt (fun z ↦ (1 - ζ₄ * z) ^ (1 / 2 : ℂ)) (-ζ₄ / 2) 0 :=
      (hfac_deriv ζ₄ hζ₄ 0 h0mem).congr_deriv (by
        simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]; ring)
    have d1234 := ((d1.mul d2).mul d3).mul d4
    refine d1234.congr_deriv ?_
    simp only [Pi.mul_apply, mul_zero, sub_zero, Complex.one_cpow, mul_one, one_mul]
    ring
  have hsum_ζ : -(ζ₁ + ζ₂ + ζ₃ + ζ₄) / 2 = ((2 * B / A : ℝ) : ℂ) := by
    have hm_pair : ζ₁ + ζ₂ = (2 * Real.cos τm : ℂ) := by
      have hc : (Complex.cos (τm : ℂ)) = (ζ₁ + ζ₂) / 2 := by
        rw [Complex.cos]; simp only [ζ₁, ζ₂]; congr 2
        · ring_nf
        · congr 1; ring_nf
      rw [← Complex.ofReal_cos] at hc
      have h2 : 2 * ((Real.cos τm : ℝ) : ℂ) = 2 * ((ζ₁ + ζ₂) / 2) := congrArg (2 * ·) hc
      rw [show 2 * ((ζ₁ + ζ₂) / 2) = ζ₁ + ζ₂ by ring] at h2
      exact h2.symm
    have hp_pair : ζ₃ + ζ₄ = (2 * Real.cos τp : ℂ) := by
      have hc : (Complex.cos (τp : ℂ)) = (ζ₃ + ζ₄) / 2 := by
        rw [Complex.cos]; simp only [ζ₃, ζ₄]; congr 2
        · ring_nf
        · congr 1; ring_nf
      rw [← Complex.ofReal_cos] at hc
      have h2 : 2 * ((Real.cos τp : ℝ) : ℂ) = 2 * ((ζ₃ + ζ₄) / 2) := congrArg (2 * ·) hc
      rw [show 2 * ((ζ₃ + ζ₄) / 2) = ζ₃ + ζ₄ by ring] at h2
      exact h2.symm
    rw [show ζ₁ + ζ₂ + ζ₃ + ζ₄ = (ζ₁ + ζ₂) + (ζ₃ + ζ₄) by ring, hm_pair, hp_pair, hcosm, hcosp]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hAp.ne']
    ring
  let F : ℝ → ℝ → ℂ := fun r θ ↦
    ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ)) *
      g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hcircle_eq : ∀ r : ℝ, 0 < r → r < 1 →
      ∫ θ in (0 : ℝ)..2 * π, F r θ = ((2 * π * B : ℝ) : ℂ) := by
    intro r hr0 hr1
    have hsub_ball : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      rw [mem_ball, dist_zero_right]
      exact hz.trans_lt hr1
    have hg_diff_cl : DifferentiableOn ℂ g (closedBall (0 : ℂ) r) := hg_diff.mono hsub_ball
    have hcint_eq : ∀ w ∈ ball (0 : ℂ) r,
        (∮ z in C(0, r), (z - w)⁻¹ • g z) = (2 * π * Complex.I : ℂ) * g w := by
      intro w hw
      simpa only [smul_eq_mul] using hg_diff_cl.circleIntegral_sub_inv_smul hw
    have hci_int : CircleIntegrable g 0 r :=
      (hg_diff_cl.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr0.le
    have h0_not_sph : (0 : ℂ) ∉ sphere (0 : ℂ) |r| := by
      rw [mem_sphere_iff_norm, sub_zero, norm_zero]
      exact ne_of_lt (abs_pos.mpr hr0.ne')
    have hderiv_ci := Complex.hasDerivAt_circleIntegral_sub_inv_smul hci_int h0_not_sph
    have hev_eq : (fun w ↦ ∮ z in C(0, r), (z - w)⁻¹ • g z) =ᶠ[nhds (0 : ℂ)]
        fun w ↦ (2 * π * Complex.I : ℂ) * g w :=
      Filter.eventually_of_mem (ball_mem_nhds 0 hr0) hcint_eq
    have hderiv_rhs : HasDerivAt (fun w ↦ (2 * π * Complex.I : ℂ) * g w)
        ((2 * π * Complex.I : ℂ) * ((2 * B / A : ℝ) : ℂ)) 0 := by
      simpa only [hsum_ζ] using hg_deriv0.const_mul (2 * π * Complex.I : ℂ)
    have hderiv_at0 : ∮ z in C(0, r), (z - (0 : ℂ)) ^ (-2 : ℤ) • g z =
        (2 * π * Complex.I : ℂ) * ((2 * B / A : ℝ) : ℂ) :=
      (hderiv_ci.congr_of_eventuallyEq hev_eq.symm).unique hderiv_rhs
    have hcint_simp : ∮ z in C(0, r), (z - (0 : ℂ)) ^ (-2 : ℤ) • g z =
        Complex.I * ∫ θ in (0 : ℝ)..2 * π,
          (Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ)) *
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul]
      simp only [circleIntegral, deriv_circleMap, sub_zero, smul_eq_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hc0 : circleMap (0 : ℂ) r θ ≠ 0 := by
        simp [circleMap, Complex.ofReal_ne_zero.mpr hr0.ne', Complex.exp_ne_zero]
      have hcz : circleMap (0 : ℂ) r θ * (circleMap (0 : ℂ) r θ) ^ (-2 : ℤ) =
          (circleMap (0 : ℂ) r θ)⁻¹ := by
        have h1 : circleMap (0 : ℂ) r θ = (circleMap (0 : ℂ) r θ) ^ (1 : ℤ) := (zpow_one _).symm
        conv_lhs => lhs; rw [h1]
        rw [← zpow_add₀ hc0]
        norm_num
      have hcirc : (circleMap (0 : ℂ) r θ)⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ) := by
        simp [circleMap, Complex.exp_neg, div_eq_mul_inv, mul_comm]
      calc (circleMap (0 : ℂ) r θ * Complex.I) *
            ((circleMap (0 : ℂ) r θ) ^ (-2 : ℤ) * g (circleMap (0 : ℂ) r θ))
          = Complex.I * ((circleMap (0 : ℂ) r θ * (circleMap (0 : ℂ) r θ) ^ (-2 : ℤ)) *
              g (circleMap (0 : ℂ) r θ)) := by ring
        _ = Complex.I * ((Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ)) *
              g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
            rw [hcz, hcirc]; simp [circleMap]
    rw [hcint_simp] at hderiv_at0
    have hmulA : ∫ θ in (0 : ℝ)..2 * π, F r θ =
        ((A / 2 : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
          (Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ)) *
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [F, mul_assoc]
    rw [hmulA]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmain : ∫ θ in (0 : ℝ)..2 * π,
        (Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ)) *
          g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (2 * π : ℂ) * ((2 * B / A : ℝ) : ℂ) := by
      have h := congrArg (Complex.I⁻¹ * ·) hderiv_at0
      have hl : Complex.I⁻¹ * (Complex.I * ∫ θ in (0 : ℝ)..2 * π,
          Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ) *
            g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ∫ θ in (0 : ℝ)..2 * π,
            Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ) *
              g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hI, one_mul]
      have hr : Complex.I⁻¹ * ((2 * π * Complex.I : ℂ) * ((2 * B / A : ℝ) : ℂ)) =
          (2 * π : ℂ) * ((2 * B / A : ℝ) : ℂ) := by
        field_simp [hI]
      exact hl.symm.trans (h.trans hr)
    rw [hmain]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hAp.ne']
  have hg_conj : ∀ w ∈ ball (0 : ℂ) 1,
      g (starRingEnd ℂ w) = starRingEnd ℂ (g w) := by
    intro w hw
    have hc_cpow : ∀ ζ₁' ζ₂' : ℂ, ‖ζ₁'‖ = 1 → starRingEnd ℂ ζ₁' = ζ₂' →
        (1 - ζ₂' * starRingEnd ℂ w) ^ (1 / 2 : ℂ) =
          starRingEnd ℂ ((1 - ζ₁' * w) ^ (1 / 2 : ℂ)) := by
      intro ζ₁' ζ₂' hζ₁' hst
      have hsl : 1 - ζ₁' * w ∈ Complex.slitPlane := hslit_ball ζ₁' hζ₁' w hw
      have harg : (1 - ζ₁' * w).arg ≠ π := by
        rw [Complex.mem_slitPlane_iff] at hsl
        intro hpi
        have him : (1 - ζ₁' * w).im = 0 := by
          rw [← Complex.norm_mul_sin_arg (1 - ζ₁' * w), hpi, Real.sin_pi, mul_zero]
        have hre_nonpos : (1 - ζ₁' * w).re ≤ 0 := by
          rw [← Complex.norm_mul_cos_arg (1 - ζ₁' * w), hpi, Real.cos_pi, mul_neg_one]
          linarith [norm_nonneg (1 - ζ₁' * w)]
        rcases hsl with hpos | him0
        · linarith
        · exact him0 him
      have hcc := Complex.cpow_conj (1 - ζ₁' * w) (1 / 2 : ℂ) harg
      have hconj_half : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        rw [map_div₀, map_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.conj_ofReal]
      rw [hconj_half] at hcc
      have hconj_arg : starRingEnd ℂ (1 - ζ₁' * w) = 1 - ζ₂' * starRingEnd ℂ w := by
        simp [map_sub, map_one, map_mul, hst]
      rw [hconj_arg] at hcc
      have hcc' := congrArg (starRingEnd ℂ) hcc
      simpa only [starRingEnd_self_apply] using hcc'.symm
    have hs12 : starRingEnd ℂ ζ₁ = ζ₂ := by
      simp only [ζ₁, ζ₂, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hs21 : starRingEnd ℂ ζ₂ = ζ₁ := by rw [← hs12, starRingEnd_self_apply]
    have hs34 : starRingEnd ℂ ζ₃ = ζ₄ := by
      simp only [ζ₃, ζ₄, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hs43 : starRingEnd ℂ ζ₄ = ζ₃ := by rw [← hs34, starRingEnd_self_apply]
    simp only [g, map_mul]
    rw [hc_cpow ζ₁ ζ₂ hζ₁ hs12, hc_cpow ζ₂ ζ₁ hζ₂ hs21,
      hc_cpow ζ₃ ζ₄ hζ₃ hs34, hc_cpow ζ₄ ζ₃ hζ₄ hs43]
    ring
  have hF_conj : ∀ r : ℝ, 0 < r → r < 1 → ∀ θ : ℝ,
      (F r (2 * π - θ)).re = (F r θ).re := by
    intro r hr0 hr1 θ
    have hmem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hconj_exp : Complex.exp (((2 * π - θ : ℝ) : ℂ) * Complex.I) =
        starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
      have hexp : Complex.exp (((2 * π - θ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(θ : ℂ) * Complex.I) := by
        rw [show (((2 * π - θ : ℝ) : ℂ) * Complex.I) =
          (2 * π * Complex.I) + (-(θ : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      rw [hexp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    have hconj_exp_neg : Complex.exp (-((2 * π - θ : ℝ) : ℂ) * Complex.I) =
        starRingEnd ℂ (Complex.exp (-(θ : ℂ) * Complex.I)) := by
      rw [show -((2 * π - θ : ℝ) : ℂ) * Complex.I =
        (-(2 * π * Complex.I)) + ((θ : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul,
        ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    have hconj_arg : ((r : ℂ) * Complex.exp (((2 * π - θ : ℝ) : ℂ) * Complex.I)) =
        starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [hconj_exp, map_mul, Complex.conj_ofReal]
    have hF_eq : F r (2 * π - θ) = starRingEnd ℂ (F r θ) := by
      simp only [F]
      rw [hconj_exp_neg, hconj_arg, hg_conj _ hmem]
      simp only [map_mul, map_div₀, Complex.conj_ofReal]
    rw [hF_eq, Complex.conj_re]
  have hF_cont : ∀ r : ℝ, 0 < r → r < 1 → Continuous (fun θ : ℝ ↦ F r θ) := by
    intro r hr0 hr1
    have hγ_cont : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      fun_prop
    have hγ_mem : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
      intro θ
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hg_comp : Continuous (fun θ : ℝ ↦ g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      rw [← continuousOn_univ]
      exact hg_diff.continuousOn.comp hγ_cont.continuousOn fun θ _ ↦ hγ_mem θ
    exact (continuous_const.mul ((Complex.continuous_exp.comp (by fun_prop)).div_const (r : ℂ))).mul
      hg_comp
  have hhalf_int : ∀ r : ℝ, 0 < r → r < 1 →
      ∫ θ in (0 : ℝ)..π, (F r θ).re = π * B := by
    intro r hr0 hr1
    have hre_cont : Continuous (fun θ : ℝ ↦ (F r θ).re) :=
      Complex.continuous_re.comp (hF_cont r hr0 hr1)
    have hsplit : (∫ θ in (0 : ℝ)..π, (F r θ).re) + (∫ θ in π..(2 * π), (F r θ).re) =
        ∫ θ in (0 : ℝ)..2 * π, (F r θ).re :=
      intervalIntegral.integral_add_adjacent_intervals
        (hre_cont.intervalIntegrable 0 π) (hre_cont.intervalIntegrable π (2 * π))
    have hsym : ∫ θ in π..(2 * π), (F r θ).re = ∫ θ in (0 : ℝ)..π, (F r θ).re := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦ (F r θ).re) (2 * π)
        (a := 0) (b := π)
      have h2pi_sub_pi : 2 * π - π = π := by ring
      rw [h2pi_sub_pi, sub_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ _ ↦ hF_conj r hr0 hr1 θ
    have htot : ∫ θ in (0 : ℝ)..2 * π, (F r θ).re = 2 * π * B := by
      have hre_int := Complex.reCLM.intervalIntegral_comp_comm
        ((hF_cont r hr0 hr1).intervalIntegrable (μ := volume) 0 (2 * π))
      change (∫ θ in (0 : ℝ)..2 * π, (F r θ).re) = (∫ θ in (0 : ℝ)..2 * π, F r θ).re at hre_int
      rw [hre_int, hcircle_eq r hr0 hr1]
      simp
    linarith
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrSeq_ge : ∀ n : ℕ, 1 / 2 ≤ rSeq n := by
    intro n
    dsimp [rSeq]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have hrSeq_lt : ∀ n : ℕ, rSeq n < 1 := by
    intro n
    dsimp [rSeq]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hrSeq_tendsto : Tendsto rSeq atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa [rSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  have hfac_bound : ∀ (ζ w : ℂ), ‖ζ‖ = 1 → ‖w‖ ≤ 1 →
      ‖(1 - ζ * w) ^ (1 / 2 : ℂ)‖ ≤ 2 := by
    intro ζ w hζ hw
    have hhalf_eq : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hhalf_eq, Complex.norm_cpow_real]
    have hle1 : ‖1 - ζ * w‖ ≤ 2 := by
      calc ‖1 - ζ * w‖ ≤ ‖(1 : ℂ)‖ + ‖ζ * w‖ := norm_sub_le _ _
        _ = 1 + ‖ζ‖ * ‖w‖ := by rw [norm_one, norm_mul]
        _ ≤ 2 := by rw [hζ, one_mul]; linarith
    calc ‖1 - ζ * w‖ ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hle1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hF_bound : ∀ n : ℕ, ∀ θ : ℝ, ‖(F (rSeq n) θ).re‖ ≤ 16 * A := by
    intro n θ
    refine (Complex.abs_re_le_norm _).trans ?_
    have hr0 : 0 < rSeq n := by linarith [hrSeq_ge n]
    have hrexp : ‖Complex.exp (-(θ : ℂ) * Complex.I) / (rSeq n : ℂ)‖ ≤ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      exact (div_le_iff₀ hr0).mpr (by linarith [hrSeq_ge n])
    have hw_norm : ‖(rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (hrSeq_lt n).le
    have hg_norm : ‖g ((rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ 16 := by
      dsimp [g]
      rw [norm_mul, norm_mul, norm_mul]
      set w0 := (rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have b1 := hfac_bound ζ₁ w0 hζ₁ hw_norm
      have b2 := hfac_bound ζ₂ w0 hζ₂ hw_norm
      have b3 := hfac_bound ζ₃ w0 hζ₃ hw_norm
      have b4 := hfac_bound ζ₄ w0 hζ₄ hw_norm
      have hb12 : ‖(1 - ζ₁ * w0) ^ (1 / 2 : ℂ)‖ * ‖(1 - ζ₂ * w0) ^ (1 / 2 : ℂ)‖ ≤ 4 := by
        have h := mul_le_mul b1 b2 (norm_nonneg _) (by norm_num)
        linarith
      have hb34 : ‖(1 - ζ₃ * w0) ^ (1 / 2 : ℂ)‖ * ‖(1 - ζ₄ * w0) ^ (1 / 2 : ℂ)‖ ≤ 4 := by
        have h := mul_le_mul b3 b4 (norm_nonneg _) (by norm_num)
        linarith
      have hb := mul_le_mul hb12 hb34 (by positivity) (by norm_num)
      linarith
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ A / 2)]
    have hmul1 : (A / 2) * ‖Complex.exp (-(θ : ℂ) * Complex.I) / (rSeq n : ℂ)‖ ≤ A := by
      nlinarith
    have hmul2 : ((A / 2) * ‖Complex.exp (-(θ : ℂ) * Complex.I) / (rSeq n : ℂ)‖) *
        ‖g ((rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ A * 16 :=
      mul_le_mul hmul1 hg_norm (norm_nonneg _) hAp.le
    linarith
  let uLim : ℝ → ℝ := fun θ ↦
    if θ < τm then Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1)
    else if θ < τp then 0
    else -Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1)
  have huLim_eq_on_good : ∀ θ ∈ Ioo (0 : ℝ) π, θ ≠ τm → θ ≠ τp →
      Tendsto (fun n : ℕ ↦ (F (rSeq n) θ).re) atTop (nhds (uLim θ)) := by
    intro θ hθ hne_m hne_p
    obtain ⟨hθ0, hθπ⟩ := hθ
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hsl1 : 1 - ζ₁ * u ∈ Complex.slitPlane := by
      apply one_sub_unit_mem_slitPlane (by rw [norm_mul, hζ₁, hu_norm, mul_one])
      have heq : ζ₁ * u = Complex.exp (Complex.I * ((θ + τm : ℝ) : ℂ)) := by
        dsimp [ζ₁, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [heq]
      exact exp_I_mul_ne_one (by linarith) (by linarith) (by linarith)
    have hsl2 : 1 - ζ₂ * u ∈ Complex.slitPlane := by
      apply one_sub_unit_mem_slitPlane (by rw [norm_mul, hζ₂, hu_norm, mul_one])
      have heq : ζ₂ * u = Complex.exp (Complex.I * ((θ - τm : ℝ) : ℂ)) := by
        dsimp [ζ₂, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [heq]
      exact exp_I_mul_ne_one (by linarith) (by linarith) (sub_ne_zero.mpr hne_m)
    have hsl3 : 1 - ζ₃ * u ∈ Complex.slitPlane := by
      apply one_sub_unit_mem_slitPlane (by rw [norm_mul, hζ₃, hu_norm, mul_one])
      have heq : ζ₃ * u = Complex.exp (Complex.I * ((θ + τp : ℝ) : ℂ)) := by
        dsimp [ζ₃, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [heq]
      exact exp_I_mul_ne_one (by linarith) (by linarith) (by linarith)
    have hsl4 : 1 - ζ₄ * u ∈ Complex.slitPlane := by
      apply one_sub_unit_mem_slitPlane (by rw [norm_mul, hζ₄, hu_norm, mul_one])
      have heq : ζ₄ * u = Complex.exp (Complex.I * ((θ - τp : ℝ) : ℂ)) := by
        dsimp [ζ₄, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [heq]
      exact exp_I_mul_ne_one (by linarith) (by linarith) (sub_ne_zero.mpr hne_p)
    have hfac_cont : ∀ ζ : ℂ, 1 - ζ * u ∈ Complex.slitPlane →
        ContinuousAt (fun z : ℂ ↦ (1 - ζ * z) ^ (1 / 2 : ℂ)) u := by
      intro ζ hsl
      exact ContinuousAt.cpow
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
        continuousAt_const hsl
    have hg_cont_u : ContinuousAt g u :=
      (((hfac_cont ζ₁ hsl1).mul (hfac_cont ζ₂ hsl2)).mul (hfac_cont ζ₃ hsl3)).mul
        (hfac_cont ζ₄ hsl4)
    have hw_tendsto : Tendsto (fun n : ℕ ↦ (rSeq n : ℂ) * u) atTop (nhds u) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hrSeq_tendsto).mul_const u
    have hF_tendsto : Tendsto (fun n : ℕ ↦ (F (rSeq n) θ).re) atTop
        (nhds ((((A / 2 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) * g u).re)) := by
      refine Complex.continuous_re.continuousAt.tendsto.comp ?_
      have hdiv : Tendsto (fun n : ℕ ↦ Complex.exp (-(θ : ℂ) * Complex.I) / (rSeq n : ℂ)) atTop
          (nhds (Complex.exp (-(θ : ℂ) * Complex.I))) := by
        have hcomp : Tendsto (fun n : ℕ ↦ (rSeq n : ℂ)) atTop (nhds (1 : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hrSeq_tendsto
        have hten :=
          (tendsto_const_nhds (x := Complex.exp (-(θ : ℂ) * Complex.I))).div hcomp one_ne_zero
        rw [div_one] at hten
        exact hten
      exact (tendsto_const_nhds.mul hdiv).mul (hg_cont_u.tendsto.comp hw_tendsto)
    suffices hval : (((A / 2 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) * g u).re = uLim θ by
      rwa [hval] at hF_tendsto
    have hf1 : (1 - ζ₁ * u) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.sin ((θ + τm) / 2)) : ℂ) *
          Complex.exp (Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ)) := by
      have heq : ζ₁ * u = Complex.exp (Complex.I * ((θ + τm : ℝ) : ℂ)) := by
        dsimp [ζ₁, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [heq]
      exact one_sub_exp_I_cpow_half_of_Ioo_pos (by linarith) (by linarith)
    have hf3 : (1 - ζ₃ * u) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.sin ((θ + τp) / 2)) : ℂ) *
          Complex.exp (Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ)) := by
      have heq : ζ₃ * u = Complex.exp (Complex.I * ((θ + τp : ℝ) : ℂ)) := by
        dsimp [ζ₃, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [heq]
      exact one_sub_exp_I_cpow_half_of_Ioo_pos (by linarith) (by linarith)
    have hf4_lt : θ < τp → (1 - ζ₄ * u) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.sin ((τp - θ) / 2)) : ℂ) *
          Complex.exp (Complex.I * (((θ - τp + π) / 4 : ℝ) : ℂ)) := by
      intro hlt
      have heq : ζ₄ * u = Complex.exp (Complex.I * ((θ - τp : ℝ) : ℂ)) := by
        dsimp [ζ₄, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [heq, one_sub_exp_I_cpow_half_of_Ioo_neg (by linarith) (by linarith)]
      congr 3; ring_nf
    have hmod_eval : ∀ a b : ℝ, 0 ≤ a → a ≤ π → 0 ≤ b → b ≤ π →
        (2 * Real.sin ((θ + τm) / 2)) * (2 * Real.sin (a / 2)) *
          ((2 * Real.sin ((θ + τp) / 2)) * (2 * Real.sin (b / 2))) =
          4 * ((B + A * Real.cos θ) ^ 2 - 1) / A ^ 2 →
        (A / 2) * (Real.sqrt (2 * Real.sin ((θ + τm) / 2)) *
          Real.sqrt (2 * Real.sin (a / 2)) *
          Real.sqrt (2 * Real.sin ((θ + τp) / 2)) *
          Real.sqrt (2 * Real.sin (b / 2))) =
          Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1) := by
      intro a b ha0 haπ hb0 hbπ hprod_eq
      have hs1 : 0 ≤ 2 * Real.sin ((θ + τm) / 2) :=
        mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      have hs2 : 0 ≤ 2 * Real.sin (a / 2) :=
        mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      have hs3 : 0 ≤ 2 * Real.sin ((θ + τp) / 2) :=
        mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      have hs4 : 0 ≤ 2 * Real.sin (b / 2) :=
        mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      have hnum_nn : 0 ≤ 4 * ((B + A * Real.cos θ) ^ 2 - 1) := by
        have hpos_prod : 0 ≤ 4 * ((B + A * Real.cos θ) ^ 2 - 1) / A ^ 2 := by
          rw [← hprod_eq]; positivity
        exact (div_nonneg_iff.mp hpos_prod).elim (fun h ↦ h.1)
          (fun h ↦ absurd h.2 (not_le.mpr (sq_pos_of_pos hAp)))
      have hsqrt_prod : Real.sqrt (2 * Real.sin ((θ + τm) / 2)) *
          Real.sqrt (2 * Real.sin (a / 2)) *
          Real.sqrt (2 * Real.sin ((θ + τp) / 2)) *
          Real.sqrt (2 * Real.sin (b / 2)) =
          Real.sqrt (4 * ((B + A * Real.cos θ) ^ 2 - 1) / A ^ 2) := by
        rw [mul_assoc (Real.sqrt _ * Real.sqrt _), ← Real.sqrt_mul hs1, ← Real.sqrt_mul hs3,
          ← Real.sqrt_mul (mul_nonneg hs1 hs2), hprod_eq]
      rw [hsqrt_prod, Real.sqrt_div hnum_nn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        Real.sqrt_sq hAp.le, show Real.sqrt 4 = 2 by norm_num]
      field_simp [hAp.ne']
    rcases lt_or_gt_of_ne hne_m with hlt_m | hgt_m
    · have hlt_p : θ < τp := hlt_m.trans hmp
      have hf2 : (1 - ζ₂ * u) ^ (1 / 2 : ℂ) =
          (Real.sqrt (2 * Real.sin ((τm - θ) / 2)) : ℂ) *
            Complex.exp (Complex.I * (((θ - τm + π) / 4 : ℝ) : ℂ)) := by
        have heq : ζ₂ * u = Complex.exp (Complex.I * ((θ - τm : ℝ) : ℂ)) := by
          dsimp [ζ₂, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [heq, one_sub_exp_I_cpow_half_of_Ioo_neg (by linarith) (by linarith)]
        congr 3; ring_nf
      have hexp_one : Complex.exp (-(θ : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((θ - τm + π) / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((θ - τp + π) / 4 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        have hzero : -(θ : ℂ) * Complex.I +
            Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ) +
            Complex.I * (((θ - τm + π) / 4 : ℝ) : ℂ) +
            Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ) +
            Complex.I * (((θ - τp + π) / 4 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [hzero, Complex.exp_zero]
      have hmod : (A / 2) * (Real.sqrt (2 * Real.sin ((θ + τm) / 2)) *
          Real.sqrt (2 * Real.sin ((τm - θ) / 2)) *
          Real.sqrt (2 * Real.sin ((θ + τp) / 2)) *
          Real.sqrt (2 * Real.sin ((τp - θ) / 2))) =
          Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1) := by
        refine hmod_eval (τm - θ) (τp - θ)
          (by linarith) (by linarith) (by linarith) (by linarith) ?_
        have hm12 : (2 * Real.sin ((θ + τm) / 2)) * (2 * Real.sin ((τm - θ) / 2)) =
            2 * (Real.cos θ - Real.cos τm) := by
          rw [show (θ + τm) / 2 = (τm + θ) / 2 by ring]
          exact two_sin_sum_half_mul_two_sin_sub_half τm θ
        have hm34 : (2 * Real.sin ((θ + τp) / 2)) * (2 * Real.sin ((τp - θ) / 2)) =
            2 * (Real.cos θ - Real.cos τp) := by
          rw [show (θ + τp) / 2 = (τp + θ) / 2 by ring]
          exact two_sin_sum_half_mul_two_sin_sub_half τp θ
        rw [hm12, hm34, hcosm, hcosp]
        field_simp [hAp.ne']
        ring
      have hfull_eq : ((A / 2 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) * g u =
          (Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1) : ℂ) := by
        dsimp [g]
        rw [hf1, hf2, hf3, hf4_lt hlt_p]
        have hrearr : ((A / 2 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) *
            (((Real.sqrt (2 * Real.sin ((θ + τm) / 2)) : ℂ) *
                Complex.exp (Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ))) *
              ((Real.sqrt (2 * Real.sin ((τm - θ) / 2)) : ℂ) *
                Complex.exp (Complex.I * (((θ - τm + π) / 4 : ℝ) : ℂ))) *
              ((Real.sqrt (2 * Real.sin ((θ + τp) / 2)) : ℂ) *
                Complex.exp (Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ))) *
              ((Real.sqrt (2 * Real.sin ((τp - θ) / 2)) : ℂ) *
                Complex.exp (Complex.I * (((θ - τp + π) / 4 : ℝ) : ℂ)))) =
            ((A / 2) * (Real.sqrt (2 * Real.sin ((θ + τm) / 2)) *
              Real.sqrt (2 * Real.sin ((τm - θ) / 2)) *
              Real.sqrt (2 * Real.sin ((θ + τp) / 2)) *
              Real.sqrt (2 * Real.sin ((τp - θ) / 2))) : ℝ) *
            (Complex.exp (-(θ : ℂ) * Complex.I) *
              Complex.exp (Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((θ - τm + π) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((θ - τp + π) / 4 : ℝ) : ℂ))) := by
          push_cast; ring
        rw [hrearr, hmod, hexp_one, mul_one]
      rw [hfull_eq, Complex.ofReal_re]
      simp [uLim, hlt_m]
    · have hf2 : (1 - ζ₂ * u) ^ (1 / 2 : ℂ) =
          (Real.sqrt (2 * Real.sin ((θ - τm) / 2)) : ℂ) *
            Complex.exp (Complex.I * (((θ - τm - π) / 4 : ℝ) : ℂ)) := by
        have heq : ζ₂ * u = Complex.exp (Complex.I * ((θ - τm : ℝ) : ℂ)) := by
          dsimp [ζ₂, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [heq]
        exact one_sub_exp_I_cpow_half_of_Ioo_pos (by linarith) (by linarith)
      rcases lt_or_gt_of_ne hne_p with hlt_p | hgt_p
      · have hexp_I : Complex.exp (-(θ : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((θ - τm - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((θ - τp + π) / 4 : ℝ) : ℂ)) = -Complex.I := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          have hpi2 : -(θ : ℂ) * Complex.I +
              Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ) +
              Complex.I * (((θ - τm - π) / 4 : ℝ) : ℂ) +
              Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ) +
              Complex.I * (((θ - τp + π) / 4 : ℝ) : ℂ) = (((-(π / 2) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [hpi2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp
        have hfull_eq : ((A / 2 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) * g u =
            ((A / 2) * (Real.sqrt (2 * Real.sin ((θ + τm) / 2)) *
              Real.sqrt (2 * Real.sin ((θ - τm) / 2)) *
              Real.sqrt (2 * Real.sin ((θ + τp) / 2)) *
              Real.sqrt (2 * Real.sin ((τp - θ) / 2))) : ℝ) * (-Complex.I) := by
          dsimp [g]
          rw [hf1, hf2, hf3, hf4_lt hlt_p, ← hexp_I]
          push_cast; ring
        rw [hfull_eq]
        simp [uLim, not_lt.mpr hgt_m.le, hlt_p]
      · have hf4 : (1 - ζ₄ * u) ^ (1 / 2 : ℂ) =
            (Real.sqrt (2 * Real.sin ((θ - τp) / 2)) : ℂ) *
              Complex.exp (Complex.I * (((θ - τp - π) / 4 : ℝ) : ℂ)) := by
          have heq : ζ₄ * u = Complex.exp (Complex.I * ((θ - τp : ℝ) : ℂ)) := by
            dsimp [ζ₄, u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [heq]
          exact one_sub_exp_I_cpow_half_of_Ioo_pos (by linarith) (by linarith)
        have hexp_neg1 : Complex.exp (-(θ : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((θ - τm - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((θ - τp - π) / 4 : ℝ) : ℂ)) = -1 := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          have hpi : -(θ : ℂ) * Complex.I +
              Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ) +
              Complex.I * (((θ - τm - π) / 4 : ℝ) : ℂ) +
              Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ) +
              Complex.I * (((θ - τp - π) / 4 : ℝ) : ℂ) = (((-π : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [hpi, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp
        have hmod : (A / 2) * (Real.sqrt (2 * Real.sin ((θ + τm) / 2)) *
            Real.sqrt (2 * Real.sin ((θ - τm) / 2)) *
            Real.sqrt (2 * Real.sin ((θ + τp) / 2)) *
            Real.sqrt (2 * Real.sin ((θ - τp) / 2))) =
            Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1) := by
          refine hmod_eval (θ - τm) (θ - τp)
            (by linarith) (by linarith) (by linarith) (by linarith) ?_
          rw [two_sin_sum_half_mul_two_sin_sub_half θ τm,
            two_sin_sum_half_mul_two_sin_sub_half θ τp, hcosm, hcosp]
          field_simp [hAp.ne']
          ring
        have hfull_eq : ((A / 2 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) * g u =
            -(Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1) : ℂ) := by
          dsimp [g]
          rw [hf1, hf2, hf3, hf4]
          have hrearr : ((A / 2 : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) *
              (((Real.sqrt (2 * Real.sin ((θ + τm) / 2)) : ℂ) *
                  Complex.exp (Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ))) *
                ((Real.sqrt (2 * Real.sin ((θ - τm) / 2)) : ℂ) *
                  Complex.exp (Complex.I * (((θ - τm - π) / 4 : ℝ) : ℂ))) *
                ((Real.sqrt (2 * Real.sin ((θ + τp) / 2)) : ℂ) *
                  Complex.exp (Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ))) *
                ((Real.sqrt (2 * Real.sin ((θ - τp) / 2)) : ℂ) *
                  Complex.exp (Complex.I * (((θ - τp - π) / 4 : ℝ) : ℂ)))) =
              ((A / 2) * (Real.sqrt (2 * Real.sin ((θ + τm) / 2)) *
                Real.sqrt (2 * Real.sin ((θ - τm) / 2)) *
                Real.sqrt (2 * Real.sin ((θ + τp) / 2)) *
                Real.sqrt (2 * Real.sin ((θ - τp) / 2))) : ℝ) *
              (Complex.exp (-(θ : ℂ) * Complex.I) *
                Complex.exp (Complex.I * (((θ + τm - π) / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (((θ - τm - π) / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (((θ + τp - π) / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (((θ - τp - π) / 4 : ℝ) : ℂ))) := by
            push_cast; ring
          rw [hrearr, hmod, hexp_neg1, mul_neg_one]
        rw [hfull_eq, Complex.neg_re, Complex.ofReal_re]
        simp [uLim, not_lt.mpr hgt_m.le, not_lt.mpr hgt_p.le]
  have hdct : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..π, (F (rSeq n) θ).re)
      atTop (nhds (∫ θ in (0 : ℝ)..π, uLim θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 16 * A) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hr0 : 0 < rSeq n := by linarith [hrSeq_ge n]
      exact (Complex.continuous_re.comp (hF_cont (rSeq n) hr0 (hrSeq_lt n))).aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun θ _ ↦ hF_bound n θ
    · have hae : ∀ᵐ θ : ℝ, θ ≠ (0 : ℝ) ∧ θ ≠ π ∧ θ ≠ τm ∧ θ ≠ τp := by
        have hsingle : ∀ c : ℝ, ∀ᵐ θ : ℝ, θ ≠ c := fun c ↦ by
          rw [ae_iff]; simp
        exact (hsingle 0).and ((hsingle π).and ((hsingle τm).and (hsingle τp)))
      filter_upwards [hae] with θ ⟨h0, hπ, hm, hp⟩ hmem
      rw [uIoc_of_le Real.pi_pos.le] at hmem
      exact huLim_eq_on_good θ ⟨lt_of_le_of_ne hmem.1.le h0.symm, lt_of_le_of_ne hmem.2 hπ⟩ hm hp
  have hconst_tendsto : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..π, (F (rSeq n) θ).re)
      atTop (nhds (π * B)) := by
    have hfun : (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..π, (F (rSeq n) θ).re) = fun _ ↦ π * B := by
      ext n
      exact hhalf_int (rSeq n) (by linarith [hrSeq_ge n]) (hrSeq_lt n)
    rw [hfun]
    exact tendsto_const_nhds
  have huLim_eq : ∫ θ in (0 : ℝ)..π, uLim θ = π * B := tendsto_nhds_unique hdct hconst_tendsto
  have hcont_sqrt : Continuous (fun θ : ℝ ↦ Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1)) := by
    fun_prop
  have hi1 : IntervalIntegrable uLim volume 0 τm := by
    refine (hcont_sqrt.intervalIntegrable 0 τm).congr_uIoo ?_
    rw [uIoo_of_le h0m.le]
    intro θ hθ
    dsimp [uLim]
    split_ifs with h1 h2
    · rfl
    · exact absurd hθ.2 h1
    · exact absurd hθ.2 h1
  have hi2 : IntervalIntegrable uLim volume τm τp := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
    rw [uIoo_of_le hmp.le]
    intro θ hθ
    dsimp [uLim]
    split_ifs with h1 h2
    · exact absurd hθ.1 (not_lt.mpr h1.le)
    · rfl
    · exact absurd hθ.2 h2
  have hi3 : IntervalIntegrable uLim volume τp π := by
    refine (hcont_sqrt.neg.intervalIntegrable τp π).congr_uIoo ?_
    rw [uIoo_of_le hpp.le]
    intro θ hθ
    have hgt_m : τm < θ := hmp.trans hθ.1
    dsimp [uLim]
    split_ifs with h1 h2
    · exact absurd hgt_m (not_lt.mpr h1.le)
    · exact absurd hθ.1 (not_lt.mpr h2.le)
    · rfl
  have hsplit1 : ∫ θ in (0 : ℝ)..π, uLim θ =
      (∫ θ in (0 : ℝ)..τm, uLim θ) + (∫ θ in τm..π, uLim θ) :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3)).symm
  have hsplit2 : ∫ θ in τm..π, uLim θ =
      (∫ θ in τm..τp, uLim θ) + (∫ θ in τp..π, uLim θ) :=
    (intervalIntegral.integral_add_adjacent_intervals hi2 hi3).symm
  have hev1 : ∫ θ in (0 : ℝ)..τm, uLim θ =
      ∫ θ in (0 : ℝ)..τm, Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1) := by
    refine intervalIntegral.integral_congr_Ioo_of_le h0m.le fun θ hθ ↦ ?_
    dsimp [uLim]
    split_ifs with h1 h2
    · rfl
    · exact absurd hθ.2 h1
    · exact absurd hθ.2 h1
  have hev2 : ∫ θ in τm..τp, uLim θ = 0 := by
    rw [← intervalIntegral.integral_zero (a := τm) (b := τp)]
    refine intervalIntegral.integral_congr_Ioo_of_le hmp.le fun θ hθ ↦ ?_
    dsimp [uLim]
    split_ifs with h1 h2
    · exact absurd hθ.1 (not_lt.mpr h1.le)
    · rfl
    · exact absurd hθ.2 h2
  have hev3 : ∫ θ in τp..π, uLim θ =
      -∫ θ in τp..π, Real.sqrt ((B + A * Real.cos θ) ^ 2 - 1) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_Ioo_of_le hpp.le fun θ hθ ↦ ?_
    have hgt_m : τm < θ := hmp.trans hθ.1
    dsimp [uLim]
    split_ifs with h1 h2
    · exact absurd hgt_m (not_lt.mpr h1.le)
    · exact absurd hθ.1 (not_lt.mpr h2.le)
    · rfl
  rw [hsplit1, hsplit2, hev1, hev2, hev3] at huLim_eq
  linarith

/-- Exact residue identity (`eq:leading-order-int` / `main.tex:291`): in the positive-`A` 2FP
regime `1 + |B| < A`, `ω (N_>(A, B) - N_<(A, B)) = π B` with zero `ω`-corrections. -/
theorem rsjNodes_diff_exact {A B ω : ℝ} (hA : 1 + |B| < A) (hω : ω ≠ 0) :
    ω * (rsjNodesZeroWell A B ω - rsjNodesPiWell A B ω) = π * B := by
  rw [rsjNodesZeroWell_eq_sqrt, rsjNodesPiWell_eq_sqrt, ← mul_sub, ← mul_assoc,
    mul_one_div_cancel hω, one_mul]
  exact rsjAction_diff_exact hA

/-- Negative-`A` 2FP exact residue identity (`A < -(1 + |B|)`, `main.tex:289–292`):
under `A < 0`, the fold ordering flips to `0 < τ₊ < τ₋ < π`, with the `q > 1` (`f₋ < 0`, `N_>`)
well on `[τ₋, π]` and the `q < -1` (`f₊ < 0`, `N_<`) well on `[0, τ₊]` (while the forbidden
lens `(τ₊, τ₋)` has `-f₋ f₊ < 0`). Both well integrands are nonnegative on their respective
physical intervals, and `τ ↦ π - τ` yields `ω (N_>(A, B) - N_<(A, B)) = π B`. -/
theorem rsjNodes_diff_exact_neg {A B ω : ℝ} (hA : A < -(1 + |B|)) (hω : ω ≠ 0) :
    let Ngt := (2 / ω) * ∫ τ in rsjFoldMinus A B..π, Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ)
    let Nlt := (2 / ω) *
      ∫ τ in (0 : ℝ)..rsjFoldPlus A B, Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ)
    0 < rsjFoldPlus A B ∧ rsjFoldPlus A B < rsjFoldMinus A B ∧ rsjFoldMinus A B < π ∧
      (∀ τ ∈ Set.Icc (rsjFoldMinus A B) π, 0 ≤ -rsjFMinus A B τ * rsjFPlus A B τ) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) (rsjFoldPlus A B), 0 ≤ -rsjFMinus A B τ * rsjFPlus A B τ) ∧
      ω * (Ngt - Nlt) = π * B := by
  intro Ngt Nlt
  have hpos : 1 + |B| < -A := by linarith
  have hord := twoFold_ordering hpos
  have hm_eq : rsjFoldMinus A B = π - rsjFoldMinus (-A) B := by
    simp only [rsjFoldMinus_def]
    rw [show (1 - B) / A = -((1 - B) / (-A)) by ring, Real.arccos_neg]
  have hp_eq : rsjFoldPlus A B = π - rsjFoldPlus (-A) B := by
    simp only [rsjFoldPlus_def]
    rw [show (-1 - B) / A = -((-1 - B) / (-A)) by ring, Real.arccos_neg]
  have h0p : 0 < rsjFoldPlus A B := by rw [hp_eq]; linarith [hord.2.2]
  have hpm : rsjFoldPlus A B < rsjFoldMinus A B := by rw [hp_eq, hm_eq]; linarith [hord.2.1]
  have hmπ : rsjFoldMinus A B < π := by rw [hm_eq]; linarith [hord.1]
  have hrad_eq (τ : ℝ) : -rsjFMinus A B τ * rsjFPlus A B τ =
      -rsjFMinus (-A) B (π - τ) * rsjFPlus (-A) B (π - τ) := by
    simp only [rsjFMinus_apply, rsjFPlus_apply, Real.cos_pi_sub]; ring
  have hnn_gt : ∀ τ ∈ Set.Icc (rsjFoldMinus A B) π, 0 ≤ -rsjFMinus A B τ * rsjFPlus A B τ := by
    intro τ hτ
    rw [hrad_eq]
    have hlt_m : π - τ ≤ rsjFoldMinus (-A) B := by rw [hm_eq] at hτ; linarith [hτ.1]
    have h0_le : 0 ≤ π - τ := sub_nonneg.mpr hτ.2
    rcases lt_or_eq_of_le hlt_m with hlt | heq
    · have hfm := twoFold_fMinus_neg_on hpos h0_le hlt
      have hfp := twoFold_fPlus_pos_on_Icc hpos h0_le (hlt.trans hord.2.1)
      exact mul_nonneg (neg_nonneg.mpr hfm.le) hfp.le
    · rw [heq]
      have hAp : -A ≠ 0 := by linarith [abs_nonneg B]
      have hAp_pos : 0 < -A := by linarith [abs_nonneg B]
      have h1 : |(1 - B) / (-A)| ≤ 1 := by
        rw [abs_div, show |-A| = -A from abs_of_pos hAp_pos, div_le_one hAp_pos]
        exact (abs_sub_le (1 : ℝ) 0 B |>.trans_eq (by simp)).trans hpos.le
      rw [rsjFMinus_rsjFoldMinus hAp h1, neg_zero, zero_mul]
  have hnn_lt : ∀ τ ∈ Set.Icc (0 : ℝ) (rsjFoldPlus A B), 0 ≤ -rsjFMinus A B τ * rsjFPlus A B τ := by
    intro τ hτ
    rw [hrad_eq]
    have hgt_p : rsjFoldPlus (-A) B ≤ π - τ := by rw [hp_eq] at hτ; linarith [hτ.2]
    have hle_π : π - τ ≤ π := sub_le_self π hτ.1
    rcases lt_or_eq_of_le hgt_p with hlt | heq
    · have hfp := twoFold_fPlus_neg_on hpos hlt hle_π
      have hfm := twoFold_fMinus_pos_on_Ioi hpos (hord.2.1.trans hlt) hle_π
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hfm.le) hfp.le
    · rw [← heq]
      have hAp : -A ≠ 0 := by linarith [abs_nonneg B]
      have hAp_pos : 0 < -A := by linarith [abs_nonneg B]
      have h1 : |(-1 - B) / (-A)| ≤ 1 := by
        rw [abs_div, show |-A| = -A from abs_of_pos hAp_pos, div_le_one hAp_pos]
        have : |-1 - B| ≤ 1 + |B| := by
          rw [show (-1 - B : ℝ) = -(1 + B) by ring, abs_neg]
          simpa using abs_add_le (1 : ℝ) B
        exact this.trans hpos.le
      rw [rsjFPlus_rsjFoldPlus hAp h1, mul_zero]
  have hsub_gt : ∫ τ in rsjFoldMinus A B..π, Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ) =
      ∫ s in (0 : ℝ)..rsjFoldMinus (-A) B, Real.sqrt (-rsjFMinus (-A) B s * rsjFPlus (-A) B s) := by
    rw [hm_eq]
    have h := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ Real.sqrt (-rsjFMinus A B s * rsjFPlus A B s)) π
      (a := (0 : ℝ)) (b := rsjFoldMinus (-A) B)
    rw [sub_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [hrad_eq, sub_sub_cancel]
  have hsub_lt : ∫ τ in (0 : ℝ)..rsjFoldPlus A B, Real.sqrt (-rsjFMinus A B τ * rsjFPlus A B τ) =
      ∫ s in rsjFoldPlus (-A) B..π, Real.sqrt (-rsjFMinus (-A) B s * rsjFPlus (-A) B s) := by
    rw [hp_eq]
    have h := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ Real.sqrt (-rsjFMinus A B s * rsjFPlus A B s)) π
      (a := rsjFoldPlus (-A) B) (b := π)
    rw [sub_self] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [hrad_eq, sub_sub_cancel]
  refine ⟨h0p, hpm, hmπ, hnn_gt, hnn_lt, ?_⟩
  dsimp only [Ngt, Nlt]
  rw [hsub_gt, hsub_lt]
  simpa [rsjNodesZeroWell_def, rsjNodesPiWell_def] using rsjNodes_diff_exact hpos hω

/-- Double-resonance / Arnold-tongue constriction quantization (`main.tex:295`): if both
`N_>(A, B) = π (n + 1/2)` and `N_<(A, B) = π (m + 1/2)` hold simultaneously in `1 + |B| < A`,
then `B = (n - m) ω` (`B = l ω` with `l ∈ ℤ`). -/
theorem double_resonance_quantization {A B ω : ℝ} {n m : ℕ}
    (hA : 1 + |B| < A) (hω : ω ≠ 0)
    (hn : rsjNodesZeroWell A B ω = π * ((n : ℝ) + 1 / 2))
    (hm : rsjNodesPiWell A B ω = π * ((m : ℝ) + 1 / 2)) :
    B = ((n : ℤ) - (m : ℤ)) * ω := by
  have hres := rsjNodes_diff_exact hA hω
  rw [hn, hm] at hres
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hcancel : ω * ((n : ℝ) - (m : ℝ)) = B := by
    have h1 := congrArg (· / π) hres
    field_simp [hpi] at h1
    linarith
  push_cast
  linarith

end Papers.arxiv_2608_00579

end
