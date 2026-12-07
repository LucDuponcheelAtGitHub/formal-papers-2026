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

import Papers.arxiv_2608_00579.SfpContourHelpers
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Single-Fold Modified Phase Identity (`2 π B = Re I_α - 2 Im I_β`)

This module formalizes the exact complex-contour identity in the `A > 0, B > 0` single-fold
regime (`0 < A`, `0 < B`, `IsSingleFoldRegime A B`) from Appendix E of
`main.tex` (`arXiv:2608.00579v3`, line 1050):
`2 * π * B = rsjAlphaIntegral A B - 2 * rsjSfpBetaImagPart A B`.

## Proof outline

Using the hyperbolic turning point `y₊ = arcosh((1 + B) / A)` and real turning point
`τ₋ = arccos((1 - B) / A)`, we construct a single-valued complex analytic function
`H(z)` on the closed rectangle `[-π, π] × [0, Y]` (with `Y > y₊`), holomorphic on the
interior `(-π, π) × (0, Y)`:
- Along the bottom edge `y = 0`, `Re H(x)` vanishes on `(τ₋, π]` and `[-π, -τ₋)` and equals
  `√((B + A cos x)² - 1)` on `[-τ₋, τ₋]`, integrating to `rsjAlphaIntegral A B`.
- Along the vertical edges `x = ±π`, `Re(I H(π + I y) - I H(-π + I y))` cancels for
  `y ≥ y₊` and sums over `[0, y₊]` to `-2 * rsjSfpBetaImagPart A B`.
- Along the top edge `y = Y > y₊`, `H(x + I Y)` equals `(A / 2) e^{-I(x+IY)} g(e^{I(x+IY)})`
  on `(-π, π)`, whose integral over `[-π, π]` evaluates directly to `2 * π * B` via
  Cauchy's derivative formula at `w = 0` inside the disk `|w| = e^{-Y} < e^{-y₊}`.

## Main declarations

* `Papers.arxiv_2608_00579.rsjSFP_modified_phase_identity`: exact single-fold relation
  `2 * π * B = rsjAlphaIntegral A B - 2 * rsjSfpBetaImagPart A B`.

## Source correspondence

* `main.tex` (Appendix E `\label{app:ddp}`, line 1050).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open Complex Filter MeasureTheory Metric Set intervalIntegral
open scoped Real Topology Interval

/-- **Single-fold modified phase identity** (`main.tex:1050`):
in the `A > 0, B > 0` single-fold regime (`IsSingleFoldRegime A B`),
`2 * π * B = rsjAlphaIntegral A B - 2 * rsjSfpBetaImagPart A B`,
i.e., `2π B = Re I_α - 2 Im I_β` where `Im I_β = -∫₀^{y₊} √(1 - (B - A cosh y)²) dy`. -/
private noncomputable def sfpRectH₃ (ep_inv : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * z / 2) + (ep_inv : ℂ) * Complex.exp (Complex.I * z / 2)

private noncomputable def sfpRectH (A τm ep ep_inv : ℝ) (z : ℂ) : ℂ :=
  let ζ₁ : ℂ := Complex.exp (Complex.I * (τm : ℂ))
  let ζ₂ : ℂ := Complex.exp (-Complex.I * (τm : ℂ))
  ((A / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * z) *
    (1 - ζ₁ * Complex.exp (Complex.I * z)) ^ (1 / 2 : ℂ) *
    (1 - ζ₂ * Complex.exp (Complex.I * z)) ^ (1 / 2 : ℂ) *
    (1 - (-ep : ℂ) * Complex.exp (Complex.I * z)) ^ (1 / 2 : ℂ) *
    (Complex.exp (Complex.I * z / 4) * (sfpRectH₃ ep_inv z) ^ (1 / 2 : ℂ))

private lemma sfpRectH_bottom_eq {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    let τm := rsjFoldMinus A B
    let yp := Real.arcosh ((1 + B) / A)
    let ep := Real.exp (-yp)
    let ep_inv := Real.exp yp
    ∫ x in (-π)..π, (sfpRectH A τm ep ep_inv (x : ℂ)).re = rsjAlphaIntegral A B := by
  intro τm yp ep ep_inv
  obtain ⟨hm_abs1, hA1B, _, _, _⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]; exact hm_abs1
  have hm_lt := abs_lt.mp hm_abs
  have h0m : 0 < τm := by dsimp [τm]; rw [rsjFoldMinus_def]; exact Real.arccos_pos.mpr hm_lt.2
  have hmπ : τm < π := by dsimp [τm]; rw [rsjFoldMinus_def]; exact Real.arccos_lt_pi.mpr hm_lt.1
  have h1BA : 1 < (1 + B) / A := (one_lt_div hAp).mpr hA1B
  have h0yp : 0 < yp := (Real.arcosh_pos_iff h1BA.le).mpr h1BA
  have hcosh_yp : Real.cosh yp = (1 + B) / A := Real.cosh_arcosh h1BA.le
  have hep_pos : 0 < ep := Real.exp_pos (-yp)
  have hep_lt : ep < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h0yp)
  have hepinv_pos : 0 < ep_inv := Real.exp_pos yp
  have hep_mul_inv : ep * ep_inv = 1 := by
    dsimp [ep, ep_inv]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heps_sum : ep + ep_inv = 2 * ((1 + B) / A) := by
    dsimp [ep, ep_inv]; linarith [Real.cosh_eq yp, hcosh_yp]
  have hbot_pt : ∀ x ∈ Ioo (-π) π, x ≠ -τm → x ≠ τm →
      (sfpRectH A τm ep ep_inv (x : ℂ)).re =
        if -τm < x ∧ x < τm then Real.sqrt ((B + A * Real.cos x) ^ 2 - 1) else 0 := by
    intro x hx hne_nm hne_m
    have h4re : 0 < (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))).re :=
      rect_z4_re_pos hep_pos hep_lt (by simp)
    have hh3re : 0 < (sfpRectH₃ ep_inv (x : ℂ)).re :=
      rect_h3_re_pos hepinv_pos (by simpa using hx.1) (by simpa using hx.2)
    have h4mul :
        (Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
          (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) =
          Complex.exp (-Complex.I * ((x : ℂ) / 4)) *
            (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) := by
      have hexp : Complex.exp (-Complex.I * ((x : ℂ) / 2)) =
          Complex.exp (Complex.I * (((-(x / 2) : ℝ) : ℂ))) := by
        congr 1; push_cast; ring
      have hexp4 : Complex.exp (-Complex.I * ((x : ℂ) / 4)) =
          Complex.exp (Complex.I * ((((-(x / 2)) / 2 : ℝ) : ℂ))) := by
        congr 1; push_cast; ring
      rw [hexp, hexp4]
      exact cpow_half_mul_exp_of_re_pos h4re (by linarith [hx.2]) (by linarith [hx.1])
    have hexp_re4 : 0 < (Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
        (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ)))).re := by
      have hr : Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
          (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) =
          Complex.exp (-Complex.I * ((x : ℂ) / 2)) +
            (ep : ℂ) * Complex.exp (Complex.I * ((x : ℂ) / 2)) := by
        have hm : Complex.exp (-Complex.I * ((x : ℂ) / 2)) * Complex.exp (Complex.I * (x : ℂ)) =
            Complex.exp (Complex.I * ((x : ℂ) / 2)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
              (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
            = Complex.exp (-Complex.I * ((x : ℂ) / 2)) +
                (ep : ℂ) * (Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
                  Complex.exp (Complex.I * (x : ℂ))) := by ring
          _ = _ := by rw [hm]
      rw [hr]
      have hz := rect_h3_re_pos hep_pos (z := (x : ℂ)) (by simpa using hx.1)
        (by simpa using hx.2)
      have hz' : Complex.exp (-Complex.I * (x : ℂ) / 2) +
          (ep : ℂ) * Complex.exp (Complex.I * (x : ℂ) / 2) =
          Complex.exp (-Complex.I * ((x : ℂ) / 2)) +
            (ep : ℂ) * Complex.exp (Complex.I * ((x : ℂ) / 2)) := by
        congr 2 <;> congr 1 <;> ring
      rwa [← hz']
    have hprod34 : (Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
          (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ)))) * (sfpRectH₃ ep_inv (x : ℂ)) =
        ((2 * (1 + B) / A + 2 * Real.cos x : ℝ) : ℂ) := by
      have hm1 : Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
          Complex.exp (-Complex.I * (x : ℂ) / 2) = Complex.exp (-Complex.I * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hm2 : Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
          Complex.exp (Complex.I * (x : ℂ) / 2) = 1 := by
        rw [← Complex.exp_add, show -Complex.I * ((x : ℂ) / 2) + Complex.I * (x : ℂ) / 2 = 0 by
          ring, Complex.exp_zero]
      have hstep1 : Complex.exp (-Complex.I * ((x : ℂ) / 2)) * sfpRectH₃ ep_inv (x : ℂ) =
          Complex.exp (-Complex.I * (x : ℂ)) + (ep_inv : ℂ) := by
        dsimp [sfpRectH₃]; rw [mul_add, hm1, mul_left_comm, hm2, mul_one]
      have h34_alg : (Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
            (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ)))) * sfpRectH₃ ep_inv (x : ℂ) =
          (1 + (ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) *
            (Complex.exp (-Complex.I * (x : ℂ)) + (ep_inv : ℂ)) := by
        calc (Complex.exp (-Complex.I * ((x : ℂ) / 2)) *
              (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ)))) * sfpRectH₃ ep_inv (x : ℂ)
            = (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) *
                (Complex.exp (-Complex.I * ((x : ℂ) / 2)) * sfpRectH₃ ep_inv (x : ℂ)) := by ring
          _ = (1 + (ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) *
                (Complex.exp (-Complex.I * (x : ℂ)) + (ep_inv : ℂ)) := by
              rw [hstep1]; ring
      rw [h34_alg]
      have hcos_c : Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
          ((2 * Real.cos x : ℝ) : ℂ) := by
        have hc : Complex.cos (x : ℂ) = (Complex.exp ((x : ℂ) * Complex.I) +
            Complex.exp (-(x : ℂ) * Complex.I)) / 2 := by rw [Complex.cos]
        rw [← Complex.ofReal_cos] at hc
        have hc2 := congrArg (2 * ·) hc
        rw [show 2 * ((Complex.exp ((x : ℂ) * Complex.I) +
            Complex.exp (-(x : ℂ) * Complex.I)) / 2) =
            Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) by
          have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
          have h2 : -Complex.I * (x : ℂ) = -(x : ℂ) * Complex.I := by ring
          rw [h1, h2]; ring] at hc2
        push_cast at hc2 ⊢
        exact hc2.symm
      have hsum_c : (ep : ℂ) + (ep_inv : ℂ) = ((2 * ((1 + B) / A) : ℝ) : ℂ) := by
        exact_mod_cast heps_sum
      have hexp0 : Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add, show Complex.I * (x : ℂ) + -Complex.I * (x : ℂ) = 0 by ring,
          Complex.exp_zero]
      have hepi_c : ((ep * ep_inv : ℝ) : ℂ) = 1 := by rw [hep_mul_inv, Complex.ofReal_one]
      calc (1 + (ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) *
            (Complex.exp (-Complex.I * (x : ℂ)) + (ep_inv : ℂ))
          = (ep_inv : ℂ) + (ep : ℂ) *
              (Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ))) +
              (Complex.exp (-Complex.I * (x : ℂ)) +
                ((ep * ep_inv : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ))) := by
            push_cast; ring
        _ = (ep_inv : ℂ) + (ep : ℂ) * 1 +
              (Complex.exp (-Complex.I * (x : ℂ)) + 1 * Complex.exp (Complex.I * (x : ℂ))) := by
            rw [hexp0, hepi_c]
        _ = ((ep : ℂ) + (ep_inv : ℂ)) +
              (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ))) := by ring
        _ = ((2 * (1 + B) / A + 2 * Real.cos x : ℝ) : ℂ) := by
            rw [hsum_c, hcos_c]; push_cast; ring
    have hpos34 : 0 < 2 * (1 + B) / A + 2 * Real.cos x := by
      have hdiv : 2 < 2 * (1 + B) / A := by rw [lt_div_iff₀ hAp]; linarith
      linarith [Real.neg_one_le_cos x]
    have hsqrt34 :
        (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * (x : ℂ) / 4) * (sfpRectH₃ ep_inv (x : ℂ)) ^ (1 / 2 : ℂ)) =
          Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
            (Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℂ) := by
      have hmul_re := cpow_half_mul_of_re_pos hexp_re4 hh3re
      rw [hprod34, h4mul] at hmul_re
      have hsqrt_r : (((2 * (1 + B) / A + 2 * Real.cos x : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
          (Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℂ) := by
        have hc := cpow_half_ofReal_mul_exp' hpos34 (by linarith [Real.pi_pos] : (-π : ℝ) < 0)
          Real.pi_pos.le
        simpa using hc
      rw [hsqrt_r] at hmul_re
      have heq_e : Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((x : ℂ) / 4)) = Complex.exp (Complex.I * (x : ℂ) / 4) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * (x : ℂ) / 4) * (sfpRectH₃ ep_inv (x : ℂ)) ^ (1 / 2 : ℂ))
          = (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) *
              ((Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((x : ℂ) / 4))) *
                (sfpRectH₃ ep_inv (x : ℂ)) ^ (1 / 2 : ℂ)) := by rw [heq_e]
        _ = Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
              ((Complex.exp (-Complex.I * ((x : ℂ) / 4)) *
                (1 - (-ep : ℂ) * Complex.exp (Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ)) *
                (sfpRectH₃ ep_inv (x : ℂ)) ^ (1 / 2 : ℂ)) := by ring
        _ = Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
              (Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℂ) := by rw [← hmul_re]
    have hf1_eq : Complex.exp (Complex.I * (τm : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) =
        Complex.exp (Complex.I * ((x + τm : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hf2_eq : Complex.exp (-Complex.I * (τm : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) =
        Complex.exp (Complex.I * ((x - τm : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hH_simp : sfpRectH A τm ep ep_inv (x : ℂ) =
        ((A / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
          (1 - Complex.exp (Complex.I * ((x + τm : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
          (1 - Complex.exp (Complex.I * ((x - τm : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
            (Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℂ)) := by
      dsimp [sfpRectH]
      rw [mul_assoc _ ((1 - (-ep : ℂ) * _) ^ _) _, hsqrt34, hf1_eq, hf2_eq]
    rw [hH_simp]
    rcases lt_or_gt_of_ne hne_nm with hlt_nm | hgt_nm
    · have hlt_m : x < τm := hlt_nm.trans (by linarith)
      have hf1 : (1 - Complex.exp (Complex.I * ((x + τm : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
          (Real.sqrt (2 * Real.sin (-(x + τm) / 2)) : ℂ) *
            Complex.exp (Complex.I * (((x + τm + π) / 4 : ℝ) : ℂ)) :=
        one_sub_exp_I_cpow_half_neg (by linarith [hx.1]) (by linarith)
      have hf2 : (1 - Complex.exp (Complex.I * ((x - τm : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
          (Real.sqrt (2 * Real.sin (-(x - τm) / 2)) : ℂ) *
            Complex.exp (Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ)) :=
        one_sub_exp_I_cpow_half_neg (by linarith [hx.1]) (by linarith)
      have hexp_I : Complex.exp (-Complex.I * (x : ℂ)) *
          Complex.exp (Complex.I * (((x + τm + π) / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        have hpi2 : -Complex.I * (x : ℂ) +
            Complex.I * (((x + τm + π) / 4 : ℝ) : ℂ) +
            Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ) +
            Complex.I * ((x / 2 : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hpi2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
      rw [hf1, hf2]
      have hrearr : ((A / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
          ((Real.sqrt (2 * Real.sin (-(x + τm) / 2)) : ℂ) *
            Complex.exp (Complex.I * (((x + τm + π) / 4 : ℝ) : ℂ))) *
          ((Real.sqrt (2 * Real.sin (-(x - τm) / 2)) : ℂ) *
            Complex.exp (Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
            (Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℂ)) =
          ((A / 2 * Real.sqrt (2 * Real.sin (-(x + τm) / 2)) *
            Real.sqrt (2 * Real.sin (-(x - τm) / 2)) *
            Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) *
            Complex.exp (Complex.I * (((x + τm + π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ))) := by
        push_cast; ring
      rw [hrearr, hexp_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, sub_zero,
        ite_eq_right (fun h : -τm < x ∧ x < τm ↦ absurd h.1 (not_lt.mpr hlt_nm.le))]
    · have hf1 : (1 - Complex.exp (Complex.I * ((x + τm : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
          (Real.sqrt (2 * Real.sin ((x + τm) / 2)) : ℂ) *
            Complex.exp (Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ)) :=
        one_sub_exp_I_cpow_half_pos (by linarith) (by linarith [hx.2])
      rcases lt_or_gt_of_ne hne_m with hlt_m | hgt_m
      · have hf2 : (1 - Complex.exp (Complex.I * ((x - τm : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
            (Real.sqrt (2 * Real.sin ((τm - x) / 2)) : ℂ) *
              Complex.exp (Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ)) := by
          have h := one_sub_exp_I_cpow_half_neg (θ := x - τm) (by linarith [hx.1]) (by linarith)
          rwa [show -(x - τm) / 2 = (τm - x) / 2 by ring] at h
        have hexp_one : Complex.exp (-Complex.I * (x : ℂ)) *
            Complex.exp (Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) = 1 := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          have h0 : -Complex.I * (x : ℂ) +
              Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ) +
              Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ) +
              Complex.I * ((x / 2 : ℝ) : ℂ) = 0 := by
            push_cast; ring
          rw [h0, Complex.exp_zero]
        have hsqrt_eq := real_sqrt_product_sfp hAp hA1B hm_abs hgt_nm hlt_m
        rw [hf1, hf2]
        have hrearr : ((A / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
            ((Real.sqrt (2 * Real.sin ((x + τm) / 2)) : ℂ) *
              Complex.exp (Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ))) *
            ((Real.sqrt (2 * Real.sin ((τm - x) / 2)) : ℂ) *
              Complex.exp (Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
              (Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℂ)) =
            (((A / 2) * Real.sqrt (2 * Real.sin ((τm - x) / 2)) *
              Real.sqrt (2 * Real.sin ((x + τm) / 2)) *
              Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (x : ℂ)) *
              Complex.exp (Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((x - τm + π) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ))) := by
          push_cast; ring
        rw [hrearr, hexp_one, mul_one, hsqrt_eq, Complex.ofReal_re,
          ite_eq_left ⟨hgt_nm, hlt_m⟩]
      · have hf2 : (1 - Complex.exp (Complex.I * ((x - τm : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
            (Real.sqrt (2 * Real.sin ((x - τm) / 2)) : ℂ) *
              Complex.exp (Complex.I * (((x - τm - π) / 4 : ℝ) : ℂ)) :=
          one_sub_exp_I_cpow_half_pos (by linarith) (by linarith [hx.2])
        have hexp_negI : Complex.exp (-Complex.I * (x : ℂ)) *
            Complex.exp (Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((x - τm - π) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) = -Complex.I := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          have hpi2 : -Complex.I * (x : ℂ) +
              Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ) +
              Complex.I * (((x - τm - π) / 4 : ℝ) : ℂ) +
              Complex.I * ((x / 2 : ℝ) : ℂ) = ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hpi2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
        rw [hf1, hf2]
        have hrearr : ((A / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
            ((Real.sqrt (2 * Real.sin ((x + τm) / 2)) : ℂ) *
              Complex.exp (Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ))) *
            ((Real.sqrt (2 * Real.sin ((x - τm) / 2)) : ℂ) *
              Complex.exp (Complex.I * (((x - τm - π) / 4 : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
              (Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℂ)) =
            ((A / 2 * Real.sqrt (2 * Real.sin ((x + τm) / 2)) *
              Real.sqrt (2 * Real.sin ((x - τm) / 2)) *
              Real.sqrt (2 * (1 + B) / A + 2 * Real.cos x) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (x : ℂ)) *
              Complex.exp (Complex.I * (((x + τm - π) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((x - τm - π) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ))) := by
          push_cast; ring
        rw [hrearr, hexp_negI, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
          Complex.neg_im, Complex.I_re, Complex.I_im]
        simp [ite_eq_right (fun h : -τm < x ∧ x < τm ↦ absurd h.2 (not_lt.mpr hgt_m.le))]
  let g_bot : ℝ → ℝ := fun x ↦ if -τm < x ∧ x < τm then
    Real.sqrt ((B + A * Real.cos x) ^ 2 - 1) else 0
  have hcont_sq : Continuous fun x : ℝ ↦ Real.sqrt ((B + A * Real.cos x) ^ 2 - 1) := by fun_prop
  have h1 : IntervalIntegrable g_bot volume (-π) (-τm) :=
    (intervalIntegrable_const (c := 0)).congr_uIoo fun x hx ↦ by
      rw [uIoo_of_le (by linarith : -π ≤ -τm)] at hx
      exact (ite_eq_right (fun h : -τm < x ∧ x < τm ↦ absurd h.1 (not_lt.mpr hx.2.le))).symm
  have h2 : IntervalIntegrable g_bot volume (-τm) τm :=
    (hcont_sq.intervalIntegrable (-τm) τm).congr_uIoo fun x hx ↦ by
      rw [uIoo_of_le (by linarith : -τm ≤ τm)] at hx
      exact (ite_eq_left hx).symm
  have h3 : IntervalIntegrable g_bot volume τm π :=
    (intervalIntegrable_const (c := 0)).congr_uIoo fun x hx ↦ by
      rw [uIoo_of_le hmπ.le] at hx
      exact (ite_eq_right (fun h : -τm < x ∧ x < τm ↦ absurd h.2 (not_lt.mpr hx.1.le))).symm
  have hcongr_bot : ∫ x in (-π)..π, (sfpRectH A τm ep ep_inv (x : ℂ)).re =
      ∫ x in (-π)..π, g_bot x := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x : ℝ, x ≠ -τm ∧ x ≠ τm ∧ x ≠ π := by
      have hs : ∀ c : ℝ, ∀ᵐ x : ℝ, x ≠ c := fun c ↦ by rw [ae_iff]; simp
      exact (hs (-τm)).and ((hs τm).and (hs π))
    filter_upwards [hae] with x ⟨hx1, hx2, hxπ⟩ hxmem
    rw [uIoc_of_le (by linarith [Real.pi_pos] : (-π : ℝ) ≤ π)] at hxmem
    exact hbot_pt x ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxπ⟩ hx1 hx2
  rw [hcongr_bot, ← intervalIntegral.integral_add_adjacent_intervals h1 (h2.trans h3),
    ← intervalIntegral.integral_add_adjacent_intervals h2 h3]
  have hi1 : ∫ x in (-π)..(-τm), g_bot x = 0 := by
    rw [← intervalIntegral.integral_zero (a := -π) (b := -τm)]
    exact intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦
      ite_eq_right (fun h : -τm < x ∧ x < τm ↦ absurd h.1 (not_lt.mpr hx.2.le))
  have hi3 : ∫ x in τm..π, g_bot x = 0 := by
    rw [← intervalIntegral.integral_zero (a := τm) (b := π)]
    exact intervalIntegral.integral_congr_Ioo_of_le hmπ.le fun x hx ↦
      ite_eq_right (fun h : -τm < x ∧ x < τm ↦ absurd h.2 (not_lt.mpr hx.1.le))
  have hi2 : ∫ x in (-τm)..τm, g_bot x = rsjAlphaIntegral A B := by
    rw [rsjAlphaIntegral_eq_symmetric]
    exact intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦
      ite_eq_left hx
  rw [hi1, hi2, hi3, zero_add, add_zero]

private lemma sfpRectH_vertical_eq {A B Y : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) (hY : Real.arcosh ((1 + B) / A) < Y) :
    let τm := rsjFoldMinus A B
    let yp := Real.arcosh ((1 + B) / A)
    let ep := Real.exp (-yp)
    let ep_inv := Real.exp yp
    (∫ y in (0 : ℝ)..Y, (Complex.I * sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)).re -
      (Complex.I * sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I)).re) =
      -2 * rsjSfpBetaImagPart A B := by
  intro τm yp ep ep_inv
  obtain ⟨hm_abs1, hA1B, _, _, _⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]; exact hm_abs1
  have hm_lt := abs_lt.mp hm_abs
  have hcosm : Real.cos τm = (1 - B) / A := by
    dsimp [τm]; rw [rsjFoldMinus_def]; exact Real.cos_arccos hm_lt.1.le hm_lt.2.le
  have h1BA : 1 < (1 + B) / A := (one_lt_div hAp).mpr hA1B
  have h0yp : 0 < yp := (Real.arcosh_pos_iff h1BA.le).mpr h1BA
  have hY_pos : 0 < Y := h0yp.trans hY
  set ζ₁ : ℂ := Complex.exp (Complex.I * (τm : ℂ))
  set ζ₂ : ℂ := Complex.exp (-Complex.I * (τm : ℂ))
  have hvert_pt : ∀ y : ℝ, 0 < y → y < Y → y ≠ yp →
      (Complex.I * sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)).re -
        (Complex.I * sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I)).re =
        if y < yp then 2 * Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) else 0 := by
    intro y hy0 hyY hne_yp
    have hexp_pm : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        Complex.exp (Complex.I * ((s * π : ℝ) + (y : ℂ) * Complex.I)) =
          ((-Real.exp (-y) : ℝ) : ℂ) := by
      intro s hs
      have hexp_s : Complex.exp (Complex.I * ((s * π : ℝ) : ℂ)) = -1 := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rcases hs with rfl | rfl <;> simp
      rw [mul_add, Complex.exp_add, hexp_s, show Complex.I * ((y : ℂ) * Complex.I) =
          ((-y : ℝ) : ℂ) by push_cast; linear_combination Complex.I_sq * (y : ℂ),
        ← Complex.ofReal_exp]
      push_cast; ring
    have hexp_neg_pm : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        Complex.exp (-Complex.I * ((s * π : ℝ) + (y : ℂ) * Complex.I)) =
          ((-Real.exp y : ℝ) : ℂ) := by
      intro s hs
      have hexp_s : Complex.exp (-Complex.I * ((s * π : ℝ) : ℂ)) = -1 := by
        rw [show -Complex.I * ((s * π : ℝ) : ℂ) = (((-(s * π) : ℝ) : ℂ)) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rcases hs with rfl | rfl <;> simp
      rw [mul_add, Complex.exp_add, hexp_s, show -Complex.I * ((y : ℂ) * Complex.I) =
          (y : ℂ) by linear_combination -(Complex.I_sq * (y : ℂ)),
        ← Complex.ofReal_exp]
      push_cast; ring
    have hexp_e4_pos : Complex.exp (Complex.I * (π + (y : ℂ) * Complex.I) / 4) =
        ((Real.exp (-y / 4) : ℝ) : ℂ) * Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) := by
      have he1 : Complex.I * (π + (y : ℂ) * Complex.I) / 4 =
          ((-y / 4 : ℝ) : ℂ) + Complex.I * ((π / 4 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [div_eq_mul_inv]
        · simp [div_eq_mul_inv]
      rw [he1, Complex.exp_add, ← Complex.ofReal_exp]
    have hexp_e4_neg : Complex.exp (Complex.I * (-π + (y : ℂ) * Complex.I) / 4) =
        ((Real.exp (-y / 4) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ)) := by
      have he1 : Complex.I * (-π + (y : ℂ) * Complex.I) / 4 =
          ((-y / 4 : ℝ) : ℂ) + Complex.I * ((-π / 4 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [div_eq_mul_inv]
        · simp [div_eq_mul_inv]
      rw [he1, Complex.exp_add, ← Complex.ofReal_exp]
    have h12_prod : (1 - ζ₁ * ((-Real.exp (-y) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
          (1 - ζ₂ * ((-Real.exp (-y) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        (Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) : ℂ) := by
      have hre1 : 0 < (1 - ζ₁ * ((-Real.exp (-y) : ℝ) : ℂ)).re := by
        have hζ1r : ζ₁ = (Real.cos τm : ℂ) + (Real.sin τm : ℂ) * Complex.I := by
          dsimp [ζ₁]; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hmul_re : (ζ₁ * ((-Real.exp (-y) : ℝ) : ℂ)).re = Real.cos τm * (-Real.exp (-y)) := by
          rw [hζ1r]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
          ring
        rw [Complex.sub_re, Complex.one_re, hmul_re, hcosm]
        have he1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hmul : Real.exp (-y) * |((1 - B) / A)| < 1 :=
          (mul_le_of_le_one_left (abs_nonneg _) he1).trans_lt hm_abs
        have hmul' : |((1 - B) / A) * (-Real.exp (-y))| < 1 := by
          rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos (-y)), mul_comm]; exact hmul
        linarith [(abs_lt.mp hmul').2]
      have hre2 : 0 < (1 - ζ₂ * ((-Real.exp (-y) : ℝ) : ℂ)).re := by
        have hζ2r : ζ₂ = (Real.cos τm : ℂ) - (Real.sin τm : ℂ) * Complex.I := by
          dsimp [ζ₂]
          rw [show -Complex.I * (τm : ℂ) = ((-τm : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
            Real.sin_neg]
          push_cast; ring
        have hmul_re : (ζ₂ * ((-Real.exp (-y) : ℝ) : ℂ)).re = Real.cos τm * (-Real.exp (-y)) := by
          rw [hζ2r]
          simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
        rw [Complex.sub_re, Complex.one_re, hmul_re, hcosm]
        have he1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hmul : Real.exp (-y) * |((1 - B) / A)| < 1 :=
          (mul_le_of_le_one_left (abs_nonneg _) he1).trans_lt hm_abs
        have hmul' : |((1 - B) / A) * (-Real.exp (-y))| < 1 := by
          rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos (-y)), mul_comm]; exact hmul
        linarith [(abs_lt.mp hmul').2]
      rw [← cpow_half_mul_of_re_pos hre1 hre2]
      have hprod_real : (1 - ζ₁ * ((-Real.exp (-y) : ℝ) : ℂ)) *
          (1 - ζ₂ * ((-Real.exp (-y) : ℝ) : ℂ)) =
          ((Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A)) : ℝ) : ℂ) := by
        have hζp : ζ₁ * ζ₂ = 1 := by
          dsimp [ζ₁, ζ₂]; rw [← Complex.exp_add, show Complex.I * (τm : ℂ) +
            -Complex.I * (τm : ℂ) = 0 by ring, Complex.exp_zero]
        have hζs : ζ₁ + ζ₂ = ((2 * ((1 - B) / A) : ℝ) : ℂ) := by
          have hcos_e : Complex.cos (τm : ℂ) = (ζ₁ + ζ₂) / 2 := by
            rw [Complex.cos]
            simp only [ζ₁, ζ₂, show (τm : ℂ) * Complex.I = Complex.I * (τm : ℂ) from mul_comm _ _,
              show -(τm : ℂ) * Complex.I = -Complex.I * (τm : ℂ) by ring]
          rw [← Complex.ofReal_cos, hcosm] at hcos_e
          have h2 := congrArg (2 * ·) hcos_e
          rw [show 2 * ((ζ₁ + ζ₂) / 2) = ζ₁ + ζ₂ by ring] at h2
          push_cast at h2 ⊢; exact h2.symm
        have h_ch : Real.exp y + Real.exp (-y) = 2 * Real.cosh y := by linarith [Real.cosh_eq y]
        have he_yy : ((Real.exp (-y) * Real.exp y : ℝ) : ℂ) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
        calc (1 - ζ₁ * ((-Real.exp (-y) : ℝ) : ℂ)) * (1 - ζ₂ * ((-Real.exp (-y) : ℝ) : ℂ))
            = 1 + (ζ₁ + ζ₂) * (Real.exp (-y) : ℂ) +
                (ζ₁ * ζ₂) * ((Real.exp (-y) : ℂ) * (Real.exp (-y) : ℂ)) := by
              push_cast; ring
          _ = ((Real.exp (-y) * Real.exp y : ℝ) : ℂ) +
                ((2 * ((1 - B) / A) : ℝ) : ℂ) * (Real.exp (-y) : ℂ) +
                1 * ((Real.exp (-y) : ℂ) * (Real.exp (-y) : ℂ)) := by
              rw [hζs, hζp, he_yy]
          _ = ((Real.exp (-y) * (Real.exp y + Real.exp (-y) + 2 * ((1 - B) / A)) : ℝ) : ℂ) := by
              push_cast; ring
          _ = _ := by rw [h_ch]
      rw [hprod_real]
      have hpos_r : 0 < Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A)) := by
        have hch : 1 ≤ Real.cosh y := Real.one_le_cosh y
        have : -1 < (1 - B) / A := (abs_lt.mp hm_abs).1
        exact mul_pos (Real.exp_pos _) (by linarith)
      have hc := cpow_half_ofReal_mul_exp' hpos_r (by linarith [Real.pi_pos] : (-π : ℝ) < 0)
        Real.pi_pos.le
      simpa using hc
    have hz4_val : (1 - (-ep : ℂ) * ((-Real.exp (-y) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        (Real.sqrt (1 - ep * Real.exp (-y)) : ℂ) := by
      have hre : 0 < 1 - ep * Real.exp (-y) := by
        have hprod : ep * Real.exp (-y) < 1 := by
          dsimp [ep]; rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith [h0yp, hy0]
        linarith
      have heq : 1 - (-ep : ℂ) * ((-Real.exp (-y) : ℝ) : ℂ) =
          ((1 - ep * Real.exp (-y) : ℝ) : ℂ) := by push_cast; ring
      rw [heq]
      have hc := cpow_half_ofReal_mul_exp' hre (by linarith [Real.pi_pos] : (-π : ℝ) < 0)
        Real.pi_pos.le
      simpa using hc
    have hh3_pos_eq : sfpRectH₃ ep_inv (π + (y : ℂ) * Complex.I) =
        Complex.I * ((ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2) : ℝ) : ℂ) := by
      dsimp [sfpRectH₃]
      have he1 : -Complex.I * (π + (y : ℂ) * Complex.I) / 2 =
          ((y / 2 : ℝ) : ℂ) + ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [div_eq_mul_inv]
        · simp [div_eq_mul_inv]
      have he2 : Complex.I * (π + (y : ℂ) * Complex.I) / 2 =
          ((-(y / 2) : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [div_eq_mul_inv]
        · simp [div_eq_mul_inv]
      rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hh3_neg_eq : sfpRectH₃ ep_inv (-π + (y : ℂ) * Complex.I) =
        Complex.I * ((Real.exp (y / 2) - ep_inv * Real.exp (-(y / 2)) : ℝ) : ℂ) := by
      dsimp [sfpRectH₃]
      have he1 : -Complex.I * (-π + (y : ℂ) * Complex.I) / 2 =
          ((y / 2 : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [div_eq_mul_inv]
        · simp [div_eq_mul_inv]
      have he2 : Complex.I * (-π + (y : ℂ) * Complex.I) / 2 =
          ((-(y / 2) : ℝ) : ℂ) + ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [div_eq_mul_inv]
        · simp [div_eq_mul_inv]
      rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hdiff_exp : ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2) =
        (ep_inv - Real.exp y) * Real.exp (-(y / 2)) := by
      have he : Real.exp (y / 2) = Real.exp y * Real.exp (-(y / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]; ring
    have hexp_34 : Real.exp y * Real.exp (-y / 4) = Real.exp (3 * y / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_1_p : Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) = Complex.I := by
      rw [← Complex.exp_add, show Complex.I * ((π / 4 : ℝ) : ℂ) + Complex.I * ((π / 4 : ℝ) : ℂ) =
        ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    have hexp_1_m : Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ)) = -Complex.I := by
      rw [← Complex.exp_add, show Complex.I * ((-π / 4 : ℝ) : ℂ) +
        Complex.I * ((-π / 4 : ℝ) : ℂ) = ((-(π / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    rcases lt_or_gt_of_ne hne_yp with hlt_yp | hgt_yp
    · have hd_pos : 0 < ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2) := by
        rw [hdiff_exp]
        exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt_yp)) (Real.exp_pos _)
      have h3p : (sfpRectH₃ ep_inv (π + (y : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) =
          (Real.sqrt (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) : ℂ) *
            Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) := by
        rw [hh3_pos_eq]; exact cpow_half_ofReal_pos_mul_I hd_pos
      have h3n : (sfpRectH₃ ep_inv (-π + (y : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) =
          (Real.sqrt (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) : ℂ) *
            Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ)) := by
        rw [hh3_neg_eq, show (Real.exp (y / 2) - ep_inv * Real.exp (-(y / 2)) : ℝ) =
            -(ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) by ring]
        exact cpow_half_ofReal_neg_mul_I hd_pos
      have hsqrt_v := vert_sqrt_product_sfp hAp hA1B (by linarith [(abs_lt.mp hm_abs).1])
        hy0.le hlt_yp
      have hHp : Complex.I * sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I) =
          ((Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) : ℝ) : ℂ) := by
        dsimp [sfpRectH]
        have hp_exp := hexp_pm 1 (Or.inl rfl)
        have hnp_exp := hexp_neg_pm 1 (Or.inl rfl)
        rw [one_mul] at hp_exp hnp_exp
        rw [hp_exp, hnp_exp]
        have h12' : ((A / 2 : ℝ) : ℂ) * ((-Real.exp y : ℝ) : ℂ) *
              (1 - Complex.exp (Complex.I * (τm : ℂ)) * ((-Real.exp (-y) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
              (1 - Complex.exp (-Complex.I * (τm : ℂ)) * ((-Real.exp (-y) : ℝ) : ℂ)) ^
                (1 / 2 : ℂ) =
            ((A / 2 : ℝ) : ℂ) * ((-Real.exp y : ℝ) : ℂ) *
              (Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) : ℂ) := by
          rw [mul_assoc, ← h12_prod]
        rw [h12', hz4_val, hexp_e4_pos, h3p]
        have hrearr : Complex.I * (((A / 2 : ℝ) : ℂ) * ((-Real.exp y : ℝ) : ℂ) *
            (Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) : ℂ) *
            (Real.sqrt (1 - ep * Real.exp (-y)) : ℂ) *
            (((Real.exp (-y / 4) : ℝ) : ℂ) * Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
              ((Real.sqrt (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) : ℂ) *
                Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ))))) =
            -(((A / 2 * (Real.exp y * Real.exp (-y / 4)) *
              Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) *
              Real.sqrt (1 - ep * Real.exp (-y)) *
              Real.sqrt (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) : ℝ) : ℂ) *
            (Complex.I * (Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ))))) := by
          push_cast; ring
        rw [hrearr, hexp_34, hsqrt_v, hexp_1_p, Complex.I_mul_I, mul_neg_one, neg_neg]
      have hHm : Complex.I * sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I) =
          -((Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) : ℝ) : ℂ) := by
        dsimp [sfpRectH]
        have hp_exp := hexp_pm (-1) (Or.inr rfl)
        have hnp_exp := hexp_neg_pm (-1) (Or.inr rfl)
        rw [show ((-1 * π : ℝ) : ℂ) = -(π : ℂ) by push_cast; ring] at hp_exp hnp_exp
        rw [hp_exp, hnp_exp]
        have h12' : ((A / 2 : ℝ) : ℂ) * ((-Real.exp y : ℝ) : ℂ) *
              (1 - Complex.exp (Complex.I * (τm : ℂ)) * ((-Real.exp (-y) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
              (1 - Complex.exp (-Complex.I * (τm : ℂ)) * ((-Real.exp (-y) : ℝ) : ℂ)) ^
                (1 / 2 : ℂ) =
            ((A / 2 : ℝ) : ℂ) * ((-Real.exp y : ℝ) : ℂ) *
              (Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) : ℂ) := by
          rw [mul_assoc, ← h12_prod]
        rw [h12', hz4_val, hexp_e4_neg, h3n]
        have hrearr : Complex.I * (((A / 2 : ℝ) : ℂ) * ((-Real.exp y : ℝ) : ℂ) *
            (Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) : ℂ) *
            (Real.sqrt (1 - ep * Real.exp (-y)) : ℂ) *
            (((Real.exp (-y / 4) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ)) *
              ((Real.sqrt (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) : ℂ) *
                Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ))))) =
            -(((A / 2 * (Real.exp y * Real.exp (-y / 4)) *
              Real.sqrt (Real.exp (-y) * (2 * Real.cosh y + 2 * ((1 - B) / A))) *
              Real.sqrt (1 - ep * Real.exp (-y)) *
              Real.sqrt (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) : ℝ) : ℂ) *
            (Complex.I * (Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ))))) := by
          push_cast; ring
        rw [hrearr, hexp_34, hsqrt_v, hexp_1_m, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
      rw [hHp, hHm, Complex.ofReal_re, Complex.neg_re, Complex.ofReal_re,
        ite_eq_left hlt_yp]
      ring
    · have hd_pos : 0 < Real.exp (y / 2) - ep_inv * Real.exp (-(y / 2)) := by
        rw [show Real.exp (y / 2) - ep_inv * Real.exp (-(y / 2)) =
            -(ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2)) by ring, hdiff_exp]
        have hlt_e := Real.exp_lt_exp.mpr hgt_yp
        nlinarith [Real.exp_pos (-(y / 2))]
      have h3p : (sfpRectH₃ ep_inv (π + (y : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) =
          (Real.sqrt (Real.exp (y / 2) - ep_inv * Real.exp (-(y / 2))) : ℂ) *
            Complex.exp (Complex.I * ((-π / 4 : ℝ) : ℂ)) := by
        rw [hh3_pos_eq, show (ep_inv * Real.exp (-(y / 2)) - Real.exp (y / 2) : ℝ) =
            -(Real.exp (y / 2) - ep_inv * Real.exp (-(y / 2))) by ring]
        exact cpow_half_ofReal_neg_mul_I hd_pos
      have h3n : (sfpRectH₃ ep_inv (-π + (y : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) =
          (Real.sqrt (Real.exp (y / 2) - ep_inv * Real.exp (-(y / 2))) : ℂ) *
            Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) := by
        rw [hh3_neg_eq]
        exact cpow_half_ofReal_pos_mul_I hd_pos
      have hHeq : sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I) =
          sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I) := by
        dsimp [sfpRectH]
        have hp1 := hexp_pm 1 (Or.inl rfl); have hnp1 := hexp_neg_pm 1 (Or.inl rfl)
        have hpm1 := hexp_pm (-1) (Or.inr rfl); have hnpm1 := hexp_neg_pm (-1) (Or.inr rfl)
        rw [one_mul] at hp1 hnp1
        rw [show ((-1 * π : ℝ) : ℂ) = -(π : ℂ) by push_cast; ring] at hpm1 hnpm1
        rw [hp1, hnp1, hpm1, hnpm1, hexp_e4_pos, hexp_e4_neg, h3p, h3n]
        ring
      rw [hHeq, sub_self, ite_eq_right (not_lt.mpr hgt_yp.le)]
  let g_vert : ℝ → ℝ := fun y ↦
    if y < yp then 2 * Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) else 0
  have hcont_v : Continuous fun y : ℝ ↦ 2 * Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) := by
    fun_prop
  have hv1 : IntervalIntegrable g_vert volume 0 yp :=
    (hcont_v.intervalIntegrable 0 yp).congr_uIoo fun y hy ↦ by
      rw [uIoo_of_le h0yp.le] at hy
      exact (ite_eq_left hy.2).symm
  have hv2 : IntervalIntegrable g_vert volume yp Y :=
    (intervalIntegrable_const (c := 0)).congr_uIoo fun y hy ↦ by
      rw [uIoo_of_le hY.le] at hy
      exact (ite_eq_right (not_lt.mpr hy.1.le)).symm
  have hcongr_v : (∫ y in (0 : ℝ)..Y,
      (Complex.I * sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)).re -
        (Complex.I * sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I)).re) =
      ∫ y in (0 : ℝ)..Y, g_vert y := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ y : ℝ, y ≠ (0 : ℝ) ∧ y ≠ Y ∧ y ≠ yp := by
      have hs : ∀ c : ℝ, ∀ᵐ y : ℝ, y ≠ c := fun c ↦ by rw [ae_iff]; simp
      exact (hs 0).and ((hs Y).and (hs yp))
    filter_upwards [hae] with y ⟨hy0, hyY, hyp⟩ hymem
    rw [uIoc_of_le hY_pos.le] at hymem
    exact hvert_pt y (lt_of_le_of_ne hymem.1.le hy0.symm)
      (lt_of_le_of_ne hymem.2 hyY) hyp
  rw [hcongr_v, ← intervalIntegral.integral_add_adjacent_intervals hv1 hv2]
  have hi1 : ∫ y in (0 : ℝ)..yp, g_vert y =
      2 * ∫ y in (0 : ℝ)..yp, Real.sqrt (1 - (B - A * Real.cosh y) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le h0yp.le fun y hy ↦ ite_eq_left hy.2
  have hi2 : ∫ y in yp..Y, g_vert y = 0 := by
    rw [← intervalIntegral.integral_zero (a := yp) (b := Y)]
    exact intervalIntegral.integral_congr_Ioo_of_le hY.le fun y hy ↦
      ite_eq_right (not_lt.mpr hy.1.le)
  rw [hi1, hi2, add_zero, rsjSfpBetaImagPart_def]
  ring

private lemma sfpRectH_top_eq {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    let τm := rsjFoldMinus A B
    let yp := Real.arcosh ((1 + B) / A)
    let ep := Real.exp (-yp)
    let ep_inv := Real.exp yp
    let Y := yp + 1
    ∫ x in (-π)..π, sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I) =
      ((2 * π * B : ℝ) : ℂ) := by
  intro τm yp ep ep_inv Y
  obtain ⟨hm_abs1, hA1B, _, _, _⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]; exact hm_abs1
  have hm_lt := abs_lt.mp hm_abs
  have hcosm : Real.cos τm = (1 - B) / A := by
    dsimp [τm]; rw [rsjFoldMinus_def]; exact Real.cos_arccos hm_lt.1.le hm_lt.2.le
  have h1BA : 1 < (1 + B) / A := (one_lt_div hAp).mpr hA1B
  have h0yp : 0 < yp := (Real.arcosh_pos_iff h1BA.le).mpr h1BA
  have hcosh_yp : Real.cosh yp = (1 + B) / A := Real.cosh_arcosh h1BA.le
  have hep_pos : 0 < ep := Real.exp_pos (-yp)
  have hep_lt : ep < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h0yp)
  have hepinv_pos : 0 < ep_inv := Real.exp_pos yp
  have hep_mul_inv : ep * ep_inv = 1 := by
    dsimp [ep, ep_inv]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heps_sum : ep + ep_inv = 2 * ((1 + B) / A) := by
    dsimp [ep, ep_inv]; linarith [Real.cosh_eq yp, hcosh_yp]
  set ζ₁ : ℂ := Complex.exp (Complex.I * (τm : ℂ))
  set ζ₂ : ℂ := Complex.exp (-Complex.I * (τm : ℂ))
  have hnorm_ζ₁ : ‖ζ₁‖ = 1 := by
    dsimp [ζ₁]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm_ζ₂ : ‖ζ₂‖ = 1 := by
    dsimp [ζ₂]; rw [show -Complex.I * (τm : ℂ) = ((-τm : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set r : ℝ := Real.exp (-Y)
  have hr0 : 0 < r := Real.exp_pos (-Y)
  have hr_lt_ep : r < ep := Real.exp_lt_exp.mpr (by dsimp [Y]; linarith)
  let g_top : ℂ → ℂ := fun w ↦
    (1 - ζ₁ * w) ^ (1 / 2 : ℂ) * (1 - ζ₂ * w) ^ (1 / 2 : ℂ) *
      (1 - (-ep : ℂ) * w) ^ (1 / 2 : ℂ) * (1 - (-ep_inv : ℂ) * w) ^ (1 / 2 : ℂ)
  have hsl_ball : ∀ ζ : ℂ, ‖ζ‖ * ep ≤ 1 → ∀ w ∈ ball (0 : ℂ) ep,
      1 - ζ * w ∈ Complex.slitPlane := by
    intro ζ hζ w hw
    apply slitPlane_of_re_pos
    have hwn : ‖w‖ < ep := by simpa [mem_ball, dist_zero_right] using hw
    have hmul_lt : ‖ζ * w‖ < 1 := by
      rw [norm_mul]
      rcases eq_or_lt_of_le (norm_nonneg ζ) with h0 | hpos
      · rw [← h0, zero_mul]; exact one_pos
      · exact (mul_lt_mul_of_pos_left hwn hpos).trans_le hζ
    have hre := Complex.re_le_norm (ζ * w)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hfac_d : ∀ ζ : ℂ, ‖ζ‖ * ep ≤ 1 → ∀ w ∈ ball (0 : ℂ) ep,
      HasDerivAt (fun z ↦ (1 - ζ * z) ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * (1 - ζ * w) ^ ((1 / 2 : ℂ) - 1) * (-ζ)) w := by
    intro ζ hζ w hw
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - ζ * z) (-ζ) w :=
      ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul ζ)).congr_deriv (by ring)
    exact hlin.cpow_const (hsl_ball ζ hζ w hw)
  have hb1 : ‖ζ₁‖ * ep ≤ 1 := by rw [hnorm_ζ₁, one_mul]; exact hep_lt.le
  have hb2 : ‖ζ₂‖ * ep ≤ 1 := by rw [hnorm_ζ₂, one_mul]; exact hep_lt.le
  have hb3 : ‖(-ep : ℂ)‖ * ep ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hep_pos.le]; nlinarith
  have hb4 : ‖(-ep_inv : ℂ)‖ * ep ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hepinv_pos.le, mul_comm, hep_mul_inv]
  have hg_diff : DifferentiableOn ℂ g_top (ball (0 : ℂ) ep) := by
    intro w hw
    exact (((((hfac_d ζ₁ hb1 w hw).differentiableAt).mul
      ((hfac_d ζ₂ hb2 w hw).differentiableAt)).mul
      ((hfac_d (-ep : ℂ) hb3 w hw).differentiableAt)).mul
      ((hfac_d (-ep_inv : ℂ) hb4 w hw).differentiableAt)).differentiableWithinAt
  have hg_deriv0 : HasDerivAt g_top (-(ζ₁ + ζ₂ - (ep : ℂ) - (ep_inv : ℂ)) / 2) 0 := by
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) ep := mem_ball_self hep_pos
    have d1 : HasDerivAt (fun z ↦ (1 - ζ₁ * z) ^ (1 / 2 : ℂ)) (-ζ₁ / 2) 0 :=
      (hfac_d ζ₁ hb1 0 h0mem).congr_deriv (by
        simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]; ring)
    have d2 : HasDerivAt (fun z ↦ (1 - ζ₂ * z) ^ (1 / 2 : ℂ)) (-ζ₂ / 2) 0 :=
      (hfac_d ζ₂ hb2 0 h0mem).congr_deriv (by
        simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]; ring)
    have d3 : HasDerivAt (fun z ↦ (1 - (-ep : ℂ) * z) ^ (1 / 2 : ℂ)) (-(-ep : ℂ) / 2) 0 :=
      (hfac_d (-ep : ℂ) hb3 0 h0mem).congr_deriv (by
        simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]; ring)
    have d4 : HasDerivAt (fun z ↦ (1 - (-ep_inv : ℂ) * z) ^ (1 / 2 : ℂ))
        (-(-ep_inv : ℂ) / 2) 0 :=
      (hfac_d (-ep_inv : ℂ) hb4 0 h0mem).congr_deriv (by
        simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one]; ring)
    refine (((d1.mul d2).mul d3).mul d4).congr_deriv ?_
    simp only [Pi.mul_apply, mul_zero, sub_zero, Complex.one_cpow, mul_one, one_mul]
    ring
  have hsum_ζ : -(ζ₁ + ζ₂ - (ep : ℂ) - (ep_inv : ℂ)) / 2 = ((2 * B / A : ℝ) : ℂ) := by
    have hm_pair : ζ₁ + ζ₂ = ((2 * ((1 - B) / A) : ℝ) : ℂ) := by
      have hc : Complex.cos (τm : ℂ) = (ζ₁ + ζ₂) / 2 := by
        rw [Complex.cos]
        simp only [ζ₁, ζ₂, show (τm : ℂ) * Complex.I = Complex.I * (τm : ℂ) from mul_comm _ _,
          show -(τm : ℂ) * Complex.I = -Complex.I * (τm : ℂ) by ring]
      rw [← Complex.ofReal_cos, hcosm] at hc
      have h2 := congrArg (2 * ·) hc
      rw [show 2 * ((ζ₁ + ζ₂) / 2) = ζ₁ + ζ₂ by ring] at h2
      push_cast at h2 ⊢; exact h2.symm
    have hep_c : (ep : ℂ) + (ep_inv : ℂ) = ((2 * ((1 + B) / A) : ℝ) : ℂ) := by
      exact_mod_cast heps_sum
    rw [show -(ζ₁ + ζ₂ - (ep : ℂ) - (ep_inv : ℂ)) / 2 =
        (-((ζ₁ + ζ₂) - ((ep : ℂ) + (ep_inv : ℂ)))) / 2 by ring, hm_pair, hep_c]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hAp.ne']
    ring
  have hcircle_eq : ∮ z in C(0, r), (z - (0 : ℂ)) ^ (-2 : ℤ) • g_top z =
      (2 * π * Complex.I : ℂ) * ((2 * B / A : ℝ) : ℂ) := by
    have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) ep := fun z hz ↦ by
      rw [mem_closedBall, dist_zero_right] at hz
      rw [mem_ball, dist_zero_right]; exact hz.trans_lt hr_lt_ep
    have hg_cl : DifferentiableOn ℂ g_top (closedBall (0 : ℂ) r) := hg_diff.mono hsub
    have hci_int : CircleIntegrable g_top 0 r :=
      (hg_cl.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr0.le
    have h0_not : (0 : ℂ) ∉ sphere (0 : ℂ) |r| := by
      rw [mem_sphere_iff_norm, sub_zero, norm_zero]
      exact ne_of_lt (abs_pos.mpr hr0.ne')
    have hd_ci := Complex.hasDerivAt_circleIntegral_sub_inv_smul hci_int h0_not
    have hev : (fun w ↦ ∮ z in C(0, r), (z - w)⁻¹ • g_top z) =ᶠ[nhds (0 : ℂ)]
        fun w ↦ (2 * π * Complex.I : ℂ) * g_top w :=
      Filter.eventually_of_mem (ball_mem_nhds 0 hr0) fun w hw ↦ by
        simpa only [smul_eq_mul] using hg_cl.circleIntegral_sub_inv_smul hw
    have hd_rhs : HasDerivAt (fun w ↦ (2 * π * Complex.I : ℂ) * g_top w)
        ((2 * π * Complex.I : ℂ) * ((2 * B / A : ℝ) : ℂ)) 0 := by
      simpa only [hsum_ζ] using hg_deriv0.const_mul (2 * π * Complex.I : ℂ)
    exact (hd_ci.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hcint_simp : ∮ z in C(0, r), (z - (0 : ℂ)) ^ (-2 : ℤ) • g_top z =
      Complex.I * ∫ θ in (0 : ℝ)..2 * π,
        (Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ)) *
          g_top ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [circleIntegral, deriv_circleMap, sub_zero, smul_eq_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hc0 : circleMap (0 : ℂ) r θ ≠ 0 := by
      simp [circleMap, Complex.ofReal_ne_zero.mpr hr0.ne', Complex.exp_ne_zero]
    have hcz : circleMap (0 : ℂ) r θ * (circleMap (0 : ℂ) r θ) ^ (-2 : ℤ) =
        (circleMap (0 : ℂ) r θ)⁻¹ := by
      have h1 : circleMap (0 : ℂ) r θ = (circleMap (0 : ℂ) r θ) ^ (1 : ℤ) := (zpow_one _).symm
      conv_lhs => lhs; rw [h1]
      rw [← zpow_add₀ hc0]; norm_num
    have hcirc : (circleMap (0 : ℂ) r θ)⁻¹ =
        Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ) := by
      simp [circleMap, Complex.exp_neg, div_eq_mul_inv, mul_comm]
    calc (circleMap (0 : ℂ) r θ * Complex.I) *
          ((circleMap (0 : ℂ) r θ) ^ (-2 : ℤ) * g_top (circleMap (0 : ℂ) r θ))
        = Complex.I * ((circleMap (0 : ℂ) r θ * (circleMap (0 : ℂ) r θ) ^ (-2 : ℤ)) *
            g_top (circleMap (0 : ℂ) r θ)) := by ring
      _ = Complex.I * ((Complex.exp (-(θ : ℂ) * Complex.I) / (r : ℂ)) *
            g_top ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
          rw [hcz, hcirc]; simp [circleMap]
  have hcirc_02pi : ∫ x in (0 : ℝ)..2 * π,
      ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
        g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) = ((2 * π * B : ℝ) : ℂ) := by
    rw [hcint_simp] at hcircle_eq
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmain : ∫ x in (0 : ℝ)..2 * π,
        (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
          g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) =
        (2 * π : ℂ) * ((2 * B / A : ℝ) : ℂ) := by
      have h := congrArg (Complex.I⁻¹ * ·) hcircle_eq
      have hl : Complex.I⁻¹ * (Complex.I * ∫ x in (0 : ℝ)..2 * π,
          Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ) *
            g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) =
          ∫ x in (0 : ℝ)..2 * π,
            Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ) *
              g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hI, one_mul]
      have hr_eq : Complex.I⁻¹ * ((2 * π * Complex.I : ℂ) * ((2 * B / A : ℝ) : ℂ)) =
          (2 * π : ℂ) * ((2 * B / A : ℝ) : ℂ) := by
        field_simp [hI]
      exact hl.symm.trans (h.trans hr_eq)
    have hmulA : (∫ x in (0 : ℝ)..2 * π,
        ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
          g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) =
        ((A / 2 : ℝ) : ℂ) * ∫ x in (0 : ℝ)..2 * π,
          (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
            g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [hmulA, hmain]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hAp.ne']
  have htop_per : ∫ x in (-π)..π,
      ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
        g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) =
      ((2 * π * B : ℝ) : ℂ) := by
    let f_per : ℝ → ℂ := fun x ↦
      ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
        g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))
    have hf_per : Function.Periodic f_per (2 * π) := by
      intro x
      dsimp [f_per]
      have he1 : Complex.exp (-((x + 2 * π : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(x : ℂ) * Complex.I) := by
        rw [show -((x + 2 * π : ℝ) : ℂ) * Complex.I =
            -(x : ℂ) * Complex.I + (-(2 * π * Complex.I)) by push_cast; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
      have he2 : Complex.exp (((x + 2 * π : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((x : ℂ) * Complex.I) := by
        rw [show ((x + 2 * π : ℝ) : ℂ) * Complex.I =
            (x : ℂ) * Complex.I + (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [he1, he2]
    have hf_int : IntervalIntegrable f_per volume 0 (2 * π) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * π)
      have hγ : Continuous fun x : ℝ ↦ (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
        fun_prop
      have hg_c : Continuous fun x : ℝ ↦ g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) := by
        rw [← continuousOn_univ]
        refine hg_diff.continuousOn.comp hγ.continuousOn fun x _ ↦ ?_
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr_lt_ep
      exact (continuous_const.mul ((Complex.continuous_exp.comp (by fun_prop)).div_const
        (r : ℂ))).mul hg_c
    have hshift := hf_per.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at hshift
    exact hshift.trans hcirc_02pi
  have htop_match : ∀ x ∈ Ioo (-π) π,
      sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I) =
        ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
          g_top ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) := by
    intro x hx
    have hw_eq : Complex.exp (Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
      rw [mul_add, Complex.exp_add, show Complex.I * ((Y : ℂ) * Complex.I) =
          ((-Y : ℝ) : ℂ) by push_cast; linear_combination Complex.I_sq * (Y : ℂ),
        ← Complex.ofReal_exp]
      change Complex.exp (Complex.I * (x : ℂ)) * (r : ℂ) =
        (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)
      rw [mul_comm (Complex.I : ℂ) (x : ℂ), mul_comm]
    have hwinv_eq : Complex.exp (-Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I)) =
        Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ) := by
      rw [neg_mul, mul_add, neg_add, Complex.exp_add, show -(Complex.I * ((Y : ℂ) * Complex.I)) =
          (Y : ℂ) by linear_combination -(Complex.I_sq * (Y : ℂ)),
        ← Complex.ofReal_exp]
      have hr_inv : (Real.exp Y : ℂ) = (r : ℂ)⁻¹ := by
        dsimp [r]; rw [Real.exp_neg, Complex.ofReal_inv, inv_inv]
      rw [hr_inv, div_eq_mul_inv, show -(Complex.I * (x : ℂ)) = -(x : ℂ) * Complex.I by ring]
    have hh3_top : sfpRectH₃ ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((-(x / 2) : ℝ) : ℂ)) *
          ((Real.exp (Y / 2) : ℂ) * (1 - (-ep_inv : ℂ) * ((r : ℂ) *
            Complex.exp ((x : ℂ) * Complex.I)))) := by
      dsimp [sfpRectH₃]
      have he1 : Complex.exp (-Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) / 2) =
          Complex.exp (Complex.I * ((-(x / 2) : ℝ) : ℂ)) * (Real.exp (Y / 2) : ℂ) := by
        rw [show -Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) / 2 =
            Complex.I * ((-(x / 2) : ℝ) : ℂ) + ((Y / 2 : ℝ) : ℂ) by
          apply Complex.ext
          · simp [div_eq_mul_inv]
          · simp [div_eq_mul_inv] ]
        rw [Complex.exp_add, ← Complex.ofReal_exp]
      have he2 : Complex.exp (Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) / 2) =
          Complex.exp (Complex.I * ((-(x / 2) : ℝ) : ℂ)) * (Real.exp (Y / 2) : ℂ) *
            ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) := by
        have hr_def : (r : ℂ) = Complex.exp ((-Y : ℝ) : ℂ) := by
          dsimp [r]; rw [← Complex.ofReal_exp]
        have heY2 : (Real.exp (Y / 2) : ℂ) = Complex.exp ((Y / 2 : ℝ) : ℂ) :=
          Complex.ofReal_exp (Y / 2)
        rw [heY2, hr_def, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        apply Complex.ext
        · simp [div_eq_mul_inv]; ring
        · simp [div_eq_mul_inv]; ring
      rw [he1, he2]; ring
    have he_re1 : 0 < (1 - (-ep_inv : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))).re := by
      have hnorm_b : ‖(-ep_inv : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))‖ < 1 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hepinv_pos.le,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have : ep_inv * r = Real.exp (-1) := by
          dsimp [ep_inv, r]; rw [← Real.exp_add]; congr 1; dsimp [Y]; ring
        rw [this, Real.exp_lt_one_iff]; norm_num
      have hre := Complex.re_le_norm
        ((-ep_inv : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)))
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hre_top : 0 < ((Real.exp (Y / 2) : ℂ) *
        (1 - (-ep_inv : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)))).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (Real.exp_pos _) he_re1
    have hcp_top : (sfpRectH₃ ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) =
        Complex.exp (Complex.I * ((-(x / 4) : ℝ) : ℂ)) *
          ((Real.exp (Y / 4) : ℂ) *
            (1 - (-ep_inv : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ)) := by
      rw [hh3_top, cpow_half_mul_exp_of_re_pos hre_top (by linarith [hx.2]) (by linarith [hx.1])]
      have hre_eY : 0 < ((Real.exp (Y / 2) : ℝ) : ℂ).re := by
        rw [Complex.ofReal_re]; exact Real.exp_pos (Y / 2)
      rw [cpow_half_mul_of_re_pos hre_eY he_re1]
      have hrtY : ((Real.exp (Y / 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.exp (Y / 4) : ℂ) := by
        have hc : (((Real.exp (Y / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) ^
            (1 / 2 : ℂ) = (Real.sqrt (Real.exp (Y / 2)) : ℂ) *
              Complex.exp (Complex.I * ((0 / 2 : ℝ) : ℂ)) :=
          cpow_half_ofReal_mul_exp' (Real.exp_pos (Y / 2))
            (by linarith [Real.pi_pos] : (-π : ℝ) < 0) Real.pi_pos.le
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_div] at hc
        rw [hc, ← Real.sqrt_sq (Real.exp_pos (Y / 4)).le, sq, ← Real.exp_add]
        congr 2; rw [show Y / 4 + Y / 4 = Y / 2 by ring]
      rw [hrtY, show (-(x / 2) / 2 : ℝ) = -(x / 4) by ring, Complex.ofReal_exp]
    have he4_cancel : Complex.exp (Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) / 4) *
        (Complex.exp (Complex.I * ((-(x / 4) : ℝ) : ℂ)) * (Real.exp (Y / 4) : ℂ)) = 1 := by
      have heY4 : (Real.exp (Y / 4) : ℂ) = Complex.exp ((Y / 4 : ℝ) : ℂ) :=
        Complex.ofReal_exp (Y / 4)
      rw [heY4, ← Complex.exp_add, ← Complex.exp_add]
      have h0 : Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) / 4 +
          (Complex.I * ((-(x / 4) : ℝ) : ℂ) + ((Y / 4 : ℝ) : ℂ)) = 0 := by
        apply Complex.ext
        · simp [div_eq_mul_inv]
        · simp [div_eq_mul_inv]
      rw [h0, Complex.exp_zero]
    dsimp [sfpRectH, g_top]
    rw [hw_eq, hwinv_eq, hcp_top]
    calc ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
          (1 - ζ₁ * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
          (1 - ζ₂ * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
          (1 - (-ep : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) / 4) *
            (Complex.exp (Complex.I * ((-(x / 4) : ℝ) : ℂ)) *
              ((Real.exp (Y / 4) : ℂ) *
                (1 - (-ep_inv : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^
                  (1 / 2 : ℂ))))
        = ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
            ((1 - ζ₁ * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
              (1 - ζ₂ * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
              (1 - (-ep : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
              (1 - (-ep_inv : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^
                (1 / 2 : ℂ)) *
            (Complex.exp (Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) / 4) *
              (Complex.exp (Complex.I * ((-(x / 4) : ℝ) : ℂ)) * (Real.exp (Y / 4) : ℂ))) := by
          ring
      _ = ((A / 2 : ℝ) : ℂ) * (Complex.exp (-(x : ℂ) * Complex.I) / (r : ℂ)) *
            ((1 - ζ₁ * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
              (1 - ζ₂ * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
              (1 - (-ep : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^ (1 / 2 : ℂ) *
              (1 - (-ep_inv : ℂ) * ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) ^
                (1 / 2 : ℂ)) := by
          rw [he4_cancel, mul_one]
  rw [← htop_per]
  exact intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos]) htop_match

/-- **Single-fold modified phase identity** (`main.tex:1050`):
in the `A > 0, B > 0` single-fold regime (`IsSingleFoldRegime A B`),
`2 * π * B = rsjAlphaIntegral A B - 2 * rsjSfpBetaImagPart A B`,
i.e., `2π B = Re I_α - 2 Im I_β` where `Im I_β = -∫₀^{y₊} √(1 - (B - A cosh y)²) dy`. -/
theorem rsjSFP_modified_phase_identity {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    2 * π * B = rsjAlphaIntegral A B - 2 * rsjSfpBetaImagPart A B := by
  obtain ⟨_, hA1B, _, _, _⟩ := sfp_posA_posB_ineqs hAp hB hS
  set τm : ℝ := rsjFoldMinus A B
  set yp : ℝ := Real.arcosh ((1 + B) / A)
  have h1BA : 1 < (1 + B) / A := (one_lt_div hAp).mpr hA1B
  have h0yp : 0 < yp := (Real.arcosh_pos_iff h1BA.le).mpr h1BA
  set ep : ℝ := Real.exp (-yp)
  set ep_inv : ℝ := Real.exp yp
  have hep_pos : 0 < ep := Real.exp_pos (-yp)
  have hep_lt : ep < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h0yp)
  have hepinv_pos : 0 < ep_inv := Real.exp_pos yp
  set ζ₁ : ℂ := Complex.exp (Complex.I * (τm : ℂ))
  set ζ₂ : ℂ := Complex.exp (-Complex.I * (τm : ℂ))
  have hnorm_ζ₁ : ‖ζ₁‖ = 1 := by dsimp [ζ₁]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm_ζ₂ : ‖ζ₂‖ = 1 := by
    dsimp [ζ₂]; rw [show -Complex.I * (τm : ℂ) = ((-τm : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set Y : ℝ := yp + 1
  have hY_gt : yp < Y := by dsimp [Y]; linarith
  have hY_pos : 0 < Y := h0yp.trans hY_gt
  have hH_rect_cont : ContinuousOn (sfpRectH A τm ep ep_inv)
      ([[(-π : ℝ), π]] ×ℂ [[(0 : ℝ), Y]]) := by
    have hf1 : ContinuousOn (fun z : ℂ ↦ (1 - ζ₁ * Complex.exp (Complex.I * z)) ^ (1 / 2 : ℂ))
        ([[(-π : ℝ), π]] ×ℂ [[(0 : ℝ), Y]]) := by
      refine continuousOn_sqrt_slitPlane_or_zero (by fun_prop) fun z hz ↦ ?_
      rw [mem_reProdIm, uIcc_of_le hY_pos.le] at hz
      exact rect_factor_slit_or_zero hnorm_ζ₁ hz.2.1
    have hf2 : ContinuousOn (fun z : ℂ ↦ (1 - ζ₂ * Complex.exp (Complex.I * z)) ^ (1 / 2 : ℂ))
        ([[(-π : ℝ), π]] ×ℂ [[(0 : ℝ), Y]]) := by
      refine continuousOn_sqrt_slitPlane_or_zero (by fun_prop) fun z hz ↦ ?_
      rw [mem_reProdIm, uIcc_of_le hY_pos.le] at hz
      exact rect_factor_slit_or_zero hnorm_ζ₂ hz.2.1
    have hf4 : ContinuousOn (fun z : ℂ ↦
        (1 - (-ep : ℂ) * Complex.exp (Complex.I * z)) ^ (1 / 2 : ℂ))
        ([[(-π : ℝ), π]] ×ℂ [[(0 : ℝ), Y]]) := by
      refine continuousOn_sqrt_slitPlane_or_zero (by fun_prop) fun z hz ↦ ?_
      rw [mem_reProdIm, uIcc_of_le hY_pos.le] at hz
      exact Or.inl (slitPlane_of_re_pos (rect_z4_re_pos hep_pos hep_lt hz.2.1))
    have hf3 : ContinuousOn (fun z : ℂ ↦ (sfpRectH₃ ep_inv z) ^ (1 / 2 : ℂ))
        ([[(-π : ℝ), π]] ×ℂ [[(0 : ℝ), Y]]) := by
      have hh3_cont : ContinuousOn (sfpRectH₃ ep_inv) ([[(-π : ℝ), π]] ×ℂ [[(0 : ℝ), Y]]) := by
        unfold sfpRectH₃; fun_prop
      refine continuousOn_sqrt_slitPlane_or_zero hh3_cont fun z hz ↦ ?_
      rw [mem_reProdIm, uIcc_of_le (by linarith [Real.pi_pos] : (-π : ℝ) ≤ π)] at hz
      exact rect_h3_slit_or_zero hepinv_pos hz.1.1 hz.1.2
    have hpre : ContinuousOn (fun z : ℂ ↦ ((A / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * z))
        ([[(-π : ℝ), π]] ×ℂ [[(0 : ℝ), Y]]) := by fun_prop
    have he4 : ContinuousOn (fun z : ℂ ↦ Complex.exp (Complex.I * z / 4))
        ([[(-π : ℝ), π]] ×ℂ [[(0 : ℝ), Y]]) := by fun_prop
    exact (((hpre.mul hf1).mul hf2).mul hf4).mul (he4.mul hf3)
  have hH_rect_diff : DifferentiableOn ℂ (sfpRectH A τm ep ep_inv)
      (Ioo (-π) π ×ℂ Ioo (0 : ℝ) Y) := by
    intro z hz
    rw [mem_reProdIm] at hz
    have hs1 := rect_factor_re_pos hnorm_ζ₁ hz.2.1
    have hs2 := rect_factor_re_pos hnorm_ζ₂ hz.2.1
    have hs4 := rect_z4_re_pos hep_pos hep_lt hz.2.1.le
    have hs3 := rect_h3_re_pos hepinv_pos hz.1.1 hz.1.2
    have hd1 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (1 - ζ₁ * Complex.exp (Complex.I * w)) ^ (1 / 2 : ℂ)) z :=
      DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) (slitPlane_of_re_pos hs1)
    have hd2 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (1 - ζ₂ * Complex.exp (Complex.I * w)) ^ (1 / 2 : ℂ)) z :=
      DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) (slitPlane_of_re_pos hs2)
    have hd4 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (1 - (-ep : ℂ) * Complex.exp (Complex.I * w)) ^ (1 / 2 : ℂ)) z :=
      DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) (slitPlane_of_re_pos hs4)
    have hh3_diff : DifferentiableAt ℂ (sfpRectH₃ ep_inv) z := by
      unfold sfpRectH₃; fun_prop
    have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ (sfpRectH₃ ep_inv w) ^ (1 / 2 : ℂ)) z :=
      DifferentiableAt.cpow hh3_diff (differentiableAt_const _) (slitPlane_of_re_pos hs3)
    have hd_pre : DifferentiableAt ℂ
        (fun w : ℂ ↦ ((A / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * w)) z := by fun_prop
    have hd_e4 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.I * w / 4)) z := by fun_prop
    exact (((((hd_pre.mul hd1).mul hd2).mul hd4).mul (hd_e4.mul hd3))).differentiableWithinAt
  have hCauchy_raw : ((∫ x in (-π)..π, sfpRectH A τm ep ep_inv (x : ℂ)) -
      (∫ x in (-π)..π, sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I)) +
      Complex.I • (∫ y in (0 : ℝ)..Y, sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y in (0 : ℝ)..Y, sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I))).re =
      0 := by
    have hc := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (sfpRectH A τm ep ep_inv) ((-π : ℝ) : ℂ) ((π : ℝ) + (Y : ℂ) * Complex.I)
      (by
        simpa [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im] using hH_rect_cont)
      (by
        have hmin1 : min (-π) π = -π := min_eq_left (by linarith [Real.pi_pos])
        have hmax1 : max (-π) π = π := max_eq_right (by linarith [Real.pi_pos])
        have hmin2 : min (0 : ℝ) Y = 0 := min_eq_left hY_pos.le
        have hmax2 : max (0 : ℝ) Y = Y := max_eq_right hY_pos.le
        simpa [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, hmin1, hmax1, hmin2, hmax2] using hH_rect_diff)
    have hc' : ((∫ x in (-π)..π, sfpRectH A τm ep ep_inv ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (-π)..π, sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (0 : ℝ)..Y, sfpRectH A τm ep ep_inv ((π : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (0 : ℝ)..Y, sfpRectH A τm ep ep_inv ((-π : ℂ) + (y : ℂ) * Complex.I))) =
        0 := by
      simpa [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im] using hc
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hc'
    rw [hc', Complex.zero_re]
  have hpi_le : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hbot_int : IntervalIntegrable (fun x : ℝ ↦ sfpRectH A τm ep ep_inv (x : ℂ))
      volume (-π) π := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hH_rect_cont.comp (Complex.continuous_ofReal.continuousOn) fun x hx ↦ ?_
    rw [mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hx, uIcc_of_le hY_pos.le ▸ ⟨le_rfl, hY_pos.le⟩⟩
  have htop_int : IntervalIntegrable
      (fun x : ℝ ↦ sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I)) volume (-π) π := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hH_rect_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun x hx ↦ ?_
    have hre : ((x : ℂ) + (Y : ℂ) * Complex.I).re = x := by simp
    have him : ((x : ℂ) + (Y : ℂ) * Complex.I).im = Y := by simp
    rw [mem_reProdIm, hre, him, uIcc_of_le hY_pos.le]
    exact ⟨hx, hY_pos.le, le_rfl⟩
  have hright_cont : ContinuousOn
      (fun y : ℝ ↦ sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)) [[(0 : ℝ), Y]] := by
    refine hH_rect_cont.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y hy ↦ ?_
    have hre : (π + (y : ℂ) * Complex.I).re = π := by simp
    have him : (π + (y : ℂ) * Complex.I).im = y := by simp
    rw [mem_reProdIm, hre, him, uIcc_of_le hpi_le]
    exact ⟨⟨hpi_le, le_rfl⟩, hy⟩
  have hleft_cont : ContinuousOn
      (fun y : ℝ ↦ sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I)) [[(0 : ℝ), Y]] := by
    refine hH_rect_cont.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y hy ↦ ?_
    have hre : ((-π : ℂ) + (y : ℂ) * Complex.I).re = -π := by simp
    have him : ((-π : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [mem_reProdIm, hre, him, uIcc_of_le hpi_le]
    exact ⟨⟨le_rfl, hpi_le⟩, hy⟩
  have hright_int : IntervalIntegrable
      (fun y : ℝ ↦ sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)) volume 0 Y :=
    hright_cont.intervalIntegrable
  have hleft_int : IntervalIntegrable
      (fun y : ℝ ↦ sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I)) volume 0 Y :=
    hleft_cont.intervalIntegrable
  have hre_split :
      (∫ x in (-π)..π, (sfpRectH A τm ep ep_inv (x : ℂ)).re) -
        (∫ x in (-π)..π, (sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I)).re) +
        (∫ y in (0 : ℝ)..Y, (Complex.I * sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)).re -
          (Complex.I * sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I)).re) = 0 := by
    have hb := Complex.reCLM.intervalIntegral_comp_comm hbot_int
    have ht := Complex.reCLM.intervalIntegral_comp_comm htop_int
    have hr := Complex.reCLM.intervalIntegral_comp_comm (hright_int.const_mul Complex.I)
    have hl := Complex.reCLM.intervalIntegral_comp_comm (hleft_int.const_mul Complex.I)
    have hrm : Complex.I • (∫ y in (0 : ℝ)..Y, sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)) =
        ∫ y in (0 : ℝ)..Y, Complex.I * sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I) := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have hlm : Complex.I • (∫ y in (0 : ℝ)..Y, sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I)) =
        ∫ y in (0 : ℝ)..Y, Complex.I * sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I) := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have hr_re : IntervalIntegrable
        (fun y : ℝ ↦ (Complex.I * sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I)).re)
        volume 0 Y :=
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul hright_cont)).intervalIntegrable
    have hl_re : IntervalIntegrable
        (fun y : ℝ ↦ (Complex.I * sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I)).re)
        volume 0 Y :=
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul hleft_cont)).intervalIntegrable
    have hsub := intervalIntegral.integral_sub hr_re hl_re
    rw [hrm, hlm] at hCauchy_raw
    simp only [Complex.sub_re, Complex.add_re] at hCauchy_raw
    change (∫ x in (-π)..π, Complex.reCLM (sfpRectH A τm ep ep_inv (x : ℂ))) = _ at hb
    change (∫ x in (-π)..π,
      Complex.reCLM (sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I))) = _ at ht
    change (∫ y in (0 : ℝ)..Y,
      Complex.reCLM (Complex.I * sfpRectH A τm ep ep_inv (π + (y : ℂ) * Complex.I))) = _ at hr
    change (∫ y in (0 : ℝ)..Y,
      Complex.reCLM (Complex.I * sfpRectH A τm ep ep_inv (-π + (y : ℂ) * Complex.I))) = _ at hl
    simp only [Complex.reCLM_apply] at hb ht hr hl
    rw [hb, ht, hsub, hr, hl]
    linarith [hCauchy_raw]
  have hbot_eq := sfpRectH_bottom_eq hAp hB hS
  have hvert_eq := sfpRectH_vertical_eq hAp hB hS hY_gt
  have htop_c := sfpRectH_top_eq hAp hB hS
  have htop_eq : ∫ x in (-π)..π, (sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I)).re =
      2 * π * B := by
    have ht := Complex.reCLM.intervalIntegral_comp_comm htop_int
    change (∫ x in (-π)..π, (sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I)).re) =
      (∫ x in (-π)..π, sfpRectH A τm ep ep_inv ((x : ℂ) + (Y : ℂ) * Complex.I)).re at ht
    rw [ht, htop_c, Complex.ofReal_re]
  rw [hbot_eq, htop_eq, hvert_eq] at hre_split
  linarith

end Papers.arxiv_2608_00579

end
