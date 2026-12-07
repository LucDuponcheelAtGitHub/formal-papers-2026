module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02743.AdS3Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# AdS₃ Multiverse Instantons and Virasoro Descendant Washout

Formalization of Section 5.3 of `arXiv:2608.02743v2`
(`erratic_draft_revised.tex`):

* Analytic continuation of the sub-regime `(i)` fixed-spin primary density of states to
  `2 E_R = -c u²` (`√E_R = i √(c / 2) u`), exhibiting infinitely many real zeros with first
  positive zero `u_s = π / b₂ = 1 / (2 √3)`.
* Exact closed-form evaluation of the would-be multiverse instanton integral
  `λ(E_s) = 4π i c ∫_0^{u_s} u ρ_J(-u²) du` and instanton action `I_MI = -Re λ(E_s)`, together
  with the large-`c` asymptotic at order `c^(-3/2)` and infinite sign oscillation as `c → ∞`.
* Washing out of zeros of the primary density of states by Virasoro descendants via integer
  partition convolution (`cft2FullDOSConv_ge_primary_and_washout`).

## Source correspondence

* `erratic_draft_revised.tex`: Sec. 5.3.
* Reference version: `arXiv:2608.02743v2`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_02743

open Filter MeasureTheory Set
open scoped Topology Real

/-! ### Section 5.3: AdS₃ Multiverse Instantons -/

section MultiverseInstantons

/-- Frequency constant `a = π / √3` in the analytically continued sub-regime `(i)` density. -/
noncomputable def ads3InstA : ℝ := Real.pi / Real.sqrt 3
theorem ads3InstA_def : ads3InstA = Real.pi / Real.sqrt 3 := by rfl

/-- Phase shift constant `b₁ = (13 / 6) π √3` in the analytically continued density. -/
noncomputable def ads3InstB1 : ℝ := (13 / 6) * Real.pi * Real.sqrt 3
theorem ads3InstB1_def : ads3InstB1 = (13 / 6) * Real.pi * Real.sqrt 3 := by rfl

/-- Oscillation constant `b₂ = 2π √3` determining the zeros of the continued density. -/
noncomputable def ads3InstB2 : ℝ := 2 * Real.pi * Real.sqrt 3
theorem ads3InstB2_def : ads3InstB2 = 2 * Real.pi * Real.sqrt 3 := by rfl

/-- First positive real zero `u_s = 1 / (2 √3)` of the analytically continued density. -/
noncomputable def ads3FirstZero : ℝ := 1 / (2 * Real.sqrt 3)
theorem ads3FirstZero_def : ads3FirstZero = 1 / (2 * Real.sqrt 3) := by rfl

/-- Complexification of the sub-regime `(i)` fixed-spin primary density as a function of
`s = √E_R`. -/
noncomputable def ads3RhoSubIComplex (M₁ c : ℝ) (s : ℂ) : ℂ :=
  (M₁ : ℂ) * Complex.exp (-(13 / 24 : ℂ) * (4 * Real.pi * Real.sqrt (6 / c) : ℝ) * s) *
    Complex.sinh ((2 * Real.pi * Real.sqrt (6 / c) : ℝ) * s) *
    Complex.exp ((2 * Real.pi * Real.sqrt (c / 6) : ℝ) * s) / s
theorem ads3RhoSubIComplex_def (M₁ c : ℝ) : ads3RhoSubIComplex M₁ c = fun s ↦
    (M₁ : ℂ) * Complex.exp (-(13 / 24 : ℂ) * (4 * Real.pi * Real.sqrt (6 / c) : ℝ) * s) *
      Complex.sinh ((2 * Real.pi * Real.sqrt (6 / c) : ℝ) * s) *
      Complex.exp ((2 * Real.pi * Real.sqrt (c / 6) : ℝ) * s) / s := by rfl
@[simp] theorem ads3RhoSubIComplex_apply (M₁ c : ℝ) (s : ℂ) : ads3RhoSubIComplex M₁ c s =
    (M₁ : ℂ) * Complex.exp (-(13 / 24 : ℂ) * (4 * Real.pi * Real.sqrt (6 / c) : ℝ) * s) *
      Complex.sinh ((2 * Real.pi * Real.sqrt (6 / c) : ℝ) * s) *
      Complex.exp ((2 * Real.pi * Real.sqrt (c / 6) : ℝ) * s) / s := by rfl

/-- Analytically continued sub-regime `(i)` density of states along `2 E_R = -c u²`
(`√E_R = i √(c / 2) u`):
`ρ_J(-u²) = M₁ √(2 / c) exp(-i b₁ u) (sin(b₂ u) / u) exp(i c a u)`. -/
noncomputable def ads3RhoSubICont (M₁ c u : ℝ) : ℂ :=
  (M₁ : ℂ) * (Real.sqrt (2 / c) : ℂ) *
    Complex.exp (-Complex.I * ((ads3InstB1 * u : ℝ) : ℂ)) *
    ((Real.sin (ads3InstB2 * u) / u : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((c * ads3InstA * u : ℝ) : ℂ))
theorem ads3RhoSubICont_def (M₁ c : ℝ) : ads3RhoSubICont M₁ c = fun u ↦
    (M₁ : ℂ) * (Real.sqrt (2 / c) : ℂ) *
      Complex.exp (-Complex.I * ((ads3InstB1 * u : ℝ) : ℂ)) *
      ((Real.sin (ads3InstB2 * u) / u : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * ads3InstA * u : ℝ) : ℂ)) := by rfl
@[simp] theorem ads3RhoSubICont_apply (M₁ c u : ℝ) : ads3RhoSubICont M₁ c u =
    (M₁ : ℂ) * (Real.sqrt (2 / c) : ℂ) *
      Complex.exp (-Complex.I * ((ads3InstB1 * u : ℝ) : ℂ)) *
      ((Real.sin (ads3InstB2 * u) / u : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * ads3InstA * u : ℝ) : ℂ)) := by rfl

/-- Exact analytic continuation identity along `√E_R = i √(c / 2) u` for `c > 0` and `u > 0`. -/
theorem ads3RhoSubIComplex_continuation {M₁ c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ads3RhoSubIComplex M₁ c (Complex.I * (Real.sqrt (c / 2) : ℂ) * (u : ℂ)) =
      ads3RhoSubICont M₁ c u := by
  simp only [ads3RhoSubIComplex_apply, ads3RhoSubICont_apply]
  have hsq6c : (Real.sqrt (6 / c) : ℂ) * (Real.sqrt (c / 2) : ℂ) = (Real.sqrt 3 : ℂ) := by
    exact_mod_cast (by rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc.ne']; ring :
      Real.sqrt (6 / c) * Real.sqrt (c / 2) = Real.sqrt 3)
  have hsqc6 : (Real.sqrt (c / 6) : ℂ) * (Real.sqrt (c / 2) : ℂ) =
      (c : ℂ) / (2 * (Real.sqrt 3 : ℂ)) := by
    exact_mod_cast (by
      rw [← Real.sqrt_mul (by positivity), show c / 6 * (c / 2) = (c / (2 * Real.sqrt 3)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring,
        Real.sqrt_sq (by positivity)] : Real.sqrt (c / 6) * Real.sqrt (c / 2) = c / (2 * √3))
  have he1 : -(13 / 24 : ℂ) * ((4 * Real.pi * Real.sqrt (6 / c) : ℝ) : ℂ) *
        (Complex.I * (Real.sqrt (c / 2) : ℂ) * (u : ℂ)) =
      -Complex.I * ((ads3InstB1 * u : ℝ) : ℂ) := by
    rw [ads3InstB1_def]; push_cast
    linear_combination -(13 / 6 : ℂ) * (Real.pi : ℂ) * Complex.I * (u : ℂ) * hsq6c
  have he2 : ((2 * Real.pi * Real.sqrt (6 / c) : ℝ) : ℂ) *
        (Complex.I * (Real.sqrt (c / 2) : ℂ) * (u : ℂ)) =
      ((ads3InstB2 * u : ℝ) : ℂ) * Complex.I := by
    rw [ads3InstB2_def]; push_cast
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * hsq6c
  have he3 : ((2 * Real.pi * Real.sqrt (c / 6) : ℝ) : ℂ) *
        (Complex.I * (Real.sqrt (c / 2) : ℂ) * (u : ℂ)) =
      Complex.I * ((c * ads3InstA * u : ℝ) : ℂ) := by
    rw [ads3InstA_def]; push_cast
    have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [show 2 * (Real.pi : ℂ) * (Real.sqrt (c / 6) : ℂ) *
          (Complex.I * (Real.sqrt (c / 2) : ℂ) * (u : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) *
          ((Real.sqrt (c / 6) : ℂ) * (Real.sqrt (c / 2) : ℂ)) by ring, hsqc6]
    field_simp [h3]
  rw [he1, he2, he3, Complex.sinh_mul_I, ← Complex.ofReal_sin, Complex.ofReal_div,
    ← show (Real.sqrt (c / 2))⁻¹ = Real.sqrt (2 / c) by rw [← Real.sqrt_inv, inv_div],
    Complex.ofReal_inv]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr (by positivity : √(c / 2) ≠ 0),
    Complex.ofReal_ne_zero.mpr hu.ne']

/-- The first positive zero satisfies `u_s = π / b₂ = 1 / (2 √3)`, the continued density
vanishes at `u_s`, and it is nonzero on `(0, u_s)` whenever `M₁ ≠ 0` and `c > 0`. -/
theorem ads3RhoSubICont_firstZero_properties {M₁ c : ℝ} (hM : M₁ ≠ 0) (hc : 0 < c) :
    ads3FirstZero = Real.pi / ads3InstB2 ∧ ads3RhoSubICont M₁ c ads3FirstZero = 0 ∧
      ∀ u ∈ Ioo (0 : ℝ) ads3FirstZero, ads3RhoSubICont M₁ c u ≠ 0 := by
  have hus : ads3FirstZero = Real.pi / ads3InstB2 := by
    rw [ads3FirstZero_def, ads3InstB2_def]; field_simp [Real.pi_ne_zero]
  refine ⟨hus, ?_, ?_⟩
  · rw [ads3RhoSubICont_apply, hus, mul_div_cancel₀ _ (by rw [ads3InstB2_def]; positivity),
      Real.sin_pi]; simp
  · intro u hu; rw [ads3RhoSubICont_apply]
    have hb2_pos : 0 < ads3InstB2 := by rw [ads3InstB2_def]; positivity
    have harg_lt : ads3InstB2 * u < Real.pi := by
      simpa [hus, mul_div_cancel₀ _ hb2_pos.ne'] using mul_lt_mul_of_pos_left hu.2 hb2_pos
    have hdiv_ne : Real.sin (ads3InstB2 * u) / u ≠ 0 :=
      div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (mul_pos hb2_pos hu.1) harg_lt).ne' hu.1.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hM)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))))
      (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr hdiv_ne)) (Complex.exp_ne_zero _)

/-- Would-be multiverse instanton integral
`λ(E_s) = 4π i c ∫_0^{u_s} u ρ_J(-u²) du`. -/
noncomputable def ads3LambdaIntegral (M₁ c : ℝ) : ℂ :=
  4 * Real.pi * Complex.I * (c : ℂ) *
    ∫ u in (0 : ℝ)..ads3FirstZero, (u : ℂ) * ads3RhoSubICont M₁ c u
theorem ads3LambdaIntegral_def (M₁ c : ℝ) : ads3LambdaIntegral M₁ c = 4 * Real.pi * Complex.I *
    (c : ℂ) * ∫ u in (0 : ℝ)..ads3FirstZero, (u : ℂ) * ads3RhoSubICont M₁ c u := by rfl
@[simp] theorem ads3LambdaIntegral_apply (M₁ c : ℝ) : ads3LambdaIntegral M₁ c =
    4 * Real.pi * Complex.I * (c : ℂ) *
      ∫ u in (0 : ℝ)..ads3FirstZero, (u : ℂ) * ads3RhoSubICont M₁ c u := by rfl

/-- Would-be multiverse instanton action `I_MI = -Re λ(E_s)`. -/
noncomputable def ads3InstantonAction (M₁ c : ℝ) : ℝ := -(ads3LambdaIntegral M₁ c).re
theorem ads3InstantonAction_def (M₁ c : ℝ) :
    ads3InstantonAction M₁ c = -(ads3LambdaIntegral M₁ c).re := by rfl
@[simp] theorem ads3InstantonAction_apply (M₁ c : ℝ) :
    ads3InstantonAction M₁ c = -(ads3LambdaIntegral M₁ c).re := by rfl

private lemma ads3_res_pos {c : ℝ} (hc : 13 < c) :
    0 < (c * ads3InstA - ads3InstB1) ^ 2 - ads3InstB2 ^ 2 := by
  have hb2_pos : 0 < ads3InstB2 := by rw [ads3InstB2_def]; positivity
  have hlt : ads3InstB2 < c * ads3InstA - ads3InstB1 := by
    rw [ads3InstA_def, ads3InstB1_def, ads3InstB2_def]
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : (c * (Real.pi / Real.sqrt 3) - 13 / 6 * Real.pi * Real.sqrt 3 -
        2 * Real.pi * Real.sqrt 3) * Real.sqrt 3 = Real.pi * (c - 25 / 2) := by
      field_simp [hsq3.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    nlinarith [mul_pos Real.pi_pos (by linarith : 0 < c - 25 / 2)]
  nlinarith

private lemma integral_exp_I_mul_sin {ω b : ℝ} (hb : 0 < b) (hω : ω ^ 2 ≠ b ^ 2) :
    ∫ u in (0 : ℝ)..(Real.pi / b),
        Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) * (Real.sin (b * u) : ℂ) =
      -(b : ℂ) * (1 + Complex.exp (Complex.I * ((ω * (Real.pi / b) : ℝ) : ℂ))) /
        ((ω ^ 2 - b ^ 2 : ℝ) : ℂ) := by
  have hden_ne : ((b ^ 2 - ω ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hω.symm)
  let F : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) *
    (Complex.I * (ω : ℂ) * (Real.sin (b * u) : ℂ) - (b : ℂ) * (Real.cos (b * u) : ℂ)) /
    ((b ^ 2 - ω ^ 2 : ℝ) : ℂ)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) (Real.pi / b),
      HasDerivAt F (Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) * (Real.sin (b * u) : ℂ)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((ω * t : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) u := by
      simpa using ((by simpa [mul_comm] using ((hasDerivAt_id u).const_mul ω).ofReal_comp :
        HasDerivAt (fun t : ℝ ↦ ((ω * t : ℝ) : ℂ)) (ω : ℂ) u)).const_mul Complex.I
    have hlin : HasDerivAt (fun t : ℝ ↦ b * t) b u := by simpa using (hasDerivAt_id u).const_mul b
    convert (h1.cexp.mul (((hlin.sin.ofReal_comp).const_mul (Complex.I * (ω : ℂ))).sub
      ((hlin.cos.ofReal_comp).const_mul (b : ℂ)))).div_const ((b ^ 2 - ω ^ 2 : ℝ) : ℂ) using 1
    rw [eq_div_iff hden_ne]; simp only [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination -(Complex.exp (Complex.I * ((ω : ℂ) * (u : ℂ))) *
      (Real.sin (b * u) : ℂ) * (ω : ℂ) ^ 2) * Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) *
      (Real.sin (b * u) : ℂ)).intervalIntegrable 0 (Real.pi / b))]
  dsimp only [F]; simp only [mul_div_cancel₀ _ hb.ne', mul_zero, Complex.ofReal_zero, Real.sin_pi,
    Real.cos_pi, Real.sin_zero, Real.cos_zero, Complex.exp_zero]; push_cast
  have hne2 : (ω : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hω
  rw [show (b : ℂ) ^ 2 - (ω : ℂ) ^ 2 = -((ω : ℂ) ^ 2 - (b : ℂ) ^ 2) by ring]
  field_simp [hne2]; ring

/-- Exact closed-form evaluation of the multiverse instanton integral `λ(E_s)` for all `c > 0`
away from the resonance `(c a - b₁)² = b₂²` (in particular for all `c > 13`). -/
theorem ads3LambdaIntegral_eq_exact {M₁ c : ℝ} (hc : 0 < c)
    (hres : (c * ads3InstA - ads3InstB1) ^ 2 ≠ ads3InstB2 ^ 2) :
    ads3LambdaIntegral M₁ c =
      -Complex.I *
        ((Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) *
          ((c * ads3InstA) ^ 2 / ((c * ads3InstA - ads3InstB1) ^ 2 - ads3InstB2 ^ 2)) : ℝ) : ℂ) *
        (1 - Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi * c / 6 : ℝ) : ℂ))) := by
  rw [ads3LambdaIntegral_def]
  have hpt : ∀ u : ℝ, (u : ℂ) * ads3RhoSubICont M₁ c u = ((M₁ * Real.sqrt (2 / c) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (((c * ads3InstA - ads3InstB1) * u : ℝ) : ℂ)) *
        (Real.sin (ads3InstB2 * u) : ℂ)) := fun u ↦ by
    rw [ads3RhoSubICont_apply]
    by_cases hu : u = 0
    · simp [hu]
    · have hsin : (u : ℂ) * ((Real.sin (ads3InstB2 * u) / u : ℝ) : ℂ) =
          (Real.sin (ads3InstB2 * u) : ℂ) := by
        rw [Complex.ofReal_div]; field_simp [Complex.ofReal_ne_zero.mpr hu]
      have hexp : Complex.exp (-Complex.I * ((ads3InstB1 * u : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((c * ads3InstA * u : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((c * ads3InstA - ads3InstB1) * u : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [show (u : ℂ) * ((M₁ : ℂ) * (Real.sqrt (2 / c) : ℂ) *
            Complex.exp (-Complex.I * ((ads3InstB1 * u : ℝ) : ℂ)) *
            ((Real.sin (ads3InstB2 * u) / u : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((c * ads3InstA * u : ℝ) : ℂ))) =
          (M₁ : ℂ) * (Real.sqrt (2 / c) : ℂ) *
            (Complex.exp (-Complex.I * ((ads3InstB1 * u : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((c * ads3InstA * u : ℝ) : ℂ))) *
            ((u : ℂ) * ((Real.sin (ads3InstB2 * u) / u : ℝ) : ℂ)) by ring,
        hexp, hsin]; push_cast; ring
  have hb2_pos : 0 < ads3InstB2 := by rw [ads3InstB2_def]; positivity
  have hus : ads3FirstZero = Real.pi / ads3InstB2 := by
    rw [ads3FirstZero_def, ads3InstB2_def]; field_simp [Real.pi_ne_zero]
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  rw [hus, integral_exp_I_mul_sin hb2_pos hres]
  have hphase : Complex.exp (Complex.I *
        (((c * ads3InstA - ads3InstB1) * (Real.pi / ads3InstB2) : ℝ) : ℂ)) =
      -(Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi * c / 6 : ℝ) : ℂ))) := by
    have harg : (c * ads3InstA - ads3InstB1) * (Real.pi / ads3InstB2) =
        (Real.pi * c / 6 - Real.pi / 12) - Real.pi := by
      rw [ads3InstA_def, ads3InstB1_def, ads3InstB2_def]
      field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [harg, ← Complex.exp_add, show Complex.I * (((Real.pi * c / 6 - Real.pi / 12) - Real.pi :
          ℝ) : ℂ) = (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ) +
        Complex.I * ((Real.pi * c / 6 : ℝ) : ℂ)) + -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have hpref : ((4 * Real.pi * c * (M₁ * Real.sqrt (2 / c)) * ads3InstB2 : ℝ) : ℂ) =
      ((Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) * (c * ads3InstA) ^ 2 : ℝ) : ℂ) := by
    congr 1; rw [ads3InstA_def, ads3InstB2_def,
      show (12 / c) ^ ((3 : ℝ) / 2) = (12 / c) * Real.sqrt (12 / c) by
        rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by positivity),
          Real.rpow_one, ← Real.sqrt_eq_rpow],
      show Real.sqrt (12 / c) = Real.sqrt 6 * Real.sqrt (2 / c) by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]; congr 1; ring,
      mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [show Real.sqrt 2 * M₁ * (12 / c * (Real.sqrt 6 * Real.sqrt (2 / c))) *
        (c ^ 2 * (Real.pi ^ 2 / 3)) =
        4 * Real.pi ^ 2 * c * M₁ * Real.sqrt (2 / c) * (Real.sqrt 2 * Real.sqrt 6) by
      field_simp [hc.ne']; ring, h26]; ring
  rw [hphase]; push_cast at hpref ⊢
  linear_combination (-Complex.I *
      (1 - Complex.exp (-Complex.I * ((Real.pi : ℂ) / 12)) *
        Complex.exp (Complex.I * ((Real.pi : ℂ) * (c : ℂ) / 6))) /
      (((c : ℂ) * (ads3InstA : ℂ) - (ads3InstB1 : ℂ)) ^ 2 - (ads3InstB2 : ℂ) ^ 2)) * hpref

/-- Exact closed-form formula for the would-be multiverse instanton action `I_MI = -Re λ(E_s)`
for all `c > 0` away from the resonance `(c a - b₁)² = b₂²`. -/
theorem ads3InstantonAction_eq_exact {M₁ c : ℝ} (hc : 0 < c)
    (hres : (c * ads3InstA - ads3InstB1) ^ 2 ≠ ads3InstB2 ^ 2) :
    ads3InstantonAction M₁ c = Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) *
        ((c * ads3InstA) ^ 2 / ((c * ads3InstA - ads3InstB1) ^ 2 - ads3InstB2 ^ 2)) *
        Real.sin (Real.pi * (c - 1 / 2) / 6) := by
  rw [ads3InstantonAction_def, ads3LambdaIntegral_eq_exact hc hres]
  rw [show Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi * c / 6 : ℝ) : ℂ)) =
      Complex.exp (((Real.pi * (c - 1 / 2) / 6 : ℝ) : ℂ) * Complex.I) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma tendsto_resonance_factor_one : Tendsto (fun c : ℝ ↦
      (c * ads3InstA) ^ 2 / ((c * ads3InstA - ads3InstB1) ^ 2 - ads3InstB2 ^ 2)) atTop (𝓝 1) := by
  have ha_pos : 0 < ads3InstA := by rw [ads3InstA_def]; positivity
  have hdiv : ∀ k : ℝ, Tendsto (fun c : ℝ ↦ k / (c * ads3InstA)) atTop (𝓝 0) := fun k ↦
    (tendsto_const_nhds (x := k)).div_atTop (Tendsto.atTop_mul_const ha_pos tendsto_id)
  have hden : Tendsto (fun c : ℝ ↦
      (1 - ads3InstB1 / (c * ads3InstA)) ^ 2 - (ads3InstB2 / (c * ads3InstA)) ^ 2) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv ads3InstB1)).pow 2).sub
      ((hdiv ads3InstB2).pow 2)
  have hinv : Tendsto (fun c : ℝ ↦
      ((1 - ads3InstB1 / (c * ads3InstA)) ^ 2 - (ads3InstB2 / (c * ads3InstA)) ^ 2)⁻¹)
      atTop (𝓝 1) := by simpa using hden.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  field_simp [(mul_pos hc ha_pos).ne']

/-- Large-`c` asymptotic of the would-be multiverse instanton integral `λ(E_s)` and action
`I_MI = -Re λ(E_s)` at order `c^(-3/2)`. -/
theorem ads3InstantonAction_large_c_tendsto (M₁ : ℝ) :
    Tendsto (fun c : ℝ ↦
        (ads3LambdaIntegral M₁ c -
          (-Complex.I * ((Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            (1 - Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi * c / 6 : ℝ) : ℂ))))) *
          ((c ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
        atTop (𝓝 0) ∧
      Tendsto (fun c : ℝ ↦
        (ads3InstantonAction M₁ c -
          Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) *
            Real.sin (Real.pi * (c - 1 / 2) / 6)) * c ^ ((3 : ℝ) / 2))
        atTop (𝓝 0) := by
  have hrsub : Tendsto (fun c : ℝ ↦
      |(c * ads3InstA) ^ 2 / ((c * ads3InstA - ads3InstB1) ^ 2 - ads3InstB2 ^ 2) - 1|)
      atTop (𝓝 0) := by
    simpa using (tendsto_resonance_factor_one.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
  have h12 : ∀ c : ℝ, 0 < c → (12 / c) ^ ((3 : ℝ) / 2) * c ^ ((3 : ℝ) / 2) =
      (12 : ℝ) ^ ((3 : ℝ) / 2) := fun c hc ↦ by
    rw [Real.div_rpow (by norm_num) hc.le]; field_simp [(Real.rpow_pos_of_pos hc _).ne']
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa only [mul_zero] using hrsub.const_mul
        (|Real.sqrt 2 * M₁ * (12 : ℝ) ^ ((3 : ℝ) / 2)| * 2))
    filter_upwards [eventually_gt_atTop (13 : ℝ)] with c hc
    have hc0 : 0 < c := by linarith
    rw [ads3LambdaIntegral_eq_exact hc0 (sub_ne_zero.mp (ads3_res_pos hc).ne')]
    set R : ℝ := (c * ads3InstA) ^ 2 / ((c * ads3InstA - ads3InstB1) ^ 2 - ads3InstB2 ^ 2)
    set Z : ℂ := 1 - Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi * c / 6 : ℝ) : ℂ))
    have h12c : (((12 / c) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((c ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
        (((12 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by exact_mod_cast h12 c hc0
    have hfact : (-Complex.I * ((Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) * R : ℝ) : ℂ) * Z -
          -Complex.I * ((Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * Z) *
          ((c ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
        -Complex.I * ((Real.sqrt 2 * M₁ * (12 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          ((R - 1 : ℝ) : ℂ) * Z := by
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination (-Complex.I * (Real.sqrt 2 : ℂ) * (M₁ : ℂ) * ((R : ℂ) - 1) * Z) * h12c
    have hZ : ‖Z‖ ≤ 2 := by
      have h1 : ‖Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ))‖ = 1 := by
        rw [show -Complex.I * ((Real.pi / 12 : ℝ) : ℂ) =
          ((-(Real.pi / 12) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (Complex.I * ((Real.pi * c / 6 : ℝ) : ℂ))‖ = 1 := by
        rw [show Complex.I * ((Real.pi * c / 6 : ℝ) : ℂ) =
          ((Real.pi * c / 6 : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_mul, h1, h2]; norm_num)
    rw [hfact, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hZ (by positivity :
      0 ≤ |Real.sqrt 2 * M₁ * (12 : ℝ) ^ ((3 : ℝ) / 2)| * |R - 1|)]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa only [mul_zero] using hrsub.const_mul |Real.sqrt 2 * M₁ * (12 : ℝ) ^ ((3 : ℝ) / 2)|)
    filter_upwards [eventually_gt_atTop (13 : ℝ)] with c hc
    have hc0 : 0 < c := by linarith
    rw [ads3InstantonAction_eq_exact hc0 (sub_ne_zero.mp (ads3_res_pos hc).ne'), Real.norm_eq_abs]
    set R : ℝ := (c * ads3InstA) ^ 2 / ((c * ads3InstA - ads3InstB1) ^ 2 - ads3InstB2 ^ 2)
    rw [show (Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) * R *
          Real.sin (Real.pi * (c - 1 / 2) / 6) - Real.sqrt 2 * M₁ * (12 / c) ^ ((3 : ℝ) / 2) *
          Real.sin (Real.pi * (c - 1 / 2) / 6)) * c ^ ((3 : ℝ) / 2) =
        (Real.sqrt 2 * M₁ * (12 : ℝ) ^ ((3 : ℝ) / 2)) * (R - 1) *
          Real.sin (Real.pi * (c - 1 / 2) / 6) by
      linear_combination (Real.sqrt 2 * M₁ * (R - 1) * Real.sin (Real.pi * (c - 1 / 2) / 6)) *
        h12 c hc0, abs_mul, abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity :
      0 ≤ |Real.sqrt 2 * M₁ * (12 : ℝ) ^ ((3 : ℝ) / 2)| * |R - 1|)

/-- For every `M₁ > 0`, the exact would-be multiverse instanton action `I_MI(c)` changes sign
infinitely often as `c → ∞`. -/
theorem ads3InstantonAction_sign_oscillation {M₁ : ℝ} (hM : 0 < M₁) (C : ℝ) :
    (∃ c₁ > C, 0 < ads3InstantonAction M₁ c₁) ∧
      (∃ c₂ > C, ads3InstantonAction M₁ c₂ < 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 13)
  have hha : 0 < ads3InstA := by rw [ads3InstA_def]; positivity
  refine ⟨⟨12 * (N : ℝ) + 7 / 2, by linarith [le_max_left C 13], ?_⟩,
    ⟨12 * (N : ℝ) + 19 / 2, by linarith [le_max_left C 13], ?_⟩⟩
  · set c₁ : ℝ := 12 * (N : ℝ) + 7 / 2
    have hc13 : 13 < c₁ := by dsimp [c₁]; linarith [le_max_right C 13]
    have hden := ads3_res_pos hc13
    rw [ads3InstantonAction_eq_exact (by linarith) (sub_ne_zero.mp hden.ne'),
      show Real.pi * (c₁ - 1 / 2) / 6 = Real.pi / 2 + (N : ℕ) * (2 * Real.pi) by
        dsimp [c₁]; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
    have : 0 < (12 / c₁) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  · set c₂ : ℝ := 12 * (N : ℝ) + 19 / 2
    have hc13 : 13 < c₂ := by dsimp [c₂]; linarith [le_max_right C 13]
    have hden := ads3_res_pos hc13
    rw [ads3InstantonAction_eq_exact (by linarith) (sub_ne_zero.mp hden.ne'),
      show Real.pi * (c₂ - 1 / 2) / 6 = (Real.pi / 2 + Real.pi) + (N : ℕ) * (2 * Real.pi) by
        dsimp [c₂]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg_one]
    have : 0 < (12 / c₂) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    linarith [show 0 < Real.sqrt 2 * M₁ * (12 / c₂) ^ ((3 : ℝ) / 2) *
      ((c₂ * ads3InstA) ^ 2 / ((c₂ * ads3InstA - ads3InstB1) ^ 2 - ads3InstB2 ^ 2)) by positivity]

end MultiverseInstantons

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness for Section 5.3 on `(M₁ = 1, c = 30, u = 1 / 4)` jointly
exercising analytic continuation, first real zero and positivity on `(0, u_s)`, infinite sign
oscillation of `I_MI(c)` for `c > 25`, and Virasoro descendant
washout of an exact `sin(b₂ h)` primary zero via `cft2FullDOSConv_ge_primary_and_washout`. -/
theorem ads3Instantons_nonvacuous :
    ads3RhoSubIComplex 1 30 (Complex.I * (Real.sqrt (30 / 2) : ℂ) * ((1 / 4 : ℝ) : ℂ)) =
        ads3RhoSubICont 1 30 (1 / 4) ∧
      ads3RhoSubICont 1 30 ads3FirstZero = 0 ∧
      ads3RhoSubICont 1 30 (1 / 4) ≠ 0 ∧
      (∃ c₁ > (25 : ℝ), 0 < ads3InstantonAction 1 c₁) ∧
      (∃ c₂ > (25 : ℝ), ads3InstantonAction 1 c₂ < 0) ∧
      ((fun x y : ℝ ↦ if 0 ≤ x ∧ 0 ≤ y then Real.sin (ads3InstB2 * x) ^ 2 else 0)
          (4 * ads3FirstZero) 0 = 0 ∧
        0 < cft2FullDOSConv
          (fun x y : ℝ ↦ if 0 ≤ x ∧ 0 ≤ y then Real.sin (ads3InstB2 * x) ^ 2 else 0)
          (4 * ads3FirstZero) 0) := by
  have hfz := ads3RhoSubICont_firstZero_properties (M₁ := 1) (c := 30) one_ne_zero (by norm_num)
  have hosc := ads3InstantonAction_sign_oscillation (M₁ := 1) zero_lt_one 25
  have hsq3_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu_lt : (1 / 4 : ℝ) < ads3FirstZero := by
    rw [ads3FirstZero_def]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let ρ_toy : ℝ → ℝ → ℝ := fun x y ↦
    if 0 ≤ x ∧ 0 ≤ y then Real.sin (ads3InstB2 * x) ^ 2 else 0
  have hsupp : ∀ x y, x < 0 ∨ y < 0 → ρ_toy x y = 0 := by
    rintro x y (hx | hy)
    · simp [ρ_toy, not_le.mpr hx]
    · simp [ρ_toy, not_le.mpr hy]
  have hnn : ∀ x y, 0 ≤ ρ_toy x y := fun x y ↦ by
    dsimp [ρ_toy]; split_ifs <;> positivity
  have h4z : ads3InstB2 * (4 * ads3FirstZero) = (4 : ℕ) * Real.pi := by
    rw [ads3InstB2_def, ads3FirstZero_def]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hzero : ρ_toy (4 * ads3FirstZero) 0 = 0 := by
    have h4nn : 0 ≤ 4 * ads3FirstZero := by rw [ads3FirstZero_def]; positivity
    simp only [ρ_toy, h4nn, le_refl, and_self, ↓reduceIte]
    rw [h4z, Real.sin_nat_mul_pi]; norm_num
  have hwash : 0 < cft2FullDOSConv ρ_toy (4 * ads3FirstZero) 0 := by
    refine (cft2FullDOSConv_ge_primary_and_washout hsupp hnn (4 * ads3FirstZero) 0).2 ⟨1, 0, ?_⟩
    have hx_pos : 0 < 4 * ads3FirstZero - 1 := by
      rw [ads3FirstZero_def, show 4 * (1 / (2 * Real.sqrt 3)) - 1 =
        (2 - Real.sqrt 3) / Real.sqrt 3 by
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring]
      exact div_pos (by linarith) (by positivity)
    have harg_eq : ads3InstB2 * (4 * ads3FirstZero - (1 : ℕ)) =
        4 * Real.pi - 2 * Real.pi * Real.sqrt 3 := by
      rw [Nat.cast_one, mul_sub, h4z, mul_one, ads3InstB2_def]; push_cast; ring
    have hsin_pos : 0 < Real.sin (ads3InstB2 * (4 * ads3FirstZero - (1 : ℕ))) := by
      rw [harg_eq]
      exact Real.sin_pos_of_pos_of_lt_pi
        (sub_pos.mpr (by nlinarith [Real.pi_pos]))
        (by nlinarith [Real.pi_pos])
    simpa [ρ_toy, hx_pos.le] using sq_pos_of_pos hsin_pos
  exact ⟨ads3RhoSubIComplex_continuation (by norm_num) (by norm_num),
    hfz.2.1, hfz.2.2 (1 / 4) ⟨by norm_num, hu_lt⟩, hosc.1, hosc.2, hzero, hwash⟩

end NonVacuity

end Papers.arxiv_2608_02743
