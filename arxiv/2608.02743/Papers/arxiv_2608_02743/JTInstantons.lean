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

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# JT Branch Continuations and Multiverse Instantons

Formalization of Sections 4.3.2 & 4.4.1 (branch continuations) and Section 4.4.3 of
`arXiv:2608.02743v2` (`erratic_draft_revised.tex`):

* Analytic continuations of the JT baby-universe propagator `g(E₁, E₂)` across sheets
  (`g_{++}`, `g_{+-}`, `g(E)`, `c(E)`, `g̃(E)`, `g̃^{(2)}(E)`, `c̃(E)`) and dressed density
  oscillatory prefactor `1 / (4π E)` (`eqs 4.50-4.54`, `4.61`).
* Analytically continued JT density `ρ_+(E)` (`E < 0`), first zero (ZZ-brane saddle)
  `E_s = -(8γ)⁻¹`, exact sine integral, multiverse instanton action `I_MI = e^N / (4π²)`, and
  overlap prefactor `2 i γ exp(-e^N / (4π²))` (`eqs 4.67-4.72`).

## Source correspondence

* `erratic_draft_revised.tex`: `\label{jtgx}`, `\label{jtgx1}` (Sec. 4.3.2 & 4.4.1);
  `\label{oenw}`, `eqs 4.67-4.72` (Sec. 4.4.3).
* Reference version: `arXiv:2608.02743v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 4.3.2 & 4.4.1 (cont.): Branch Continuations and Dressed Prefactor -/

section JTBranchContinuation

private lemma complex_sqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Complex.sqrt, Real.sqrt_eq_rpow, show (2⁻¹ : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hr]

/-- Complex JT baby-universe propagator `g(E₁, E₂) = -log(√(-E₁) + √(-E₂))` (`eq 4.50`). -/
noncomputable def jtProp (E₁ E₂ : ℂ) : ℂ :=
  -Complex.log (Complex.sqrt (-E₁) + Complex.sqrt (-E₂))

theorem jtProp_def (E₁ E₂ : ℂ) :
    jtProp E₁ E₂ = -Complex.log (Complex.sqrt (-E₁) + Complex.sqrt (-E₂)) := by rfl

@[simp]
theorem jtProp_apply (E₁ E₂ : ℂ) :
    jtProp E₁ E₂ = -Complex.log (Complex.sqrt (-E₁) + Complex.sqrt (-E₂)) := by rfl

/-- On negative real energies `E₁, E₂ < 0`, `jtProp` agrees with `-log(√(-E₁) + √(-E₂))`. -/
theorem jtProp_of_neg {E₁ E₂ : ℝ} (h₁ : E₁ < 0) (h₂ : E₂ < 0) :
    jtProp (E₁ : ℂ) (E₂ : ℂ) = (-Real.log (Real.sqrt (-E₁) + Real.sqrt (-E₂)) : ℂ) := by
  have hs1 : Complex.sqrt (-(E₁ : ℂ)) = (Real.sqrt (-E₁) : ℂ) := by
    rw [← Complex.ofReal_neg, complex_sqrt_ofReal_nonneg (neg_pos.mpr h₁).le]
  have hs2 : Complex.sqrt (-(E₂ : ℂ)) = (Real.sqrt (-E₂) : ℂ) := by
    rw [← Complex.ofReal_neg, complex_sqrt_ofReal_nonneg (neg_pos.mpr h₂).le]
  rw [jtProp_apply, hs1, hs2, ← Complex.ofReal_add, ← Complex.ofReal_log (by positivity)]

/-- Upper-upper branch continuation `g_{++}(E₁, E₂) = -log(-i (√E₁ + √E₂))` (`eq 4.51`). -/
noncomputable def jtPropPlusPlus (E₁ E₂ : ℝ) : ℂ :=
  -Complex.log (-Complex.I * ((Real.sqrt E₁ : ℂ) + (Real.sqrt E₂ : ℂ)))

theorem jtPropPlusPlus_def (E₁ E₂ : ℝ) :
    jtPropPlusPlus E₁ E₂ =
      -Complex.log (-Complex.I * ((Real.sqrt E₁ : ℂ) + (Real.sqrt E₂ : ℂ))) := by rfl

@[simp]
theorem jtPropPlusPlus_apply (E₁ E₂ : ℝ) :
    jtPropPlusPlus E₁ E₂ =
      -Complex.log (-Complex.I * ((Real.sqrt E₁ : ℂ) + (Real.sqrt E₂ : ℂ))) := by rfl

/-- Upper-lower branch continuation `g_{+-}(E₁, E₂) = -log(-i (√E₁ - √E₂))` (`eq 4.52`). -/
noncomputable def jtPropPlusMinus (E₁ E₂ : ℝ) : ℂ :=
  -Complex.log (-Complex.I * ((Real.sqrt E₁ : ℂ) - (Real.sqrt E₂ : ℂ)))

theorem jtPropPlusMinus_def (E₁ E₂ : ℝ) :
    jtPropPlusMinus E₁ E₂ =
      -Complex.log (-Complex.I * ((Real.sqrt E₁ : ℂ) - (Real.sqrt E₂ : ℂ))) := by rfl

@[simp]
theorem jtPropPlusMinus_apply (E₁ E₂ : ℝ) :
    jtPropPlusMinus E₁ E₂ =
      -Complex.log (-Complex.I * ((Real.sqrt E₁ : ℂ) - (Real.sqrt E₂ : ℂ))) := by rfl

/-- Coincidental upper-sheet function `g(E) = -log(-2i √E)` for `E > 0` (`eq 4.53`). -/
noncomputable def jtG (E : ℝ) : ℂ :=
  -Complex.log (-2 * Complex.I * (Real.sqrt E : ℂ))

theorem jtG_def (E : ℝ) : jtG E = -Complex.log (-2 * Complex.I * (Real.sqrt E : ℂ)) := by rfl

@[simp]
theorem jtG_apply (E : ℝ) : jtG E = -Complex.log (-2 * Complex.I * (Real.sqrt E : ℂ)) := by rfl

/-- Coincidental constant `c(E) = log(2 √E)` for `E > 0` (`eq 4.53`). -/
noncomputable def jtC (E : ℝ) : ℂ :=
  Complex.log (2 * (Real.sqrt E : ℂ))

theorem jtC_def (E : ℝ) : jtC E = Complex.log (2 * (Real.sqrt E : ℂ)) := by rfl

@[simp]
theorem jtC_apply (E : ℝ) : jtC E = Complex.log (2 * (Real.sqrt E : ℂ)) := by rfl

/-- Coincidental relation `g_{++}(E, E) = g(E)` (`eq 4.53`). -/
theorem jtPropPlusPlus_self (E : ℝ) : jtPropPlusPlus E E = jtG E := by
  simp only [jtPropPlusPlus_apply, jtG_apply]
  congr 2; ring

/-- Small-`ε` extraction of `c(E)` from `g_{+-}(E + ε/2, E - ε/2) + log(-i ε) → c(E)` as
`ε → 0⁺` (`eq 4.53`). -/
theorem tendsto_jtPropPlusMinus_add_log {E : ℝ} (hE : 0 < E) :
    Tendsto (fun ε : ℝ ↦ jtPropPlusMinus (E + ε / 2) (E - ε / 2) +
        Complex.log (-Complex.I * (ε : ℂ))) (𝓝[>] 0) (𝓝 (jtC E)) := by
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      jtPropPlusMinus (E + ε / 2) (E - ε / 2) + Complex.log (-Complex.I * (ε : ℂ)) =
        Complex.log ((Real.sqrt (E + ε / 2) + Real.sqrt (E - ε / 2) : ℝ) : ℂ) := by
    have hmem : Ioo (0 : ℝ) (2 * E) ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)
        (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * E)))
    filter_upwards [hmem] with ε hε
    have hε0 : 0 < ε := hε.1
    have hEp : 0 < E + ε / 2 := by linarith
    have hEm : 0 < E - ε / 2 := by linarith [hε.2]
    let r : ℝ := Real.sqrt (E + ε / 2) + Real.sqrt (E - ε / 2)
    have hr : 0 < r := by positivity
    have hdiff : Real.sqrt (E + ε / 2) - Real.sqrt (E - ε / 2) = ε / r := by
      have hsq : Real.sqrt (E + ε / 2) ^ 2 - Real.sqrt (E - ε / 2) ^ 2 = ε := by
        rw [Real.sq_sqrt hEp.le, Real.sq_sqrt hEm.le]; ring
      have hmul : (Real.sqrt (E + ε / 2) - Real.sqrt (E - ε / 2)) * r = ε := by
        dsimp only [r]
        linarith [sq_sub_sq (Real.sqrt (E + ε / 2)) (Real.sqrt (E - ε / 2)), hsq]
      exact eq_div_of_mul_eq hr.ne' hmul
    rw [jtPropPlusMinus_apply, ← Complex.ofReal_sub, hdiff, Complex.ofReal_div,
      show -Complex.I * ((ε : ℂ) / (r : ℂ)) = ((r⁻¹ : ℝ) : ℂ) * (-Complex.I * (ε : ℂ)) by
        push_cast; ring,
      Complex.log_ofReal_mul (inv_pos.mpr hr)
        (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hε0.ne')),
      Real.log_inv, Complex.ofReal_neg, ← Complex.ofReal_log hr.le]
    ring
  have hcont : ContinuousAt (fun ε : ℝ ↦
      Complex.log ((Real.sqrt (E + ε / 2) + Real.sqrt (E - ε / 2) : ℝ) : ℂ)) 0 := by
    refine ContinuousAt.clog ?_ ?_
    · exact Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
    · simp only [zero_div, add_zero, sub_zero, Complex.ofReal_mem_slitPlane]; positivity
  refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (heq.mono fun _ h ↦ h.symm)).trans_eq ?_
  simp [jtC_apply, two_mul]

/-- `c(E)` is real for `E > 0` (`eq 4.53`). -/
theorem jtC_im {E : ℝ} (hE : 0 < E) : (jtC E).im = 0 := by
  rw [jtC_apply, show (2 : ℂ) * (Real.sqrt E : ℂ) = ((2 * Real.sqrt E : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_log (by positivity), Complex.ofReal_im]

/-- Analytic continuation to `E < 0`: `g̃(E) = -log(2 √(-E))` (`eq 4.54`). -/
noncomputable def jtGTilde (E : ℝ) : ℂ :=
  -Complex.log (2 * (Real.sqrt (-E) : ℂ))

theorem jtGTilde_def (E : ℝ) : jtGTilde E = -Complex.log (2 * (Real.sqrt (-E) : ℂ)) := by rfl

@[simp]
theorem jtGTilde_apply (E : ℝ) : jtGTilde E = -Complex.log (2 * (Real.sqrt (-E) : ℂ)) := by rfl

/-- Second-sheet continuation to `E < 0`: `g̃^{(2)}(E) = -log(2 √(-E)) - π i` (`eq 4.54`). -/
noncomputable def jtGTildeTwo (E : ℝ) : ℂ :=
  -Complex.log (2 * (Real.sqrt (-E) : ℂ)) - Real.pi * Complex.I

theorem jtGTildeTwo_def (E : ℝ) :
    jtGTildeTwo E = -Complex.log (2 * (Real.sqrt (-E) : ℂ)) - Real.pi * Complex.I := by rfl

@[simp]
theorem jtGTildeTwo_apply (E : ℝ) :
    jtGTildeTwo E = -Complex.log (2 * (Real.sqrt (-E) : ℂ)) - Real.pi * Complex.I := by rfl

/-- Cross-sheet constant for `E < 0`: `c̃(E) = log(2 √(-E)) - i π / 2` (`eq 4.54`). -/
noncomputable def jtCTilde (E : ℝ) : ℂ :=
  Complex.log (2 * (Real.sqrt (-E) : ℂ)) - Real.pi / 2 * Complex.I

theorem jtCTilde_def (E : ℝ) :
    jtCTilde E = Complex.log (2 * (Real.sqrt (-E) : ℂ)) - Real.pi / 2 * Complex.I := by rfl

@[simp]
theorem jtCTilde_apply (E : ℝ) :
    jtCTilde E = Complex.log (2 * (Real.sqrt (-E) : ℂ)) - Real.pi / 2 * Complex.I := by rfl

/-- Dressed JT density oscillatory prefactor `exp(Re g(E) - Re c(E)) / π = (4π E)⁻¹` for
`E > 0` (`eq 4.61`). -/
theorem jtDressedPrefactor_eq {E : ℝ} (hE : 0 < E) :
    Real.exp ((jtG E).re - (jtC E).re) / Real.pi = (4 * Real.pi * E)⁻¹ := by
  have hGre : (jtG E).re = -Real.log (2 * Real.sqrt E) := by
    rw [jtG_apply, Complex.neg_re, Complex.log_re,
      show (-2 : ℂ) * Complex.I * (Real.sqrt E : ℂ) = (-Complex.I) * ((2 * Real.sqrt E : ℝ) : ℂ) by
        push_cast; ring,
      norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hCre : (jtC E).re = Real.log (2 * Real.sqrt E) := by
    rw [jtC_apply, Complex.log_re,
      show (2 : ℂ) * (Real.sqrt E : ℂ) = ((2 * Real.sqrt E : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hGre, hCre, show -Real.log (2 * Real.sqrt E) - Real.log (2 * Real.sqrt E) =
      -(2 * Real.log (2 * Real.sqrt E)) by ring,
    Real.exp_neg, show (2 : ℝ) * Real.log (2 * Real.sqrt E) = Real.log ((2 * Real.sqrt E) ^ 2) by
      rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity), mul_pow, Real.sq_sqrt hE.le]
  field_simp [Real.pi_ne_zero, hE.ne']
  ring

end JTBranchContinuation

/-! ### Section 4.4.3: JT Multiverse Instantons (`eqs 4.67-4.72`) -/

section JTMultiverseInstanton

/-- Analytically continued JT density of states `ρ_+(E) = i (e^N γ / (2π²)) sin(2π √(-2γ E))`
(`eq 4.67`). -/
noncomputable def jtRhoPlus (N γ E : ℝ) : ℂ :=
  Complex.I * ((Real.exp N * γ / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
    Complex.sin (2 * Real.pi * Complex.sqrt (-2 * γ * E : ℂ))

theorem jtRhoPlus_def (N γ E : ℝ) :
    jtRhoPlus N γ E = Complex.I * ((Real.exp N * γ / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
      Complex.sin (2 * Real.pi * Complex.sqrt (-2 * γ * E : ℂ)) := by rfl

@[simp]
theorem jtRhoPlus_apply (N γ E : ℝ) :
    jtRhoPlus N γ E = Complex.I * ((Real.exp N * γ / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
      Complex.sin (2 * Real.pi * Complex.sqrt (-2 * γ * E : ℂ)) := by rfl

/-- On `E ≤ 0` with `γ > 0`, `jtRhoPlus` reduces to real `sin(2π √(-2γ E))`. -/
theorem jtRhoPlus_of_nonpos {N γ E : ℝ} (hγ : 0 < γ) (hE : E ≤ 0) :
    jtRhoPlus N γ E = Complex.I * ((Real.exp N * γ / (2 * Real.pi ^ 2) *
      Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * E)) : ℝ) : ℂ) := by
  have hnn : 0 ≤ -2 * γ * E := by nlinarith
  have hsq : Complex.sqrt (-2 * (γ : ℂ) * (E : ℂ)) = (Real.sqrt (-2 * γ * E) : ℂ) := by
    rw [show -2 * (γ : ℂ) * (E : ℂ) = ((-2 * γ * E : ℝ) : ℂ) by norm_cast,
      complex_sqrt_ofReal_nonneg hnn]
  rw [jtRhoPlus_apply, hsq]
  push_cast
  rw [mul_assoc]

/-- First zero (ZZ-brane saddle) `E_s = -(8γ)⁻¹` (`eq 4.68` / `4.70`). -/
noncomputable def jtSaddle (γ : ℝ) : ℝ := -(8 * γ)⁻¹

theorem jtSaddle_def (γ : ℝ) : jtSaddle γ = -(8 * γ)⁻¹ := by rfl

@[simp]
theorem jtSaddle_apply (γ : ℝ) : jtSaddle γ = -(8 * γ)⁻¹ := by rfl

/-- `E_s = -(8γ)⁻¹` is a zero of `jtRhoPlus N γ` (`eq 4.70`). -/
theorem jtRhoPlus_saddle {N γ : ℝ} (hγ : 0 < γ) : jtRhoPlus N γ (jtSaddle γ) = 0 := by
  have hle : jtSaddle γ ≤ 0 := by
    rw [jtSaddle_apply]; linarith [inv_pos.mpr (by positivity : 0 < 8 * γ)]
  rw [jtRhoPlus_of_nonpos hγ hle, jtSaddle_apply]
  have harg : -2 * γ * -(8 * γ)⁻¹ = 1 / 4 := by field_simp [hγ.ne']; ring
  rw [harg, show Real.sqrt (1 / 4) = 1 / 2 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, mul_zero, Complex.ofReal_zero,
    mul_zero]

/-- `E_s = -(8γ)⁻¹` is the first negative zero: `jtRhoPlus N γ E ≠ 0` on `(E_s, 0)` (`eq 4.70`). -/
theorem jtRhoPlus_ne_zero_of_Ioo {N γ E : ℝ} (hγ : 0 < γ) (hE : E ∈ Ioo (jtSaddle γ) 0) :
    jtRhoPlus N γ E ≠ 0 := by
  rw [jtRhoPlus_of_nonpos hγ hE.2.le]
  have harg0 : 0 < -2 * γ * E := by nlinarith [hE.2]
  have harg1 : -2 * γ * E < 1 / 4 := by
    have hlt := hE.1
    rw [jtSaddle_apply] at hlt
    have : -2 * γ * E < -2 * γ * -(8 * γ)⁻¹ := mul_lt_mul_of_neg_left hlt (by linarith)
    have hid : -2 * γ * -(8 * γ)⁻¹ = 1 / 4 := by field_simp [hγ.ne']; ring
    linarith
  have hs0 : 0 < Real.sqrt (-2 * γ * E) := Real.sqrt_pos.mpr harg0
  have hs1 : Real.sqrt (-2 * γ * E) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
    exact Real.sqrt_lt_sqrt harg0.le harg1
  have hsin : 0 < Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * E)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcoef : Real.exp N * γ / (2 * Real.pi ^ 2) *
      Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * E)) ≠ 0 := by positivity
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hcoef)

private lemma hasDerivAt_mul_sin_two_pi (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi) ^ 2 -
        t * Real.cos (2 * Real.pi * t) / (2 * Real.pi))
      (y * Real.sin (2 * Real.pi * y)) y := by
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * y) * (2 * Real.pi)) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 * Real.pi)).sin
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * y) * (2 * Real.pi)) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 * Real.pi)).cos
  have h := (hsin.div_const ((2 * Real.pi) ^ 2)).sub
    (((hasDerivAt_id y).mul hcos).div_const (2 * Real.pi))
  refine h.congr_deriv ?_
  simp only [id_eq]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact sine integral `∫ y in 0..(1/2), y * sin(2π y) = (4π)⁻¹` (`eq 4.71`). -/
theorem integral_mul_sin_two_pi :
    ∫ y in (0 : ℝ)..(1 / 2), y * Real.sin (2 * Real.pi * y) = (4 * Real.pi)⁻¹ := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ y * Real.sin (2 * Real.pi * y)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun y : ℝ ↦ y * Real.sin (2 * Real.pi * y)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_mul_sin_two_pi y) hint
  rw [h, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi, Real.cos_pi,
    mul_zero, Real.sin_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-- Instanton exponent `λ(E) = -2π i ∫_{0}^{E} ρ_+(E') dE'` (`eq 3.31` / `4.71`). -/
noncomputable def jtLambda (N γ E : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I * ∫ E' in (0 : ℝ)..E, jtRhoPlus N γ E'

theorem jtLambda_def (N γ E : ℝ) :
    jtLambda N γ E = -2 * Real.pi * Complex.I * ∫ E' in (0 : ℝ)..E, jtRhoPlus N γ E' := by rfl

/-- Evaluation of `jtLambda` for `E ≤ 0` in terms of `∫ y in 0..√(-2γ E), y sin(2π y)`
(`eq 4.71`). -/
theorem jtLambda_of_nonpos {N γ E : ℝ} (hγ : 0 < γ) (hE : E ≤ 0) :
    jtLambda N γ E = -((Real.exp N / Real.pi : ℝ) : ℂ) *
      (∫ y in (0 : ℝ)..(Real.sqrt (-2 * γ * E)), y * Real.sin (2 * Real.pi * y) : ℝ) := by
  let G : ℝ → ℝ := fun y ↦ Real.sin (2 * Real.pi * y) / (2 * Real.pi) ^ 2 -
    y * Real.cos (2 * Real.pi * y) / (2 * Real.pi)
  have hG_int : ∀ b : ℝ, ∫ y in (0 : ℝ)..b, y * Real.sin (2 * Real.pi * y) = G b := by
    intro b
    have hint : IntervalIntegrable (fun y : ℝ ↦ y * Real.sin (2 * Real.pi * y)) volume 0 b :=
      (by fun_prop : Continuous fun y : ℝ ↦ y * Real.sin (2 * Real.pi * y)).intervalIntegrable _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_mul_sin_two_pi y) hint
    simpa [G, Real.sin_zero] using h
  have h_real_int : ∫ E' in E..0, Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * E')) =
      γ⁻¹ * G (Real.sqrt (-2 * γ * E)) := by
    let H : ℝ → ℝ := fun E' ↦ -(γ⁻¹) * G (Real.sqrt (-2 * γ * E'))
    have hcont : ContinuousOn H (Icc E 0) := by
      dsimp only [H, G]; fun_prop
    have hderiv : ∀ x ∈ Ioo E 0,
        HasDerivAt H (Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * x))) x := by
      intro x hx
      have hx0 : x < 0 := hx.2
      have harg : -2 * γ * x ≠ 0 := by nlinarith
      have hsq : HasDerivAt (fun t ↦ Real.sqrt (-2 * γ * t))
          ((-2 * γ) / (2 * Real.sqrt (-2 * γ * x))) x := by
        have hd := HasDerivAt.sqrt ((hasDerivAt_id x).const_mul (-2 * γ)) harg
        refine hd.congr_deriv ?_
        simp only [id_eq, mul_one]
      have hc := (hasDerivAt_mul_sin_two_pi (Real.sqrt (-2 * γ * x))).comp x hsq
      refine (hc.const_mul (-(γ⁻¹))).congr_deriv ?_
      have hs0 : Real.sqrt (-2 * γ * x) ≠ 0 := Real.sqrt_ne_zero'.mpr (by nlinarith)
      calc
        -(γ⁻¹) * (Real.sqrt (-2 * γ * x) * Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * x)) *
            (-2 * γ / (2 * Real.sqrt (-2 * γ * x))))
          = (γ⁻¹ * γ) * (Real.sqrt (-2 * γ * x) / Real.sqrt (-2 * γ * x)) *
              Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * x)) := by ring
        _ = Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * x)) := by
              rw [inv_mul_cancel₀ hγ.ne', div_self hs0, one_mul, one_mul]
    have hint_real : IntervalIntegrable (fun E' ↦ Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * E')))
        volume E 0 :=
      (by fun_prop : Continuous fun E' ↦
        Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * E'))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hE hcont hderiv hint_real
    simpa [H, G, Real.sin_zero] using hftc
  have hcongr : ∫ E' in E..0, jtRhoPlus N γ E' =
      (Complex.I * ((Real.exp N * γ / (2 * Real.pi ^ 2) : ℝ) : ℂ)) *
        ((∫ E' in E..0, Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * E')) : ℝ) : ℂ) := by
    have hfun : EqOn (fun E' ↦ jtRhoPlus N γ E')
        (fun E' ↦ Complex.I * ((Real.exp N * γ / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
          (Real.sin (2 * Real.pi * Real.sqrt (-2 * γ * E')) : ℂ)) (Set.uIcc E 0) := by
      intro E' hE'
      rw [Set.uIcc_of_le hE] at hE'
      dsimp only
      rw [jtRhoPlus_of_nonpos hγ hE'.2, Complex.ofReal_mul, ← mul_assoc]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  rw [jtLambda_def, intervalIntegral.integral_symm E 0, hcongr, h_real_int,
    hG_int (Real.sqrt (-2 * γ * E))]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -2 * Real.pi * Complex.I *
        -(Complex.I * ((Real.exp N * γ / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
          ((γ⁻¹ * G (Real.sqrt (-2 * γ * E)) : ℝ) : ℂ))
      = (2 * Real.pi) * (Complex.I * Complex.I) *
          ((Real.exp N * γ / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
            ((γ : ℂ)⁻¹ * (G (Real.sqrt (-2 * γ * E)) : ℂ)) := by push_cast; ring
    _ = -((Real.exp N / Real.pi : ℝ) : ℂ) * (G (Real.sqrt (-2 * γ * E)) : ℂ) := by
        rw [hI2]
        push_cast
        field_simp [Real.pi_ne_zero, hγ.ne']

/-- Evaluation of `jtLambda` at the ZZ-brane saddle `E_s = -(8γ)⁻¹` (`eq 4.71`). -/
theorem jtLambda_saddle {N γ : ℝ} (hγ : 0 < γ) :
    jtLambda N γ (jtSaddle γ) = -((Real.exp N / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have hle : jtSaddle γ ≤ 0 := by
    rw [jtSaddle_apply]; linarith [inv_pos.mpr (by positivity : 0 < 8 * γ)]
  rw [jtLambda_of_nonpos hγ hle, jtSaddle_apply,
    show -2 * γ * -(8 * γ)⁻¹ = 1 / 4 by field_simp [hγ.ne']; ring,
    show Real.sqrt (1 / 4) = 1 / 2 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num,
    integral_mul_sin_two_pi]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Multiverse instanton action `I_MI = -Re λ(E_s)` (`eq 4.66` / `4.71`). -/
noncomputable def jtInstantonAction (N γ : ℝ) : ℝ :=
  -(jtLambda N γ (jtSaddle γ)).re

theorem jtInstantonAction_def (N γ : ℝ) :
    jtInstantonAction N γ = -(jtLambda N γ (jtSaddle γ)).re := by rfl

/-- Exact multiverse instanton action `I_MI = e^N / (4π²)` (`eq 4.71`). -/
theorem jtInstantonAction_eq {N γ : ℝ} (hγ : 0 < γ) :
    jtInstantonAction N γ = Real.exp N / (4 * Real.pi ^ 2) := by
  rw [jtInstantonAction_def, jtLambda_saddle hγ, Complex.neg_re, Complex.ofReal_re, neg_neg]

/-- Self-consistency condition `I_MI > 0` (`eq 4.66` / `4.71`). -/
theorem jtInstantonAction_pos {N γ : ℝ} (hγ : 0 < γ) : 0 < jtInstantonAction N γ := by
  rw [jtInstantonAction_eq hγ]; positivity

/-- Multiverse instanton overlap `<R(E_s) | I(E_s)> = 2 i γ exp(-e^N / (4π²))` (`eq 4.72`). -/
theorem jtInstantonOverlap_eq {N γ : ℝ} (hγ : 0 < γ) :
    Complex.I * Complex.exp (-(jtInstantonAction N γ : ℂ)) *
        Complex.exp ((jtGTilde (jtSaddle γ) + jtGTildeTwo (jtSaddle γ)) / 2 -
          jtCTilde (jtSaddle γ)) =
      2 * Complex.I * (γ : ℂ) * Complex.exp (-((Real.exp N / (4 * Real.pi ^ 2) : ℝ) : ℂ)) := by
  have hEs_pos : 0 < -jtSaddle γ := by rw [jtSaddle_apply, neg_neg]; positivity
  have hexp_arg : (jtGTilde (jtSaddle γ) + jtGTildeTwo (jtSaddle γ)) / 2 -
      jtCTilde (jtSaddle γ) = -2 * Complex.log ((2 * Real.sqrt (-jtSaddle γ) : ℝ) : ℂ) := by
    simp only [jtGTilde_apply, jtGTildeTwo_apply, jtCTilde_apply]
    push_cast
    ring
  have hlog_eq : -2 * Complex.log ((2 * Real.sqrt (-jtSaddle γ) : ℝ) : ℂ) =
      Complex.log ((2 * γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
      show (-2 : ℂ) * ((Real.log (2 * Real.sqrt (-jtSaddle γ)) : ℝ) : ℂ) =
        ((-2 * Real.log (2 * Real.sqrt (-jtSaddle γ)) : ℝ) : ℂ) by push_cast; ring]
    congr 1
    calc
      -2 * Real.log (2 * Real.sqrt (-jtSaddle γ))
        = -(2 * Real.log (2 * Real.sqrt (-jtSaddle γ))) := by ring
      _ = -Real.log ((2 * Real.sqrt (-jtSaddle γ)) ^ 2) := by rw [Real.log_pow]; norm_num
      _ = Real.log (((2 * Real.sqrt (-jtSaddle γ)) ^ 2)⁻¹) := (Real.log_inv _).symm
      _ = Real.log (2 * γ) := by
            congr 1
            rw [mul_pow, Real.sq_sqrt hEs_pos.le, jtSaddle_apply, neg_neg]
            field_simp [hγ.ne']
            ring
  rw [hexp_arg, hlog_eq, Complex.exp_log (Complex.ofReal_ne_zero.mpr (by positivity)),
    jtInstantonAction_eq hγ]
  push_cast
  ring

end JTMultiverseInstanton

/-! ### Intended-Domain Non-Vacuity Checks -/

section NonVacuity

/-- Concrete multiverse instanton witness at `N = 0`, `γ = 1 / 2`. -/
theorem witness_jtInstanton :
    jtSaddle (1 / 2) = -(4 : ℝ)⁻¹ ∧
      jtInstantonAction 0 (1 / 2) = (4 * Real.pi ^ 2)⁻¹ ∧
      Complex.I * Complex.exp (-(jtInstantonAction 0 (1 / 2) : ℂ)) *
          Complex.exp ((jtGTilde (jtSaddle (1 / 2)) + jtGTildeTwo (jtSaddle (1 / 2))) / 2 -
            jtCTilde (jtSaddle (1 / 2))) =
        Complex.I * Complex.exp (-((4 * Real.pi ^ 2)⁻¹ : ℂ)) := by
  refine ⟨by norm_num [jtSaddle_apply], ?_, ?_⟩
  · simpa using jtInstantonAction_eq (N := 0) (by norm_num : (0 : ℝ) < 1 / 2)
  · have h := jtInstantonOverlap_eq (N := 0) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (2 : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Complex.I by push_cast; ring] at h
    simpa using h

end NonVacuity

end Papers.arxiv_2608_02743
