module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. Escobar-Ruiz, R. Azuaje, "Nonlinear
   Lissajous orbits and particular superintegrability", arXiv:2606.25145 (v2),
   https://arxiv.org/abs/2606.25145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedCosine
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2606_25145.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General `N ≥ 1` Frequency Scaling, `powerCos` Trajectories, and Action-Angle Integrals

This module develops (under standard Lean axioms) the general `N ≥ 1` separated power-oscillator
action-angle formalism for
`H^{(N)}(x, y, p_x, p_y) = (p_x^2 + p_y^2)/(2m) + (x^{2N} + A y^{2N})/2` on `PhaseSpace`:

- Turning points `turningPointX`, `turningPointY`, period integrals `periodX`, `periodY`, scaling
  constant `freqScaleConst`, nonlinear angular frequencies `angularFreqX`, `angularFreqY`,
  frequency ratio, and the `1 : n` resonance manifold `A = n^{2N} (E_x / E_y)^{N - 1}`.
- Global `Real.powerCos` trajectory representation `exists_powerCos_trajectory` and least positive
  periods `isLeast_period_posX_trajectory`, `isLeast_period_posY_trajectory`.
- 1D action-angle diffeomorphism `(E, u) ↦ ((2E)^{1/(2N)} C_N(u), √(2mE) C_N'(u))` on
  `(0, ∞) × ℝ`, Inverse Function Theorem local smoothness across turning points, and linear phase
  evolution of `(phaseAngleX, phaseAngleY)` on `AddCircle (4 K_N)`.
- Single-valued particular integrals `resonantPhaseCos` and `resonantPhaseSin`, global
  differentiability and exact Poisson brackets on `{H_x > 0 ∧ H_y > 0}`, resonance equivalence,
  trajectory conservation on resonant tori, and non-globality for `N ≥ 2`.

## Source correspondence

From `arXiv:2606.25145v2` (`main.tex`):
- Section 3.1: `resonantPhaseCos`, `resonantPhaseSin`,
  `poissonBracket_anisoPowerHamiltonian_resonantPhaseCos`,
  `poissonBracket_anisoPowerHamiltonian_resonantPhaseSin`.
- Section 4.1: `turningPointX`, `turningPointY`.
- Section 4.2: `periodX`, `periodY`,
  `periodX_eq_integral`, `periodY_eq_integral`, `freqScaleConst`, `angularFreqX`, `angularFreqY`,
  `angularFreqX_div_angularFreqY`, `angularFreq_ratio_eq_one_div_iff`.
- Section 4.3: `exists_powerCos_trajectory`, `powerPhaseAngle1D`,
  `phaseAngleX`, `phaseAngleY`, `phaseAngleX_trajectory`, `phaseAngleY_trajectory`,
  `poissonBracket_resonantPhase_eq_zero_iff`, `exists_poissonBracket_resonantPhaseCos_ne_zero`,
  `exists_poissonBracket_resonantPhaseSin_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25145

open Real TauCeti Filter
open scoped Topology

/-! ### Turning points, periods, frequencies, and nonlinear resonance manifolds -/

/-- Positive `x`-turning point `x_{\max} = (2 E_x)^{1/(2N)}`. -/
noncomputable def turningPointX (N : ℕ) (Ex : ℝ) : ℝ := (2 * Ex) ^ (1 / (2 * (N : ℝ)))

/-- Unfolding lemma for `turningPointX`. -/
theorem turningPointX_def (N : ℕ) (Ex : ℝ) :
    turningPointX N Ex = (2 * Ex) ^ (1 / (2 * (N : ℝ))) := by rw [turningPointX]

/-- Positive `y`-turning point `y_{\max} = (2 E_y / A)^{1/(2N)}`. -/
noncomputable def turningPointY (N : ℕ) (A Ey : ℝ) : ℝ := (2 * Ey / A) ^ (1 / (2 * (N : ℝ)))

/-- Unfolding lemma for `turningPointY`. -/
theorem turningPointY_def (N : ℕ) (A Ey : ℝ) :
    turningPointY N A Ey = (2 * Ey / A) ^ (1 / (2 * (N : ℝ))) := by rw [turningPointY]

/-- Positivity of `turningPointX` for `E_x > 0`. -/
theorem turningPointX_pos (N : ℕ) {Ex : ℝ} (hEx : 0 < Ex) : 0 < turningPointX N Ex :=
  turningPointX_def N Ex ▸ rpow_pos_of_pos (by positivity) _

/-- Positivity of `turningPointY` for `A > 0` and `E_y > 0`. -/
theorem turningPointY_pos (N : ℕ) {A Ey : ℝ} (hA : 0 < A) (hEy : 0 < Ey) :
    0 < turningPointY N A Ey :=
  turningPointY_def N A Ey ▸ rpow_pos_of_pos (by positivity) _

/-- Power identity `(turningPointX N Ex) ^ (2 * N) = 2 * Ex` for `N ≥ 1` and `E_x ≥ 0`. -/
theorem turningPointX_pow {N : ℕ} (hN : 1 ≤ N) {Ex : ℝ} (hEx : 0 ≤ Ex) :
    turningPointX N Ex ^ (2 * N) = 2 * Ex := by
  rw [turningPointX_def, ← rpow_natCast, ← rpow_mul (by positivity)]
  push_cast; rw [one_div_mul_cancel (by positivity), rpow_one]

/-- Power identity `(turningPointY N A Ey) ^ (2 * N) = 2 * Ey / A` for `N ≥ 1`, `A > 0`,
`E_y ≥ 0`. -/
theorem turningPointY_pow {N : ℕ} (hN : 1 ≤ N) {A Ey : ℝ} (hA : 0 < A) (hEy : 0 ≤ Ey) :
    turningPointY N A Ey ^ (2 * N) = 2 * Ey / A := by
  rw [turningPointY_def, ← rpow_natCast, ← rpow_mul (by positivity)]
  push_cast; rw [one_div_mul_cancel (by positivity), rpow_one]

private lemma turningPointY_eq_mul (N : ℕ) {A Ey : ℝ} (hA : 0 < A) (hEy : 0 ≤ Ey) :
    turningPointY N A Ey = A ^ (-(1 / (2 * (N : ℝ)))) * turningPointX N Ey := by
  rw [turningPointY_def, turningPointX_def, div_rpow (by positivity) hA.le, rpow_neg hA.le]; ring

/-- Period of the `x`-oscillation: `T_x = 4 √m (2 E_x)^{1/(2N) - 1/2} K_N`. -/
noncomputable def periodX (N : ℕ) (m Ex : ℝ) : ℝ :=
  4 * √m * (2 * Ex) ^ (1 / (2 * (N : ℝ)) - 1 / 2) * Real.powerCosQuarterPeriod N

/-- Unfolding lemma for `periodX`. -/
theorem periodX_def (N : ℕ) (m Ex : ℝ) :
    periodX N m Ex = 4 * √m * (2 * Ex) ^ (1 / (2 * (N : ℝ)) - 1 / 2) *
      Real.powerCosQuarterPeriod N := by rw [periodX]

/-- Period of the `y`-oscillation: `T_y = 4 √m A^{-1/(2N)} (2 E_y)^{1/(2N) - 1/2} K_N`. -/
noncomputable def periodY (N : ℕ) (m A Ey : ℝ) : ℝ :=
  4 * √m * A ^ (-(1 / (2 * (N : ℝ)))) * (2 * Ey) ^ (1 / (2 * (N : ℝ)) - 1 / 2) *
    Real.powerCosQuarterPeriod N

/-- Unfolding lemma for `periodY`. -/
theorem periodY_def (N : ℕ) (m A Ey : ℝ) :
    periodY N m A Ey = 4 * √m * A ^ (-(1 / (2 * (N : ℝ)))) *
      (2 * Ey) ^ (1 / (2 * (N : ℝ)) - 1 / 2) * Real.powerCosQuarterPeriod N := by rw [periodY]

/-- Positivity of `periodX` for `N ≥ 1`, `m > 0`, `E_x > 0`. -/
theorem periodX_pos {N : ℕ} (hN : 1 ≤ N) {m Ex : ℝ} (hm : 0 < m) (hEx : 0 < Ex) :
    0 < periodX N m Ex :=
  periodX_def N m Ex ▸ mul_pos (mul_pos (mul_pos (by positivity) (sqrt_pos.mpr hm))
    (rpow_pos_of_pos (by positivity) _)) (Real.powerCosQuarterPeriod_pos hN)

/-- Positivity of `periodY` for `N ≥ 1`, `m > 0`, `A > 0`, `E_y > 0`. -/
theorem periodY_pos {N : ℕ} (hN : 1 ≤ N) {m A Ey : ℝ} (hm : 0 < m) (hA : 0 < A)
    (hEy : 0 < Ey) : 0 < periodY N m A Ey :=
  periodY_def N m A Ey ▸ mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (sqrt_pos.mpr hm))
    (rpow_pos_of_pos hA _)) (rpow_pos_of_pos (by positivity) _))
    (Real.powerCosQuarterPeriod_pos hN)

private lemma integral_turningPoint_scale (N : ℕ) {E A c : ℝ} (hE : 0 < E) (hc : 0 < c)
    (hpow : A * c ^ (2 * N) = 2 * E) :
    ∫ x in (0 : ℝ)..c, (2 * E - A * x ^ (2 * N)) ^ (-1 / 2 : ℝ) =
      c * (2 * E) ^ (-1 / 2 : ℝ) * Real.powerCosQuarterPeriod N := by
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ ↦ (2 * E - A * x ^ (2 * N)) ^ (-1 / 2 : ℝ)) hc.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have h1 : ∫ x in (0 : ℝ)..c, (2 * E - A * x ^ (2 * N)) ^ (-1 / 2 : ℝ) =
      c * ∫ u in (0 : ℝ)..1, (2 * E - A * (c * u) ^ (2 * N)) ^ (-1 / 2 : ℝ) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [h1, show ∫ u in (0 : ℝ)..1, (2 * E - A * (c * u) ^ (2 * N)) ^ (-1 / 2 : ℝ) =
      ∫ u in (0 : ℝ)..1, (2 * E) ^ (-1 / 2 : ℝ) * (1 - u ^ (2 * N)) ^ (-1 / 2 : ℝ) from
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [show 2 * E - A * (c * u) ^ (2 * N) = (2 * E) * (1 - u ^ (2 * N)) by
          rw [mul_pow, ← mul_assoc, hpow]; ring,
        mul_rpow (by positivity) (sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2))],
    intervalIntegral.integral_const_mul, ← Real.powerCosQuarterPeriod_def, mul_assoc]

/-- Change-of-variables formula for the `x`-period integral:
`4 √m ∫_0^{(2 E_x)^{1/(2N)}} (2 E_x - x^{2N})^{-1/2} dx = periodX N m Ex`. -/
theorem periodX_eq_integral {N : ℕ} (hN : 1 ≤ N) {m Ex : ℝ} (_hm : 0 < m) (hEx : 0 < Ex) :
    4 * √m *
        ∫ x in (0 : ℝ)..turningPointX N Ex, (2 * Ex - x ^ (2 * N)) ^ (-1 / 2 : ℝ) =
      periodX N m Ex := by
  have hint := integral_turningPoint_scale N hEx (turningPointX_pos N hEx) (A := 1)
    (by rw [one_mul, turningPointX_pow hN hEx.le])
  simp_rw [one_mul] at hint
  rw [hint, ← mul_assoc, ← mul_assoc, mul_assoc (4 * √m), turningPointX_def,
    ← rpow_add (by positivity),
    show 1 / (2 * (N : ℝ)) + (-1 / 2 : ℝ) = 1 / (2 * (N : ℝ)) - 1 / 2 by ring, periodX_def]

/-- Change-of-variables formula for the `y`-period integral:
`4 √m ∫_0^{(2 E_y / A)^{1/(2N)}} (2 E_y - A y^{2N})^{-1/2} dy = periodY N m A Ey`. -/
theorem periodY_eq_integral {N : ℕ} (hN : 1 ≤ N) {m A Ey : ℝ} (_hm : 0 < m)
    (hA : 0 < A) (hEy : 0 < Ey) :
    4 * √m *
        ∫ y in (0 : ℝ)..turningPointY N A Ey, (2 * Ey - A * y ^ (2 * N)) ^ (-1 / 2 : ℝ) =
      periodY N m A Ey := by
  have hint := integral_turningPoint_scale N hEy (turningPointY_pos N hA hEy) (A := A)
    (by rw [turningPointY_pow hN hA hEy.le]; field_simp [hA.ne'])
  have hcexp : turningPointY N A Ey * (2 * Ey) ^ (-1 / 2 : ℝ) =
      A ^ (-(1 / (2 * (N : ℝ)))) * (2 * Ey) ^ (1 / (2 * (N : ℝ)) - 1 / 2) := by
    rw [turningPointY_eq_mul N hA hEy.le, turningPointX_def, mul_assoc,
      ← rpow_add (by positivity), sub_eq_add_neg]; norm_num
  rw [hint, ← mul_assoc, ← mul_assoc, mul_assoc (4 * √m), hcexp, periodY_def]; ring

/-- Dimensionless frequency scaling constant `C_N = π * 2^{(N - 1)/(2N) - 1} / K_N`. -/
noncomputable def freqScaleConst (N : ℕ) : ℝ :=
  π * (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)) - 1) / Real.powerCosQuarterPeriod N

/-- Unfolding lemma for `freqScaleConst`. -/
theorem freqScaleConst_def (N : ℕ) : freqScaleConst N =
    π * (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)) - 1) / Real.powerCosQuarterPeriod N := by
  rw [freqScaleConst]

/-- Positivity of `freqScaleConst N` for `N ≥ 1`. -/
theorem freqScaleConst_pos {N : ℕ} (hN : 1 ≤ N) : 0 < freqScaleConst N :=
  freqScaleConst_def N ▸ div_pos (mul_pos pi_pos (rpow_pos_of_pos two_pos _))
    (Real.powerCosQuarterPeriod_pos hN)

/-- Harmonic specialization `freqScaleConst 1 = 1`. -/
@[simp]
theorem freqScaleConst_one : freqScaleConst 1 = 1 := by
  rw [freqScaleConst_def, Real.powerCosQuarterPeriod_one]
  norm_num [rpow_neg_one]; field_simp [pi_ne_zero]

/-- Physical `x`-angular frequency `Ω_x = C_N * E_x^{(N - 1)/(2N)} / √m`. -/
noncomputable def angularFreqX (N : ℕ) (m Ex : ℝ) : ℝ :=
  freqScaleConst N * Ex ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m

/-- Unfolding lemma for `angularFreqX`. -/
theorem angularFreqX_def (N : ℕ) (m Ex : ℝ) : angularFreqX N m Ex =
    freqScaleConst N * Ex ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m := by rw [angularFreqX]

/-- Physical `y`-angular frequency `Ω_y = C_N * A^{1/(2N)} * E_y^{(N - 1)/(2N)} / √m`. -/
noncomputable def angularFreqY (N : ℕ) (m A Ey : ℝ) : ℝ :=
  freqScaleConst N * (A ^ (1 / (2 * (N : ℝ))) * Ey ^ (((N : ℝ) - 1) / (2 * (N : ℝ)))) / √m

/-- Unfolding lemma for `angularFreqY`. -/
theorem angularFreqY_def (N : ℕ) (m A Ey : ℝ) :
    angularFreqY N m A Ey = freqScaleConst N *
      (A ^ (1 / (2 * (N : ℝ))) * Ey ^ (((N : ℝ) - 1) / (2 * (N : ℝ)))) / √m := by
  rw [angularFreqY]

/-- Positivity of `angularFreqX` for `N ≥ 1`, `m > 0`, `E_x > 0`. -/
theorem angularFreqX_pos {N : ℕ} (hN : 1 ≤ N) {m Ex : ℝ} (hm : 0 < m) (hEx : 0 < Ex) :
    0 < angularFreqX N m Ex :=
  angularFreqX_def N m Ex ▸
    div_pos (mul_pos (freqScaleConst_pos hN) (rpow_pos_of_pos hEx _)) (sqrt_pos.mpr hm)

/-- Positivity of `angularFreqY` for `N ≥ 1`, `m > 0`, `A > 0`, `E_y > 0`. -/
theorem angularFreqY_pos {N : ℕ} (hN : 1 ≤ N) {m A Ey : ℝ} (hm : 0 < m) (hA : 0 < A)
    (hEy : 0 < Ey) : 0 < angularFreqY N m A Ey :=
  angularFreqY_def N m A Ey ▸ div_pos (mul_pos (freqScaleConst_pos hN)
    (mul_pos (rpow_pos_of_pos hA _) (rpow_pos_of_pos hEy _))) (sqrt_pos.mpr hm)

private lemma freq_period_factor {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)) - 1) * E ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) *
        (2 * E) ^ (1 / (2 * (N : ℝ)) - 1 / 2) = 1 / 2 := by
  have hNpos : (0 : ℝ) < N := by positivity
  rw [mul_rpow zero_le_two hE.le]
  calc _ = ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)) - 1) *
            (2 : ℝ) ^ (1 / (2 * (N : ℝ)) - 1 / 2)) *
          (E ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) * E ^ (1 / (2 * (N : ℝ)) - 1 / 2)) := by ring
    _ = (2 : ℝ) ^ (-1 : ℝ) * E ^ (0 : ℝ) := by
        rw [← rpow_add two_pos, ← rpow_add hE,
          show (((N : ℝ) - 1) / (2 * (N : ℝ)) - 1) + (1 / (2 * (N : ℝ)) - 1 / 2) = -1 by
            field_simp [hNpos.ne']; ring,
          show ((N : ℝ) - 1) / (2 * (N : ℝ)) + (1 / (2 * (N : ℝ)) - 1 / 2) = 0 by
            field_simp [hNpos.ne']; ring]
    _ = 1 / 2 := by rw [rpow_neg_one, rpow_zero, mul_one, one_div]

/-- Frequency-period identity `Ω_x = 2π / T_x`. -/
theorem angularFreqX_eq_two_pi_div_periodX {N : ℕ} (hN : 1 ≤ N) {m Ex : ℝ}
    (hm : 0 < m) (hEx : 0 < Ex) :
    angularFreqX N m Ex = 2 * π / periodX N m Ex := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  have hm0 : √m ≠ 0 := (sqrt_pos.mpr hm).ne'
  rw [eq_div_iff (periodX_pos hN hm hEx).ne', angularFreqX_def, freqScaleConst_def, periodX_def]
  calc _ = 4 * π * (√m / √m) * (Real.powerCosQuarterPeriod N / Real.powerCosQuarterPeriod N) *
          ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)) - 1) * Ex ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) *
            (2 * Ex) ^ (1 / (2 * (N : ℝ)) - 1 / 2)) := by ring
    _ = 2 * π := by rw [div_self hm0, div_self hK, freq_period_factor hN hEx]; ring

/-- Frequency-period identity `Ω_y = 2π / T_y`. -/
theorem angularFreqY_eq_two_pi_div_periodY {N : ℕ} (hN : 1 ≤ N) {m A Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEy : 0 < Ey) :
    angularFreqY N m A Ey = 2 * π / periodY N m A Ey := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  have hm0 : √m ≠ 0 := (sqrt_pos.mpr hm).ne'
  have hApow : A ^ (1 / (2 * (N : ℝ))) * A ^ (-(1 / (2 * (N : ℝ)))) = 1 := by
    rw [← rpow_add hA, add_neg_cancel, rpow_zero]
  rw [eq_div_iff (periodY_pos hN hm hA hEy).ne', angularFreqY_def, freqScaleConst_def,
    periodY_def]
  calc _ = 4 * π * (√m / √m) * (Real.powerCosQuarterPeriod N / Real.powerCosQuarterPeriod N) *
          (A ^ (1 / (2 * (N : ℝ))) * A ^ (-(1 / (2 * (N : ℝ))))) *
          ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)) - 1) * Ey ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) *
            (2 * Ey) ^ (1 / (2 * (N : ℝ)) - 1 / 2)) := by ring
    _ = 2 * π := by rw [div_self hm0, div_self hK, hApow, freq_period_factor hN hEy]; ring

/-- Nonlinear frequency ratio `Ω_x / Ω_y = A^{-1/(2N)} (E_x / E_y)^{(N - 1)/(2N)}`. -/
theorem angularFreqX_div_angularFreqY {N : ℕ} (hN : 1 ≤ N) {m A Ex Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    angularFreqX N m Ex / angularFreqY N m A Ey =
      A ^ (-(1 / (2 * (N : ℝ)))) * (Ex / Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) := by
  rw [angularFreqX_def, angularFreqY_def, div_rpow hEx.le hEy.le, rpow_neg hA.le]
  field_simp [(freqScaleConst_pos hN).ne', (sqrt_pos.mpr hm).ne']

/-- Exact characterization of the `1 : n` nonlinear resonance manifold:
`Ω_x / Ω_y = 1 / n ↔ A = n^{2N} (E_x / E_y)^{N - 1}`. -/
theorem angularFreq_ratio_eq_one_div_iff {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m A Ex Ey : ℝ} (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    angularFreqX N m Ex / angularFreqY N m A Ey = 1 / (n : ℝ) ↔
      A = (n : ℝ) ^ (2 * N) * (Ex / Ey) ^ (N - 1) := by
  rw [angularFreqX_div_angularFreqY hN hm hA hEx hEy]
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hLHS_pos := mul_pos (rpow_pos_of_pos hA (-(1 / (2 * (N : ℝ)))))
    (rpow_pos_of_pos (div_pos hEx hEy) (((N : ℝ) - 1) / (2 * (N : ℝ))))
  have hpow_eq :
      (A ^ (-(1 / (2 * (N : ℝ)))) * (Ex / Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)))) ^ (2 * N) =
        A⁻¹ * (Ex / Ey) ^ (N - 1) := by
    rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hA.le,
      ← rpow_mul (div_pos hEx hEy).le,
      show (((2 * N : ℕ) : ℝ)) = 2 * (N : ℝ) by push_cast; ring, neg_mul,
      one_div_mul_cancel h2N_pos.ne', rpow_neg_one,
      show (((N : ℝ) - 1) / (2 * (N : ℝ))) * (2 * (N : ℝ)) = ((N - 1 : ℕ) : ℝ) by
        rw [div_mul_cancel₀ _ h2N_pos.ne', Nat.cast_sub hN, Nat.cast_one], rpow_natCast]
  have hinj :
      A ^ (-(1 / (2 * (N : ℝ)))) * (Ex / Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) = 1 / (n : ℝ) ↔
        (A ^ (-(1 / (2 * (N : ℝ)))) * (Ex / Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)))) ^ (2 * N) =
          (1 / (n : ℝ)) ^ (2 * N) := ⟨fun h ↦ by rw [h],
    fun h ↦ (pow_left_inj₀ hLHS_pos.le (by positivity) (by positivity : 2 * N ≠ 0)).1 h⟩
  rw [hinj, hpow_eq, one_div, inv_pow]
  have hnne : ((n : ℝ) ^ (2 * N)) ≠ 0 := by positivity
  have hEne : ((Ex / Ey) ^ (N - 1)) ≠ 0 := (pow_pos (div_pos hEx hEy) _).ne'
  constructor
  · intro h; have h1 := congrArg (· * (A * (n : ℝ) ^ (2 * N))) h
    field_simp [hA.ne', hnne] at h1; linarith
  · intro h; rw [h]; field_simp [hnne, hEne]

/-! ### Global `powerCos` trajectory representation and primitive periods -/

/-- Rescaled time-rate coefficient `α_x = (2 E_x)^{(N - 1)/(2N)} / √m` inside
`C_N(α_x t + φ_x)`. -/
noncomputable def angularSpeedX (N : ℕ) (m Ex : ℝ) : ℝ :=
  (2 * Ex) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m

/-- Unfolding lemma for `angularSpeedX`. -/
theorem angularSpeedX_def (N : ℕ) (m Ex : ℝ) : angularSpeedX N m Ex =
    (2 * Ex) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m := by rw [angularSpeedX]

/-- Rescaled time-rate coefficient `α_y = A^{1/(2N)} (2 E_y)^{(N - 1)/(2N)} / √m` inside
`C_N(α_y t + φ_y)`. -/
noncomputable def angularSpeedY (N : ℕ) (m A Ey : ℝ) : ℝ :=
  A ^ (1 / (2 * (N : ℝ))) * (2 * Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m

/-- Unfolding lemma for `angularSpeedY`. -/
theorem angularSpeedY_def (N : ℕ) (m A Ey : ℝ) : angularSpeedY N m A Ey =
    A ^ (1 / (2 * (N : ℝ))) * (2 * Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m := by
  rw [angularSpeedY]

/-- Positivity of `angularSpeedX` for `m > 0` and `E_x > 0`. -/
theorem angularSpeedX_pos (N : ℕ) {m Ex : ℝ} (hm : 0 < m) (hEx : 0 < Ex) :
    0 < angularSpeedX N m Ex :=
  angularSpeedX_def N m Ex ▸ div_pos (rpow_pos_of_pos (by positivity) _) (sqrt_pos.mpr hm)

/-- Positivity of `angularSpeedY` for `m > 0`, `A > 0`, `E_y > 0`. -/
theorem angularSpeedY_pos (N : ℕ) {m A Ey : ℝ} (hm : 0 < m) (hA : 0 < A) (hEy : 0 < Ey) :
    0 < angularSpeedY N m A Ey :=
  angularSpeedY_def N m A Ey ▸
    div_pos (mul_pos (rpow_pos_of_pos hA _) (rpow_pos_of_pos (by positivity) _)) (sqrt_pos.mpr hm)

private lemma two_rpow_sub_one (N : ℕ) :
    (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)) - 1) =
      (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) * 2⁻¹ := by
  rw [sub_eq_add_neg (((N : ℝ) - 1) / _), rpow_add two_pos, rpow_neg_one]

/-- Conversion between `angularSpeedX` and `angularFreqX`: `α_x = (2 K_N / π) Ω_x`. -/
theorem angularSpeedX_eq_mul_angularFreqX {N : ℕ} (hN : 1 ≤ N) (m : ℝ) {Ex : ℝ} (hEx : 0 ≤ Ex) :
    angularSpeedX N m Ex = (2 * Real.powerCosQuarterPeriod N / π) * angularFreqX N m Ex := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  rw [angularSpeedX_def, angularFreqX_def, freqScaleConst_def, mul_rpow zero_le_two hEx,
    two_rpow_sub_one]
  field_simp [pi_ne_zero, hK]

/-- Conversion between `angularSpeedY` and `angularFreqY`: `α_y = (2 K_N / π) Ω_y`. -/
theorem angularSpeedY_eq_mul_angularFreqY {N : ℕ} (hN : 1 ≤ N) (m A : ℝ) {Ey : ℝ} (hEy : 0 ≤ Ey) :
    angularSpeedY N m A Ey = (2 * Real.powerCosQuarterPeriod N / π) * angularFreqY N m A Ey := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  rw [angularSpeedY_def, angularFreqY_def, freqScaleConst_def, mul_rpow zero_le_two hEy,
    two_rpow_sub_one]
  field_simp [pi_ne_zero, hK]

/-- Product identity `α_x * T_x = 4 K_N`. -/
theorem angularSpeedX_mul_periodX {N : ℕ} (hN : 1 ≤ N) {m Ex : ℝ} (hm : 0 < m) (hEx : 0 < Ex) :
    angularSpeedX N m Ex * periodX N m Ex = 4 * Real.powerCosQuarterPeriod N := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  rw [angularSpeedX_eq_mul_angularFreqX hN m hEx.le, angularFreqX_eq_two_pi_div_periodX hN hm hEx]
  field_simp [pi_ne_zero, hK, (periodX_pos hN hm hEx).ne']; norm_num

/-- Product identity `α_y * T_y = 4 K_N`. -/
theorem angularSpeedY_mul_periodY {N : ℕ} (hN : 1 ≤ N) {m A Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEy : 0 < Ey) :
    angularSpeedY N m A Ey * periodY N m A Ey = 4 * Real.powerCosQuarterPeriod N := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  rw [angularSpeedY_eq_mul_angularFreqY hN m A hEy.le,
    angularFreqY_eq_two_pi_div_periodY hN hm hA hEy]
  field_simp [pi_ne_zero, hK, (periodY_pos hN hm hA hEy).ne']; norm_num

private lemma scale_rpow_ids {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 < A) :
    A ^ (1 / (2 * (N : ℝ))) * A ^ (-(1 / (2 * (N : ℝ)))) = 1 ∧
    A ^ (1 / (2 * (N : ℝ))) * A ^ (1 / (2 * (N : ℝ))) = A ^ (1 / (N : ℝ)) ∧
    (A ^ (-(1 / (2 * (N : ℝ))))) ^ 2 = (A ^ (1 / (N : ℝ)))⁻¹ ∧
    (A ^ (1 / (2 * (N : ℝ)))) ^ (2 * N) = A ∧
    (A ^ (1 / (2 * (N : ℝ)))) ^ (2 * N - 1) = A * A ^ (-(1 / (2 * (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < N := by positivity
  refine ⟨by rw [← rpow_add hA, add_neg_cancel, rpow_zero],
    by rw [← rpow_add hA]; congr 1; ring, ?_, ?_, ?_⟩
  · rw [← rpow_natCast, ← rpow_mul hA.le]; push_cast
    rw [neg_mul, show (1 / (2 * (N : ℝ))) * 2 = 1 / (N : ℝ) by ring, rpow_neg hA.le]
  · rw [← rpow_natCast, ← rpow_mul hA.le]; push_cast
    rw [one_div_mul_cancel (by positivity), rpow_one]
  · rw [← rpow_natCast, ← rpow_mul hA.le, Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast
    rw [show (1 / (2 * (N : ℝ))) * (2 * (N : ℝ) - 1) = 1 + -(1 / (2 * (N : ℝ))) by
        field_simp [hNpos.ne']; ring, rpow_add hA, rpow_one]

private lemma mul_turningPointX_mul_angularSpeedX {N : ℕ} (hN : 1 ≤ N) {m Ex : ℝ}
    (hm : 0 < m) (hEx : 0 < Ex) :
    m * turningPointX N Ex * angularSpeedX N m Ex = √(2 * m * Ex) := by
  have hNpos : (0 : ℝ) < N := by positivity
  rw [turningPointX_def, angularSpeedX_def]
  have hE2 : (2 * Ex) ^ (1 / (2 * (N : ℝ))) * (2 * Ex) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) =
      √(2 * Ex) := by
    rw [← rpow_add (by positivity), show 1 / (2 * (N : ℝ)) + ((N : ℝ) - 1) / (2 * (N : ℝ)) =
      1 / 2 by field_simp [hNpos.ne']; ring, ← sqrt_eq_rpow]
  have hm_div : m / √m = √m := by rw [div_eq_iff (sqrt_pos.mpr hm).ne', mul_self_sqrt hm.le]
  rw [mul_assoc m, ← mul_div_assoc, hE2, show m * (√(2 * Ex) / √m) = (m / √m) * √(2 * Ex) by ring,
    hm_div, ← sqrt_mul hm.le, show m * (2 * Ex) = 2 * m * Ex by ring]

private lemma angularSpeedX_rescaled_eq_angularSpeedY {m A Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (N : ℕ) :
    angularSpeedX N (m / A ^ (1 / (N : ℝ))) Ey = angularSpeedY N m A Ey := by
  have hAr : 0 < A ^ (1 / (N : ℝ)) := rpow_pos_of_pos hA _
  have hsqrtA : √(A ^ (1 / (N : ℝ))) = A ^ (1 / (2 * (N : ℝ))) := by
    rw [sqrt_eq_rpow, ← rpow_mul hA.le]; congr 1; ring
  rw [angularSpeedX_def, angularSpeedY_def, sqrt_div hm.le, hsqrtA]
  field_simp [(sqrt_pos.mpr hm).ne', hAr.ne']

private lemma mom_of_powerCos_pos {N : ℕ} (hN : 1 ≤ N) {q p : ℝ → ℝ} {m c α φ M : ℝ}
    (hm : 0 < m) (hq_deriv : ∀ t, HasDerivAt q (p t / m) t)
    (hq : ∀ t, q t = c * Real.powerCos N (α * t + φ)) (hM : m * c * α = M) (t : ℝ) :
    p t = M * deriv (Real.powerCos N) (α * t + φ) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ α * s + φ) α t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul α).add_const φ
  have hd1 := ((Real.hasDerivAt_powerCos hN _).comp t hlin).const_mul c
  have hd2 := hq_deriv t; rw [show q = _ from funext hq] at hd2
  have hmul := congrArg (m * ·) (hd2.unique hd1)
  rw [mul_div_cancel₀ _ hm.ne'] at hmul; rw [hmul, ← hM]; ring

/-- Global `powerCos` representation of the `x`-coordinate along a Hamiltonian trajectory with
`E_x = H_x(γ 0) > 0`. -/
theorem exists_powerCos_posX_trajectory {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ)
    (hEx : 0 < partialEnergyX N m (γ 0)) :
    ∃ φx : ℝ, ∀ t : ℝ,
      posX (γ t) = turningPointX N (partialEnergyX N m (γ 0)) *
        Real.powerCos N (angularSpeedX N m (partialEnergyX N m (γ 0)) * t + φx) ∧
      momX (γ t) = √(2 * m * partialEnergyX N m (γ 0)) *
        deriv (Real.powerCos N) (angularSpeedX N m (partialEnergyX N m (γ 0)) * t + φx) := by
  obtain ⟨hx, _, hpx, _⟩ := isHamiltonianTrajectory_iff.1 hγ
  obtain ⟨φx, hφx⟩ := Real.eq_scaled_powerCos_of_ode hN hm hEx hx
    (fun t ↦ (hpx t).congr_deriv (neg_mul _ _).symm) (partialEnergyX_def N m (γ 0)).symm
  have hpos : ∀ s : ℝ, posX (γ s) = turningPointX N (partialEnergyX N m (γ 0)) *
      Real.powerCos N (angularSpeedX N m (partialEnergyX N m (γ 0)) * s + φx) := fun s ↦ by
    simpa [turningPointX_def, angularSpeedX_def] using hφx s
  exact ⟨φx, fun t ↦ ⟨hpos t, mom_of_powerCos_pos hN hm hx hpos
    (mul_turningPointX_mul_angularSpeedX hN hm hEx) t⟩⟩

/-- Global `powerCos` representation of the `y`-coordinate along a Hamiltonian trajectory with
`E_y = H_y(γ 0) > 0`, obtained via the canonical rescaling `(A^{1/(2N)} y, A^{-1/(2N)} p_y)`. -/
theorem exists_powerCos_posY_trajectory {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m)
    (hA : 0 < A) {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ)
    (hEy : 0 < partialEnergyY N m A (γ 0)) :
    ∃ φy : ℝ, ∀ t : ℝ,
      posY (γ t) =
        turningPointY N A (partialEnergyY N m A (γ 0)) *
          Real.powerCos N (angularSpeedY N m A (partialEnergyY N m A (γ 0)) * t + φy) ∧
      momY (γ t) =
        √(2 * m * partialEnergyY N m A (γ 0)) *
          deriv (Real.powerCos N)
            (angularSpeedY N m A (partialEnergyY N m A (γ 0)) * t + φy) := by
  obtain ⟨_, hy, _, hpy⟩ := isHamiltonianTrajectory_iff.1 hγ
  set Ey := partialEnergyY N m A (γ 0)
  set cA := A ^ (1 / (2 * (N : ℝ))); set dA := A ^ (-(1 / (2 * (N : ℝ))))
  set mt := m / A ^ (1 / (N : ℝ))
  obtain ⟨hcdA, hcA_sq, hdA_sq, hcA_pow_2N, hcA_pow_pred⟩ := scale_rpow_ids hN hA
  have hAr : A ^ (1 / (N : ℝ)) ≠ 0 := (rpow_pos_of_pos hA _).ne'
  have hmt_pos : 0 < mt := div_pos hm (rpow_pos_of_pos hA _)
  let yt : ℝ → ℝ := fun t ↦ cA * posY (γ t)
  let pt : ℝ → ℝ := fun t ↦ dA * momY (γ t)
  have hyt : ∀ t, HasDerivAt yt (pt t / mt) t := fun t ↦
    ((hy t).const_mul cA).congr_deriv <| by
      dsimp only [pt, mt]
      have h1 : cA * (momY (γ t) / m) = (cA * cA) * (dA * momY (γ t)) / m := by
        rw [show (cA * cA) * (dA * momY (γ t)) / m = (cA * dA) * cA * momY (γ t) / m by ring,
          hcdA]; ring
      rw [h1, hcA_sq]; field_simp [hm.ne', hAr]
  have hpt : ∀ t, HasDerivAt pt (-(N : ℝ) * yt t ^ (2 * N - 1)) t := fun t ↦
    ((hpy t).const_mul dA).congr_deriv (by dsimp only [yt]; rw [mul_pow, hcA_pow_pred]; ring)
  have hinit : pt 0 ^ 2 / (2 * mt) + yt 0 ^ (2 * N) / 2 = Ey := by
    dsimp only [pt, yt, Ey, mt]
    rw [mul_pow, mul_pow, hcA_pow_2N, hdA_sq, partialEnergyY_def]; field_simp [hm.ne', hAr]
  obtain ⟨φy, hφy⟩ := Real.eq_scaled_powerCos_of_ode hN hmt_pos hEy hyt hpt hinit
  have hspeed := angularSpeedX_rescaled_eq_angularSpeedY (Ey := Ey) hm hA N
  have hpos_all : ∀ s : ℝ,
      posY (γ s) = turningPointY N A Ey * Real.powerCos N (angularSpeedY N m A Ey * s + φy) :=
    fun s ↦ by
      have hs := hφy s; dsimp only [yt] at hs
      rw [← angularSpeedX_def, hspeed, ← turningPointX_def] at hs
      have hmul := congrArg (dA * ·) hs
      rwa [← mul_assoc, mul_comm dA cA, hcdA, one_mul, ← mul_assoc,
        ← turningPointY_eq_mul N hA hEy.le] at hmul
  have hm_coeff : m * turningPointY N A Ey * angularSpeedY N m A Ey = √(2 * m * Ey) := by
    rw [turningPointY_eq_mul N hA hEy.le, ← hspeed]
    have h1 : m * (dA * turningPointX N Ey) * angularSpeedX N mt Ey =
        cA * (mt * turningPointX N Ey * angularSpeedX N mt Ey) := by
      have hAr_dA : A ^ (1 / (N : ℝ)) * dA = cA := by rw [← hcA_sq, mul_assoc, hcdA, mul_one]
      rw [← hAr_dA]; dsimp only [mt]; field_simp [hAr]
    rw [h1, mul_turningPointX_mul_angularSpeedX hN hmt_pos hEy,
      ← sqrt_sq (by positivity : 0 ≤ cA), ← sqrt_mul (by positivity)]
    congr 1; dsimp only [cA, mt]; rw [sq, hcA_sq]; field_simp [hAr]
  exact ⟨φy, fun t ↦ ⟨hpos_all t, mom_of_powerCos_pos hN hm hy hpos_all hm_coeff t⟩⟩

/-- Joint global `powerCos` trajectory representation for both `(x, p_x)` and `(y, p_y)` on
`{H_x > 0 ∧ H_y > 0}`. -/
theorem exists_powerCos_trajectory {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ)
    (hEx : 0 < partialEnergyX N m (γ 0)) (hEy : 0 < partialEnergyY N m A (γ 0)) :
    ∃ φx φy : ℝ, ∀ t : ℝ,
      posX (γ t) = turningPointX N (partialEnergyX N m (γ 0)) *
        Real.powerCos N (angularSpeedX N m (partialEnergyX N m (γ 0)) * t + φx) ∧
      posY (γ t) = turningPointY N A (partialEnergyY N m A (γ 0)) *
        Real.powerCos N (angularSpeedY N m A (partialEnergyY N m A (γ 0)) * t + φy) ∧
      momX (γ t) = √(2 * m * partialEnergyX N m (γ 0)) *
        deriv (Real.powerCos N) (angularSpeedX N m (partialEnergyX N m (γ 0)) * t + φx) ∧
      momY (γ t) = √(2 * m * partialEnergyY N m A (γ 0)) *
        deriv (Real.powerCos N) (angularSpeedY N m A (partialEnergyY N m A (γ 0)) * t + φy) := by
  obtain ⟨φx, hφx⟩ := exists_powerCos_posX_trajectory hN hm hγ hEx
  obtain ⟨φy, hφy⟩ := exists_powerCos_posY_trajectory hN hm hA hγ hEy
  exact ⟨φx, φy, fun t ↦ ⟨(hφx t).1, (hφy t).1, (hφx t).2, (hφy t).2⟩⟩

private lemma isLeast_period_affine_comp {g : ℝ → ℝ} {c α φ Q : ℝ} (hc : c ≠ 0) (hα : 0 < α)
    (hg : IsLeast {q | 0 < q ∧ Function.Periodic g q} Q) :
    IsLeast {p | 0 < p ∧ Function.Periodic (fun t ↦ c * g (α * t + φ)) p} (Q / α) := by
  refine ⟨⟨div_pos hg.1.1 hα, fun t ↦ ?_⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  · dsimp only
    rw [show α * (t + Q / α) + φ = (α * t + φ) + Q by field_simp [hα.ne']; ring, hg.1.2]
  · have hper_g : Function.Periodic g (α * p) := fun u ↦ by
      have ht := hper ((u - φ) / α); dsimp only at ht
      rw [show α * ((u - φ) / α + p) + φ = u + α * p by field_simp [hα.ne']; ring,
        show α * ((u - φ) / α) + φ = u by field_simp [hα.ne']; ring] at ht
      exact mul_left_cancel₀ hc ht
    exact (div_le_iff₀' hα).2 (hg.2 ⟨mul_pos hα hp, hper_g⟩)

/-- Minimality of the period `periodX N m Ex` for `posX ∘ γ` when `E_x > 0`. -/
theorem isLeast_period_posX_trajectory {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ)
    (hEx : 0 < partialEnergyX N m (γ 0)) :
    IsLeast {p | 0 < p ∧ Function.Periodic (posX ∘ γ) p}
      (periodX N m (partialEnergyX N m (γ 0))) := by
  obtain ⟨φx, hφx⟩ := exists_powerCos_posX_trajectory hN hm hγ hEx
  have hα := angularSpeedX_pos N hm hEx
  rw [show (posX ∘ γ) = _ from funext fun t ↦ (hφx t).1,
    show periodX N m (partialEnergyX N m (γ 0)) =
      4 * Real.powerCosQuarterPeriod N / angularSpeedX N m (partialEnergyX N m (γ 0)) by
      rw [eq_div_iff hα.ne', mul_comm (periodX N m _), angularSpeedX_mul_periodX hN hm hEx]]
  exact isLeast_period_affine_comp (turningPointX_pos N hEx).ne' hα
    (Real.isLeast_powerCos_period hN)

/-- Minimality of the period `periodY N m A Ey` for `posY ∘ γ` when `E_y > 0`. -/
theorem isLeast_period_posY_trajectory {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m)
    (hA : 0 < A) {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ)
    (hEy : 0 < partialEnergyY N m A (γ 0)) :
    IsLeast {p | 0 < p ∧ Function.Periodic (posY ∘ γ) p}
      (periodY N m A (partialEnergyY N m A (γ 0))) := by
  obtain ⟨φy, hφy⟩ := exists_powerCos_posY_trajectory hN hm hA hγ hEy
  have hα := angularSpeedY_pos N hm hA hEy
  rw [show (posY ∘ γ) = _ from funext fun t ↦ (hφy t).1,
    show periodY N m A (partialEnergyY N m A (γ 0)) =
      4 * Real.powerCosQuarterPeriod N / angularSpeedY N m A (partialEnergyY N m A (γ 0)) by
      rw [eq_div_iff hα.ne', mul_comm (periodY N m A _), angularSpeedY_mul_periodY hN hm hA hEy]]
  exact isLeast_period_affine_comp (turningPointY_pos N hA hEy).ne' hα
    (Real.isLeast_powerCos_period hN)

/-! ### 1D action-angle phases, periodicity uniqueness, and Inverse Function Theorem -/

/-- Canonical 1D action-angle phase `θ ∈ [0, 4 K_N)` for mass `m > 0`, position `q`, and
momentum `p`, inverting `(q, p) = ((2E)^{1/(2N)} C_N(θ), √(2mE) C_N'(θ))`. -/
noncomputable def powerPhaseAngle1D (N : ℕ) (m q p : ℝ) : ℝ :=
  if p ≤ 0 then
    Real.powerArcCos N (q / turningPointX N (p ^ 2 / (2 * m) + q ^ (2 * N) / 2))
  else
    4 * Real.powerCosQuarterPeriod N -
      Real.powerArcCos N (q / turningPointX N (p ^ 2 / (2 * m) + q ^ (2 * N) / 2))

/-- Unfolding lemma for `powerPhaseAngle1D`. -/
theorem powerPhaseAngle1D_def (N : ℕ) (m q p : ℝ) :
    powerPhaseAngle1D N m q p =
      if p ≤ 0 then
        Real.powerArcCos N (q / turningPointX N (p ^ 2 / (2 * m) + q ^ (2 * N) / 2))
      else
        4 * Real.powerCosQuarterPeriod N -
          Real.powerArcCos N (q / turningPointX N (p ^ 2 / (2 * m) + q ^ (2 * N) / 2)) := by
  rw [powerPhaseAngle1D]

private lemma deriv_powerCos_neg_of_mem_Ioo {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (2 * Real.powerCosQuarterPeriod N)) :
    deriv (Real.powerCos N) r < 0 := by
  have hnot : |Real.powerCos N r| < 1 := by
    refine lt_of_le_of_ne (Real.abs_powerCos_le_one hN r) fun habs ↦ ?_
    have h0 := Real.powerArcCos_powerCos hN (Set.Ioo_subset_Icc_self hr)
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
    · rw [h1, Real.powerArcCos_one] at h0; linarith [hr.1]
    · rw [hm1, Real.powerArcCos_neg_one hN] at h0; linarith [hr.2]
  have hpow : Real.powerCos N r ^ (2 * N) < 1 := by
    rw [pow_mul, ← sq_abs (Real.powerCos N r), ← pow_mul]
    exact (pow_lt_pow_left₀ hnot (abs_nonneg _) (by positivity)).trans_eq (one_pow _)
  rw [(Real.hasDerivAt_powerCos_of_mem_Ioo hN hr).deriv, neg_lt_zero]
  exact Real.sqrt_pos.mpr (sub_pos.mpr hpow)

private lemma powerCos_four_mul_sub {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    Real.powerCos N (4 * Real.powerCosQuarterPeriod N - r) = Real.powerCos N r := by
  rw [show 4 * Real.powerCosQuarterPeriod N - r = -r + 4 * Real.powerCosQuarterPeriod N by ring,
    Real.powerCos_periodic hN (-r), Real.powerCos_neg]

private lemma deriv_powerCos_four_mul_sub {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    deriv (Real.powerCos N) (4 * Real.powerCosQuarterPeriod N - r) =
      -deriv (Real.powerCos N) r := by
  rw [show 4 * Real.powerCosQuarterPeriod N - r = -r + 4 * Real.powerCosQuarterPeriod N by ring,
    Real.deriv_powerCos_periodic hN (-r), Real.deriv_powerCos_neg hN r]

private lemma deriv_powerCos_two_mul_quarterPeriod {N : ℕ} (hN : 1 ≤ N) :
    deriv (Real.powerCos N) (2 * Real.powerCosQuarterPeriod N) = 0 := by
  have ha := Real.deriv_powerCos_antiperiodic hN 0
  rwa [zero_add, Real.deriv_powerCos_zero hN, neg_zero] at ha

/-- Periodicity uniqueness on the unit energy curve:
`C_N(u₁) = C_N(u₂) ∧ C_N'(u₁) = C_N'(u₂)` holds if and only if `u₁ - u₂ ∈ 4 K_N ℤ`. -/
theorem powerCos_eq_and_deriv_eq_iff {N : ℕ} (hN : 1 ≤ N) (u₁ u₂ : ℝ) :
    Real.powerCos N u₁ = Real.powerCos N u₂ ∧
        deriv (Real.powerCos N) u₁ = deriv (Real.powerCos N) u₂ ↔
      ∃ k : ℤ, u₁ = u₂ + (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
  set P : ℝ := 4 * Real.powerCosQuarterPeriod N
  have hK : 0 < Real.powerCosQuarterPeriod N := Real.powerCosQuarterPeriod_pos hN
  have hP : 0 < P := by positivity
  constructor
  · rintro ⟨hc, hv⟩
    let k₁ : ℤ := ⌊u₁ / P⌋; let k₂ : ℤ := ⌊u₂ / P⌋
    let r₁ : ℝ := u₁ - (k₁ : ℝ) * P; let r₂ : ℝ := u₂ - (k₂ : ℝ) * P
    have hr_mem : ∀ u : ℝ, u - (⌊u / P⌋ : ℝ) * P ∈ Set.Ico 0 P := fun u ↦
      ⟨by linarith [(le_div_iff₀ hP).1 (Int.floor_le (u / P))],
        by linarith [(div_lt_iff₀ hP).1 (Int.lt_floor_add_one (u / P))]⟩
    have hr₁ : r₁ ∈ Set.Ico 0 P := hr_mem u₁; have hr₂ : r₂ ∈ Set.Ico 0 P := hr_mem u₂
    have hper_c : ∀ (k : ℤ) (u : ℝ), Real.powerCos N (u - (k : ℝ) * P) = Real.powerCos N u :=
      fun k u ↦ by simpa [sub_eq_add_neg, Int.cast_neg, neg_mul] using
        (Real.powerCos_periodic hN).int_mul (-k) u
    have hper_v : ∀ (k : ℤ) (u : ℝ),
        deriv (Real.powerCos N) (u - (k : ℝ) * P) = deriv (Real.powerCos N) u := fun k u ↦ by
      simpa [sub_eq_add_neg, Int.cast_neg, neg_mul] using
        (Real.deriv_powerCos_periodic hN).int_mul (-k) u
    have hcr : Real.powerCos N r₁ = Real.powerCos N r₂ := by
      dsimp only [r₁, r₂]; rw [hper_c, hper_c, hc]
    have hvr : deriv (Real.powerCos N) r₁ = deriv (Real.powerCos N) r₂ := by
      dsimp only [r₁, r₂]; rw [hper_v, hper_v, hv]
    have hclass : ∀ {r : ℝ}, r ∈ Set.Ico 0 P →
        (r = 0 ∧ deriv (Real.powerCos N) r = 0 ∧ Real.powerCos N r = 1) ∨
        (r ∈ Set.Ioo 0 (2 * Real.powerCosQuarterPeriod N) ∧ deriv (Real.powerCos N) r < 0) ∨
        (r = 2 * Real.powerCosQuarterPeriod N ∧ deriv (Real.powerCos N) r = 0 ∧
          Real.powerCos N r = -1) ∨
        (r ∈ Set.Ioo (2 * Real.powerCosQuarterPeriod N) P ∧
          0 < deriv (Real.powerCos N) r) := fun {r} hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · exact Or.inl ⟨rfl, Real.deriv_powerCos_zero hN, Real.powerCos_zero hN⟩
      · rcases lt_trichotomy r (2 * Real.powerCosQuarterPeriod N) with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨⟨hr0, hlt⟩, deriv_powerCos_neg_of_mem_Ioo hN ⟨hr0, hlt⟩⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, deriv_powerCos_two_mul_quarterPeriod hN,
            Real.powerCos_two_mul_quarterPeriod hN⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨⟨hgt, hr.2⟩, ?_⟩))
          rw [← neg_neg (deriv (Real.powerCos N) r), ← deriv_powerCos_four_mul_sub hN r]
          exact neg_pos.mpr
            (deriv_powerCos_neg_of_mem_Ioo hN ⟨by linarith [hr.2], by linarith⟩)
    have hr_eq : r₁ = r₂ := by
      rcases hclass hr₁ with ⟨hr1, hv1, hc1⟩ | ⟨m1, hv1⟩ | ⟨hr1, hv1, hc1⟩ | ⟨m1, hv1⟩ <;>
        rcases hclass hr₂ with
          ⟨hr2, hv2, hc2⟩ | ⟨m2, hv2⟩ | ⟨hr2, hv2, hc2⟩ | ⟨m2, hv2⟩ <;>
        try (exfalso; linarith)
      · rw [hr1, hr2]
      · rw [← Real.powerArcCos_powerCos hN (Set.Ioo_subset_Icc_self m1),
          ← Real.powerArcCos_powerCos hN (Set.Ioo_subset_Icc_self m2), hcr]
      · rw [hr1, hr2]
      · have he : ∀ {r : ℝ}, r ∈ Set.Ioo (2 * Real.powerCosQuarterPeriod N) P →
            Real.powerArcCos N (Real.powerCos N r) = P - r := fun {r} hr ↦ by
          rw [← powerCos_four_mul_sub hN r]
          exact Real.powerArcCos_powerCos hN ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have e1 := he m1; rw [hcr, he m2] at e1; linarith
    refine ⟨k₁ - k₂, ?_⟩; dsimp only [r₁, r₂] at hr_eq; push_cast; linarith
  · rintro ⟨k, rfl⟩
    exact ⟨(Real.powerCos_periodic hN).int_mul k u₂,
      (Real.deriv_powerCos_periodic hN).int_mul k u₂⟩

private lemma normalized_unit_circle_of_energy {N : ℕ} (hN : 1 ≤ N) {m q p : ℝ}
    (hm : 0 < m) (hE : 0 < p ^ 2 / (2 * m) + q ^ (2 * N) / 2) :
    (p / √(2 * m * (p ^ 2 / (2 * m) + q ^ (2 * N) / 2))) ^ 2 +
        (q / turningPointX N (p ^ 2 / (2 * m) + q ^ (2 * N) / 2)) ^ (2 * N) = 1 := by
  set E := p ^ 2 / (2 * m) + q ^ (2 * N) / 2
  rw [div_pow, sq_sqrt (by positivity), div_pow, turningPointX_pow hN hE.le,
    show p ^ 2 / (2 * m * E) = p ^ 2 / (2 * m) / E by field_simp [hm.ne', hE.ne'],
    show q ^ (2 * N) / (2 * E) = (q ^ (2 * N) / 2) / E by field_simp [hE.ne'],
    ← add_div, div_self hE.ne']

private lemma abs_le_one_of_pow_le_one {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : c ^ (2 * N) ≤ 1) :
    |c| ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hlt := pow_lt_pow_left₀ hgt zero_le_one (by positivity : 2 * N ≠ 0)
  rw [one_pow] at hlt; rw [pow_mul, ← sq_abs c, ← pow_mul] at hc; linarith

private lemma abs_lt_one_of_pow_lt_one {N : ℕ} {c : ℝ} (hc : c ^ (2 * N) < 1) : |c| < 1 := by
  by_contra hge; push Not at hge
  have hle := pow_le_pow_left₀ zero_le_one hge (2 * N)
  rw [one_pow] at hle; rw [pow_mul, ← sq_abs c, ← pow_mul] at hc; linarith

/-- Range membership `powerPhaseAngle1D N m q p ∈ [0, 4 K_N)` for positive 1D energy. -/
theorem powerPhaseAngle1D_mem_Ico {N : ℕ} (hN : 1 ≤ N) {m q p : ℝ} (hm : 0 < m)
    (hE : 0 < p ^ 2 / (2 * m) + q ^ (2 * N) / 2) :
    powerPhaseAngle1D N m q p ∈ Set.Ico 0 (4 * Real.powerCosQuarterPeriod N) := by
  set E := p ^ 2 / (2 * m) + q ^ (2 * N) / 2; set c := q / turningPointX N E
  have hK := Real.powerCosQuarterPeriod_pos hN
  have hunit := normalized_unit_circle_of_energy hN hm hE
  have hcIcc : c ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_le_one_of_pow_le_one hN (by linarith [sq_nonneg (p / √(2 * m * E))]))
  have hθIcc := (Real.bijOn_powerArcCos hN).mapsTo hcIcc
  rw [powerPhaseAngle1D_def]; split_ifs with hp
  · exact ⟨hθIcc.1, by linarith [hθIcc.2]⟩
  · have hv_pos : 0 < (p / √(2 * m * E)) ^ 2 :=
      sq_pos_of_pos (div_pos (not_le.mp hp) (sqrt_pos.mpr (by positivity)))
    have hc_abs := abs_lt.mp (abs_lt_one_of_pow_lt_one (by linarith))
    have hθ_pos := Real.powerArcCos_one N ▸
      Real.strictAntiOn_powerArcCos hN hcIcc (by norm_num) hc_abs.2
    have hθ_lt := Real.powerArcCos_neg_one hN ▸
      Real.strictAntiOn_powerArcCos hN (by norm_num) hcIcc hc_abs.1
    exact ⟨by linarith, by linarith⟩

/-- Position reconstruction `(2 E)^{1/(2N)} C_N(powerPhaseAngle1D N m q p) = q` and
momentum reconstruction `√(2 m E) C_N'(powerPhaseAngle1D N m q p) = p` for `E > 0`. -/
theorem powerCos_powerPhaseAngle1D {N : ℕ} (hN : 1 ≤ N) {m q p : ℝ} (hm : 0 < m)
    (hE : 0 < p ^ 2 / (2 * m) + q ^ (2 * N) / 2) :
    let E := p ^ 2 / (2 * m) + q ^ (2 * N) / 2
    turningPointX N E * Real.powerCos N (powerPhaseAngle1D N m q p) = q ∧
      √(2 * m * E) * deriv (Real.powerCos N) (powerPhaseAngle1D N m q p) = p := by
  intro E
  set c := q / turningPointX N E; set v := p / √(2 * m * E); set θ := Real.powerArcCos N c
  have hxmax := turningPointX_pos N hE
  have hvmax : 0 < √(2 * m * E) := sqrt_pos.mpr (by positivity)
  have hunit := normalized_unit_circle_of_energy hN hm hE
  have hcIcc : c ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_le_one_of_pow_le_one hN (by linarith [sq_nonneg v]))
  have hθIcc := (Real.bijOn_powerArcCos hN).mapsTo hcIcc
  have hcosθ := Real.powerCos_powerArcCos hN hcIcc
  have hpyth := hcosθ ▸ Real.deriv_powerCos_sq_add_powerCos_pow hN θ
  have hderiv_sq : deriv (Real.powerCos N) θ ^ 2 = v ^ 2 := by linarith
  have hderiv_nonpos : deriv (Real.powerCos N) θ ≤ 0 := by
    rcases eq_or_lt_of_le hθIcc.1 with h0 | hpos
    · rw [show θ = 0 from h0.symm, Real.deriv_powerCos_zero hN]
    · rcases eq_or_lt_of_le hθIcc.2 with h2K | hlt
      · rw [show θ = 2 * Real.powerCosQuarterPeriod N from h2K,
          deriv_powerCos_two_mul_quarterPeriod hN]
      · exact (deriv_powerCos_neg_of_mem_Ioo hN ⟨hpos, hlt⟩).le
  rw [powerPhaseAngle1D_def]; split_ifs with hp
  · have hv_nonpos : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp hvmax.le
    have hdv : deriv (Real.powerCos N) θ = v := by nlinarith
    refine ⟨?_, ?_⟩
    · change turningPointX N E * Real.powerCos N θ = q
      rw [hcosθ]; exact mul_div_cancel₀ q hxmax.ne'
    · change √(2 * m * E) * deriv (Real.powerCos N) θ = p
      rw [hdv]; exact mul_div_cancel₀ p hvmax.ne'
  · have hv_pos : 0 < v := div_pos (not_le.mp hp) hvmax
    have hdv : deriv (Real.powerCos N) θ = -v := by nlinarith
    refine ⟨?_, ?_⟩
    · change turningPointX N E * Real.powerCos N (4 * Real.powerCosQuarterPeriod N - θ) = q
      rw [powerCos_four_mul_sub hN θ, hcosθ]; exact mul_div_cancel₀ q hxmax.ne'
    · change √(2 * m * E) * deriv (Real.powerCos N)
        (4 * Real.powerCosQuarterPeriod N - θ) = p
      rw [deriv_powerCos_four_mul_sub hN θ, hdv, neg_neg]; exact mul_div_cancel₀ p hvmax.ne'

private noncomputable def mat2CLM (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a, c) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b, d)

private lemma mat2CLM_apply (a b c d u v : ℝ) :
    mat2CLM a b c d (u, v) = (a * u + b * v, c * u + d * v) := by
  simp only [mat2CLM, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_mk, smul_eq_mul,
    Prod.mk_add_mk]; ext <;> dsimp <;> ring

private lemma norm_mat2CLM_le (a b c d : ℝ) : ‖mat2CLM a b c d‖ ≤ |a| + |b| + |c| + |d| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨u, v⟩ ↦ ?_
  have hu : |u| ≤ ‖(u, v)‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have hv : |v| ≤ ‖(u, v)‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have hbd : ∀ r s : ℝ, |r| + |s| ≤ |a| + |b| + |c| + |d| →
      |r * u + s * v| ≤ (|a| + |b| + |c| + |d|) * ‖(u, v)‖ := fun r s hrs ↦
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      calc |r| * |u| + |s| * |v| ≤ (|r| + |s|) * ‖(u, v)‖ := by
            nlinarith [abs_nonneg r, abs_nonneg s]
        _ ≤ (|a| + |b| + |c| + |d|) * ‖(u, v)‖ := by gcongr
  rw [mat2CLM_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (hbd a b (by linarith [abs_nonneg c, abs_nonneg d]))
    (hbd c d (by linarith [abs_nonneg a, abs_nonneg b]))

private lemma continuousAt_mat2CLM {α : Type*} [TopologicalSpace α] {a b c d : α → ℝ} {x₀ : α}
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀)
    (hc : ContinuousAt c x₀) (hd : ContinuousAt d x₀) :
    ContinuousAt (fun x ↦ mat2CLM (a x) (b x) (c x) (d x)) x₀ := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : |a x₀ - a x₀| + |b x₀ - b x₀| + |c x₀ - c x₀| + |d x₀ - d x₀| = 0 := by simp
  have ht : Tendsto (fun x ↦ |a x - a x₀| + |b x - b x₀| + |c x - c x₀| + |d x - d x₀|)
      (𝓝 x₀) (𝓝 0) :=
    h0 ▸ ((((ha.sub continuousAt_const).abs).add ((hb.sub continuousAt_const).abs)).add
      ((hc.sub continuousAt_const).abs)).add ((hd.sub continuousAt_const).abs)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) ht
  rw [show mat2CLM (a x) (b x) (c x) (d x) - mat2CLM (a x₀) (b x₀) (c x₀) (d x₀) =
      mat2CLM (a x - a x₀) (b x - b x₀) (c x - c x₀) (d x - d x₀) from
    ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
      simp only [sub_apply, mat2CLM_apply]; ext <;> dsimp <;> ring]
  exact norm_mat2CLM_le _ _ _ _

private noncomputable def actionAngleMap1D (N : ℕ) (m : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p ↦ (turningPointX N p.1 * Real.powerCos N p.2,
    √(2 * m * p.1) * deriv (Real.powerCos N) p.2)

private noncomputable def actionAngleJacobian1D (N : ℕ) (m E u : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  mat2CLM
    (turningPointX N E / (2 * (N : ℝ) * E) * Real.powerCos N u)
    (turningPointX N E * deriv (Real.powerCos N) u)
    (√(2 * m * E) / (2 * E) * deriv (Real.powerCos N) u)
    (-((N : ℝ) * √(2 * m * E) * Real.powerCos N u ^ (2 * N - 1)))

private noncomputable def actionAngleDerivEquiv1D {N : ℕ} (hN : 1 ≤ N) {m E : ℝ}
    (hm : 0 < m) (hE : 0 < E) (u : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let a := turningPointX N E / (2 * (N : ℝ) * E) * Real.powerCos N u
  let b := turningPointX N E * deriv (Real.powerCos N) u
  let c := √(2 * m * E) / (2 * E) * deriv (Real.powerCos N) u
  let d := -((N : ℝ) * √(2 * m * E) * Real.powerCos N u ^ (2 * N - 1))
  let det := a * d - b * c
  have hdet : det ≠ 0 := by
    have hpow : Real.powerCos N u ^ (2 * N - 1) * Real.powerCos N u =
        Real.powerCos N u ^ (2 * N) := by rw [← pow_succ, show (2 * N - 1) + 1 = 2 * N by omega]
    have hsum : det = -(turningPointX N E * √(2 * m * E) / (2 * E)) *
        (deriv (Real.powerCos N) u ^ 2 + Real.powerCos N u ^ (2 * N)) := by
      dsimp only [det, a, b, c, d]; rw [← hpow]
      field_simp [(by positivity : (N : ℝ) ≠ 0), hE.ne']; ring
    rw [hsum, Real.deriv_powerCos_sq_add_powerCos_pow hN u, mul_one]
    exact neg_ne_zero.mpr (div_pos (mul_pos (turningPointX_pos N hE)
      (sqrt_pos.mpr (by positivity))) (by positivity)).ne'
  ContinuousLinearEquiv.equivOfInverse
    (mat2CLM a b c d) (mat2CLM (d / det) (-b / det) (-c / det) (a / det))
    (fun ⟨x, y⟩ ↦ by simp only [mat2CLM_apply]; ext <;> dsimp <;> field_simp [hdet] <;> ring)
    (fun ⟨x, y⟩ ↦ by simp only [mat2CLM_apply]; ext <;> dsimp <;> field_simp [hdet] <;> ring)

private lemma hasFDerivAt_mul_prod {f g : ℝ → ℝ} {f' g' E u : ℝ}
    (hf : HasDerivAt f f' E) (hg : HasDerivAt g g' u) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
      ((f' * g u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (f E * g') • ContinuousLinearMap.snd ℝ ℝ ℝ) (E, u) :=
  ((hf.comp_hasFDerivAt (E, u) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul
    (hg.comp_hasFDerivAt (E, u) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by simp [smul_eq_mul]; ring)

private lemma hasStrictFDerivAt_actionAngleMap1D {N : ℕ} (hN : 1 ≤ N) {m E : ℝ}
    (hm : 0 < m) (hE : 0 < E) (u : ℝ) :
    HasStrictFDerivAt (actionAngleMap1D N m)
      ((actionAngleDerivEquiv1D hN hm hE u : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (E, u) := by
  rw [show (actionAngleDerivEquiv1D hN hm hE u : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
    actionAngleJacobian1D N m E u from ContinuousLinearMap.ext fun _ ↦ rfl]
  have hder : ∀ᶠ p in 𝓝 (E, u),
      HasFDerivAt (actionAngleMap1D N m) (actionAngleJacobian1D N m p.1 p.2) p := by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hE] with p hp
    have h2E : 0 < 2 * p.1 := mul_pos two_pos hp
    have h2mE : 0 < 2 * m * p.1 := mul_pos (mul_pos two_pos hm) hp
    have hx_deriv :
        HasDerivAt (turningPointX N) (turningPointX N p.1 / (2 * (N : ℝ) * p.1)) p.1 := by
      have h2 : HasDerivAt (fun e : ℝ ↦ 2 * e) 2 p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul 2
      refine ((h2.rpow_const (p := 1 / (2 * (N : ℝ))) (Or.inl h2E.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun e ↦ (turningPointX_def N e).symm)).congr_deriv ?_
      rw [turningPointX_def, sub_eq_add_neg, rpow_add h2E, rpow_neg_one]
      field_simp [(by positivity : (N : ℝ) ≠ 0), hp.ne']
    have hv_deriv : HasDerivAt (fun e : ℝ ↦ √(2 * m * e)) (√(2 * m * p.1) / (2 * p.1)) p.1 := by
      have h2 : HasDerivAt (fun e : ℝ ↦ 2 * m * e) (2 * m) p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul (2 * m)
      refine (h2.sqrt h2mE.ne').congr_deriv ?_
      have hsq : √(2 * m * p.1) * √(2 * m * p.1) = 2 * m * p.1 := mul_self_sqrt h2mE.le
      field_simp [(sqrt_pos.mpr h2mE).ne', hp.ne']; nlinarith
    refine ((hasFDerivAt_mul_prod hx_deriv (Real.hasDerivAt_powerCos hN p.2)).prodMk
      (hasFDerivAt_mul_prod hv_deriv (Real.hasDerivAt_deriv_powerCos hN p.2))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', actionAngleJacobian1D,
      mat2CLM_apply, smul_eq_mul]
    ext <;> ring
  have htp : ContinuousAt (fun p : ℝ × ℝ ↦ turningPointX N p.1) (E, u) := by
    simp_rw [turningPointX_def]
    exact (continuous_const.mul continuous_fst).continuousAt.rpow_const
      (Or.inl (by positivity : 2 * E ≠ 0))
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder <| continuousAt_mat2CLM
    ((htp.div (continuous_const.mul continuous_fst).continuousAt (by dsimp; positivity)).mul
      ((Real.continuous_powerCos N).comp continuous_snd).continuousAt)
    (htp.mul ((Real.continuous_deriv_powerCos hN).comp continuous_snd).continuousAt)
    ((((continuous_const.mul continuous_fst).sqrt.continuousAt).div
      (continuous_const.mul continuous_fst).continuousAt (by dsimp; positivity)).mul
      ((Real.continuous_deriv_powerCos hN).comp continuous_snd).continuousAt)
    (((continuous_const.mul ((continuous_const.mul continuous_fst).sqrt)).continuousAt.mul
      (((Real.continuous_powerCos N).pow (2 * N - 1)).comp continuous_snd).continuousAt).neg)

private lemma unit_energy_of_powerCos {N : ℕ} (hN : 1 ≤ N) {m E A c u : ℝ}
    (hm : 0 < m) (hE : 0 ≤ E) (hc : A * c ^ (2 * N) = 2 * E) :
    (√(2 * m * E) * deriv (Real.powerCos N) u) ^ 2 / (2 * m) +
        A * (c * Real.powerCos N u) ^ (2 * N) / 2 = E := by
  rw [mul_pow, mul_pow, sq_sqrt (by positivity),
    show 2 * m * E * deriv (Real.powerCos N) u ^ 2 / (2 * m) +
      A * (c ^ (2 * N) * Real.powerCos N u ^ (2 * N)) / 2 =
      E * deriv (Real.powerCos N) u ^ 2 + (A * c ^ (2 * N)) * Real.powerCos N u ^ (2 * N) / 2
      by field_simp [hm.ne'],
    hc, show E * deriv (Real.powerCos N) u ^ 2 + (2 * E) * Real.powerCos N u ^ (2 * N) / 2 =
      E * (deriv (Real.powerCos N) u ^ 2 + Real.powerCos N u ^ (2 * N)) by ring,
    Real.deriv_powerCos_sq_add_powerCos_pow hN u, mul_one]

private lemma localInverse_phaseAngle1D {N : ℕ} (hN : 1 ≤ N) {m q₀ p₀ : ℝ} (hm : 0 < m)
    (hE : 0 < p₀ ^ 2 / (2 * m) + q₀ ^ (2 * N) / 2) :
    let E₀ := p₀ ^ 2 / (2 * m) + q₀ ^ (2 * N) / 2
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt g (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (q₀, p₀) ∧
      g (q₀, p₀) = (E₀, powerPhaseAngle1D N m q₀ p₀) ∧
      L (0, angularSpeedX N m E₀) = (p₀ / m, -((N : ℝ) * q₀ ^ (2 * N - 1))) ∧
      ∀ᶠ qp in 𝓝 (q₀, p₀),
        ∃ k : ℤ, powerPhaseAngle1D N m qp.1 qp.2 =
          (g qp).2 + (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
  set E₀ := p₀ ^ 2 / (2 * m) + q₀ ^ (2 * N) / 2; set u₀ := powerPhaseAngle1D N m q₀ p₀
  have hrecon := powerCos_powerPhaseAngle1D hN hm hE
  change turningPointX N E₀ * Real.powerCos N u₀ = q₀ ∧
    √(2 * m * E₀) * deriv (Real.powerCos N) u₀ = p₀ at hrecon
  have hmap0 : actionAngleMap1D N m (E₀, u₀) = (q₀, p₀) := Prod.ext hrecon.1 hrecon.2
  set L := actionAngleDerivEquiv1D hN hm hE u₀
  have hf := hasStrictFDerivAt_actionAngleMap1D hN hm hE u₀
  set g := hf.localInverse (actionAngleMap1D N m) L (E₀, u₀)
  have hg0 : g (q₀, p₀) = (E₀, u₀) := by have h0 := hf.localInverse_apply_image; rwa [hmap0] at h0
  refine ⟨g, L, by have hg := hf.to_localInverse.hasFDerivAt; rwa [hmap0] at hg, hg0, ?_, ?_⟩
  · have hNpos : (0 : ℝ) < N := by positivity
    rw [show L (0, angularSpeedX N m E₀) =
        (turningPointX N E₀ * deriv (Real.powerCos N) u₀ * angularSpeedX N m E₀,
          -((N : ℝ) * √(2 * m * E₀) * Real.powerCos N u₀ ^ (2 * N - 1)) *
            angularSpeedX N m E₀) by
      change mat2CLM _ _ _ _ (0, angularSpeedX N m E₀) = _
      rw [mat2CLM_apply]; ext <;> dsimp <;> ring]
    ext
    · conv_rhs => rw [← hrecon.2, ← mul_turningPointX_mul_angularSpeedX hN hm hE]
      field_simp [hm.ne']
    · have hcoeff : √(2 * m * E₀) * angularSpeedX N m E₀ = turningPointX N E₀ ^ (2 * N - 1) := by
        have hsum_exp : (1 / 2 : ℝ) + ((N : ℝ) - 1) / (2 * (N : ℝ)) =
            (1 / (2 * (N : ℝ))) * (((2 * N - 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; field_simp [hNpos.ne']; ring
        have hsq : √(2 * m * E₀) = (2 * E₀) ^ (1 / 2 : ℝ) * √m := by
          rw [← sqrt_eq_rpow, ← sqrt_mul (by positivity), show 2 * E₀ * m = 2 * m * E₀ by ring]
        rw [angularSpeedX_def, hsq, show ((2 * E₀) ^ (1 / 2 : ℝ) * √m) *
            ((2 * E₀) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m) =
            (2 * E₀) ^ (1 / 2 : ℝ) * (2 * E₀) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) by
            field_simp [(sqrt_pos.mpr hm).ne'],
          ← rpow_add (by positivity : 0 < 2 * E₀), hsum_exp, rpow_mul (by positivity),
          rpow_natCast, turningPointX_def]
      conv_rhs => rw [← hrecon.1, mul_pow]
      rw [← hcoeff]; ring
  · have hright : ∀ᶠ qp in 𝓝 (q₀, p₀), actionAngleMap1D N m (g qp) = qp := by
      have h := hf.eventually_right_inverse; rwa [hmap0] at h
    have hEpos : ∀ᶠ qp in 𝓝 (q₀, p₀), 0 < (g qp).1 := by
      have hcont : ContinuousAt g (q₀, p₀) := by
        have h := hf.localInverse_continuousAt; rwa [hmap0] at h
      refine (continuous_fst.continuousAt.comp hcont).eventually (lt_mem_nhds ?_)
      change 0 < (g (q₀, p₀)).1; rw [hg0]; exact hE
    filter_upwards [hright, hEpos] with qp hinv hEg
    set E := (g qp).1; set u := (g qp).2
    have hq_eq : turningPointX N E * Real.powerCos N u = qp.1 := congrArg Prod.fst hinv
    have hp_eq : √(2 * m * E) * deriv (Real.powerCos N) u = qp.2 := congrArg Prod.snd hinv
    have hEqp : qp.2 ^ 2 / (2 * m) + qp.1 ^ (2 * N) / 2 = E := by
      rw [← hq_eq, ← hp_eq]; simpa using unit_energy_of_powerCos hN hm hEg.le (A := 1)
        (by rw [one_mul, turningPointX_pow hN hEg.le])
    have hrecon' := powerCos_powerPhaseAngle1D hN hm (hEqp.symm ▸ hEg)
    dsimp only at hrecon'; rw [hEqp] at hrecon'
    exact (powerCos_eq_and_deriv_eq_iff hN _ _).1
      ⟨mul_left_cancel₀ (turningPointX_pos N hEg).ne' (hrecon'.1.trans hq_eq.symm),
       mul_left_cancel₀ (sqrt_pos.mpr (by positivity : 0 < 2 * m * E)).ne'
         (hrecon'.2.trans hp_eq.symm)⟩

/-! ### Phase angles `(θ_x, θ_y)` and particular integrals `I^{(N,p,q)}_{Δ,c}`,
`I^{(N,p,q)}_{Δ,s}` -/

/-- Action-angle phase `θ_x ∈ [0, 4 K_N)` on `PhaseSpace`. -/
noncomputable def phaseAngleX (N : ℕ) (m : ℝ) (z : PhaseSpace) : ℝ :=
  powerPhaseAngle1D N m (posX z) (momX z)

/-- Unfolding lemma for `phaseAngleX`. -/
theorem phaseAngleX_def (N : ℕ) (m : ℝ) (z : PhaseSpace) :
    phaseAngleX N m z = powerPhaseAngle1D N m (posX z) (momX z) := by rw [phaseAngleX]

/-- Action-angle phase `θ_y ∈ [0, 4 K_N)` on `PhaseSpace`, defined via the canonical scaling
`(A^{1/(2N)} y, A^{-1/(2N)} p_y)` with effective mass `m / A^{1/N}`. -/
noncomputable def phaseAngleY (N : ℕ) (m A : ℝ) (z : PhaseSpace) : ℝ :=
  powerPhaseAngle1D N (m / A ^ (1 / (N : ℝ)))
    (A ^ (1 / (2 * (N : ℝ))) * posY z) (A ^ (-(1 / (2 * (N : ℝ)))) * momY z)

/-- Unfolding lemma for `phaseAngleY`. -/
theorem phaseAngleY_def (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    phaseAngleY N m A z =
      powerPhaseAngle1D N (m / A ^ (1 / (N : ℝ)))
        (A ^ (1 / (2 * (N : ℝ))) * posY z) (A ^ (-(1 / (2 * (N : ℝ)))) * momY z) := by
  rw [phaseAngleY]

private lemma rescaledY_energy_eq {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    (z : PhaseSpace) :
    (A ^ (-(1 / (2 * (N : ℝ)))) * momY z) ^ 2 / (2 * (m / A ^ (1 / (N : ℝ)))) +
        (A ^ (1 / (2 * (N : ℝ))) * posY z) ^ (2 * N) / 2 =
      partialEnergyY N m A z := by
  obtain ⟨_, _, hdA_sq, hcA_pow, _⟩ := scale_rpow_ids hN hA
  rw [mul_pow, mul_pow, hcA_pow, hdA_sq, partialEnergyY_def]
  field_simp [hm.ne', (rpow_pos_of_pos hA (1 / (N : ℝ))).ne']

/-- Phase-space reconstruction of `(x, p_x)` from `phaseAngleX`. -/
theorem powerCos_phaseAngleX {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z) :
    turningPointX N (partialEnergyX N m z) * Real.powerCos N (phaseAngleX N m z) = posX z ∧
      √(2 * m * partialEnergyX N m z) * deriv (Real.powerCos N) (phaseAngleX N m z) = momX z := by
  have hEx' : 0 < momX z ^ 2 / (2 * m) + posX z ^ (2 * N) / 2 := by rwa [← partialEnergyX_def]
  simpa only [← partialEnergyX_def, phaseAngleX_def] using powerCos_powerPhaseAngle1D hN hm hEx'

/-- Phase-space reconstruction of `(y, p_y)` from `phaseAngleY`. -/
theorem powerCos_phaseAngleY {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {z : PhaseSpace} (hEy : 0 < partialEnergyY N m A z) :
    turningPointY N A (partialEnergyY N m A z) * Real.powerCos N (phaseAngleY N m A z) =
        posY z ∧
      √(2 * m * partialEnergyY N m A z) * deriv (Real.powerCos N) (phaseAngleY N m A z) =
        momY z := by
  set mt := m / A ^ (1 / (N : ℝ))
  have hmt : 0 < mt := div_pos hm (rpow_pos_of_pos hA _)
  have hEy' : 0 < (A ^ (-(1 / (2 * (N : ℝ)))) * momY z) ^ 2 / (2 * mt) +
      (A ^ (1 / (2 * (N : ℝ))) * posY z) ^ (2 * N) / 2 := by rwa [rescaledY_energy_eq hN hm hA z]
  have hrec := powerCos_powerPhaseAngle1D hN hmt hEy'
  dsimp only at hrec; rw [rescaledY_energy_eq hN hm hA z] at hrec
  obtain ⟨hcdA, _, hdA_sq, _, _⟩ := scale_rpow_ids hN hA
  have hm_id : √(2 * m * partialEnergyY N m A z) =
      A ^ (1 / (2 * (N : ℝ))) * √(2 * mt * partialEnergyY N m A z) := by
    have hmt_E : √(2 * mt * partialEnergyY N m A z) =
        A ^ (-(1 / (2 * (N : ℝ)))) * √(2 * m * partialEnergyY N m A z) := by
      rw [← sqrt_sq (rpow_pos_of_pos hA _).le, ← sqrt_mul (by positivity)]
      congr 1; dsimp only [mt]; rw [hdA_sq]; ring
    rw [hmt_E, ← mul_assoc, hcdA, one_mul]
  exact ⟨by rw [turningPointY_eq_mul N hA hEy.le, phaseAngleY_def, mul_assoc, hrec.1, ← mul_assoc,
      mul_comm (A ^ (-(1 / (2 * (N : ℝ))))), hcdA, one_mul],
    by rw [hm_id, phaseAngleY_def, mul_assoc, hrec.2, ← mul_assoc, hcdA, one_mul]⟩

private lemma addCircle_coe_add_int_mul {P : ℝ} (u : ℝ) (k : ℤ) :
    ((u + (k : ℝ) * P : ℝ) : AddCircle P) = (u : AddCircle P) := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

private lemma addCircle_phaseAngle_trajectory {N : ℕ} (hN : 1 ≤ N) (θ q p : ℝ → ℝ)
    {c M α φ : ℝ} (hc : c ≠ 0) (hM : M ≠ 0)
    (hrec : ∀ s, c * Real.powerCos N (θ s) = q s ∧ M * deriv (Real.powerCos N) (θ s) = p s)
    (hqp : ∀ s, q s = c * Real.powerCos N (α * s + φ) ∧
      p s = M * deriv (Real.powerCos N) (α * s + φ)) (t : ℝ) :
    (θ t : AddCircle (4 * Real.powerCosQuarterPeriod N)) =
      (θ 0 : AddCircle (4 * Real.powerCosQuarterPeriod N)) +
        ((α * t : ℝ) : AddCircle (4 * Real.powerCosQuarterPeriod N)) := by
  have hmatch : ∀ s : ℝ, ∃ k : ℤ,
      θ s = (α * s + φ) + (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := fun s ↦
    (powerCos_eq_and_deriv_eq_iff hN _ _).1
      ⟨mul_left_cancel₀ hc ((hrec s).1.trans (hqp s).1),
        mul_left_cancel₀ hM ((hrec s).2.trans (hqp s).2)⟩
  obtain ⟨k0, hk0⟩ := hmatch 0; obtain ⟨kt, hkt⟩ := hmatch t
  rw [mul_zero, zero_add] at hk0
  rw [hkt, hk0, addCircle_coe_add_int_mul, addCircle_coe_add_int_mul,
    add_comm (α * t) φ, AddCircle.coe_add]

/-- Linear evolution of `θ_x` on the circle `AddCircle (4 K_N)` along every Hamiltonian
trajectory with `E_x > 0`. -/
theorem phaseAngleX_trajectory {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ)
    (hEx : 0 < partialEnergyX N m (γ 0)) (t : ℝ) :
    (phaseAngleX N m (γ t) : AddCircle (4 * Real.powerCosQuarterPeriod N)) =
      (phaseAngleX N m (γ 0) : AddCircle (4 * Real.powerCosQuarterPeriod N)) +
        ((angularSpeedX N m (partialEnergyX N m (γ 0)) * t : ℝ) :
          AddCircle (4 * Real.powerCosQuarterPeriod N)) := by
  obtain ⟨φx, hφx⟩ := exists_powerCos_posX_trajectory hN hm hγ hEx
  exact addCircle_phaseAngle_trajectory hN (fun s ↦ phaseAngleX N m (γ s))
    (fun s ↦ posX (γ s)) (fun s ↦ momX (γ s)) (turningPointX_pos N hEx).ne'
    (sqrt_pos.mpr (by positivity : 0 < 2 * m * partialEnergyX N m (γ 0))).ne' (fun s ↦ by
      have hrec := powerCos_phaseAngleX hN hm (partialEnergyX_const_of_trajectory hγ s ▸ hEx)
      rwa [partialEnergyX_const_of_trajectory hγ s] at hrec) hφx t

/-- Linear evolution of `θ_y` on the circle `AddCircle (4 K_N)` along every Hamiltonian
trajectory with `E_y > 0`. -/
theorem phaseAngleY_trajectory {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ)
    (hEy : 0 < partialEnergyY N m A (γ 0)) (t : ℝ) :
    (phaseAngleY N m A (γ t) : AddCircle (4 * Real.powerCosQuarterPeriod N)) =
      (phaseAngleY N m A (γ 0) : AddCircle (4 * Real.powerCosQuarterPeriod N)) +
        ((angularSpeedY N m A (partialEnergyY N m A (γ 0)) * t : ℝ) :
          AddCircle (4 * Real.powerCosQuarterPeriod N)) := by
  obtain ⟨φy, hφy⟩ := exists_powerCos_posY_trajectory hN hm hA hγ hEy
  exact addCircle_phaseAngle_trajectory hN (fun s ↦ phaseAngleY N m A (γ s))
    (fun s ↦ posY (γ s)) (fun s ↦ momY (γ s)) (turningPointY_pos N hA hEy).ne'
    (sqrt_pos.mpr (by positivity : 0 < 2 * m * partialEnergyY N m A (γ 0))).ne' (fun s ↦ by
      have hrec := powerCos_phaseAngleY hN hm hA (partialEnergyY_const_of_trajectory hγ s ▸ hEy)
      rwa [partialEnergyY_const_of_trajectory hγ s] at hrec) hφy t

/-- Single-valued cosine particular integral
`I^{(N,p,q)}_{Δ,c}(z) = cos((π / (2 K_N)) * (p θ_y(z) - q θ_x(z) - Δ))`. -/
noncomputable def resonantPhaseCos (N p q : ℕ) (m A Δ : ℝ) (z : PhaseSpace) : ℝ :=
  Real.cos (π / (2 * Real.powerCosQuarterPeriod N) *
    ((p : ℝ) * phaseAngleY N m A z - (q : ℝ) * phaseAngleX N m z - Δ))

/-- Unfolding lemma for `resonantPhaseCos`. -/
theorem resonantPhaseCos_def (N p q : ℕ) (m A Δ : ℝ) (z : PhaseSpace) :
    resonantPhaseCos N p q m A Δ z =
      Real.cos (π / (2 * Real.powerCosQuarterPeriod N) *
        ((p : ℝ) * phaseAngleY N m A z - (q : ℝ) * phaseAngleX N m z - Δ)) := by
  rw [resonantPhaseCos]

/-- Single-valued sine particular integral
`I^{(N,p,q)}_{Δ,s}(z) = sin((π / (2 K_N)) * (p θ_y(z) - q θ_x(z) - Δ))`. -/
noncomputable def resonantPhaseSin (N p q : ℕ) (m A Δ : ℝ) (z : PhaseSpace) : ℝ :=
  Real.sin (π / (2 * Real.powerCosQuarterPeriod N) *
    ((p : ℝ) * phaseAngleY N m A z - (q : ℝ) * phaseAngleX N m z - Δ))

/-- Unfolding lemma for `resonantPhaseSin`. -/
theorem resonantPhaseSin_def (N p q : ℕ) (m A Δ : ℝ) (z : PhaseSpace) :
    resonantPhaseSin N p q m A Δ z =
      Real.sin (π / (2 * Real.powerCosQuarterPeriod N) *
        ((p : ℝ) * phaseAngleY N m A z - (q : ℝ) * phaseAngleX N m z - Δ)) := by
  rw [resonantPhaseSin]

/-- Pythagorean identity `(I^{(N,p,q)}_{Δ,c})^2 + (I^{(N,p,q)}_{Δ,s})^2 = 1`. -/
theorem resonantPhaseCos_sq_add_resonantPhaseSin_sq (N p q : ℕ) (m A Δ : ℝ) (z : PhaseSpace) :
    resonantPhaseCos N p q m A Δ z ^ 2 + resonantPhaseSin N p q m A Δ z ^ 2 = 1 :=
  resonantPhaseCos_def N p q m A Δ z ▸ resonantPhaseSin_def N p q m A Δ z ▸
    Real.cos_sq_add_sin_sq _

private lemma trig_shift_of_mod_period {N : ℕ} (hN : 1 ≤ N) (p q : ℕ) (Δ ax ay bx by_ : ℝ)
    (hx : ∃ kx : ℤ, ax = bx + (kx : ℝ) * (4 * Real.powerCosQuarterPeriod N))
    (hy : ∃ ky : ℤ, ay = by_ + (ky : ℝ) * (4 * Real.powerCosQuarterPeriod N)) :
    Real.cos (π / (2 * Real.powerCosQuarterPeriod N) * ((p : ℝ) * ay - (q : ℝ) * ax - Δ)) =
        Real.cos (π / (2 * Real.powerCosQuarterPeriod N) * ((p : ℝ) * by_ - (q : ℝ) * bx - Δ)) ∧
      Real.sin (π / (2 * Real.powerCosQuarterPeriod N) * ((p : ℝ) * ay - (q : ℝ) * ax - Δ)) =
        Real.sin (π / (2 * Real.powerCosQuarterPeriod N) *
          ((p : ℝ) * by_ - (q : ℝ) * bx - Δ)) := by
  obtain ⟨kx, rfl⟩ := hx; obtain ⟨ky, rfl⟩ := hy
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  have hshift :
      π / (2 * Real.powerCosQuarterPeriod N) *
          ((p : ℝ) * (by_ + (ky : ℝ) * (4 * Real.powerCosQuarterPeriod N)) -
            (q : ℝ) * (bx + (kx : ℝ) * (4 * Real.powerCosQuarterPeriod N)) - Δ) =
        π / (2 * Real.powerCosQuarterPeriod N) * ((p : ℝ) * by_ - (q : ℝ) * bx - Δ) +
          (((p : ℤ) * ky - (q : ℤ) * kx : ℤ) : ℝ) * (2 * π) := by
    push_cast; field_simp [hK]; ring
  rw [hshift]; exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

private lemma hasFDerivAt_resonantPhase_aux {N : ℕ} (hN : 1 ≤ N) (p q : ℕ) {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z₀ : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z₀) (hEy : 0 < partialEnergyY N m A z₀) :
    ∃ (dψ : PhaseSpace →L[ℝ] ℝ),
      HasFDerivAt (resonantPhaseCos N p q m A Δ)
        ((-resonantPhaseSin N p q m A Δ z₀) • dψ) z₀ ∧
      HasFDerivAt (resonantPhaseSin N p q m A Δ)
        ((resonantPhaseCos N p q m A Δ z₀) • dψ) z₀ ∧
      dψ ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (anisoPowerHamiltonian N m A) z₀) =
        (p : ℝ) * angularFreqY N m A (partialEnergyY N m A z₀) -
          (q : ℝ) * angularFreqX N m (partialEnergyX N m z₀) := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  have hEx' : 0 < momX z₀ ^ 2 / (2 * m) + posX z₀ ^ (2 * N) / 2 := by rwa [← partialEnergyX_def]
  obtain ⟨gx, Lx, hgx_der, hgx_0, hLx_flow, hgx_ev⟩ := localInverse_phaseAngle1D hN hm hEx'
  rw [← partialEnergyX_def] at hLx_flow
  set mt := m / A ^ (1 / (N : ℝ))
  have hmt : 0 < mt := div_pos hm (rpow_pos_of_pos hA _)
  have hEy' :
      0 < (A ^ (-(1 / (2 * (N : ℝ)))) * momY z₀) ^ 2 / (2 * mt) +
        (A ^ (1 / (2 * (N : ℝ))) * posY z₀) ^ (2 * N) / 2 := by
    rwa [rescaledY_energy_eq hN hm hA z₀]
  obtain ⟨gy, Ly, hgy_der, hgy_0, hLy_flow, hgy_ev⟩ := localInverse_phaseAngle1D hN hmt hEy'
  rw [rescaledY_energy_eq hN hm hA z₀] at hLy_flow
  let projX : PhaseSpace →L[ℝ] (ℝ × ℝ) := posXCLM.prod momXCLM
  let scaleY : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    mat2CLM (A ^ (1 / (2 * (N : ℝ)))) 0 0 (A ^ (-(1 / (2 * (N : ℝ)))))
  let projY : PhaseSpace →L[ℝ] (ℝ × ℝ) := scaleY.comp (posYCLM.prod momYCLM)
  have hpx0 : projX z₀ = (posX z₀, momX z₀) := by simp [projX]
  have hpy0 : projY z₀ =
      (A ^ (1 / (2 * (N : ℝ))) * posY z₀, A ^ (-(1 / (2 * (N : ℝ)))) * momY z₀) := by
    simp only [projY, scaleY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      posYCLM_apply, momYCLM_apply, mat2CLM_apply]
    ext <;> dsimp <;> ring
  let θx_loc : PhaseSpace → ℝ := fun z ↦ (gx (projX z)).2
  let θy_loc : PhaseSpace → ℝ := fun z ↦ (gy (projY z)).2
  let ψ_loc : PhaseSpace → ℝ := fun z ↦
    π / (2 * Real.powerCosQuarterPeriod N) * ((p : ℝ) * θy_loc z - (q : ℝ) * θx_loc z - Δ)
  set dx := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((Lx.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp projX)
  set dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((Ly.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp projY)
  set dψ := (π / (2 * Real.powerCosQuarterPeriod N)) • ((p : ℝ) • dy - (q : ℝ) • dx)
  have hθx_der : HasFDerivAt θx_loc dx z₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp _
      ((hpx0 ▸ hgx_der).comp z₀ projX.hasFDerivAt)
  have hθy_der : HasFDerivAt θy_loc dy z₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp _
      ((hpy0 ▸ hgy_der).comp z₀ projY.hasFDerivAt)
  have hψ_der : HasFDerivAt ψ_loc dψ z₀ :=
    ((((((hθy_der.const_smul (p : ℝ)).sub (hθx_der.const_smul (q : ℝ))).sub_const Δ).const_smul
      (π / (2 * Real.powerCosQuarterPeriod N))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [ψ_loc, smul_eq_mul])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [dψ]))
  have hψ_0 : ψ_loc z₀ = π / (2 * Real.powerCosQuarterPeriod N) *
      ((p : ℝ) * phaseAngleY N m A z₀ - (q : ℝ) * phaseAngleX N m z₀ - Δ) := by
    dsimp only [ψ_loc, θx_loc, θy_loc]
    rw [hpx0, hpy0, hgx_0, hgy_0, phaseAngleX_def, phaseAngleY_def]
  have hpx_ev : ∀ᶠ z in 𝓝 z₀, ∃ kx : ℤ,
      phaseAngleX N m z = θx_loc z + (kx : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
    filter_upwards [(hpx0 ▸ projX.continuous.continuousAt.tendsto).eventually hgx_ev] with z hz
    simpa [θx_loc, projX, phaseAngleX_def] using hz
  have hpy_ev : ∀ᶠ z in 𝓝 z₀, ∃ ky : ℤ,
      phaseAngleY N m A z = θy_loc z + (ky : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
    filter_upwards [(hpy0 ▸ projY.continuous.continuousAt.tendsto).eventually hgy_ev] with z hz
    simpa [θy_loc, projY, scaleY, mat2CLM_apply, phaseAngleY_def, mt] using hz
  have hev_pair : ∀ᶠ z in 𝓝 z₀,
      Real.cos (ψ_loc z) = resonantPhaseCos N p q m A Δ z ∧
      Real.sin (ψ_loc z) = resonantPhaseSin N p q m A Δ z := by
    filter_upwards [hpx_ev, hpy_ev] with z hx hy
    have htr := trig_shift_of_mod_period hN p q Δ _ _ (θx_loc z) (θy_loc z) hx hy
    rw [resonantPhaseCos_def, resonantPhaseSin_def]; exact ⟨htr.1.symm, htr.2.symm⟩
  refine ⟨dψ, ?_, ?_, ?_⟩
  · refine (((Real.hasDerivAt_cos (ψ_loc z₀)).comp_hasFDerivAt z₀ hψ_der).congr_of_eventuallyEq
      (hev_pair.mono fun _ h ↦ h.1.symm)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul, resonantPhaseSin_def, ← hψ_0]
  · refine (((Real.hasDerivAt_sin (ψ_loc z₀)).comp_hasFDerivAt z₀ hψ_der).congr_of_eventuallyEq
      (hev_pair.mono fun _ h ↦ h.2.symm)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul, resonantPhaseCos_def, ← hψ_0]
  · set XH := (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (anisoPowerHamiltonian N m A) z₀
    have hXH : XH = phasePoint (momX z₀ / m) (momY z₀ / m)
        (-((N : ℝ) * posX z₀ ^ (2 * N - 1))) (-(A * (N : ℝ) * posY z₀ ^ (2 * N - 1))) :=
      hamiltonianVectorField_anisoPowerHamiltonian N m A z₀
    have hdx_XH : dx XH = angularSpeedX N m (partialEnergyX N m z₀) := by
      dsimp only [dx]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe]
      rw [show projX XH = (momX z₀ / m, -((N : ℝ) * posX z₀ ^ (2 * N - 1))) by
          rw [hXH]; simp [projX], ← hLx_flow, Lx.symm_apply_apply]
    have hdy_XH : dy XH = angularSpeedY N m A (partialEnergyY N m A z₀) := by
      obtain ⟨hcd, hsq, _, _, hcA_pow⟩ := scale_rpow_ids hN hA
      have hAr : A ^ (1 / (N : ℝ)) ≠ 0 := (rpow_pos_of_pos hA _).ne'
      have hpY : projY XH = ((A ^ (-(1 / (2 * (N : ℝ)))) * momY z₀) / mt,
            -((N : ℝ) * (A ^ (1 / (2 * (N : ℝ))) * posY z₀) ^ (2 * N - 1))) := by
        rw [hXH]; simp only [projY, scaleY, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, posYCLM_apply, momYCLM_apply, posY_phasePoint,
          momY_phasePoint, mat2CLM_apply]
        ext
        · dsimp only [mt]; rw [show A ^ (1 / (2 * (N : ℝ))) * (momY z₀ / m) + 0 * _ =
              (A ^ (1 / (2 * (N : ℝ))) * (A ^ (1 / (2 * (N : ℝ))) *
                A ^ (-(1 / (2 * (N : ℝ)))))) * momY z₀ / m by rw [hcd, mul_one]; ring,
            ← mul_assoc, hsq]; field_simp [hm.ne', hAr]
        · dsimp only; rw [mul_pow, hcA_pow]; ring
      dsimp only [dy]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe]
      rw [hpY, ← hLy_flow, Ly.symm_apply_apply, angularSpeedX_rescaled_eq_angularSpeedY hm hA N]
    dsimp only [dψ]; simp only [smul_apply, sub_apply, smul_eq_mul, hdx_XH, hdy_XH]
    rw [mul_sub, mul_left_comm _ (p : ℝ), show π / (2 * Real.powerCosQuarterPeriod N) *
        angularSpeedY N m A (partialEnergyY N m A z₀) =
        angularFreqY N m A (partialEnergyY N m A z₀) by
      rw [angularSpeedY_eq_mul_angularFreqY hN m A hEy.le]; field_simp [pi_ne_zero, hK],
      mul_left_comm _ (q : ℝ), show π / (2 * Real.powerCosQuarterPeriod N) *
        angularSpeedX N m (partialEnergyX N m z₀) =
        angularFreqX N m (partialEnergyX N m z₀) by
      rw [angularSpeedX_eq_mul_angularFreqX hN m hEx.le]; field_simp [pi_ne_zero, hK]]

/-- Smooth differentiability of `resonantPhaseCos` at every point of `{H_x > 0 ∧ H_y > 0}`,
including turning points `p_x = 0` or `p_y = 0`. -/
theorem differentiableAt_resonantPhaseCos {N : ℕ} (hN : 1 ≤ N) (p q : ℕ) {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z) (hEy : 0 < partialEnergyY N m A z) :
    DifferentiableAt ℝ (resonantPhaseCos N p q m A Δ) z :=
  (hasFDerivAt_resonantPhase_aux hN p q hm hA Δ hEx hEy).choose_spec.1.differentiableAt

/-- Smooth differentiability of `resonantPhaseSin` at every point of `{H_x > 0 ∧ H_y > 0}`,
including turning points `p_x = 0` or `p_y = 0`. -/
theorem differentiableAt_resonantPhaseSin {N : ℕ} (hN : 1 ≤ N) (p q : ℕ) {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z) (hEy : 0 < partialEnergyY N m A z) :
    DifferentiableAt ℝ (resonantPhaseSin N p q m A Δ) z :=
  (hasFDerivAt_resonantPhase_aux hN p q hm hA Δ hEx hEy).choose_spec.2.1.differentiableAt

/-- Exact Poisson bracket `{H^{(N)}, I^{(N,p,q)}_{Δ,c}} = (p Ω_y - q Ω_x) I^{(N,p,q)}_{Δ,s}` on
`{H_x > 0 ∧ H_y > 0}`. -/
theorem poissonBracket_anisoPowerHamiltonian_resonantPhaseCos {N : ℕ} (hN : 1 ≤ N)
    (p q : ℕ) {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z) (hEy : 0 < partialEnergyY N m A z) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m A) (resonantPhaseCos N p q m A Δ) z =
      ((p : ℝ) * angularFreqY N m A (partialEnergyY N m A z) -
          (q : ℝ) * angularFreqX N m (partialEnergyX N m z)) *
        resonantPhaseSin N p q m A Δ z := by
  obtain ⟨_, hcos, _, hdψ⟩ := hasFDerivAt_resonantPhase_aux hN p q hm hA Δ hEx hEy
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hcos.fderiv]
  simp only [smul_apply, smul_eq_mul, neg_mul, neg_neg, hdψ]; ring

/-- Exact Poisson bracket `{H^{(N)}, I^{(N,p,q)}_{Δ,s}} = -(p Ω_y - q Ω_x) I^{(N,p,q)}_{Δ,c}`
on `{H_x > 0 ∧ H_y > 0}`. -/
theorem poissonBracket_anisoPowerHamiltonian_resonantPhaseSin {N : ℕ} (hN : 1 ≤ N)
    (p q : ℕ) {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z) (hEy : 0 < partialEnergyY N m A z) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m A) (resonantPhaseSin N p q m A Δ) z =
      -((p : ℝ) * angularFreqY N m A (partialEnergyY N m A z) -
          (q : ℝ) * angularFreqX N m (partialEnergyX N m z)) *
        resonantPhaseCos N p q m A Δ z := by
  obtain ⟨_, _, hsin, hdψ⟩ := hasFDerivAt_resonantPhase_aux hN p q hm hA Δ hEx hEy
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hsin.fderiv]
  simp only [smul_apply, smul_eq_mul, hdψ]; ring

/-- Sum-of-squares Poisson bracket identity:
`{H^{(N)}, I_c}^2 + {H^{(N)}, I_s}^2 = (p Ω_y - q Ω_x)^2`. -/
theorem poissonBracket_resonantPhaseCos_sq_add_sin_sq {N : ℕ} (hN : 1 ≤ N) (p q : ℕ)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z) (hEy : 0 < partialEnergyY N m A z) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseCos N p q m A Δ) z ^ 2 +
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseSin N p q m A Δ) z ^ 2 =
      ((p : ℝ) * angularFreqY N m A (partialEnergyY N m A z) -
        (q : ℝ) * angularFreqX N m (partialEnergyX N m z)) ^ 2 := by
  rw [poissonBracket_anisoPowerHamiltonian_resonantPhaseCos hN p q hm hA Δ hEx hEy,
    poissonBracket_anisoPowerHamiltonian_resonantPhaseSin hN p q hm hA Δ hEx hEy]
  set ω := (p : ℝ) * angularFreqY N m A (partialEnergyY N m A z) -
      (q : ℝ) * angularFreqX N m (partialEnergyX N m z)
  rw [show (ω * resonantPhaseSin N p q m A Δ z) ^ 2 + (-ω * resonantPhaseCos N p q m A Δ z) ^ 2 =
      ω ^ 2 * (resonantPhaseCos N p q m A Δ z ^ 2 + resonantPhaseSin N p q m A Δ z ^ 2) by ring,
    resonantPhaseCos_sq_add_resonantPhaseSin_sq, mul_one]

/-- Equivalence between vanishing of both particular-integral Poisson brackets and the `p : q`
nonlinear resonance condition `Ω_x / Ω_y = p / q` on `{H_x > 0 ∧ H_y > 0}`. -/
theorem poissonBracket_resonantPhase_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (p q : ℕ) (hq : q ≠ 0)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z) (hEy : 0 < partialEnergyY N m A z) :
    ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseCos N p q m A Δ) z = 0 ∧
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseSin N p q m A Δ) z = 0) ↔
      angularFreqX N m (partialEnergyX N m z) /
          angularFreqY N m A (partialEnergyY N m A z) =
        (p : ℝ) / (q : ℝ) := by
  have hΩy := angularFreqY_pos hN hm hA hEy; have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hsq := poissonBracket_resonantPhaseCos_sq_add_sin_sq hN p q hm hA Δ hEx hEy
  refine ⟨fun ⟨hc, hs⟩ ↦ ?_, fun hrat ↦ ?_⟩
  · rw [hc, hs, zero_pow two_ne_zero, zero_add] at hsq
    have hω := sq_eq_zero_iff.mp hsq.symm; field_simp [hΩy.ne', hqR]; linarith
  · have hω : (p : ℝ) * angularFreqY N m A (partialEnergyY N m A z) -
        (q : ℝ) * angularFreqX N m (partialEnergyX N m z) = 0 := by
      linarith [(div_eq_div_iff hΩy.ne' hqR).1 hrat]
    rw [poissonBracket_anisoPowerHamiltonian_resonantPhaseCos hN p q hm hA Δ hEx hEy,
      poissonBracket_anisoPowerHamiltonian_resonantPhaseSin hN p q hm hA Δ hEx hEy, hω]; simp

/-- Conservation of `I^{(N,p,q)}_{Δ,c}` and `I^{(N,p,q)}_{Δ,s}` along any resonant Hamiltonian
trajectory satisfying `p Ω_y = q Ω_x`. -/
theorem resonantPhase_const_of_trajectory_of_resonant {N : ℕ} (hN : 1 ≤ N) (p q : ℕ)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m A γ)
    (hEx : 0 < partialEnergyX N m (γ 0)) (hEy : 0 < partialEnergyY N m A (γ 0))
    (hres : (p : ℝ) * angularFreqY N m A (partialEnergyY N m A (γ 0)) =
        (q : ℝ) * angularFreqX N m (partialEnergyX N m (γ 0)))
    (t : ℝ) :
    resonantPhaseCos N p q m A Δ (γ t) = resonantPhaseCos N p q m A Δ (γ 0) ∧
      resonantPhaseSin N p q m A Δ (γ t) = resonantPhaseSin N p q m A Δ (γ 0) := by
  have hExs := fun s ↦ partialEnergyX_const_of_trajectory hγ s ▸ hEx
  have hEys := fun s ↦ partialEnergyY_const_of_trajectory hγ s ▸ hEy
  have hc_d : ∀ s : ℝ, HasDerivAt (resonantPhaseCos N p q m A Δ ∘ γ) 0 s := fun s ↦ by
    have hd := hasDerivAt_comp_trajectory_eq_neg_poissonBracket hγ
      (differentiableAt_resonantPhaseCos hN p q hm hA Δ (hExs s) (hEys s))
    rwa [poissonBracket_anisoPowerHamiltonian_resonantPhaseCos hN p q hm hA Δ (hExs s) (hEys s),
      partialEnergyX_const_of_trajectory hγ s, partialEnergyY_const_of_trajectory hγ s,
      hres, sub_self, zero_mul, neg_zero] at hd
  have hs_d : ∀ s : ℝ, HasDerivAt (resonantPhaseSin N p q m A Δ ∘ γ) 0 s := fun s ↦ by
    have hd := hasDerivAt_comp_trajectory_eq_neg_poissonBracket hγ
      (differentiableAt_resonantPhaseSin hN p q hm hA Δ (hExs s) (hEys s))
    rwa [poissonBracket_anisoPowerHamiltonian_resonantPhaseSin hN p q hm hA Δ (hExs s) (hEys s),
      partialEnergyX_const_of_trajectory hγ s, partialEnergyY_const_of_trajectory hγ s,
      hres, sub_self, neg_zero, zero_mul, neg_zero] at hd
  exact ⟨is_const_of_deriv_eq_zero (fun s ↦ (hc_d s).differentiableAt) (fun s ↦ (hc_d s).deriv)
      t 0,
    is_const_of_deriv_eq_zero (fun s ↦ (hs_d s).differentiableAt) (fun s ↦ (hs_d s).deriv) t 0⟩

private lemma exists_torusPoint_lin {N : ℕ} (hN : 2 ≤ N) (p q : ℕ) (hpq : p ≠ 0 ∨ q ≠ 0)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ τ : ℝ) :
    ∃ z : PhaseSpace, 0 < partialEnergyX N m z ∧ 0 < partialEnergyY N m A z ∧
      (p : ℝ) * angularFreqY N m A (partialEnergyY N m A z) -
        (q : ℝ) * angularFreqX N m (partialEnergyX N m z) ≠ 0 ∧
      resonantPhaseCos N p q m A Δ z = Real.cos (π / (2 * Real.powerCosQuarterPeriod N) * τ) ∧
      resonantPhaseSin N p q m A Δ z = Real.sin (π / (2 * Real.powerCosQuarterPeriod N) * τ) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Ex, Ey, hEx, hEy, hω⟩ : ∃ Ex Ey : ℝ, 0 < Ex ∧ 0 < Ey ∧
      (p : ℝ) * angularFreqY N m A Ey - (q : ℝ) * angularFreqX N m Ex ≠ 0 := by
    by_cases h1 : (p : ℝ) * angularFreqY N m A 1 - (q : ℝ) * angularFreqX N m 1 ≠ 0
    · exact ⟨1, 1, one_pos, one_pos, h1⟩
    · push Not at h1
      have hωy1 := angularFreqY_pos hN1 hm hA one_pos
      have hq0 : q ≠ 0 := fun hqz ↦ by
        subst hqz; simp only [Nat.cast_zero, zero_mul, sub_zero] at h1
        rcases hpq with hp0 | h0
        · exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)) hωy1).ne' h1
        · exact absurd rfl h0
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have hωx_lt : angularFreqX N m 1 < angularFreqX N m 2 := by
        rw [angularFreqX_def, angularFreqX_def, one_rpow, mul_one]
        exact div_lt_div_of_pos_right (lt_mul_of_one_lt_right (freqScaleConst_pos hN1)
          (one_lt_rpow one_lt_two (by positivity))) (sqrt_pos.mpr hm)
      have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      exact ⟨2, 1, two_pos, one_pos, by nlinarith⟩
  obtain ⟨ux, uy, hlin⟩ : ∃ ux uy : ℝ, (p : ℝ) * uy - (q : ℝ) * ux - Δ = τ := by
    rcases hpq with hp | hq
    · exact ⟨0, (Δ + τ) / p, by field_simp [(Nat.cast_ne_zero.mpr hp : (p : ℝ) ≠ 0)]; ring⟩
    · exact ⟨-(Δ + τ) / q, 0, by field_simp [(Nat.cast_ne_zero.mpr hq : (q : ℝ) ≠ 0)]; ring⟩
  set z := phasePoint (turningPointX N Ex * Real.powerCos N ux)
    (turningPointY N A Ey * Real.powerCos N uy)
    (√(2 * m * Ex) * deriv (Real.powerCos N) ux) (√(2 * m * Ey) * deriv (Real.powerCos N) uy)
  have hEx_z : partialEnergyX N m z = Ex := by
    rw [partialEnergyX_phasePoint]; simpa using unit_energy_of_powerCos hN1 hm hEx.le (A := 1)
      (by rw [one_mul, turningPointX_pow hN1 hEx.le])
  have hEy_z : partialEnergyY N m A z = Ey := by
    rw [partialEnergyY_phasePoint]; exact unit_energy_of_powerCos hN1 hm hEy.le
      (by rw [turningPointY_pow hN1 hA hEy.le]; field_simp [hA.ne'])
  have hrecX := hEx_z ▸ powerCos_phaseAngleX hN1 hm (hEx_z.symm ▸ hEx)
  have hrecY := hEy_z ▸ powerCos_phaseAngleY hN1 hm hA (hEy_z.symm ▸ hEy)
  have hkx := (powerCos_eq_and_deriv_eq_iff hN1 _ _).1
    ⟨mul_left_cancel₀ (turningPointX_pos N hEx).ne' (hrecX.1.trans (posX_phasePoint _ _ _ _)),
      mul_left_cancel₀ (sqrt_pos.mpr (by positivity : 0 < 2 * m * Ex)).ne'
        (hrecX.2.trans (momX_phasePoint _ _ _ _))⟩
  have hky := (powerCos_eq_and_deriv_eq_iff hN1 _ _).1
    ⟨mul_left_cancel₀ (turningPointY_pos N hA hEy).ne' (hrecY.1.trans (posY_phasePoint _ _ _ _)),
      mul_left_cancel₀ (sqrt_pos.mpr (by positivity : 0 < 2 * m * Ey)).ne'
        (hrecY.2.trans (momY_phasePoint _ _ _ _))⟩
  have htr := hlin ▸ trig_shift_of_mod_period hN1 p q Δ _ _ ux uy hkx hky
  exact ⟨z, hEx_z.symm ▸ hEx, hEy_z.symm ▸ hEy, by rwa [hEx_z, hEy_z],
    resonantPhaseCos_def N p q m A Δ z ▸ htr.1, resonantPhaseSin_def N p q m A Δ z ▸ htr.2⟩

/-- Non-globality of `I^{(N,p,q)}_{Δ,c}` for `N ≥ 2` (`p ≠ 0 ∨ q ≠ 0`):
there exists a point in `{H_x > 0 ∧ H_y > 0}` where `{H^{(N)}, I^{(N,p,q)}_{Δ,c}} ≠ 0`. -/
theorem exists_poissonBracket_resonantPhaseCos_ne_zero {N : ℕ} (hN : 2 ≤ N) (p q : ℕ)
    (hpq : p ≠ 0 ∨ q ≠ 0) {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) :
    ∃ z : PhaseSpace, 0 < partialEnergyX N m z ∧ 0 < partialEnergyY N m A z ∧
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseCos N p q m A Δ) z ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN1).ne'
  obtain ⟨z, hEx, hEy, hω, _, hsin⟩ :=
    exists_torusPoint_lin hN p q hpq hm hA Δ (Real.powerCosQuarterPeriod N)
  refine ⟨z, hEx, hEy, ?_⟩
  rw [poissonBracket_anisoPowerHamiltonian_resonantPhaseCos hN1 p q hm hA Δ hEx hEy, hsin,
    show π / (2 * Real.powerCosQuarterPeriod N) * Real.powerCosQuarterPeriod N = π / 2 by
      field_simp [hK], Real.sin_pi_div_two, mul_one]
  exact hω

/-- Non-globality of `I^{(N,p,q)}_{Δ,s}` for `N ≥ 2` (`p ≠ 0 ∨ q ≠ 0`):
there exists a point in `{H_x > 0 ∧ H_y > 0}` where `{H^{(N)}, I^{(N,p,q)}_{Δ,s}} ≠ 0`. -/
theorem exists_poissonBracket_resonantPhaseSin_ne_zero {N : ℕ} (hN : 2 ≤ N) (p q : ℕ)
    (hpq : p ≠ 0 ∨ q ≠ 0) {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) :
    ∃ z : PhaseSpace, 0 < partialEnergyX N m z ∧ 0 < partialEnergyY N m A z ∧
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseSin N p q m A Δ) z ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨z, hEx, hEy, hω, hcos, _⟩ := exists_torusPoint_lin hN p q hpq hm hA Δ 0
  refine ⟨z, hEx, hEy, ?_⟩
  rw [poissonBracket_anisoPowerHamiltonian_resonantPhaseSin hN1 p q hm hA Δ hEx hEy, hcos,
    mul_zero, Real.cos_zero, mul_one]
  exact neg_ne_zero.mpr hω

end Papers.arxiv_2606_25145
