module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_04407.PositiveReal
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2601_04407.JacobiResolvent
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Brune Conductance Extraction, Transmon Mathieu Theory, and Counter-Rotating QRM Shifts

Formalizes positive-real Brune minimum-conductance extraction and perturbative complex-pole
linewidths, the compact-phase $S^1$ Fourier charge basis, the offset-charge transmon Jacobi
matrix and Mathieu differential equation equivalence, the quartic transmon plasma frequency and
anharmonicity on `TauCeti.hermiteFunction`, and the counter-rotating Bloch-Siegert shift and
virtual ground-state photon population of the quantum Rabi model.

## Main declarations

- `isPositiveReal_sub_minConductance`, `isPositiveReal_inv_sub_minConductance`,
  `brune_shuntConductance_extraction`, `losslessBoundaryCondition`, `modalEffectiveCapacitance`,
  `complexPoleShift`, `modeLinewidth`, `hasDerivAt_losslessBoundaryCondition_imagAxis`,
  `lossyBoundaryCondition_pole_perturbation_isLittleO`, `complexPoleShift_eq_and_linewidth`
- `chargeBasisWave`, `chargeBasisWave_add_two_pi`, `neg_deriv_deriv_chargeBasisWave`,
  `integral_chargeBasisWave_orthonormal`, `integral_chargeBasisWave_cos`,
  `integral_chargeBasisWave_phaseTransmon`, `transmonChargeDiag`, `transmonChargeHamiltonian`,
  `transmonGaugeSign`, `transmonChargeHamiltonian_gauge_conj`,
  `transmonChargeHamiltonian_eigenvalues_strictMono`, `transmon_phaseODE_iff_mathieu_unshifted`,
  `transmon_phaseODE_iff_mathieu_canonical`
- `integral_x_sq_mul_hermiteFunction_sq`, `integral_x_pow_four_mul_hermiteFunction_sq`,
  `transmon_plasma_harmonic_eigenstate`, `transmonQuarticLevel`,
  `transmonQuarticLevel_eq_mathieu_asymptotic`, `transmonQuarticLevel_omega01`,
  `transmonQuarticLevel_anharmonicity`, `integral_hermite_charge_ratio`
- `qrmOddSectorDiag`, `qrmParityOffDiag`, `qrmCounterRotatingBlock`, `blochSiegertShift`,
  `qrmCounterRotatingGroundEnergy`, `qrmMixingAngle`, `qrmCounterRotatingGroundVec`,
  `qrmGroundPhotonWeight`, `qrmCounterRotatingGround_eigenpair`,
  `qrmCounterRotating_blochSiegert_bound`, `qrmGroundPhotonWeight_sub_bound`,
  `qrmGroundPhotonWeight_isBigO`

## Source correspondence

Corresponds to `arXiv:2601.04407v3`:
- Sec. 5.4, Sec. 5.5, Sec. 8.1:
  `isPositiveReal_sub_minConductance`, `isPositiveReal_inv_sub_minConductance`,
  `brune_shuntConductance_extraction`, `hasDerivAt_losslessBoundaryCondition_imagAxis`,
  `lossyBoundaryCondition_pole_perturbation_isLittleO`, `complexPoleShift_eq_and_linewidth`.
- Remark 6.2, Sec. 6.7, Sec. 8.3:
  `chargeBasisWave`, `integral_chargeBasisWave_orthonormal`, `integral_chargeBasisWave_cos`,
  `integral_chargeBasisWave_phaseTransmon`, `transmonChargeHamiltonian`,
  `transmonChargeHamiltonian_gauge_conj`, `transmon_phaseODE_iff_mathieu_unshifted`,
  `transmon_phaseODE_iff_mathieu_canonical`.
- Sec. 6.7, Sec. 9.6: `integral_x_sq_mul_hermiteFunction_sq`,
  `integral_x_pow_four_mul_hermiteFunction_sq`, `transmonQuarticLevel`,
  `transmonQuarticLevel_eq_mathieu_asymptotic`, `transmonQuarticLevel_omega01`,
  `transmonQuarticLevel_anharmonicity`, `integral_hermite_charge_ratio`.
- Sec. 8.1, Sec. 8.6: `qrmOddSectorDiag`, `qrmParityOffDiag`,
  `qrmCounterRotatingBlock`, `blochSiegertShift`, `qrmCounterRotatingGround_eigenpair`,
  `qrmCounterRotating_blochSiegert_bound`, `qrmGroundPhotonWeight_isBigO`.

## Formalization Notes

In `arXiv:2601.04407v3`:
1. In Sec. 5.5 (`\label{eq:delta_s}`–`\label{eq:kappa_final}`), the complex Laplace variable
   $s_n = -\kappa_n / 2 + i\omega_n$ acquires the real shift
   $\delta s = -G_n / (2 C_n^{\mathrm{eff}})$, so
   $\kappa_n = -2\,\mathrm{Re}(\delta s) = -2\,\mathrm{Im}(-i\,\delta s)$ rather than taking the
   imaginary part of $\delta s$ directly.
2. In Sec. 6.7, the unshifted substitution $z = \varphi / 2$ transforms
   $-4 E_C \psi'' - E_J \cos\varphi\,\psi = E \psi$ into $y'' + (a + 2 q \cos(2z)) y = 0$ with
   $q = E_J / (2 E_C)$ and $a = E / E_C$, whereas the half-period shift $\varphi = 2 z + \pi$
   gives the canonical sign $w'' + (a - 2 q \cos(2z)) w = 0$.
3. In Sec. 6.7, the anharmonic denominator in $a_m(q)$ is
   printed as $((2m + 1)^2 + 1) / 4$, which would give anharmonicity $-2 E_C$ rather than
   $-E_C$. The exact quartic expectation on `TauCeti.hermiteFunction` gives
   $((2m + 1)^2 + 1) / 8$, matching `\label{eq:omega01}` ($\sqrt{8 E_J E_C} - E_C$) and
   `\label{eq:anharmonicity}` ($-E_C$).
-/

public section

namespace Papers.arxiv_2601_04407

open Asymptotics Filter Matrix MeasureTheory

/-! ## Section 1: Brune Conductance Extraction and Complex-Pole Mode Linewidths -/

/-- Subtracting a real lower bound `G0` of `Re(Y)` on `Complex.openRightHalfPlane` from a
positive-real admittance `Y` preserves positive-realness. -/
theorem isPositiveReal_sub_minConductance {Y : ℂ → ℂ} {G0 : ℝ} (hY : IsPositiveReal Y)
    (hmin : ∀ s ∈ Complex.openRightHalfPlane, G0 ≤ (Y s).re) :
    IsPositiveReal (fun s ↦ Y s - (G0 : ℂ)) := by
  rw [isPositiveReal_iff] at hY ⊢
  refine ⟨hY.1.sub (differentiableOn_const _), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp [hY.2.1 s hs]
  · simp [sub_nonneg, hmin s hs]

/-- After extracting a real lower bound `G0` of `Re(Y)` on `Complex.openRightHalfPlane`, the
reciprocal impedance `(Y(s) - G0)⁻¹` is positive-real whenever `Y(s) - G0` has no zeros in
`Complex.openRightHalfPlane`. -/
theorem isPositiveReal_inv_sub_minConductance {Y : ℂ → ℂ} {G0 : ℝ} (hY : IsPositiveReal Y)
    (hmin : ∀ s ∈ Complex.openRightHalfPlane, G0 ≤ (Y s).re)
    (hne : ∀ s ∈ Complex.openRightHalfPlane, Y s - (G0 : ℂ) ≠ 0) :
    IsPositiveReal (fun s ↦ (Y s - (G0 : ℂ))⁻¹) :=
  isPositiveReal_inv_of_ne_zero (isPositiveReal_sub_minConductance hY hmin) hne

/-- Brune parallel decomposition of a positive-real admittance into a nonnegative shunt
conductance `G0` and a positive-real remainder `Y(s) - G0`. -/
theorem brune_shuntConductance_extraction {Y : ℂ → ℂ} {G0 : ℝ} (hY : IsPositiveReal Y)
    (hG0 : 0 ≤ G0) (hmin : ∀ s ∈ Complex.openRightHalfPlane, G0 ≤ (Y s).re) :
    IsPositiveReal (fun _ ↦ (G0 : ℂ)) ∧
      IsPositiveReal (fun s ↦ Y s - (G0 : ℂ)) ∧
      ∀ s : ℂ, Y s = (G0 : ℂ) + (Y s - (G0 : ℂ)) :=
  ⟨isPositiveReal_const_of_nonneg hG0, isPositiveReal_sub_minConductance hY hmin, fun _ ↦ by ring⟩

/-- Lossless boundary-condition function `F_0(s) = s * Y_0(s) + L_J⁻¹`. -/
noncomputable def losslessBoundaryCondition (Y0 : ℂ → ℂ) (LJ : ℝ) (s : ℂ) : ℂ :=
  s * Y0 s + (LJ : ℂ)⁻¹

theorem losslessBoundaryCondition_def (Y0 : ℂ → ℂ) (LJ : ℝ) :
    losslessBoundaryCondition Y0 LJ = fun s ↦ s * Y0 s + (LJ : ℂ)⁻¹ := by rfl

@[simp]
theorem losslessBoundaryCondition_apply (Y0 : ℂ → ℂ) (LJ : ℝ) (s : ℂ) :
    losslessBoundaryCondition Y0 LJ s = s * Y0 s + (LJ : ℂ)⁻¹ := by rfl

/-- Effective modal capacitance `C_eff = d(ω B)/dω / (2 * ω_0)` extracted from the susceptance
slope at a lossless mode frequency `ω_0`. -/
noncomputable def modalEffectiveCapacitance (dωB ω0 : ℝ) : ℝ :=
  dωB / (2 * ω0)

theorem modalEffectiveCapacitance_def :
    modalEffectiveCapacitance = fun dωB ω0 ↦ dωB / (2 * ω0) := by rfl

@[simp]
theorem modalEffectiveCapacitance_apply (dωB ω0 : ℝ) :
    modalEffectiveCapacitance dωB ω0 = dωB / (2 * ω0) := by rfl

/-- First-order complex-frequency pole shift `δs = -(i * ω_0 * G_0) / F_0'(i * ω_0)`. -/
noncomputable def complexPoleShift (ω0 G0 : ℝ) (F0' : ℂ) : ℂ :=
  -(Complex.I * (ω0 : ℂ) * (G0 : ℂ)) / F0'

theorem complexPoleShift_def :
    complexPoleShift = fun (ω0 G0 : ℝ) (F0' : ℂ) ↦
      -(Complex.I * (ω0 : ℂ) * (G0 : ℂ)) / F0' := by rfl

@[simp]
theorem complexPoleShift_apply (ω0 G0 : ℝ) (F0' : ℂ) :
    complexPoleShift ω0 G0 F0' = -(Complex.I * (ω0 : ℂ) * (G0 : ℂ)) / F0' := by rfl

/-- Perturbative modal energy decay rate `κ = G_0 / C_eff`. -/
noncomputable def modeLinewidth (G0 Ceff : ℝ) : ℝ :=
  G0 / Ceff

theorem modeLinewidth_def : modeLinewidth = fun G0 Ceff ↦ G0 / Ceff := by rfl

@[simp]
theorem modeLinewidth_apply (G0 Ceff : ℝ) : modeLinewidth G0 Ceff = G0 / Ceff := by rfl

/-- For a lossless admittance `Y_0` satisfying `Y_0(i ω) = i B(ω)` along the imaginary axis and
complex-differentiable at `i ω_0`, the complex derivative of `losslessBoundaryCondition Y0 LJ` at
`i ω_0` equals `2 * i * ω_0 * modalEffectiveCapacitance dωB ω_0`. -/
theorem hasDerivAt_losslessBoundaryCondition_imagAxis {Y0 : ℂ → ℂ} {B : ℝ → ℝ}
    {LJ ω0 dωB : ℝ} {Y0' : ℂ} (hω0 : 0 < ω0)
    (hY0 : HasDerivAt Y0 Y0' (Complex.I * (ω0 : ℂ)))
    (hB : ∀ ω : ℝ, Y0 (Complex.I * (ω : ℂ)) = Complex.I * (B ω : ℂ))
    (hdωB : HasDerivAt (fun ω : ℝ ↦ ω * B ω) dωB ω0) :
    HasDerivAt (losslessBoundaryCondition Y0 LJ)
      (2 * Complex.I * (ω0 : ℂ) * (modalEffectiveCapacitance dωB ω0 : ℂ))
      (Complex.I * (ω0 : ℂ)) := by
  set s0 : ℂ := Complex.I * (ω0 : ℂ)
  have hF0 : HasDerivAt (losslessBoundaryCondition Y0 LJ) (Y0 s0 + s0 * Y0') s0 := by
    rw [losslessBoundaryCondition_def]
    have hmul : HasDerivAt (fun s : ℂ ↦ s * Y0 s) (1 * Y0 s0 + s0 * Y0') s0 :=
      (hasDerivAt_id s0).fun_mul hY0
    rw [one_mul] at hmul
    exact hmul.add_const (LJ : ℂ)⁻¹
  have hg : HasDerivAt (fun ω : ℝ ↦ Complex.I * (ω : ℂ)) Complex.I ω0 := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
  have hcomp : HasDerivAt (fun ω : ℝ ↦ losslessBoundaryCondition Y0 LJ (Complex.I * (ω : ℂ)))
      (Complex.I * (Y0 s0 + s0 * Y0')) ω0 := by
    have hcomp0 : HasDerivAt (losslessBoundaryCondition Y0 LJ ∘ fun ω : ℝ ↦ Complex.I * (ω : ℂ))
        (Complex.I • (Y0 s0 + s0 * Y0')) ω0 := hF0.scomp ω0 hg
    simpa only [Function.comp_def, smul_eq_mul] using hcomp0
  have heq : (fun ω : ℝ ↦ losslessBoundaryCondition Y0 LJ (Complex.I * (ω : ℂ))) =
      fun ω : ℝ ↦ -((ω * B ω : ℝ) : ℂ) + (LJ : ℂ)⁻¹ := by
    ext ω
    simp only [losslessBoundaryCondition_apply, hB ω, Complex.ofReal_mul]
    linear_combination ((ω : ℂ) * (B ω : ℂ)) * Complex.I_sq
  have hreal : HasDerivAt (fun ω : ℝ ↦ -((ω * B ω : ℝ) : ℂ) + (LJ : ℂ)⁻¹) (-(dωB : ℂ)) ω0 :=
    (hdωB.ofReal_comp.neg).add_const _
  have huniq : Complex.I * (Y0 s0 + s0 * Y0') = -(dωB : ℂ) :=
    (heq ▸ hcomp).unique hreal
  have hd : Y0 s0 + s0 * Y0' =
      2 * Complex.I * (ω0 : ℂ) * (modalEffectiveCapacitance dωB ω0 : ℂ) := by
    have hωc : (ω0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω0.ne'
    have h1 : Y0 s0 + s0 * Y0' = Complex.I * (dωB : ℂ) := by
      calc Y0 s0 + s0 * Y0'
          = (-Complex.I) * (Complex.I * (Y0 s0 + s0 * Y0')) := by
              rw [← mul_assoc, neg_mul, ← sq, Complex.I_sq, neg_neg, one_mul]
        _ = (-Complex.I) * (-(dωB : ℂ)) := by rw [huniq]
        _ = Complex.I * (dωB : ℂ) := by ring
    rw [h1, modalEffectiveCapacitance_apply, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [hωc]
  exact hd ▸ hF0

/-- `complexPoleShift` cancels the linear term in the lossy boundary condition
`F_0(s) + s * (t * G_0) = 0` around an unperturbed root `s_0 = i * ω_0` as `t → 0`. -/
theorem lossyBoundaryCondition_pole_perturbation_isLittleO {Y0 : ℂ → ℂ} {LJ ω0 G0 : ℝ} {F0' : ℂ}
    (hroot : losslessBoundaryCondition Y0 LJ (Complex.I * (ω0 : ℂ)) = 0)
    (hderiv : HasDerivAt (losslessBoundaryCondition Y0 LJ) F0' (Complex.I * (ω0 : ℂ)))
    (hF0' : F0' ≠ 0) :
    (fun t : ℝ ↦
      losslessBoundaryCondition Y0 LJ
          (Complex.I * (ω0 : ℂ) + (t : ℂ) * complexPoleShift ω0 G0 F0') +
        (Complex.I * (ω0 : ℂ) + (t : ℂ) * complexPoleShift ω0 G0 F0') * ((t * G0 : ℝ) : ℂ))
      =o[nhds (0 : ℝ)] (fun t : ℝ ↦ t) := by
  set s0 : ℂ := Complex.I * (ω0 : ℂ)
  set δs : ℂ := complexPoleShift ω0 G0 F0'
  have hpathC : HasDerivAt (fun z : ℂ ↦ s0 + z * δs) δs 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const δs).const_add s0
  have hderiv0 : HasDerivAt (losslessBoundaryCondition Y0 LJ) F0' (s0 + (0 : ℂ) * δs) := by
    simpa [s0] using hderiv
  have h1C : HasDerivAt (fun z : ℂ ↦ losslessBoundaryCondition Y0 LJ (s0 + z * δs))
      (F0' * δs) 0 := by
    simpa [Function.comp_def] using hderiv0.comp 0 hpathC
  have h2C : HasDerivAt (fun z : ℂ ↦ (s0 + z * δs) * (z * (G0 : ℂ))) (s0 * (G0 : ℂ)) 0 := by
    simpa using hpathC.fun_mul ((hasDerivAt_id (0 : ℂ)).mul_const (G0 : ℂ))
  have hsum : F0' * δs + s0 * (G0 : ℂ) = 0 := by
    simp only [δs, s0, complexPoleShift_apply]
    field_simp [hF0']
    ring
  have htotC : HasDerivAt (fun z : ℂ ↦ losslessBoundaryCondition Y0 LJ (s0 + z * δs) +
      (s0 + z * δs) * (z * (G0 : ℂ))) 0 0 := hsum ▸ h1C.add h2C
  have htotR : HasDerivAt (fun t : ℝ ↦
      losslessBoundaryCondition Y0 LJ (s0 + (t : ℂ) * δs) +
        (s0 + (t : ℂ) * δs) * ((t * G0 : ℝ) : ℂ)) 0 0 := by
    have hc := htotC.comp_ofReal (z := (0 : ℝ))
    simpa [Complex.ofReal_mul] using hc
  have hlo := htotR.isLittleO
  have h0 : losslessBoundaryCondition Y0 LJ (s0 + ((0 : ℝ) : ℂ) * δs) +
      (s0 + ((0 : ℝ) : ℂ) * δs) * (((0 : ℝ) * G0 : ℝ) : ℂ) = 0 := by
    simpa [s0] using hroot
  rw [h0] at hlo
  simpa only [sub_zero, smul_zero] using hlo

/-- Evaluation of the complex-pole shift `δs`, perturbed complex pole `-κ/2 + i ω_0`, energy
decay rate `κ = -2 Re(δs) = G_0 / C_eff`, and participation-ratio identity `κ = G_0 * φ_J^2`. -/
theorem complexPoleShift_eq_and_linewidth {ω0 Ceff G0 φJ : ℝ} (hω0 : 0 < ω0) (hCeff : 0 < Ceff) :
    let F0' : ℂ := 2 * Complex.I * (ω0 : ℂ) * (Ceff : ℂ)
    let δs : ℂ := complexPoleShift ω0 G0 F0'
    δs = -((G0 / (2 * Ceff) : ℝ) : ℂ) ∧
      Complex.I * (ω0 : ℂ) + δs =
        -((modeLinewidth G0 Ceff / 2 : ℝ) : ℂ) + Complex.I * (ω0 : ℂ) ∧
      -2 * δs.re = modeLinewidth G0 Ceff ∧
      (φJ ^ 2 = Ceff⁻¹ → modeLinewidth G0 Ceff = G0 * φJ ^ 2) := by
  intro F0' δs
  have hωc : (ω0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω0.ne'
  have hCc : (Ceff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCeff.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hδ : δs = -((G0 / (2 * Ceff) : ℝ) : ℂ) := by
    simp only [δs, F0', complexPoleShift_apply, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [hωc, hCc, hI]
  refine ⟨hδ, ?_, ?_, fun hφ ↦ ?_⟩
  · rw [hδ, modeLinewidth_apply]
    push_cast
    ring
  · rw [hδ, modeLinewidth_apply, Complex.neg_re, Complex.ofReal_re]
    field_simp [hCeff.ne']
  · rw [modeLinewidth_apply, div_eq_mul_inv, hφ]

/-! ## Section 2: Compact Phase Fourier Charge Basis, Transmon Jacobi Matrix & Mathieu ODE -/

/-- Normalized $2\pi$-periodic charge-basis wavefunction
`ψ_n(φ) = exp(i * n * φ) / √(2 * π)` on the superconducting phase circle. -/
noncomputable def chargeBasisWave (n : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)

theorem chargeBasisWave_def (n : ℤ) :
    chargeBasisWave n = fun (φ : ℝ) ↦
      Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ) := by rfl

@[simp]
theorem chargeBasisWave_apply (n : ℤ) (φ : ℝ) :
    chargeBasisWave n φ =
      Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ) := by rfl

/-- Each charge-basis wavefunction is $2\pi$-periodic in the superconducting phase `φ`. -/
theorem chargeBasisWave_add_two_pi (n : ℤ) (φ : ℝ) :
    chargeBasisWave n (φ + 2 * Real.pi) = chargeBasisWave n φ := by
  simp only [chargeBasisWave_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show Complex.I * (n : ℂ) * ((φ : ℂ) + 2 * (Real.pi : ℂ)) =
      Complex.I * (n : ℂ) * (φ : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma hasDerivAt_chargeBasisWave (n : ℤ) (φ : ℝ) :
    HasDerivAt (chargeBasisWave n) (Complex.I * (n : ℂ) * chargeBasisWave n φ) φ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (n : ℂ) * (x : ℂ))
      (Complex.I * (n : ℂ)) φ := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (n : ℂ))
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)))
      (Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) * (Complex.I * (n : ℂ))) φ :=
    hlin.cexp
  rw [chargeBasisWave_def]
  change HasDerivAt (fun φ : ℝ ↦
      Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ))
    (Complex.I * (n : ℂ) *
      (Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ))) φ
  convert hexp.div_const (Real.sqrt (2 * Real.pi) : ℂ) using 1
  ring

/-- First phase derivative `d/dφ (chargeBasisWave n) = i * n * chargeBasisWave n`. -/
theorem deriv_chargeBasisWave (n : ℤ) (φ : ℝ) :
    deriv (chargeBasisWave n) φ = Complex.I * (n : ℂ) * chargeBasisWave n φ :=
  (hasDerivAt_chargeBasisWave n φ).deriv

/-- Action of `-d²/dφ²` on `chargeBasisWave n`: eigenvalue `n^2` of the Cooper-pair charge
kinetic operator `n̂² = -∂_φ²`. -/
theorem neg_deriv_deriv_chargeBasisWave (n : ℤ) (φ : ℝ) :
    -deriv (deriv (chargeBasisWave n)) φ = (n : ℂ) ^ 2 * chargeBasisWave n φ := by
  have hd1 : deriv (chargeBasisWave n) = fun x ↦ Complex.I * (n : ℂ) * chargeBasisWave n x :=
    funext (deriv_chargeBasisWave n)
  rw [hd1, ((hasDerivAt_chargeBasisWave n φ).const_mul (Complex.I * (n : ℂ))).deriv]
  linear_combination -(n : ℂ) ^ 2 * chargeBasisWave n φ * Complex.I_sq

private lemma intervalIntegral_cexp_I_int_mul (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [Complex.ofReal_mul]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun φ ↦ Complex.exp (c * (φ : ℂ)) / c
    have hF : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (c * (φ : ℂ))) φ := fun φ _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c φ := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
      simpa [F, mul_div_cancel_right₀ _ hc] using hlin.cexp.div_const c
    have hint : IntervalIntegrable (fun φ : ℝ ↦ Complex.exp (c * (φ : ℂ))) volume
        0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    rw [show c * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      simp only [c]; ring, Complex.exp_int_mul_two_pi_mul_I, sub_self]

private lemma star_chargeBasisWave_mul (m n : ℤ) (φ : ℝ) :
    star (chargeBasisWave m φ) * chargeBasisWave n φ =
      Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (φ : ℂ)) / (2 * Real.pi : ℂ) := by
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
      (2 * Real.pi : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by positivity)
  simp only [chargeBasisWave_apply, RCLike.star_def, map_div₀, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, map_intCast, div_mul_div_comm, hsqrt]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Orthonormality of the charge-basis wavefunctions on `[0, 2π]`. -/
theorem integral_chargeBasisWave_orthonormal (m n : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), star (chargeBasisWave m φ) * chargeBasisWave n φ =
      if m = n then 1 else 0 := by
  simp_rw [star_chargeBasisWave_mul, div_eq_mul_inv, intervalIntegral.integral_mul_const,
    intervalIntegral_cexp_I_int_mul]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte]
    exact mul_inv_cancel₀ hpi
  · have hsub : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
    simp [hmn, hsub]

private lemma cos_mul_chargeBasisWave (n : ℤ) (φ : ℝ) :
    (Real.cos φ : ℂ) * chargeBasisWave n φ =
      (1 / 2 : ℂ) * chargeBasisWave (n + 1) φ + (1 / 2 : ℂ) * chargeBasisWave (n - 1) φ := by
  rw [Complex.ofReal_cos, Complex.cos, chargeBasisWave_apply, chargeBasisWave_apply,
    chargeBasisWave_apply]
  have h1 : (φ : ℂ) * Complex.I + Complex.I * (n : ℂ) * (φ : ℂ) =
      Complex.I * ((n + 1 : ℤ) : ℂ) * (φ : ℂ) := by push_cast; ring
  have h2 : -(φ : ℂ) * Complex.I + Complex.I * (n : ℂ) * (φ : ℂ) =
      Complex.I * ((n - 1 : ℤ) : ℂ) * (φ : ℂ) := by push_cast; ring
  rw [← h1, ← h2, Complex.exp_add, Complex.exp_add]
  ring

private lemma continuous_chargeBasisWave (k : ℤ) : Continuous (chargeBasisWave k) := by
  rw [chargeBasisWave_def]
  fun_prop

/-- Nearest-neighbor cosine matrix element in the compact-phase charge basis on `[0, 2π]`. -/
theorem integral_chargeBasisWave_cos (m n : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        star (chargeBasisWave m φ) * (Real.cos φ : ℂ) * chargeBasisWave n φ =
      (if m = n + 1 then (1 / 2 : ℂ) else 0) + (if m + 1 = n then (1 / 2 : ℂ) else 0) := by
  have hpt (φ : ℝ) : star (chargeBasisWave m φ) * (Real.cos φ : ℂ) * chargeBasisWave n φ =
      (1 / 2 : ℂ) * (star (chargeBasisWave m φ) * chargeBasisWave (n + 1) φ) +
        (1 / 2 : ℂ) * (star (chargeBasisWave m φ) * chargeBasisWave (n - 1) φ) := by
    rw [mul_assoc, cos_mul_chargeBasisWave]; ring
  have hint (k : ℤ) : IntervalIntegrable
      (fun φ : ℝ ↦ (1 / 2 : ℂ) * (star (chargeBasisWave m φ) * chargeBasisWave k φ))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_chargeBasisWave m).star.mul
      (continuous_chargeBasisWave k))).intervalIntegrable _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hint (n + 1)) (hint (n - 1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_chargeBasisWave_orthonormal, integral_chargeBasisWave_orthonormal]
  have heq : (m = n - 1) ↔ (m + 1 = n) := by omega
  simp only [heq]
  split_ifs <;> ring

/-- Exact matrix elements of the phase-space transmon differential operator
`4 E_C (-d²/dφ²) - E_J cos φ` in the orthonormal charge basis on `[0, 2π]`. -/
theorem integral_chargeBasisWave_phaseTransmon (EC EJ : ℝ) (m n : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), star (chargeBasisWave m φ) *
        (4 * (EC : ℂ) * (-deriv (deriv (chargeBasisWave n)) φ) -
          (EJ : ℂ) * (Real.cos φ : ℂ) * chargeBasisWave n φ) =
      (if m = n then (4 * EC * (n : ℝ) ^ 2 : ℂ) else 0) -
        ((EJ / 2 : ℝ) : ℂ) *
          ((if m = n + 1 then 1 else 0) + (if m + 1 = n then 1 else 0)) := by
  have hpt (φ : ℝ) : star (chargeBasisWave m φ) *
      (4 * (EC : ℂ) * (-deriv (deriv (chargeBasisWave n)) φ) -
        (EJ : ℂ) * (Real.cos φ : ℂ) * chargeBasisWave n φ) =
      (4 * (EC : ℂ) * (n : ℂ) ^ 2) * (star (chargeBasisWave m φ) * chargeBasisWave n φ) -
        (EJ : ℂ) * (star (chargeBasisWave m φ) * (Real.cos φ : ℂ) * chargeBasisWave n φ) := by
    rw [neg_deriv_deriv_chargeBasisWave]
    ring
  have hc_cos : Continuous (fun φ : ℝ ↦ (Real.cos φ : ℂ)) := by fun_prop
  have hint1 : IntervalIntegrable
      (fun φ : ℝ ↦ (4 * (EC : ℂ) * (n : ℂ) ^ 2) *
        (star (chargeBasisWave m φ) * chargeBasisWave n φ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_chargeBasisWave m).star.mul
      (continuous_chargeBasisWave n))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun φ : ℝ ↦ (EJ : ℂ) *
        (star (chargeBasisWave m φ) * (Real.cos φ : ℂ) * chargeBasisWave n φ))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (((continuous_chargeBasisWave m).star.mul hc_cos).mul
      (continuous_chargeBasisWave n))).intervalIntegrable _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_chargeBasisWave_orthonormal,
    integral_chargeBasisWave_cos]
  push_cast
  split_ifs <;> ring

/-- Diagonal charging-energy sequence `a_i = 4 * EC * (i - K - ng)^2` of the truncated
offset-charge transmon Hamiltonian on `{-K, ..., K}`. -/
def transmonChargeDiag (EC ng : ℝ) (K : ℕ) (i : ℕ) : ℝ :=
  4 * EC * ((i : ℝ) - (K : ℝ) - ng) ^ 2

theorem transmonChargeDiag_def (EC ng : ℝ) (K : ℕ) :
    transmonChargeDiag EC ng K = fun (i : ℕ) ↦ 4 * EC * ((i : ℝ) - (K : ℝ) - ng) ^ 2 := by rfl

@[simp]
theorem transmonChargeDiag_apply (EC ng : ℝ) (K : ℕ) (i : ℕ) :
    transmonChargeDiag EC ng K i = 4 * EC * ((i : ℝ) - (K : ℝ) - ng) ^ 2 := by rfl

/-- Truncated `(2K + 1) × (2K + 1)` offset-charge transmon Hamiltonian in the Cooper-pair charge
basis `{-K, ..., K}` with diagonal `4 E_C (n - n_g)^2` and nearest-neighbor hopping `-E_J / 2`. -/
noncomputable def transmonChargeHamiltonian (EC EJ ng : ℝ) (K : ℕ) :
    Matrix (Fin (2 * K + 1)) (Fin (2 * K + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 4 * EC * ((i.1 : ℝ) - (K : ℝ) - ng) ^ 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -EJ / 2
    else 0

theorem transmonChargeHamiltonian_def (EC EJ ng : ℝ) (K : ℕ) :
    transmonChargeHamiltonian EC EJ ng K =
      Matrix.of fun i j ↦
        if i.1 = j.1 then 4 * EC * ((i.1 : ℝ) - (K : ℝ) - ng) ^ 2
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -EJ / 2
        else 0 := by rfl

@[simp]
theorem transmonChargeHamiltonian_apply (EC EJ ng : ℝ) (K : ℕ) (i j : Fin (2 * K + 1)) :
    transmonChargeHamiltonian EC EJ ng K i j =
      if i.1 = j.1 then 4 * EC * ((i.1 : ℝ) - (K : ℝ) - ng) ^ 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -EJ / 2
      else 0 := by rfl

/-- `transmonChargeHamiltonian` equals `Polynomial.jacobiMatrix` with off-diagonal `-EJ / 2`. -/
theorem transmonChargeHamiltonian_eq_jacobiMatrix (EC EJ ng : ℝ) (K : ℕ) :
    transmonChargeHamiltonian EC EJ ng K =
      Polynomial.jacobiMatrix (transmonChargeDiag EC ng K) (fun _ ↦ -EJ / 2) (2 * K + 1) := by
  ext i j
  simp only [transmonChargeHamiltonian_apply, Polynomial.jacobiMatrix_apply,
    transmonChargeDiag_apply]
  by_cases hij : i.1 = j.1
  · simp [hij]
  · by_cases h1 : i.1 + 1 = j.1
    · simp [hij, h1]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [hij, h1, h2]

/-- Symmetry of the truncated offset-charge transmon Hamiltonian. -/
theorem transmonChargeHamiltonian_isSymm (EC EJ ng : ℝ) (K : ℕ) :
    (transmonChargeHamiltonian EC EJ ng K).IsSymm := by
  rw [transmonChargeHamiltonian_eq_jacobiMatrix]
  exact Polynomial.jacobiMatrix_isSymm _ _ _

/-- Hermitian property of the truncated offset-charge transmon Hamiltonian. -/
theorem transmonChargeHamiltonian_isHermitian (EC EJ ng : ℝ) (K : ℕ) :
    (transmonChargeHamiltonian EC EJ ng K).IsHermitian := by
  rw [transmonChargeHamiltonian_eq_jacobiMatrix]
  exact Polynomial.jacobiMatrix_isHermitian _ _ _

/-- At zero offset charge `ng = 0`, the entries of `transmonChargeHamiltonian` coincide with the
$L^2([0, 2\pi])$ matrix elements of the phase-space transmon operator. -/
theorem transmonChargeHamiltonian_zero_offset_eq_phaseMatrixElem (EC EJ : ℝ) (K : ℕ)
    (i j : Fin (2 * K + 1)) :
    ((transmonChargeHamiltonian EC EJ 0 K i j : ℝ) : ℂ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), star (chargeBasisWave ((i.1 : ℤ) - K) φ) *
        (4 * (EC : ℂ) * (-deriv (deriv (chargeBasisWave ((j.1 : ℤ) - K))) φ) -
          (EJ : ℂ) * (Real.cos φ : ℂ) * chargeBasisWave ((j.1 : ℤ) - K) φ) := by
  rw [integral_chargeBasisWave_phaseTransmon, transmonChargeHamiltonian_apply]
  have heq : ((i.1 : ℤ) - (K : ℤ) = (j.1 : ℤ) - (K : ℤ)) ↔ i.1 = j.1 := by omega
  have h1 : ((i.1 : ℤ) - (K : ℤ) = (j.1 : ℤ) - (K : ℤ) + 1) ↔ j.1 + 1 = i.1 := by omega
  have h2 : ((i.1 : ℤ) - (K : ℤ) + 1 = (j.1 : ℤ) - (K : ℤ)) ↔ i.1 + 1 = j.1 := by omega
  simp only [heq, h1, h2, sub_zero, Int.cast_sub, Int.cast_natCast]
  by_cases hij : i.1 = j.1
  · have hij' : i = j := Fin.ext hij
    subst hij'
    simp
  · by_cases ha : i.1 + 1 = j.1
    · have hb : ¬ (j.1 + 1 = i.1) := by omega
      simp only [hij, ha, hb, true_or, ↓reduceIte, zero_add, zero_sub]
      push_cast; ring
    · by_cases hb : j.1 + 1 = i.1
      · simp only [hij, ha, hb, or_true, ↓reduceIte, zero_sub]
        push_cast; ring
      · simp [hij, ha, hb]

/-- Diagonal alternating-sign gauge matrix `diag((-1)^i)` flipping the sign of nearest-neighbor
hoppings in the charge basis. -/
def transmonGaugeSign (K : ℕ) : Matrix (Fin (2 * K + 1)) (Fin (2 * K + 1)) ℝ :=
  Matrix.diagonal fun i ↦ (-1 : ℝ) ^ i.1

theorem transmonGaugeSign_def (K : ℕ) :
    transmonGaugeSign K = Matrix.diagonal fun i ↦ (-1 : ℝ) ^ i.1 := by rfl

@[simp]
theorem transmonGaugeSign_apply (K : ℕ) (i j : Fin (2 * K + 1)) :
    transmonGaugeSign K i j = if i = j then (-1 : ℝ) ^ i.1 else 0 := by
  simp [transmonGaugeSign_def, Matrix.diagonal_apply]

private lemma neg_one_pow_mul_self_real (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Gauge conjugation of `transmonChargeHamiltonian` by `transmonGaugeSign` yields the positive
off-diagonal Jacobi matrix with `b = EJ / 2`. -/
theorem transmonChargeHamiltonian_gauge_conj (EC EJ ng : ℝ) (K : ℕ) :
    transmonGaugeSign K * transmonChargeHamiltonian EC EJ ng K * transmonGaugeSign K =
      Polynomial.jacobiMatrix (transmonChargeDiag EC ng K) (fun _ ↦ EJ / 2) (2 * K + 1) := by
  ext i j
  simp only [transmonGaugeSign_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    transmonChargeHamiltonian_apply, Polynomial.jacobiMatrix_apply, transmonChargeDiag_apply]
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte]
    linear_combination
      (4 * EC * ((j.1 : ℝ) - (K : ℝ) - ng) ^ 2) * neg_one_pow_mul_self_real j.1
  · by_cases h1 : i.1 + 1 = j.1
    · simp only [hij, h1, true_or, ↓reduceIte]
      rw [← h1, pow_succ]
      linear_combination (-EJ / 2) * (-1 : ℝ) * neg_one_pow_mul_self_real i.1
    · by_cases h2 : j.1 + 1 = i.1
      · simp only [hij, h1, h2, or_true, ↓reduceIte]
        rw [← h2, pow_succ]
        linear_combination (-EJ / 2) * (-1 : ℝ) * neg_one_pow_mul_self_real j.1
      · simp [hij, h1, h2]

/-- Whenever `EJ ≠ 0`, both `transmonChargeHamiltonian` and its gauge-conjugated Jacobi matrix
have strictly simple (strictly increasing) eigenvalues. -/
theorem transmonChargeHamiltonian_eigenvalues_strictMono {EC EJ ng : ℝ} (K : ℕ) (hEJ : EJ ≠ 0) :
    StrictMono (transmonChargeHamiltonian_isHermitian EC EJ ng K).eigenvaluesInc ∧
      StrictMono (Polynomial.jacobiMatrix_isHermitian
        (transmonChargeDiag EC ng K) (fun _ ↦ EJ / 2) (2 * K + 1)).eigenvaluesInc := by
  have hb_neg : ∀ k, 1 ≤ k → k < 2 * K + 1 → (-EJ / 2 : ℝ) ≠ 0 :=
    fun _ _ _ ↦ div_ne_zero (neg_ne_zero.mpr hEJ) two_ne_zero
  have hb_pos : ∀ k, 1 ≤ k → k < 2 * K + 1 → (EJ / 2 : ℝ) ≠ 0 :=
    fun _ _ _ ↦ div_ne_zero hEJ two_ne_zero
  refine ⟨?_, jacobi_eigenvalues_strictMono hb_pos⟩
  rw [Matrix.IsHermitian.eigenvaluesInc_congr
    (transmonChargeHamiltonian_eq_jacobiMatrix EC EJ ng K)]
  exact jacobi_eigenvalues_strictMono hb_neg

private lemma deriv_deriv_comp_two_mul_add {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) (c z : ℝ) :
    deriv (deriv (fun w : ℝ ↦ ψ (2 * w + c))) z = 4 * deriv (deriv ψ) (2 * z + c) := by
  have hlin : ∀ w : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * u + c) 2 w := fun w ↦ by
    simpa using ((hasDerivAt_id w).const_mul (2 : ℝ)).add_const c
  have hd1 : deriv (fun w : ℝ ↦ ψ (2 * w + c)) = fun w ↦ 2 * deriv ψ (2 * w + c) := by
    ext w
    have hcomp : HasDerivAt (fun u : ℝ ↦ ψ (2 * u + c)) ((2 : ℝ) • deriv ψ (2 * w + c)) w :=
      (hψ (2 * w + c)).hasDerivAt.scomp w (hlin w)
    rw [hcomp.deriv, Complex.real_smul, Complex.ofReal_ofNat]
  rw [hd1]
  have hcomp2 : HasDerivAt (fun u : ℝ ↦ 2 * deriv ψ (2 * u + c))
      (2 * ((2 : ℝ) • deriv (deriv ψ) (2 * z + c))) z := by
    have hs : HasDerivAt (deriv ψ ∘ fun u : ℝ ↦ 2 * u + c)
        ((2 : ℝ) • deriv (deriv ψ) (2 * z + c)) z :=
      (hψ' (2 * z + c)).hasDerivAt.scomp z (hlin z)
    simpa [Function.comp_def] using hs.const_mul (2 : ℂ)
  rw [hcomp2.deriv, Complex.real_smul, Complex.ofReal_ofNat]
  ring

/-- Equivalence between the phase-space transmon eigenvalue ODE and the Mathieu ODE under the
unshifted coordinate `y(z) = ψ(2 * z)` with `q = EJ / (2 * EC)` and `a = E / EC`. -/
theorem transmon_phaseODE_iff_mathieu_unshifted {ψ : ℝ → ℂ} {EC EJ E : ℝ} (hEC : EC ≠ 0)
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) :
    let y : ℝ → ℂ := fun z ↦ ψ (2 * z)
    let q : ℝ := EJ / (2 * EC)
    let a : ℝ := E / EC
    (∀ φ : ℝ, -4 * (EC : ℂ) * deriv (deriv ψ) φ - (EJ : ℂ) * (Real.cos φ : ℂ) * ψ φ =
        (E : ℂ) * ψ φ) ↔
      (∀ z : ℝ, deriv (deriv y) z + ((a : ℂ) + 2 * (q : ℂ) * (Real.cos (2 * z) : ℂ)) * y z =
        0) := by
  intro y q a
  have hECc : (EC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEC
  have hd (z : ℝ) : deriv (deriv y) z = 4 * deriv (deriv ψ) (2 * z) := by
    simpa [y] using deriv_deriv_comp_two_mul_add hψ hψ' 0 z
  constructor
  · intro h z
    have hz := h (2 * z)
    rw [hd z]
    simp only [y, a, q, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hECc]
    linear_combination -hz
  · intro h φ
    have hz := h (φ / 2)
    have hφ : 2 * (φ / 2) = φ := by ring
    rw [hd (φ / 2), hφ] at hz
    simp only [y, hφ, a, q, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] at hz
    have hz' : (EC : ℂ) * (4 * deriv (deriv ψ) φ +
        ((E : ℂ) / (EC : ℂ) + 2 * ((EJ : ℂ) / (2 * (EC : ℂ))) * (Real.cos φ : ℂ)) * ψ φ) =
        0 := by rw [hz, mul_zero]
    have hexp : (EC : ℂ) * (4 * deriv (deriv ψ) φ +
        ((E : ℂ) / (EC : ℂ) + 2 * ((EJ : ℂ) / (2 * (EC : ℂ))) * (Real.cos φ : ℂ)) * ψ φ) =
        4 * (EC : ℂ) * deriv (deriv ψ) φ + (EJ : ℂ) * (Real.cos φ : ℂ) * ψ φ +
          (E : ℂ) * ψ φ := by
      field_simp [hECc]
      ring
    linear_combination -hz' + hexp

/-- Equivalence between the phase-space transmon eigenvalue ODE and the canonical Mathieu ODE
`w''(z) + (a - 2 q cos(2z)) w(z) = 0` under the half-period shift `w(z) = ψ(2 * z + π)` with
`q = EJ / (2 * EC)` and `a = E / EC`. -/
theorem transmon_phaseODE_iff_mathieu_canonical {ψ : ℝ → ℂ} {EC EJ E : ℝ} (hEC : EC ≠ 0)
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) :
    let w : ℝ → ℂ := fun z ↦ ψ (2 * z + Real.pi)
    let q : ℝ := EJ / (2 * EC)
    let a : ℝ := E / EC
    (∀ φ : ℝ, -4 * (EC : ℂ) * deriv (deriv ψ) φ - (EJ : ℂ) * (Real.cos φ : ℂ) * ψ φ =
        (E : ℂ) * ψ φ) ↔
      (∀ z : ℝ, deriv (deriv w) z + ((a : ℂ) - 2 * (q : ℂ) * (Real.cos (2 * z) : ℂ)) * w z =
        0) := by
  intro w q a
  have hECc : (EC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEC
  have hd (z : ℝ) : deriv (deriv w) z = 4 * deriv (deriv ψ) (2 * z + Real.pi) :=
    deriv_deriv_comp_two_mul_add hψ hψ' Real.pi z
  constructor
  · intro h z
    have hz := h (2 * z + Real.pi)
    rw [Real.cos_add_pi, Complex.ofReal_neg] at hz
    rw [hd z]
    simp only [w, a, q, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hECc]
    linear_combination -hz
  · intro h φ
    have hz := h ((φ - Real.pi) / 2)
    have hφ : 2 * ((φ - Real.pi) / 2) + Real.pi = φ := by ring
    have hcos : Real.cos (2 * ((φ - Real.pi) / 2)) = -Real.cos φ := by
      rw [show 2 * ((φ - Real.pi) / 2) = φ - Real.pi by ring, Real.cos_sub_pi]
    rw [hd ((φ - Real.pi) / 2), hφ, hcos, Complex.ofReal_neg] at hz
    simp only [w, hφ, a, q, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] at hz
    have hz' : (EC : ℂ) * (4 * deriv (deriv ψ) φ +
        ((E : ℂ) / (EC : ℂ) - 2 * ((EJ : ℂ) / (2 * (EC : ℂ))) * -(Real.cos φ : ℂ)) * ψ φ) =
        0 := by rw [hz, mul_zero]
    have hexp : (EC : ℂ) * (4 * deriv (deriv ψ) φ +
        ((E : ℂ) / (EC : ℂ) - 2 * ((EJ : ℂ) / (2 * (EC : ℂ))) * -(Real.cos φ : ℂ)) * ψ φ) =
        4 * (EC : ℂ) * deriv (deriv ψ) φ + (EJ : ℂ) * (Real.cos φ : ℂ) * ψ φ +
          (E : ℂ) * ψ φ := by
      field_simp [hECc]
      ring
    linear_combination -hz' + hexp

/-! ## Section 3: Quartic Transmon Plasma Frequency & Anharmonicity on `TauCeti.hermiteFunction` -/

private lemma integral_sq_three_hermite {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ℝ) :
    ∫ x : ℝ, (a * TauCeti.hermiteFunction i x + b * TauCeti.hermiteFunction j x +
        c * TauCeti.hermiteFunction k x) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hI (r s : ℕ) :
      Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction r x * TauCeti.hermiteFunction s x) volume :=
    (TauCeti.memLp_two_hermiteFunction r).integrable_mul (TauCeti.memLp_two_hermiteFunction s)
  have hpt (x : ℝ) :
      (a * TauCeti.hermiteFunction i x + b * TauCeti.hermiteFunction j x +
          c * TauCeti.hermiteFunction k x) ^ 2 =
        a ^ 2 * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction i x) +
          b ^ 2 * (TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j x) +
          c ^ 2 * (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k x) +
          (2 * a * b * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x) +
            2 * a * c * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction k x) +
            2 * b * c * (TauCeti.hermiteFunction j x * TauCeti.hermiteFunction k x)) := by ring
  simp_rw [hpt]
  have hL1a : Integrable (fun x : ℝ ↦
      a ^ 2 * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction i x) +
        b ^ 2 * (TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j x)) volume :=
    ((hI i i).const_mul _).add ((hI j j).const_mul _)
  have hL1 : Integrable (fun x : ℝ ↦
      a ^ 2 * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction i x) +
        b ^ 2 * (TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j x) +
        c ^ 2 * (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k x)) volume :=
    hL1a.add ((hI k k).const_mul _)
  have hL2a : Integrable (fun x : ℝ ↦
      2 * a * b * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x) +
        2 * a * c * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction k x)) volume :=
    ((hI i j).const_mul _).add ((hI i k).const_mul _)
  have hL2 : Integrable (fun x : ℝ ↦
      2 * a * b * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x) +
        2 * a * c * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction k x) +
        2 * b * c * (TauCeti.hermiteFunction j x * TauCeti.hermiteFunction k x)) volume :=
    hL2a.add ((hI j k).const_mul _)
  rw [integral_add hL1 hL2,
    integral_add hL1a ((hI k k).const_mul _),
    integral_add ((hI i i).const_mul _) ((hI j j).const_mul _),
    integral_add hL2a ((hI j k).const_mul _),
    integral_add ((hI i j).const_mul _) ((hI i k).const_mul _)]
  simp only [integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    hij, hik, hjk, ↓reduceIte]
  ring

/-- Second position moment of the $n$-th normalized Hermite function:
`∫ x, x^2 * ψ_n(x)^2 = n + 1 / 2`. -/
theorem integral_x_sq_mul_hermiteFunction_sq (n : ℕ) :
    ∫ x : ℝ, x ^ 2 * (TauCeti.hermiteFunction n x) ^ 2 = (n : ℝ) + 1 / 2 := by
  have hpt (x : ℝ) : x ^ 2 * (TauCeti.hermiteFunction n x) ^ 2 =
      (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x +
        Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x +
        0 * TauCeti.hermiteFunction (n + 2) x) ^ 2 := by
    rw [show x ^ 2 * (TauCeti.hermiteFunction n x) ^ 2 =
        (x * TauCeti.hermiteFunction n x) ^ 2 by ring, TauCeti.mul_hermiteFunction]
    ring
  simp_rw [hpt]
  rw [integral_sq_three_hermite (by omega) (by omega) (by omega),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- Fourth position moment of the $n$-th normalized Hermite function:
`∫ x, x^4 * ψ_n(x)^2 = (3 / 4) * (2 * n^2 + 2 * n + 1)`. -/
theorem integral_x_pow_four_mul_hermiteFunction_sq (n : ℕ) :
    ∫ x : ℝ, x ^ 4 * (TauCeti.hermiteFunction n x) ^ 2 =
      (3 / 4 : ℝ) * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) := by
  have hsq (a : ℝ) (ha : 0 ≤ a) : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  match n with
  | 0 =>
    have hpt (x : ℝ) : x ^ 4 * (TauCeti.hermiteFunction 0 x) ^ 2 =
        ((Real.sqrt (1 / 2) * Real.sqrt 1) * TauCeti.hermiteFunction 2 x +
          (1 / 2) * TauCeti.hermiteFunction 0 x + 0 * TauCeti.hermiteFunction 1 x) ^ 2 := by
      have h1 := TauCeti.mul_hermiteFunction 0 x
      have h2 := TauCeti.mul_hermiteFunction 1 x
      simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, add_zero, zero_add,
        Nat.cast_one, Nat.sub_self] at h1 h2
      have hx2 : x ^ 2 * TauCeti.hermiteFunction 0 x =
          (Real.sqrt (1 / 2) * Real.sqrt 1) * TauCeti.hermiteFunction 2 x +
            (1 / 2) * TauCeti.hermiteFunction 0 x := by
        calc x ^ 2 * TauCeti.hermiteFunction 0 x
            = x * (x * TauCeti.hermiteFunction 0 x) := by ring
          _ = Real.sqrt (1 / 2) * (x * TauCeti.hermiteFunction 1 x) := by rw [h1]; ring
          _ = (Real.sqrt (1 / 2) * Real.sqrt 1) * TauCeti.hermiteFunction 2 x +
                (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) * TauCeti.hermiteFunction 0 x := by
              rw [h2, show ((1 : ℝ) + 1) / 2 = 1 by ring]; ring
          _ = (Real.sqrt (1 / 2) * Real.sqrt 1) * TauCeti.hermiteFunction 2 x +
                (1 / 2) * TauCeti.hermiteFunction 0 x := by
              rw [hsq (1 / 2) (by positivity)]
      rw [show x ^ 4 * (TauCeti.hermiteFunction 0 x) ^ 2 =
          (x ^ 2 * TauCeti.hermiteFunction 0 x) ^ 2 by ring, hx2]
      ring
    simp_rw [hpt]
    rw [integral_sq_three_hermite (by omega) (by omega) (by omega), mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num
  | 1 =>
    have hpt (x : ℝ) : x ^ 4 * (TauCeti.hermiteFunction 1 x) ^ 2 =
        ((Real.sqrt 1 * Real.sqrt (3 / 2)) * TauCeti.hermiteFunction 3 x +
          (3 / 2) * TauCeti.hermiteFunction 1 x + 0 * TauCeti.hermiteFunction 0 x) ^ 2 := by
      have h0 := TauCeti.mul_hermiteFunction 0 x
      have h1 := TauCeti.mul_hermiteFunction 1 x
      have h2 := TauCeti.mul_hermiteFunction 2 x
      simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, add_zero, zero_add,
        Nat.cast_one, Nat.sub_self, Nat.cast_ofNat] at h0 h1 h2
      have hx2 : x ^ 2 * TauCeti.hermiteFunction 1 x =
          (Real.sqrt 1 * Real.sqrt (3 / 2)) * TauCeti.hermiteFunction 3 x +
            (3 / 2) * TauCeti.hermiteFunction 1 x := by
        calc x ^ 2 * TauCeti.hermiteFunction 1 x
            = x * (x * TauCeti.hermiteFunction 1 x) := by ring
          _ = Real.sqrt 1 * (x * TauCeti.hermiteFunction 2 x) +
                Real.sqrt (1 / 2) * (x * TauCeti.hermiteFunction 0 x) := by
              rw [h1, show ((1 : ℝ) + 1) / 2 = 1 by ring]; ring
          _ = (Real.sqrt 1 * Real.sqrt (3 / 2)) * TauCeti.hermiteFunction 3 x +
                (Real.sqrt 1 * Real.sqrt 1 + Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) *
                  TauCeti.hermiteFunction 1 x := by
              rw [h2, h0, show ((2 : ℝ) + 1) / 2 = 3 / 2 by ring,
                show (2 : ℝ) / 2 = 1 by ring]; ring
          _ = (Real.sqrt 1 * Real.sqrt (3 / 2)) * TauCeti.hermiteFunction 3 x +
                (3 / 2) * TauCeti.hermiteFunction 1 x := by
              rw [hsq 1 (by positivity), hsq (1 / 2) (by positivity)]; ring
      rw [show x ^ 4 * (TauCeti.hermiteFunction 1 x) ^ 2 =
          (x ^ 2 * TauCeti.hermiteFunction 1 x) ^ 2 by ring, hx2]
      ring
    simp_rw [hpt]
    rw [integral_sq_three_hermite (by omega) (by omega) (by omega), mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num
  | k + 2 =>
    set u : ℝ := ((k + 2 : ℕ) : ℝ)
    have hu : 2 ≤ u := by
      dsimp only [u]; norm_cast; omega
    have hpt (x : ℝ) : x ^ 4 * (TauCeti.hermiteFunction (k + 2) x) ^ 2 =
        ((Real.sqrt ((u + 1) / 2) * Real.sqrt ((u + 2) / 2)) *
            TauCeti.hermiteFunction (k + 4) x +
          (u + 1 / 2) * TauCeti.hermiteFunction (k + 2) x +
          (Real.sqrt (u / 2) * Real.sqrt ((u - 1) / 2)) *
            TauCeti.hermiteFunction k x) ^ 2 := by
      have hm := TauCeti.mul_hermiteFunction (k + 2) x
      have hp := TauCeti.mul_hermiteFunction (k + 3) x
      have hn := TauCeti.mul_hermiteFunction (k + 1) x
      have hcast3 : ((k + 3 : ℕ) : ℝ) = u + 1 := by simp only [u, Nat.cast_add]; ring
      have hcast1 : ((k + 1 : ℕ) : ℝ) = u - 1 := by simp only [u, Nat.cast_add]; ring
      rw [show k + 2 - 1 = k + 1 by omega] at hm
      rw [show k + 3 - 1 = k + 2 by omega, hcast3] at hp
      rw [show k + 1 - 1 = k by omega, hcast1] at hn
      have hx2 : x ^ 2 * TauCeti.hermiteFunction (k + 2) x =
          (Real.sqrt ((u + 1) / 2) * Real.sqrt ((u + 2) / 2)) *
              TauCeti.hermiteFunction (k + 4) x +
            (u + 1 / 2) * TauCeti.hermiteFunction (k + 2) x +
            (Real.sqrt (u / 2) * Real.sqrt ((u - 1) / 2)) *
              TauCeti.hermiteFunction k x := by
        calc x ^ 2 * TauCeti.hermiteFunction (k + 2) x
            = x * (x * TauCeti.hermiteFunction (k + 2) x) := by ring
          _ = Real.sqrt ((u + 1) / 2) * (x * TauCeti.hermiteFunction (k + 3) x) +
                Real.sqrt (u / 2) * (x * TauCeti.hermiteFunction (k + 1) x) := by rw [hm]; ring
          _ = (Real.sqrt ((u + 1) / 2) * Real.sqrt ((u + 2) / 2)) *
                  TauCeti.hermiteFunction (k + 4) x +
                (Real.sqrt ((u + 1) / 2) * Real.sqrt ((u + 1) / 2) +
                  Real.sqrt (u / 2) * Real.sqrt (u / 2)) *
                  TauCeti.hermiteFunction (k + 2) x +
                (Real.sqrt (u / 2) * Real.sqrt ((u - 1) / 2)) *
                  TauCeti.hermiteFunction k x := by
              rw [hp, hn, show u + 1 + 1 = u + 2 by ring,
                show u - 1 + 1 = u by ring]; ring
          _ = _ := by
              rw [hsq ((u + 1) / 2) (by linarith), hsq (u / 2) (by linarith)]; ring
      rw [show x ^ 4 * (TauCeti.hermiteFunction (k + 2) x) ^ 2 =
          (x ^ 2 * TauCeti.hermiteFunction (k + 2) x) ^ 2 by ring, hx2]
    simp_rw [hpt]
    rw [integral_sq_three_hermite (by omega) (by omega) (by omega),
      mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The rescaled Hermite eigenstate `ψ(φ) = hermiteFunction n ((EJ / (8 EC))^(1/4) * φ)` solves
the linearized plasma harmonic-oscillator ODE with energy `√(8 EJ EC) * (n + 1 / 2)`. -/
theorem transmon_plasma_harmonic_eigenstate {EC EJ : ℝ} (hEC : 0 < EC) (hEJ : 0 < EJ)
    (n : ℕ) (φ : ℝ) :
    let c : ℝ := (EJ / (8 * EC)) ^ (1 / 4 : ℝ);
    let ψ : ℝ → ℝ := fun y ↦ TauCeti.hermiteFunction n (c * y);
    -4 * EC * deriv (deriv ψ) φ + (EJ / 2) * φ ^ 2 * ψ φ =
      Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) * ψ φ := by
  intro c ψ
  have hpos : 0 ≤ EJ / (8 * EC) := by positivity
  have hc2 : c ^ 2 = Real.sqrt (EJ / (8 * EC)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast c 2, ← Real.rpow_mul hpos]
    norm_num
  have hc4 : (c ^ 2) ^ 2 = EJ / (8 * EC) := by
    rw [hc2, Real.sq_sqrt hpos]
  have hosc := TauCeti.hermiteFunction_comp_mul_oscillator n c φ
  have hmul : 4 * EC * c ^ 2 * (2 * (n : ℝ) + 1) =
      Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) := by
    have h1 : 4 * EC * Real.sqrt (EJ / (8 * EC)) = Real.sqrt (2 * EJ * EC) := by
      have h4EC : (0 : ℝ) ≤ 4 * EC := by positivity
      rw [← Real.sqrt_sq h4EC, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hEC.ne']
      ring
    rw [hc2, show 4 * EC * Real.sqrt (EJ / (8 * EC)) * (2 * (n : ℝ) + 1) =
        (4 * EC * Real.sqrt (EJ / (8 * EC))) * (2 * (n : ℝ) + 1) by ring, h1,
      show (8 : ℝ) * EJ * EC = 4 * (2 * EJ * EC) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]
    ring
  calc -4 * EC * deriv (deriv ψ) φ + (EJ / 2) * φ ^ 2 * ψ φ
      = 4 * EC * (-deriv (deriv ψ) φ + (c ^ 2) ^ 2 * φ ^ 2 * ψ φ) := by
          rw [hc4]; field_simp [hEC.ne']; ring
    _ = 4 * EC * (c ^ 2 * (2 * (n : ℝ) + 1) * ψ φ) := by rw [hosc]
    _ = Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) * ψ φ := by
          linear_combination ψ φ * hmul

/-- First-order quartic transmon energy level obtained from the fourth-order cosine expansion
`-EJ + (EJ / 2) φ^2 - (EJ / 24) φ^4` evaluated on `TauCeti.hermiteFunction n` at phase scale
`φ = (8 * EC / EJ)^(1 / 4) * x`. -/
noncomputable def transmonQuarticLevel (EC EJ : ℝ) (n : ℕ) : ℝ :=
  -EJ + Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) -
    (EJ / 24) * ∫ x : ℝ,
      (((8 * EC / EJ) ^ (1 / 4 : ℝ) * x) ^ 4) * (TauCeti.hermiteFunction n x) ^ 2

theorem transmonQuarticLevel_def :
    transmonQuarticLevel = fun (EC EJ : ℝ) (n : ℕ) ↦
      -EJ + Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) -
        (EJ / 24) * ∫ x : ℝ,
          (((8 * EC / EJ) ^ (1 / 4 : ℝ) * x) ^ 4) *
            (TauCeti.hermiteFunction n x) ^ 2 := by rfl

@[simp]
theorem transmonQuarticLevel_apply (EC EJ : ℝ) (n : ℕ) :
    transmonQuarticLevel EC EJ n =
      -EJ + Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) -
        (EJ / 24) * ∫ x : ℝ,
          (((8 * EC / EJ) ^ (1 / 4 : ℝ) * x) ^ 4) *
            (TauCeti.hermiteFunction n x) ^ 2 := by rfl

/-- Exact evaluation of `transmonQuarticLevel` and equality with the asymptotic Mathieu
characteristic expansion `EC * (-2q + 2(2n + 1)√q - ((2n + 1)^2 + 1) / 8)` for `q = EJ / (2 EC)`. -/
theorem transmonQuarticLevel_eq_mathieu_asymptotic {EC EJ : ℝ} (hEC : 0 < EC) (hEJ : 0 < EJ)
    (n : ℕ) :
    let q : ℝ := EJ / (2 * EC)
    transmonQuarticLevel EC EJ n =
      -EJ + Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) -
        (EC / 12) * (6 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 3) ∧
      transmonQuarticLevel EC EJ n =
        EC * (-2 * q + 2 * (2 * (n : ℝ) + 1) * Real.sqrt q -
          ((2 * (n : ℝ) + 1) ^ 2 + 1) / 8) := by
  intro q
  set α : ℝ := (8 * EC / EJ) ^ (1 / 4 : ℝ)
  have hα4 : α ^ 4 = 8 * EC / EJ := by
    rw [← Real.rpow_natCast α 4, ← Real.rpow_mul (by positivity)]
    norm_num
  have hint : ∫ x : ℝ, ((α * x) ^ 4) * (TauCeti.hermiteFunction n x) ^ 2 =
      (8 * EC / EJ) * ((3 / 4 : ℝ) * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1)) := by
    simp_rw [mul_pow, mul_assoc]
    rw [integral_const_mul, hα4, integral_x_pow_four_mul_hermiteFunction_sq]
  have h1 : transmonQuarticLevel EC EJ n =
      -EJ + Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) -
        (EC / 12) * (6 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 3) := by
    rw [transmonQuarticLevel_apply, hint]
    field_simp [hEJ.ne']
    ring
  refine ⟨h1, ?_⟩
  have hsqrt : 2 * EC * Real.sqrt q = Real.sqrt (2 * EJ * EC) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * EC), ← Real.sqrt_mul (by positivity)]
    congr 1
    simp only [q]
    field_simp [hEC.ne']
  have hharm : EC * (2 * (2 * (n : ℝ) + 1) * Real.sqrt q) =
      Real.sqrt (8 * EJ * EC) * ((n : ℝ) + 1 / 2) := by
    rw [show EC * (2 * (2 * (n : ℝ) + 1) * Real.sqrt q) =
        (2 * EC * Real.sqrt q) * (2 * (n : ℝ) + 1) by ring, hsqrt,
      show (8 : ℝ) * EJ * EC = 4 * (2 * EJ * EC) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]
    ring
  have h2q : EC * (2 * q) = EJ := by
    simp only [q]
    field_simp [hEC.ne']
  rw [h1]
  linear_combination h2q - hharm

/-- Fundamental quartic transmon transition frequency `ω_01 = E_1 - E_0 = √(8 EJ EC) - EC`. -/
theorem transmonQuarticLevel_omega01 {EC EJ : ℝ} (hEC : 0 < EC) (hEJ : 0 < EJ) :
    transmonQuarticLevel EC EJ 1 - transmonQuarticLevel EC EJ 0 =
      Real.sqrt (8 * EJ * EC) - EC := by
  rw [(transmonQuarticLevel_eq_mathieu_asymptotic hEC hEJ 1).1,
    (transmonQuarticLevel_eq_mathieu_asymptotic hEC hEJ 0).1]
  norm_num
  ring

/-- Quartic transmon anharmonicity `α = (E_2 - E_1) - (E_1 - E_0) = -EC`. -/
theorem transmonQuarticLevel_anharmonicity {EC EJ : ℝ} (hEC : 0 < EC) (hEJ : 0 < EJ) :
    (transmonQuarticLevel EC EJ 2 - transmonQuarticLevel EC EJ 1) -
        (transmonQuarticLevel EC EJ 1 - transmonQuarticLevel EC EJ 0) = -EC := by
  rw [(transmonQuarticLevel_eq_mathieu_asymptotic hEC hEJ 2).1,
    (transmonQuarticLevel_eq_mathieu_asymptotic hEC hEJ 1).1,
    (transmonQuarticLevel_eq_mathieu_asymptotic hEC hEJ 0).1]
  norm_num
  ring

/-- Adjacent momentum matrix elements of `TauCeti.hermiteFunction` satisfy
`|∫ ψ_j * ψ'_{j+1}| = √((j + 1) / 2)`, giving the harmonic-limit ratio `|n_12| / |n_01| = √2`. -/
theorem integral_hermite_charge_ratio (j : ℕ) :
    |∫ x : ℝ, TauCeti.hermiteFunction j x * deriv (TauCeti.hermiteFunction (j + 1)) x| =
        Real.sqrt (((j : ℝ) + 1) / 2) ∧
      |∫ x : ℝ, TauCeti.hermiteFunction 1 x * deriv (TauCeti.hermiteFunction 2) x| /
        |∫ x : ℝ, TauCeti.hermiteFunction 0 x * deriv (TauCeti.hermiteFunction 1) x| =
          Real.sqrt 2 := by
  have hval (k : ℕ) :
      |∫ x : ℝ, TauCeti.hermiteFunction k x * deriv (TauCeti.hermiteFunction (k + 1)) x| =
        Real.sqrt (((k : ℝ) + 1) / 2) := by
    have hI (r : ℕ) :
        Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction k x * TauCeti.hermiteFunction r x)
          volume :=
      (TauCeti.memLp_two_hermiteFunction k).integrable_mul (TauCeti.memLp_two_hermiteFunction r)
    have hpt (x : ℝ) :
        TauCeti.hermiteFunction k x * deriv (TauCeti.hermiteFunction (k + 1)) x =
          Real.sqrt (((k : ℝ) + 1) / 2) *
              (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k x) -
            Real.sqrt (((k : ℝ) + 2) / 2) *
              (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (k + 2) x) := by
      rw [TauCeti.deriv_hermiteFunction (k + 1) x, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      ring
    simp_rw [hpt]
    rw [integral_sub ((hI k).const_mul _) ((hI (k + 2)).const_mul _), integral_const_mul,
      integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction,
      TauCeti.integral_hermiteFunction_mul_hermiteFunction,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ by omega),
      mul_one, mul_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨hval j, ?_⟩
  rw [hval 1, hval 0, ← Real.sqrt_div (by norm_num)]
  congr 1
  norm_num

/-! ## Section 4: Bloch-Siegert Shift & QRM Ground-State Virtual Photon Population -/

/-- Odd-parity diagonal sequence `a_n = n * ω_r + (-1)^(n + 1) * (ω_q / 2)` of the quantum Rabi
parity-sector Jacobi matrix (`ℏ = 1`). -/
noncomputable def qrmOddSectorDiag (ωr ωq : ℝ) (n : ℕ) : ℝ :=
  ωr * (n : ℝ) + (-1 : ℝ) ^ (n + 1) * (ωq / 2)

theorem qrmOddSectorDiag_def (ωr ωq : ℝ) :
    qrmOddSectorDiag ωr ωq = fun (n : ℕ) ↦ ωr * (n : ℝ) + (-1 : ℝ) ^ (n + 1) * (ωq / 2) := by
  rfl

@[simp]
theorem qrmOddSectorDiag_apply (ωr ωq : ℝ) (n : ℕ) :
    qrmOddSectorDiag ωr ωq n = ωr * (n : ℝ) + (-1 : ℝ) ^ (n + 1) * (ωq / 2) := by rfl

/-- Off-diagonal coupling sequence `b_n = g * √n` of the quantum Rabi parity-sector Jacobi
matrix (`ℏ = 1`). -/
noncomputable def qrmParityOffDiag (g : ℝ) (n : ℕ) : ℝ :=
  g * Real.sqrt (n : ℝ)

theorem qrmParityOffDiag_def (g : ℝ) :
    qrmParityOffDiag g = fun (n : ℕ) ↦ g * Real.sqrt (n : ℝ) := by rfl

@[simp]
theorem qrmParityOffDiag_apply (g : ℝ) (n : ℕ) :
    qrmParityOffDiag g n = g * Real.sqrt (n : ℝ) := by rfl

/-- Counter-rotating two-level leading block `J_cr(ω_r, ω_q, g)` of the odd-parity quantum Rabi
Jacobi matrix (`ℏ = 1`), spanning `{|g, 0⟩, |e, 1⟩}` with diagonal `(-ω_q / 2, ω_r + ω_q / 2)`
and off-diagonal coupling `g`. -/
noncomputable def qrmCounterRotatingBlock (ωr ωq g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Polynomial.jacobiMatrix (qrmOddSectorDiag ωr ωq) (qrmParityOffDiag g) 2

theorem qrmCounterRotatingBlock_def (ωr ωq g : ℝ) :
    qrmCounterRotatingBlock ωr ωq g =
      Polynomial.jacobiMatrix (qrmOddSectorDiag ωr ωq) (qrmParityOffDiag g) 2 := by rfl

@[simp]
theorem qrmCounterRotatingBlock_apply (ωr ωq g : ℝ) (i j : Fin 2) :
    qrmCounterRotatingBlock ωr ωq g i j =
      if i = 0 ∧ j = 0 then -ωq / 2
      else if i = 1 ∧ j = 1 then ωr + ωq / 2
      else g := by
  rw [qrmCounterRotatingBlock_def]
  fin_cases i <;> fin_cases j <;> simp [neg_div]

/-- Leading counter-rotating Bloch-Siegert frequency shift `δ_BS = g^2 / (ω_q + ω_r)`. -/
noncomputable def blochSiegertShift (g ωq ωr : ℝ) : ℝ :=
  g ^ 2 / (ωq + ωr)

theorem blochSiegertShift_def :
    blochSiegertShift = fun g ωq ωr ↦ g ^ 2 / (ωq + ωr) := by rfl

@[simp]
theorem blochSiegertShift_apply (g ωq ωr : ℝ) :
    blochSiegertShift g ωq ωr = g ^ 2 / (ωq + ωr) := by rfl

/-- Exact lower eigenvalue `E_0(g) = (ω_r - √((ω_q + ω_r)^2 + 4 g^2)) / 2` of
`qrmCounterRotatingBlock`. -/
noncomputable def qrmCounterRotatingGroundEnergy (ωr ωq g : ℝ) : ℝ :=
  (ωr - Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2)) / 2

theorem qrmCounterRotatingGroundEnergy_def :
    qrmCounterRotatingGroundEnergy =
      fun ωr ωq g ↦ (ωr - Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2)) / 2 := by rfl

@[simp]
theorem qrmCounterRotatingGroundEnergy_apply (ωr ωq g : ℝ) :
    qrmCounterRotatingGroundEnergy ωr ωq g =
      (ωr - Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2)) / 2 := by rfl

/-- Exact counter-rotating ground-state mixing angle `θ(g)` with `v_0(g) = (cos θ, -sin θ)`. -/
noncomputable def qrmMixingAngle (ωr ωq g : ℝ) : ℝ :=
  Real.arcsin
    (2 * g / Real.sqrt ((Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2) + (ωq + ωr)) ^ 2 + 4 * g ^ 2))

theorem qrmMixingAngle_def :
    qrmMixingAngle = fun ωr ωq g ↦
      Real.arcsin (2 * g /
        Real.sqrt ((Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2) + (ωq + ωr)) ^ 2 + 4 * g ^ 2)) := by
  rfl

@[simp]
theorem qrmMixingAngle_apply (ωr ωq g : ℝ) :
    qrmMixingAngle ωr ωq g =
      Real.arcsin (2 * g /
        Real.sqrt ((Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2) + (ωq + ωr)) ^ 2 + 4 * g ^ 2)) := by
  rfl

/-- Normalized ground eigenvector `(cos θ, -sin θ)` of `qrmCounterRotatingBlock`. -/
noncomputable def qrmCounterRotatingGroundVec (ωr ωq g : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (qrmMixingAngle ωr ωq g), -Real.sin (qrmMixingAngle ωr ωq g)]

theorem qrmCounterRotatingGroundVec_def (ωr ωq g : ℝ) :
    qrmCounterRotatingGroundVec ωr ωq g =
      ![Real.cos (qrmMixingAngle ωr ωq g), -Real.sin (qrmMixingAngle ωr ωq g)] := by rfl

@[simp]
theorem qrmCounterRotatingGroundVec_apply (ωr ωq g : ℝ) (i : Fin 2) :
    qrmCounterRotatingGroundVec ωr ωq g i =
      if i = 0 then Real.cos (qrmMixingAngle ωr ωq g) else -Real.sin (qrmMixingAngle ωr ωq g) := by
  rw [qrmCounterRotatingGroundVec_def]
  fin_cases i <;> simp

/-- Virtual excited-photon population `n_0(g) = sin^2 θ(g)` in the ground state of
`qrmCounterRotatingBlock`. -/
noncomputable def qrmGroundPhotonWeight (ωr ωq g : ℝ) : ℝ :=
  (Real.sin (qrmMixingAngle ωr ωq g)) ^ 2

theorem qrmGroundPhotonWeight_def :
    qrmGroundPhotonWeight = fun ωr ωq g ↦ (Real.sin (qrmMixingAngle ωr ωq g)) ^ 2 := by rfl

@[simp]
theorem qrmGroundPhotonWeight_apply (ωr ωq g : ℝ) :
    qrmGroundPhotonWeight ωr ωq g = (Real.sin (qrmMixingAngle ωr ωq g)) ^ 2 := by rfl

private lemma qrmMixing_sin_cos {ωr ωq : ℝ} (hS : 0 < ωq + ωr) (g : ℝ) :
    let sumFreq := ωq + ωr
    let R := Real.sqrt (sumFreq ^ 2 + 4 * g ^ 2)
    let D := Real.sqrt ((R + sumFreq) ^ 2 + 4 * g ^ 2)
    Real.sin (qrmMixingAngle ωr ωq g) = 2 * g / D ∧
      Real.cos (qrmMixingAngle ωr ωq g) = (R + sumFreq) / D ∧
      qrmGroundPhotonWeight ωr ωq g = 2 * g ^ 2 / (R * (R + sumFreq)) := by
  intro sumFreq R D
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hRS_pos : 0 < R + sumFreq := by linarith
  have hD_sq : D ^ 2 = (R + sumFreq) ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = sumFreq ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hbd : (2 * g / D) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hD_pos), hD_sq]
    nlinarith
  have hIcc : -1 ≤ 2 * g / D ∧ 2 * g / D ≤ 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one (2 * g / D)).mp hbd)
  have hsin : Real.sin (qrmMixingAngle ωr ωq g) = 2 * g / D := by
    simp only [qrmMixingAngle_apply, sumFreq, R, D]
    exact Real.sin_arcsin hIcc.1 hIcc.2
  have hcos : Real.cos (qrmMixingAngle ωr ωq g) = (R + sumFreq) / D := by
    simp only [qrmMixingAngle_apply, sumFreq, R, D]
    rw [Real.cos_arcsin, show 1 - (2 * g / D) ^ 2 = ((R + sumFreq) / D) ^ 2 by
      field_simp [hD_pos.ne']
      linarith [hD_sq], Real.sqrt_sq (div_nonneg hRS_pos.le hD_pos.le)]
  refine ⟨hsin, hcos, ?_⟩
  rw [qrmGroundPhotonWeight_apply, hsin, div_pow, hD_sq]
  have hden : (R + sumFreq) ^ 2 + 4 * g ^ 2 = 2 * R * (R + sumFreq) := by linarith [hR_sq]
  rw [hden]
  field_simp [hR_pos.ne', hRS_pos.ne']

/-- Exact normalized ground eigenpair `(E_0(g), (cos θ, -sin θ))` of `qrmCounterRotatingBlock`
and closed-form virtual photon population
`n_0(g) = (1 - (ω_q + ω_r) / √((ω_q + ω_r)^2 + 4g^2)) / 2`. -/
theorem qrmCounterRotatingGround_eigenpair {ωr ωq : ℝ} (hS : 0 < ωq + ωr) (g : ℝ) :
    let v0 := qrmCounterRotatingGroundVec ωr ωq g
    let E0 := qrmCounterRotatingGroundEnergy ωr ωq g
    v0 ⬝ᵥ v0 = 1 ∧
      qrmCounterRotatingBlock ωr ωq g *ᵥ v0 = E0 • v0 ∧
      (E0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - qrmCounterRotatingBlock ωr ωq g).det = 0 ∧
      qrmGroundPhotonWeight ωr ωq g = (v0 1) ^ 2 ∧
      qrmGroundPhotonWeight ωr ωq g =
        (1 / 2 : ℝ) * (1 - (ωq + ωr) / Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2)) := by
  intro v0 E0
  set sumFreq := ωq + ωr
  set R := Real.sqrt (sumFreq ^ 2 + 4 * g ^ 2)
  set D := Real.sqrt ((R + sumFreq) ^ 2 + 4 * g ^ 2)
  obtain ⟨hsin, hcos, hnw⟩ := qrmMixing_sin_cos hS g
  have hR_sq : R ^ 2 = sumFreq ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRS_pos : 0 < R + sumFreq := by linarith [hR_pos]
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hv0_0 : v0 0 = Real.cos (qrmMixingAngle ωr ωq g) := by
    simp [v0, qrmCounterRotatingGroundVec_def]
  have hv0_1 : v0 1 = -Real.sin (qrmMixingAngle ωr ωq g) := by
    simp [v0, qrmCounterRotatingGroundVec_def]
  have hB00 : qrmCounterRotatingBlock ωr ωq g 0 0 = -ωq / 2 := by simp
  have hB01 : qrmCounterRotatingBlock ωr ωq g 0 1 = g := by simp
  have hB10 : qrmCounterRotatingBlock ωr ωq g 1 0 = g := by simp
  have hB11 : qrmCounterRotatingBlock ωr ωq g 1 1 = ωr + ωq / 2 := by simp
  have hE0 : E0 = (ωr - R) / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dotProduct, Fin.sum_univ_two, hv0_0, hv0_1]
    rw [neg_mul_neg, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq _
  · ext i
    fin_cases i
    · rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      change qrmCounterRotatingBlock ωr ωq g 0 0 * v0 0 +
          qrmCounterRotatingBlock ωr ωq g 0 1 * v0 1 = E0 * v0 0
      rw [hB00, hB01, hv0_0, hv0_1, hE0, hcos, hsin]
      have halg : -(ωq * (R + sumFreq)) - 4 * g ^ 2 = (ωr - R) * (R + sumFreq) := by
        linear_combination hR_sq
      calc (-ωq / 2) * ((R + sumFreq) / D) + g * -(2 * g / D)
          = (-(ωq * (R + sumFreq)) - 4 * g ^ 2) / (2 * D) := by ring
        _ = ((ωr - R) * (R + sumFreq)) / (2 * D) := by rw [halg]
        _ = (ωr - R) / 2 * ((R + sumFreq) / D) := by ring
    · rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      change qrmCounterRotatingBlock ωr ωq g 1 0 * v0 0 +
          qrmCounterRotatingBlock ωr ωq g 1 1 * v0 1 = E0 * v0 1
      rw [hB10, hB11, hv0_0, hv0_1, hE0, hcos, hsin]
      dsimp only [R, sumFreq]
      ring
  · rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      hB00, hB01, hB10, hB11, hE0]
    norm_num
    linear_combination (1 / 4 : ℝ) * hR_sq
  · simp [v0, qrmGroundPhotonWeight_apply]
  · rw [hnw]
    rw [show Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2) = R from rfl,
      show ωq + ωr = sumFreq from rfl]
    have halg : 4 * g ^ 2 = (R + sumFreq) * (R - sumFreq) := by
      linear_combination -hR_sq
    rw [div_eq_iff (mul_ne_zero hR_pos.ne' hRS_pos.ne')]
    calc 2 * g ^ 2
        = (1 / 2 : ℝ) * (4 * g ^ 2) := by ring
      _ = (1 / 2 : ℝ) * ((R + sumFreq) * (R - sumFreq)) := by rw [← halg]
      _ = (1 / 2 : ℝ) * (1 - sumFreq / R) * (R * (R + sumFreq)) := by
            field_simp [hR_pos.ne']

/-- Quantitative Bloch-Siegert remainder bound on the ground-state energy of
`qrmCounterRotatingBlock`: `|E_0(g) - (-ω_q / 2 - g^2 / (ω_q + ω_r))| ≤ g^4 / (ω_q + ω_r)^3`. -/
theorem qrmCounterRotating_blochSiegert_bound {ωr ωq : ℝ} (hS : 0 < ωq + ωr) (g : ℝ) :
    |qrmCounterRotatingGroundEnergy ωr ωq g - (-ωq / 2 - blochSiegertShift g ωq ωr)| ≤
      g ^ 4 / (ωq + ωr) ^ 3 := by
  set sumFreq := ωq + ωr
  set R := Real.sqrt (sumFreq ^ 2 + 4 * g ^ 2)
  have hR_sq : R ^ 2 = sumFreq ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have hS_le_R : sumFreq ≤ R := by
    rw [← Real.sqrt_sq hS.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hRS_pos : 0 < R + sumFreq := by linarith
  have heq : qrmCounterRotatingGroundEnergy ωr ωq g - (-ωq / 2 - blochSiegertShift g ωq ωr) =
      4 * g ^ 4 / (sumFreq * (R + sumFreq) ^ 2) := by
    simp only [qrmCounterRotatingGroundEnergy_apply, blochSiegertShift_apply]
    have hsub : R - sumFreq = 4 * g ^ 2 / (R + sumFreq) := by
      field_simp [hRS_pos.ne']
      linarith [hR_sq]
    have h1 : (ωr - R) / 2 - (-ωq / 2 - g ^ 2 / sumFreq) = g ^ 2 / sumFreq - (R - sumFreq) / 2 := by
      simp only [sumFreq]; ring
    rw [show (ωr - Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2)) / 2 - (-ωq / 2 - g ^ 2 / (ωq + ωr)) =
        (ωr - R) / 2 - (-ωq / 2 - g ^ 2 / sumFreq) from rfl, h1, hsub]
    field_simp [hS.ne', hRS_pos.ne']
    linear_combination 2 * g ^ 2 * hR_sq
  rw [heq, abs_of_nonneg (by positivity)]
  have hden : 4 * sumFreq ^ 3 ≤ sumFreq * (R + sumFreq) ^ 2 := by
    have hm : 4 * sumFreq ^ 2 ≤ (R + sumFreq) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hm hS.le]
  calc 4 * g ^ 4 / (sumFreq * (R + sumFreq) ^ 2)
      ≤ 4 * g ^ 4 / (4 * sumFreq ^ 3) :=
        div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * g ^ 4)
          (by positivity : 0 < 4 * sumFreq ^ 3) hden
    _ = g ^ 4 / (ωq + ωr) ^ 3 := by
        dsimp only [sumFreq]
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring

/-- Sharp global fourth-order remainder bound on the ground-state virtual photon population:
`|n_0(g) - g^2 / (ω_q + ω_r)^2| ≤ 3 * g^4 / (ω_q + ω_r)^4`. -/
theorem qrmGroundPhotonWeight_sub_bound {ωr ωq : ℝ} (hS : 0 < ωq + ωr) (g : ℝ) :
    |qrmGroundPhotonWeight ωr ωq g - g ^ 2 / (ωq + ωr) ^ 2| ≤
      3 * g ^ 4 / (ωq + ωr) ^ 4 := by
  set sumFreq := ωq + ωr
  set R := Real.sqrt (sumFreq ^ 2 + 4 * g ^ 2)
  obtain ⟨_, _, hnw⟩ := qrmMixing_sin_cos hS g
  have hR_sq : R ^ 2 = sumFreq ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have hS_le_R : sumFreq ≤ R := by
    rw [← Real.sqrt_sq hS.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hR_pos : 0 < R := by linarith
  have hRS_pos : 0 < R + sumFreq := by linarith
  have heq : qrmGroundPhotonWeight ωr ωq g - g ^ 2 / sumFreq ^ 2 =
      -(4 * g ^ 4 * (R + 2 * sumFreq) / (sumFreq ^ 2 * R * (R + sumFreq) ^ 2)) := by
    rw [hnw]
    rw [show Real.sqrt ((ωq + ωr) ^ 2 + 4 * g ^ 2) = R from rfl,
      show ωq + ωr = sumFreq from rfl]
    have hdiff : 2 * sumFreq ^ 2 - R * (R + sumFreq) =
        -(sumFreq * (R - sumFreq) + 4 * g ^ 2) := by
      linear_combination -hR_sq
    have hprod : (R + sumFreq) * (sumFreq * (R - sumFreq) + 4 * g ^ 2) =
        4 * g ^ 2 * (R + 2 * sumFreq) := by
      linear_combination sumFreq * hR_sq
    have hden1 : R * (R + sumFreq) ≠ 0 := mul_ne_zero hR_pos.ne' hRS_pos.ne'
    have hden2 : sumFreq ^ 2 ≠ 0 := pow_ne_zero 2 hS.ne'
    rw [div_sub_div _ _ hden1 hden2, ← neg_div]
    calc (2 * g ^ 2 * sumFreq ^ 2 - R * (R + sumFreq) * g ^ 2) / (R * (R + sumFreq) * sumFreq ^ 2)
        = (g ^ 2 * (2 * sumFreq ^ 2 - R * (R + sumFreq)) * (R + sumFreq)) /
            (R * (R + sumFreq) * sumFreq ^ 2 * (R + sumFreq)) := by
            rw [mul_div_mul_right _ _ hRS_pos.ne']; ring
      _ = (-(g ^ 2 * ((R + sumFreq) * (sumFreq * (R - sumFreq) + 4 * g ^ 2)))) /
            (sumFreq ^ 2 * R * (R + sumFreq) ^ 2) := by
            rw [hdiff]; ring_nf
      _ = -(4 * g ^ 4 * (R + 2 * sumFreq)) / (sumFreq ^ 2 * R * (R + sumFreq) ^ 2) := by
            rw [hprod]; ring_nf
  rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : 4 * (R + 2 * sumFreq) ≤ 6 * (R + sumFreq) := by linarith
  have h1 : 4 * g ^ 4 * (R + 2 * sumFreq) * sumFreq ^ 4 ≤
      6 * g ^ 4 * (R + sumFreq) * sumFreq ^ 4 := by
    nlinarith [show 0 ≤ g ^ 4 * sumFreq ^ 4 by positivity]
  have h2 : 2 * sumFreq ^ 2 ≤ R * (R + sumFreq) := by nlinarith
  have h3 : 6 * g ^ 4 * (R + sumFreq) * sumFreq ^ 4 ≤
      3 * g ^ 4 * (sumFreq ^ 2 * R * (R + sumFreq) ^ 2) := by
    have h4 : 2 * sumFreq ^ 2 * (3 * g ^ 4 * sumFreq ^ 2 * (R + sumFreq)) ≤
        (R * (R + sumFreq)) * (3 * g ^ 4 * sumFreq ^ 2 * (R + sumFreq)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  linarith

/-- Weak-coupling asymptotic expansion of the ground-state virtual photon population:
`n_0(g) = g^2 / (ω_q + ω_r)^2 + O(g^4)` as `g → 0`. -/
theorem qrmGroundPhotonWeight_isBigO {ωr ωq : ℝ} (hS : 0 < ωq + ωr) :
    (fun g : ℝ ↦ qrmGroundPhotonWeight ωr ωq g - g ^ 2 / (ωq + ωr) ^ 2)
      =O[nhds 0] (fun g : ℝ ↦ g ^ 4) := by
  refine IsBigO.of_bound (3 / (ωq + ωr) ^ 4) (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ g ^ 4),
    div_mul_eq_mul_div]
  exact qrmGroundPhotonWeight_sub_bound hS g

end Papers.arxiv_2601_04407
