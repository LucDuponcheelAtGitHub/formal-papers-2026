module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Shruthi Srinivasan, Siva Nadarajah, "A
   Kinetic Energy Preserving and Entropy Conserving Two-Point Flux for Multi-species
   Compressible Flow", arXiv:2609.13503 (v2), https://arxiv.org/abs/2609.13503v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13503.ThermallyPerfectFlux

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Numerical Test-Case Initializations and Multi-Species Non-Vacuity Witnesses

This module formalizes the analytical definitions and multi-species initial conditions from
Section 3 (`results.tex:3-75`) of Srinivasan and Nadarajah (`arXiv:2609.13503v2`), together with
concrete 2-species (`H_2, O_2`) and 3-species (`H_2, O_2, N_2`) non-vacuity witnesses confirming
that all standing hypotheses of the CPG, TPG, and conservative-variable EC/KEP theorems are
jointly satisfied on realistic multi-species gas mixtures.

## Main declarations

* `speedOfSound`, `approxGridSpacing`, `localWaveSpeed`, `cflTimeStep`: convective CFL time-step
  and wavespeed formulas (`results.tex:3-6`, Eq. 20).
* `densityPulseTemp`, `densityPulse2SpeciesYH2`, `densityPulse2SpeciesYO2`,
  `densityPulse2Species_sum_eq_one`, `densityPulse3SpeciesYH2`, `densityPulse3SpeciesYO2`,
  `densityPulse3SpeciesYN2`, `densityPulse3Species_sum_eq_one`: 2-species and 3-species density
  pulse advection initial conditions and partition-of-unity theorems (`results.tex:11-30`).
* `tgvVelocityU`, `tgvVelocityV`, `tgvPressure`, `tgv_at_origin`: inviscid Taylor-Green vortex
  initial velocity and pressure fields (`results.tex:67-75`).
* `msEcKepFlux_twoSpecies_witness`, `msEcKepFlux_threeSpecies_witness`: concrete non-vacuity
  witnesses for 2-species and 3-species mixtures on both primitive and conservative carriers.

## Source correspondence

* `results.tex`:
  - `results.tex:3-6` (Eq. 20): `speedOfSound`, `approxGridSpacing`, `localWaveSpeed`,
    `cflTimeStep`.
  - `results.tex:11-30`: `densityPulseTemp`, `densityPulse2SpeciesYH2`, `densityPulse2SpeciesYO2`,
    `densityPulse2Species_sum_eq_one`, `densityPulse3SpeciesYH2`, `densityPulse3SpeciesYO2`,
    `densityPulse3SpeciesYN2`, `densityPulse3Species_sum_eq_one`.
  - `results.tex:67-75`: `tgvVelocityU`, `tgvVelocityV`, `tgvPressure`, `tgv_at_origin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13503

open Real NumericalAnalysis.SummationByParts

/-! ### Section 3: CFL Condition and Multi-Species Test Case Initializations (`results.tex:3-75`) -/

/-- Speed of sound `c = \sqrt{\gamma R T}` (`results.tex:6`). -/
noncomputable def speedOfSound (γ R T : ℝ) : ℝ := Real.sqrt (γ * R * T)

theorem speedOfSound_def (γ R T : ℝ) : speedOfSound γ R T = Real.sqrt (γ * R * T) := by rfl

@[simp, grind =]
theorem speedOfSound_apply (γ R T : ℝ) : speedOfSound γ R T = Real.sqrt (γ * R * T) := by rfl

theorem speedOfSound_pos {γ R T : ℝ} (hγ : 0 < γ) (hR : 0 < R) (hT : 0 < T) :
    0 < speedOfSound γ R T := by
  rw [speedOfSound_apply]; exact Real.sqrt_pos.mpr (mul_pos (mul_pos hγ hR) hT)

theorem speedOfSound_sq {γ R T : ℝ} (hγ : 0 ≤ γ) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    (speedOfSound γ R T) ^ 2 = γ * R * T := by
  rw [speedOfSound_apply]; exact Real.sq_sqrt (mul_nonneg (mul_nonneg hγ hR) hT)

/-- Approximate grid spacing `\tilde{\Delta x} = (x_{\max} - x_{\min}) / \text{DOF}^{1/\text{dim}}`
(`results.tex:4`, Eq. 20). -/
noncomputable def approxGridSpacing (xMin xMax dof dim : ℝ) : ℝ :=
  (xMax - xMin) / dof ^ (1 / dim)

theorem approxGridSpacing_def (xMin xMax dof dim : ℝ) :
    approxGridSpacing xMin xMax dof dim = (xMax - xMin) / dof ^ (1 / dim) := by rfl

@[simp, grind =]
theorem approxGridSpacing_apply (xMin xMax dof dim : ℝ) :
    approxGridSpacing xMin xMax dof dim = (xMax - xMin) / dof ^ (1 / dim) := by rfl

/-- Positivity of `approxGridSpacing` for `xMin < xMax`, `dof > 0`, and positive spatial
dimension `dim > 0`. -/
theorem approxGridSpacing_pos {xMin xMax dof dim : ℝ}
    (hx : xMin < xMax) (hdof : 0 < dof) (hdim : 0 < dim) :
    0 < approxGridSpacing xMin xMax dof dim := by
  rw [approxGridSpacing_apply]
  have hInv : 0 < 1 / dim := one_div_pos.mpr hdim
  have hpow : (0 : ℝ) ^ (1 / dim) < dof ^ (1 / dim) :=
    Real.rpow_lt_rpow (le_refl (0 : ℝ)) hdof hInv
  rw [Real.zero_rpow (ne_of_gt hInv)] at hpow
  exact div_pos (sub_pos.mpr hx) hpow

/-- Local convective wavespeed `\lambda = |v| + c` (`results.tex:4`, Eq. 20). -/
def localWaveSpeed (v c : ℝ) : ℝ := |v| + c

theorem localWaveSpeed_def (v c : ℝ) : localWaveSpeed v c = |v| + c := by rfl

@[simp, grind =]
theorem localWaveSpeed_apply (v c : ℝ) : localWaveSpeed v c = |v| + c := by rfl

theorem localWaveSpeed_pos (v : ℝ) {c : ℝ} (hc : 0 < c) : 0 < localWaveSpeed v c := by
  rw [localWaveSpeed_apply]; exact add_pos_of_nonneg_of_pos (abs_nonneg v) hc

/-- Convective CFL time step `\Delta t = \text{CFL} \cdot (\tilde{\Delta x} / \lambda_{\max})`
(`results.tex:4`, Eq. 20). -/
noncomputable def cflTimeStep (cfl dx lambdaMax : ℝ) : ℝ := cfl * (dx / lambdaMax)

theorem cflTimeStep_def (cfl dx lambdaMax : ℝ) :
    cflTimeStep cfl dx lambdaMax = cfl * (dx / lambdaMax) := by rfl

@[simp, grind =]
theorem cflTimeStep_apply (cfl dx lambdaMax : ℝ) :
    cflTimeStep cfl dx lambdaMax = cfl * (dx / lambdaMax) := by rfl

theorem cflTimeStep_pos {cfl dx lambdaMax : ℝ}
    (hcfl : 0 < cfl) (hdx : 0 < dx) (hlam : 0 < lambdaMax) :
    0 < cflTimeStep cfl dx lambdaMax := by
  rw [cflTimeStep_apply]; exact mul_pos hcfl (div_pos hdx hlam)

/-- Initial temperature profile `T(r^2) = T_0 - \frac{(\gamma_0 - 1)\Gamma^2}{8\gamma_0\pi}
\exp((1 - r^2)/2)` for the multi-species density-pulse advection test (`results.tex:12`). -/
noncomputable def densityPulseTemp (T0 γ0 Γ rSq : ℝ) : ℝ :=
  T0 - (γ0 - 1) * Γ ^ 2 / (8 * γ0 * Real.pi) * Real.exp ((1 - rSq) / 2)

theorem densityPulseTemp_def (T0 γ0 Γ rSq : ℝ) :
    densityPulseTemp T0 γ0 Γ rSq =
      T0 - (γ0 - 1) * Γ ^ 2 / (8 * γ0 * Real.pi) * Real.exp ((1 - rSq) / 2) := by rfl

@[simp, grind =]
theorem densityPulseTemp_apply (T0 γ0 Γ rSq : ℝ) :
    densityPulseTemp T0 γ0 Γ rSq =
      T0 - (γ0 - 1) * Γ ^ 2 / (8 * γ0 * Real.pi) * Real.exp ((1 - rSq) / 2) := by rfl

/-- Hydrogen mass fraction `Y_{H_2}(r^2) = Y_{H_2,0} - \frac{2\pi a_1}{\gamma_0 \Gamma}
\exp((1 - r^2)/2)` in the 2-species (`H_2, O_2`) density-pulse configuration (`results.tex:13`). -/
noncomputable def densityPulse2SpeciesYH2 (YH2_0 a1 γ0 Γ rSq : ℝ) : ℝ :=
  YH2_0 - 2 * Real.pi * a1 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2)

theorem densityPulse2SpeciesYH2_def (YH2_0 a1 γ0 Γ rSq : ℝ) :
    densityPulse2SpeciesYH2 YH2_0 a1 γ0 Γ rSq =
      YH2_0 - 2 * Real.pi * a1 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2) := by rfl

@[simp, grind =]
theorem densityPulse2SpeciesYH2_apply (YH2_0 a1 γ0 Γ rSq : ℝ) :
    densityPulse2SpeciesYH2 YH2_0 a1 γ0 Γ rSq =
      YH2_0 - 2 * Real.pi * a1 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2) := by rfl

/-- Oxygen mass fraction `Y_{O_2}(r^2) = 1 - Y_{H_2}(r^2)` in the 2-species (`H_2, O_2`)
density-pulse configuration (`results.tex:14`). -/
noncomputable def densityPulse2SpeciesYO2 (YH2_0 a1 γ0 Γ rSq : ℝ) : ℝ :=
  1 - densityPulse2SpeciesYH2 YH2_0 a1 γ0 Γ rSq

theorem densityPulse2SpeciesYO2_def (YH2_0 a1 γ0 Γ rSq : ℝ) :
    densityPulse2SpeciesYO2 YH2_0 a1 γ0 Γ rSq =
      1 - densityPulse2SpeciesYH2 YH2_0 a1 γ0 Γ rSq := by rfl

@[simp, grind =]
theorem densityPulse2SpeciesYO2_apply (YH2_0 a1 γ0 Γ rSq : ℝ) :
    densityPulse2SpeciesYO2 YH2_0 a1 γ0 Γ rSq =
      1 - densityPulse2SpeciesYH2 YH2_0 a1 γ0 Γ rSq := by rfl

/-- Partition of unity `Y_{H_2} + Y_{O_2} = 1` for the 2-species density-pulse initialization
(`results.tex:13-14`). -/
theorem densityPulse2Species_sum_eq_one (YH2_0 a1 γ0 Γ rSq : ℝ) :
    densityPulse2SpeciesYH2 YH2_0 a1 γ0 Γ rSq +
      densityPulse2SpeciesYO2 YH2_0 a1 γ0 Γ rSq = 1 := by
  rw [densityPulse2SpeciesYO2_apply]; ring

/-- Hydrogen mass fraction `Y_{H_2}(r^2)` in the 3-species (`H_2, O_2, N_2`) density-pulse
configuration (`results.tex:22`). -/
noncomputable def densityPulse3SpeciesYH2 (YH2_0 a1 γ0 Γ rSq : ℝ) : ℝ :=
  YH2_0 - 2 * Real.pi * a1 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2)

theorem densityPulse3SpeciesYH2_def (YH2_0 a1 γ0 Γ rSq : ℝ) :
    densityPulse3SpeciesYH2 YH2_0 a1 γ0 Γ rSq =
      YH2_0 - 2 * Real.pi * a1 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2) := by rfl

@[simp, grind =]
theorem densityPulse3SpeciesYH2_apply (YH2_0 a1 γ0 Γ rSq : ℝ) :
    densityPulse3SpeciesYH2 YH2_0 a1 γ0 Γ rSq =
      YH2_0 - 2 * Real.pi * a1 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2) := by rfl

/-- Oxygen mass fraction `Y_{O_2}(r^2) = Y_{O_2,0} - \frac{2\pi a_2}{\gamma_0 \Gamma}
\exp((1 - r^2)/2)` in the 3-species (`H_2, O_2, N_2`) density-pulse configuration
(`results.tex:23`). -/
noncomputable def densityPulse3SpeciesYO2 (YO2_0 a2 γ0 Γ rSq : ℝ) : ℝ :=
  YO2_0 - 2 * Real.pi * a2 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2)

theorem densityPulse3SpeciesYO2_def (YO2_0 a2 γ0 Γ rSq : ℝ) :
    densityPulse3SpeciesYO2 YO2_0 a2 γ0 Γ rSq =
      YO2_0 - 2 * Real.pi * a2 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2) := by rfl

@[simp, grind =]
theorem densityPulse3SpeciesYO2_apply (YO2_0 a2 γ0 Γ rSq : ℝ) :
    densityPulse3SpeciesYO2 YO2_0 a2 γ0 Γ rSq =
      YO2_0 - 2 * Real.pi * a2 / (γ0 * Γ) * Real.exp ((1 - rSq) / 2) := by rfl

/-- Nitrogen mass fraction `Y_{N_2}(r^2) = 1 - (Y_{H_2}(r^2) + Y_{O_2}(r^2))` in the 3-species
(`H_2, O_2, N_2`) density-pulse configuration (`results.tex:24`). -/
noncomputable def densityPulse3SpeciesYN2 (YH2_0 YO2_0 a1 a2 γ0 Γ rSq : ℝ) : ℝ :=
  1 - (densityPulse3SpeciesYH2 YH2_0 a1 γ0 Γ rSq + densityPulse3SpeciesYO2 YO2_0 a2 γ0 Γ rSq)

theorem densityPulse3SpeciesYN2_def (YH2_0 YO2_0 a1 a2 γ0 Γ rSq : ℝ) :
    densityPulse3SpeciesYN2 YH2_0 YO2_0 a1 a2 γ0 Γ rSq =
      1 - (densityPulse3SpeciesYH2 YH2_0 a1 γ0 Γ rSq +
        densityPulse3SpeciesYO2 YO2_0 a2 γ0 Γ rSq) := by rfl

@[simp, grind =]
theorem densityPulse3SpeciesYN2_apply (YH2_0 YO2_0 a1 a2 γ0 Γ rSq : ℝ) :
    densityPulse3SpeciesYN2 YH2_0 YO2_0 a1 a2 γ0 Γ rSq =
      1 - (densityPulse3SpeciesYH2 YH2_0 a1 γ0 Γ rSq +
        densityPulse3SpeciesYO2 YO2_0 a2 γ0 Γ rSq) := by rfl

/-- Partition of unity `Y_{H_2} + Y_{O_2} + Y_{N_2} = 1` for the 3-species density-pulse
initialization (`results.tex:22-25`). -/
theorem densityPulse3Species_sum_eq_one (YH2_0 YO2_0 a1 a2 γ0 Γ rSq : ℝ) :
    densityPulse3SpeciesYH2 YH2_0 a1 γ0 Γ rSq +
      densityPulse3SpeciesYO2 YO2_0 a2 γ0 Γ rSq +
      densityPulse3SpeciesYN2 YH2_0 YO2_0 a1 a2 γ0 Γ rSq = 1 := by
  rw [densityPulse3SpeciesYN2_apply]; ring

/-- Inviscid Taylor-Green vortex `x`-velocity `u(x, y, z) = \sin x \cos y \cos z`
(`results.tex:70`). -/
noncomputable def tgvVelocityU (x y z : ℝ) : ℝ := Real.sin x * Real.cos y * Real.cos z

theorem tgvVelocityU_def (x y z : ℝ) :
    tgvVelocityU x y z = Real.sin x * Real.cos y * Real.cos z := by rfl

@[simp, grind =]
theorem tgvVelocityU_apply (x y z : ℝ) :
    tgvVelocityU x y z = Real.sin x * Real.cos y * Real.cos z := by rfl

/-- Inviscid Taylor-Green vortex `y`-velocity `v(x, y, z) = -\cos x \sin y \cos z`
(`results.tex:71`). -/
noncomputable def tgvVelocityV (x y z : ℝ) : ℝ := -Real.cos x * Real.sin y * Real.cos z

theorem tgvVelocityV_def (x y z : ℝ) :
    tgvVelocityV x y z = -Real.cos x * Real.sin y * Real.cos z := by rfl

@[simp, grind =]
theorem tgvVelocityV_apply (x y z : ℝ) :
    tgvVelocityV x y z = -Real.cos x * Real.sin y * Real.cos z := by rfl

/-- Inviscid Taylor-Green vortex pressure field
`P(x, y, z) = 1 / (\gamma M_{\infty}^2) + (1/16)(\cos(2x) + \cos(2y) + \cos(2z) + 2)`
(`results.tex:72`). -/
noncomputable def tgvPressure (γ Minf x y z : ℝ) : ℝ :=
  1 / (γ * Minf ^ 2) +
    (1 / 16 : ℝ) * (Real.cos (2 * x) + Real.cos (2 * y) + Real.cos (2 * z) + 2)

theorem tgvPressure_def (γ Minf x y z : ℝ) :
    tgvPressure γ Minf x y z =
      1 / (γ * Minf ^ 2) +
        (1 / 16 : ℝ) * (Real.cos (2 * x) + Real.cos (2 * y) + Real.cos (2 * z) + 2) := by rfl

@[simp, grind =]
theorem tgvPressure_apply (γ Minf x y z : ℝ) :
    tgvPressure γ Minf x y z =
      1 / (γ * Minf ^ 2) +
        (1 / 16 : ℝ) * (Real.cos (2 * x) + Real.cos (2 * y) + Real.cos (2 * z) + 2) := by rfl

/-- Evaluation of the Taylor-Green vortex initial velocity and pressure at the origin `(0, 0, 0)`.
-/
theorem tgv_at_origin (γ Minf : ℝ) :
    tgvVelocityU 0 0 0 = 0 ∧ tgvVelocityV 0 0 0 = 0 ∧
      tgvPressure γ Minf 0 0 0 = 1 / (γ * Minf ^ 2) + 5 / 16 := by
  simp only [tgvVelocityU_apply, tgvVelocityV_apply, tgvPressure_apply,
    mul_zero, Real.sin_zero, Real.cos_zero]
  refine ⟨by ring, by ring, by ring⟩

/-! ### Multi-Species Non-Vacuity Witnesses for 2-Species and 3-Species Mixtures -/

/-- **Non-vacuity witness for a 2-species (`s = 1`, `Ns = 2`, e.g. `H_2` and `O_2`) gas mixture**:
Exhibits concrete admissible left and right 2-species states with distinct temperatures
`T_L \ne T_R`, distinct velocities `v_L \ne v_R`, and distinct pressures `P_L \ne P_R` satisfying
all hypotheses of `msEcKepFlux_is_ec_and_kep`, `msEcKepEnergyFluxRaw_eq_msEcKepEnergyFlux`,
`satisfiesTpgTadmorShuffle_msEcKepTpgFlux`, and membership in `admissibleConservativeStateSet`
simultaneously. -/
theorem msEcKepFlux_twoSpecies_witness :
    let e0 : Fin 2 → ℝ := ![100, 50]
    let cv : Fin 2 → ℝ := ![10000, 650]
    let r : Fin 2 → ℝ := ![4124, 259]
    let aPoly : Fin 5 → Fin 2 → ℝ := fun p k ↦ ((p.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ)
    let ρL : Fin 2 → ℝ := ![1 / 10, 9 / 10]
    let ρR : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let vL : ℝ := 100
    let vR : ℝ := 120
    let TL : ℝ := 300
    let TR : ℝ := 350
    IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      conservativeState e0 cv ρL vL TL ∈ admissibleConservativeStateSet e0 cv ∧
      conservativeState e0 cv ρR vR TR ∈ admissibleConservativeStateSet e0 cv ∧
      TL ≠ TR ∧ vL ≠ vR ∧ pressure r ρL TL ≠ pressure r ρR TR ∧
      msEcKepEnergyFluxRaw e0 cv r ρL vL TL ρR vR TR =
        msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR ∧
      SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR
        (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) ∧
      SatisfiesJamesonKEP r ρL vL TL ρR vR TR
        (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) ∧
      SatisfiesTpgTadmorShuffle e0 (fun k ↦ cv k + r k) r aPoly ρL vL TL ρR vR TR
        (msEcKepTpgFlux e0 (fun k ↦ cv k + r k) r aPoly ρL vL TL ρR vR TR) := by
  dsimp
  have hcv : ∀ k : Fin 2, 0 < (![10000, 650] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hL : IsAdmissiblePrimitiveState (![1 / 10, 9 / 10] : Fin 2 → ℝ) 300 := by
    rw [isAdmissiblePrimitiveState_iff]; refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k <;> norm_num
  have hR : IsAdmissiblePrimitiveState (![1 / 5, 4 / 5] : Fin 2 → ℝ) 350 := by
    rw [isAdmissiblePrimitiveState_iff]; refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k <;> norm_num
  have hT : (300 : ℝ) ≠ 350 := by norm_num
  refine ⟨hL, hR,
    conservativeState_mem_admissibleConservativeStateSet _ _ _ hL hcv,
    conservativeState_mem_admissibleConservativeStateSet _ _ _ hR hcv,
    hT, by norm_num, ?_,
    msEcKepEnergyFluxRaw_eq_msEcKepEnergyFlux _ _ _ _ _ _ _ (by norm_num) (by norm_num) hT,
    satisfiesTadmorShuffle_msEcKepFlux _ _ _ hL hR,
    satisfiesJamesonKEP_msEcKepFlux _ _ _ _ _ _ _ _ _,
    satisfiesTpgTadmorShuffle_msEcKepTpgFlux _ _ _ _ hL hR⟩
  rw [pressure_apply, pressure_apply, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

/-- **Non-vacuity witness for a 3-species (`s = 2`, `Ns = 3`, e.g. `H_2, O_2, N_2`) gas mixture**:
Exhibits concrete admissible left and right 3-species states with distinct temperatures,
velocities, and pressures satisfying joint entropy conservation and kinetic energy preservation. -/
theorem msEcKepFlux_threeSpecies_witness :
    let e0 : Fin 3 → ℝ := ![100, 50, 25]
    let cv : Fin 3 → ℝ := ![10000, 650, 743]
    let r : Fin 3 → ℝ := ![4124, 259, 297]
    let ρL : Fin 3 → ℝ := ![1 / 100, 1 / 10, 89 / 100]
    let ρR : Fin 3 → ℝ := ![2 / 100, 15 / 100, 83 / 100]
    let vL : ℝ := 100
    let vR : ℝ := 110
    let TL : ℝ := 290
    let TR : ℝ := 310
    IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      TL ≠ TR ∧ pressure r ρL TL ≠ pressure r ρR TR ∧
      SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR
        (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) ∧
      SatisfiesJamesonKEP r ρL vL TL ρR vR TR
        (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) := by
  dsimp
  have hL : IsAdmissiblePrimitiveState (![1 / 100, 1 / 10, 89 / 100] : Fin 3 → ℝ) 290 := by
    rw [isAdmissiblePrimitiveState_iff]; refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k <;> norm_num
  have hR : IsAdmissiblePrimitiveState (![2 / 100, 15 / 100, 83 / 100] : Fin 3 → ℝ) 310 := by
    rw [isAdmissiblePrimitiveState_iff]; refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k <;> norm_num
  refine ⟨hL, hR, by norm_num, ?_,
    satisfiesTadmorShuffle_msEcKepFlux _ _ _ hL hR,
    satisfiesJamesonKEP_msEcKepFlux _ _ _ _ _ _ _ _ _⟩
  rw [pressure_apply, pressure_apply, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num

end Papers.arxiv_2609_13503
