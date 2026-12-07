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

public import Papers.arxiv_2606_25145.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.ODE.NormalMode

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Case N = 1: 2D Anisotropic Harmonic Oscillator

Formalization of Section 2 (`N = 1`, 2D anisotropic harmonic oscillator) of `arXiv:2606.25145v2`
under standard Lean axioms.

## Main declarations

- `harmFreqX`, `harmFreqY`, `secondDeriv_posX_harm`, `secondDeriv_posY_harm`: frequencies and
  equations of motion.
- `harmTrajectory`, `harmAmpX`, `harmAmpY`, `harmPhase_exists`: exact normal-mode and
  amplitude-phase solutions.
- `periodic_of_harmFreq_ratio_eq`, `isLeast_period_of_harmFreq_ratio_eq`,
  `closure_range_pos_eq_Icc_prod_of_irrational`: rational periodicity vs. irrational density.
- `erratum_lissajous_orbit_counterexample`, `lissajous_chebyshev_orbit_sq_eq`,
  `harmOrbitPolyA1`, `harmOrbitPolyA4`, `harmOrbitPolyA9`: erratum counterexample, repairs, and
  explicit `Δ = 0` algebraic curves.
- `harmComplexIntegralRe`, `harmComplexIntegralIm`,
  `harmComplexIntegral_fderiv_linearIndependent`, `harmIntegralA4`, `harmIntegralA9`:
  global third integrals `I_3` and functional independence.

## Source correspondence

From `arXiv:2606.25145v2` (`main.tex`, Section 2):
- `\label{eq:Hharm}`, `\label{eq:ratioharm}`:
  `anisoPowerHamiltonian_one_eq`, `secondDeriv_posX_harm`, `secondDeriv_posY_harm`,
  `harmFreqX`, `harmFreqY`, `harmFreqX_div_harmFreqY`.
- `\label{eq:IC}`–`\label{eq:Ry_dy}`: `harmTrajectory`, `posX_eq_of_trajectory`,
  `posY_eq_of_trajectory`, `harmAmpX`, `harmAmpY`, `harmPhase_exists`.
- Rational/irrational dichotomy: `isLeast_period_of_harmFreq_ratio_eq`,
  `closure_range_pos_eq_Icc_prod_of_irrational`.
- `\label{eq:lissajous_orbit_general}`, `\label{eq:orbit_A1}`–`\label{eq:orbit_A9}`:
  `erratum_lissajous_orbit_counterexample`, `lissajous_orbit_cos_sub_of_sin_nonneg`,
  `lissajous_orbit_cos_add_of_sin_nonpos`, `lissajous_chebyshev_orbit_sq_eq`,
  `harmOrbitPolyA1_eq_zero_of_trajectory`, `harmOrbitPolyA4_eq_zero_of_trajectory`,
  `harmOrbitPolyA9_eq_zero_of_trajectory`.
- `\label{eq:I3_A1}`–`\label{eq:I3_A9}` and maximal superintegrability:
  `harmComplexIntegralRe`, `harmComplexIntegralIm`,
  `harmComplexIntegral_fderiv_linearIndependent`,
  `angularMomentum_fderiv_linearIndependent_witness`, `harmIntegralA4`, `harmIntegralA9`.

## Formalization Notes

- Eq. `\label{eq:lissajous_orbit_general}` claims
  `cos(q arccos(x / R_x)) = cos(p arccos(y / R_y) - Δ)` identically on resonant trajectories.
  This fails on half-cycles where `sin(ω_y t - δ_y) < 0` whenever `Δ ∉ πℤ`, as witnessed by
  `erratum_lissajous_orbit_counterexample`. Repaired via `lissajous_orbit_cos_sub_of_sin_nonneg`,
  `lissajous_orbit_cos_add_of_sin_nonpos`, `lissajous_orbit_eq_of_phaseDiff_eq_int_mul_pi`,
  and `lissajous_chebyshev_orbit_sq_eq`.
-/

public section

namespace Papers.arxiv_2606_25145

open TauCeti
open scoped Real

/-! ### 1. Harmonic Hamiltonian, Frequencies, and Equations of Motion -/

/-- Explicit quadratic form of `H^{(1)} = (p_x^2 + p_y^2)/(2m) + (x^2 + A y^2)/2`. -/
theorem anisoPowerHamiltonian_one_eq (m A : ℝ) (z : PhaseSpace) :
    anisoPowerHamiltonian 1 m A z =
      (momX z ^ 2 + momY z ^ 2) / (2 * m) + (posX z ^ 2 + A * posY z ^ 2) / 2 := by
  rw [anisoPowerHamiltonian_def]

/-- Explicit quadratic form of `H_x^{(1)} = p_x^2/(2m) + x^2/2`. -/
theorem partialEnergyX_one_eq (m : ℝ) (z : PhaseSpace) :
    partialEnergyX 1 m z = momX z ^ 2 / (2 * m) + posX z ^ 2 / 2 := by rw [partialEnergyX_def]

/-- Explicit quadratic form of `H_y^{(1)} = p_y^2/(2m) + A y^2/2`. -/
theorem partialEnergyY_one_eq (m A : ℝ) (z : PhaseSpace) :
    partialEnergyY 1 m A z = momY z ^ 2 / (2 * m) + A * posY z ^ 2 / 2 := by
  rw [partialEnergyY_def]

/-- Natural frequency `ω_x = √(1 / m)` of the `x`-oscillator. -/
noncomputable def harmFreqX (m : ℝ) : ℝ := √(1 / m)

/-- Unfolding lemma for `harmFreqX`. -/
theorem harmFreqX_def (m : ℝ) : harmFreqX m = √(1 / m) := by rw [harmFreqX]

/-- Natural frequency `ω_y = √(A / m)` of the `y`-oscillator. -/
noncomputable def harmFreqY (m A : ℝ) : ℝ := √(A / m)

/-- Unfolding lemma for `harmFreqY`. -/
theorem harmFreqY_def (m A : ℝ) : harmFreqY m A = √(A / m) := by rw [harmFreqY]

/-- Positivity of `harmFreqX m` when `0 < m`. -/
theorem harmFreqX_pos {m : ℝ} (hm : 0 < m) : 0 < harmFreqX m := by rw [harmFreqX_def]; positivity

/-- Positivity of `harmFreqY m A` when `0 < m` and `0 < A`. -/
theorem harmFreqY_pos {m A : ℝ} (hm : 0 < m) (hA : 0 < A) : 0 < harmFreqY m A := by
  rw [harmFreqY_def]; positivity

/-- Squared `x`-frequency `ω_x^2 = 1 / m` for `0 ≤ m`. -/
theorem harmFreqX_sq {m : ℝ} (hm : 0 ≤ m) : harmFreqX m ^ 2 = 1 / m := by
  rw [harmFreqX_def]; exact Real.sq_sqrt (by positivity)

/-- Squared `y`-frequency `ω_y^2 = A / m` for `0 ≤ m` and `0 ≤ A`. -/
theorem harmFreqY_sq {m A : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A) : harmFreqY m A ^ 2 = A / m := by
  rw [harmFreqY_def]; exact Real.sq_sqrt (by positivity)

/-- Frequency ratio `ω_x / ω_y = 1 / √A` for `0 < m`. -/
theorem harmFreqX_div_harmFreqY {m A : ℝ} (hm : 0 < m) :
    harmFreqX m / harmFreqY m A = 1 / √A := by
  rw [harmFreqX_def, harmFreqY_def, ← Real.sqrt_div (by positivity),
    show (1 / m) / (A / m) = 1 / A by field_simp, Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma harmFreqY_nat_sq {m : ℝ} (n : ℕ) :
    harmFreqY m ((n : ℝ) ^ 2) = n * harmFreqX m := by
  rw [harmFreqX_def, harmFreqY_def, show (n : ℝ) ^ 2 / m = (n : ℝ) ^ 2 * (1 / m) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg n)]

/-- Second-order harmonic ODE `x'' = -ω_x^2 x` along an `H^{(1)}`-trajectory. -/
theorem secondDeriv_posX_harm {m A : ℝ} (hm : 0 ≤ m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    HasDerivAt (deriv (posX ∘ γ)) (-(harmFreqX m ^ 2 * posX (γ t))) t := by
  have h := secondDeriv_posX_of_trajectory hγ t
  have heq : -((1 : ℕ) / m) * posX (γ t) ^ (2 * 1 - 1) = -(harmFreqX m ^ 2 * posX (γ t)) := by
    rw [harmFreqX_sq hm]
    simp only [Nat.cast_one, Nat.reduceMul, Nat.add_one_sub_one, pow_one]; ring
  rwa [heq] at h

/-- Second-order harmonic ODE `x'' + ω_x^2 x = 0` in equation form. -/
theorem secondDeriv_posX_harm_eq {m A : ℝ} (hm : 0 ≤ m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    deriv (deriv (posX ∘ γ)) t + harmFreqX m ^ 2 * posX (γ t) = 0 := by
  rw [(secondDeriv_posX_harm hm hγ t).deriv]; ring

/-- Second-order harmonic ODE `y'' = -ω_y^2 y` along an `H^{(1)}`-trajectory. -/
theorem secondDeriv_posY_harm {m A : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    HasDerivAt (deriv (posY ∘ γ)) (-(harmFreqY m A ^ 2 * posY (γ t))) t := by
  have h := secondDeriv_posY_of_trajectory hγ t
  have heq : -(A * (1 : ℕ) / m) * posY (γ t) ^ (2 * 1 - 1) =
      -(harmFreqY m A ^ 2 * posY (γ t)) := by
    rw [harmFreqY_sq hm hA]; simp only [Nat.cast_one, Nat.reduceMul, Nat.add_one_sub_one, pow_one]
    ring
  rwa [heq] at h

/-- Second-order harmonic ODE `y'' + ω_y^2 y = 0` in equation form. -/
theorem secondDeriv_posY_harm_eq {m A : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    deriv (deriv (posY ∘ γ)) t + harmFreqY m A ^ 2 * posY (γ t) = 0 := by
  rw [(secondDeriv_posY_harm hm hA hγ t).deriv]; ring

/-! ### 2. Exact Solutions via Normal Modes and Amplitude-Phase Representation -/

/-- Explicit global trajectory of the 2D anisotropic harmonic oscillator with initial data `z₀`,
expressed via `TauCeti.normalModeMotion`. -/
noncomputable def harmTrajectory (m A : ℝ) (z₀ : PhaseSpace) (t : ℝ) : PhaseSpace :=
  phasePoint
    (normalModeMotion (harmFreqX m) (posX z₀) (momX z₀ / m) t)
    (normalModeMotion (harmFreqY m A) (posY z₀) (momY z₀ / m) t)
    (normalModeMotion (harmFreqX m) (momX z₀) (-posX z₀) t)
    (normalModeMotion (harmFreqY m A) (momY z₀) (-(A * posY z₀)) t)

/-- Unfolding lemma for `harmTrajectory`. -/
theorem harmTrajectory_def (m A : ℝ) (z₀ : PhaseSpace) (t : ℝ) :
    harmTrajectory m A z₀ t =
      phasePoint
        (normalModeMotion (harmFreqX m) (posX z₀) (momX z₀ / m) t)
        (normalModeMotion (harmFreqY m A) (posY z₀) (momY z₀ / m) t)
        (normalModeMotion (harmFreqX m) (momX z₀) (-posX z₀) t)
        (normalModeMotion (harmFreqY m A) (momY z₀) (-(A * posY z₀)) t) := by
  rw [harmTrajectory]

/-- Value of `harmTrajectory` at `t = 0`. -/
@[simp]
theorem harmTrajectory_zero (m A : ℝ) (z₀ : PhaseSpace) : harmTrajectory m A z₀ 0 = z₀ := by
  rw [harmTrajectory_def]; simp only [normalModeMotion_apply_zero, phasePoint_coords]

/-- `harmTrajectory m A z₀` is a global Hamiltonian trajectory of `H^{(1)}` for `m > 0`, `A ≥ 0`.
-/
theorem harmTrajectory_isHamiltonianTrajectory {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (z₀ : PhaseSpace) :
    IsHamiltonianTrajectory 1 m A (harmTrajectory m A z₀) := by
  rw [isHamiltonianTrajectory_iff]
  have hwx : harmFreqX m ^ 2 = 1 / m := harmFreqX_sq hm.le
  have hwy : harmFreqY m A ^ 2 = A / m := harmFreqY_sq hm.le hA
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hs := normalModeMotion_smul (harmFreqX m) m⁻¹ (momX z₀) (-posX z₀) t
    rw [show posX ∘ harmTrajectory m A z₀ =
        normalModeMotion (harmFreqX m) (posX z₀) (momX z₀ / m) from
      funext fun _ ↦ by simp [harmTrajectory_def]]
    refine (hasDerivAt_normalModeMotion _ _ _ t).congr_deriv ?_
    simp only [harmTrajectory_def, momX_phasePoint, smul_eq_mul, hwx] at hs ⊢
    rw [div_eq_inv_mul (normalModeMotion _ _ _ _) m, ← hs]; congr 1 <;> ring
  · have hs := normalModeMotion_smul (harmFreqY m A) m⁻¹ (momY z₀) (-(A * posY z₀)) t
    rw [show posY ∘ harmTrajectory m A z₀ =
        normalModeMotion (harmFreqY m A) (posY z₀) (momY z₀ / m) from
      funext fun _ ↦ by simp [harmTrajectory_def]]
    refine (hasDerivAt_normalModeMotion _ _ _ t).congr_deriv ?_
    simp only [harmTrajectory_def, momY_phasePoint, smul_eq_mul, hwy] at hs ⊢
    rw [div_eq_inv_mul (normalModeMotion _ _ _ _) m, ← hs]; congr 1 <;> ring
  · have hs := normalModeMotion_smul (harmFreqX m) (-1 : ℝ) (posX z₀) (momX z₀ / m) t
    rw [show momX ∘ harmTrajectory m A z₀ =
        normalModeMotion (harmFreqX m) (momX z₀) (-posX z₀) from
      funext fun _ ↦ by simp [harmTrajectory_def]]
    refine (hasDerivAt_normalModeMotion _ _ _ t).congr_deriv ?_
    simp only [harmTrajectory_def, posX_phasePoint, Nat.cast_one, Nat.reduceMul,
      Nat.add_one_sub_one, pow_one, one_mul, smul_eq_mul, neg_one_mul, hwx] at hs ⊢
    rw [← hs]; congr 1; ring
  · have hs := normalModeMotion_smul (harmFreqY m A) (-A) (posY z₀) (momY z₀ / m) t
    rw [show momY ∘ harmTrajectory m A z₀ =
        normalModeMotion (harmFreqY m A) (momY z₀) (-(A * posY z₀)) from
      funext fun _ ↦ by simp [harmTrajectory_def]]
    refine (hasDerivAt_normalModeMotion _ _ _ t).congr_deriv ?_
    simp only [harmTrajectory_def, posY_phasePoint, Nat.cast_one, Nat.add_one_sub_one,
      pow_one, mul_one, smul_eq_mul, hwy] at hs ⊢
    (conv_rhs => rw [← neg_mul, ← hs]); congr 1 <;> ring

/-- Every `H^{(1)}`-trajectory with `m > 0, A > 0` coincides with `harmTrajectory m A (γ 0)`. -/
theorem trajectory_eq_harmTrajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) :
    γ = harmTrajectory m A (γ 0) :=
  trajectory_unique_of_eq_zero (N := 1) le_rfl hm hA hγ
    (harmTrajectory_isHamiltonianTrajectory hm hA.le (γ 0))
    (harmTrajectory_zero m A (γ 0)).symm

/-- Exact `x`-coordinate motion via `TauCeti.normalModeMotion`. -/
theorem posX_eq_normalModeMotion_of_trajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    posX (γ t) = normalModeMotion (harmFreqX m) (posX (γ 0)) (momX (γ 0) / m) t := by
  rw [congrFun (trajectory_eq_harmTrajectory hm hA hγ) t, harmTrajectory_def, posX_phasePoint]

/-- Exact `y`-coordinate motion via `TauCeti.normalModeMotion`. -/
theorem posY_eq_normalModeMotion_of_trajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    posY (γ t) = normalModeMotion (harmFreqY m A) (posY (γ 0)) (momY (γ 0) / m) t := by
  rw [congrFun (trajectory_eq_harmTrajectory hm hA hγ) t, harmTrajectory_def, posY_phasePoint]

/-- Exact `x`-solution `x(t) = x₀ cos(ω_x t) + (p_{x0} / (m ω_x)) sin(ω_x t)`. -/
theorem posX_eq_of_trajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    posX (γ t) = posX (γ 0) * Real.cos (harmFreqX m * t) +
      (momX (γ 0) / (m * harmFreqX m)) * Real.sin (harmFreqX m * t) := by
  rw [posX_eq_normalModeMotion_of_trajectory hm hA hγ t,
    normalModeMotion_of_ne_zero (harmFreqX_pos hm).ne']
  simp only [smul_eq_mul]; ring

/-- Exact `y`-solution `y(t) = y₀ cos(ω_y t) + (p_{y0} / (m ω_y)) sin(ω_y t)`. -/
theorem posY_eq_of_trajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    posY (γ t) = posY (γ 0) * Real.cos (harmFreqY m A * t) +
      (momY (γ 0) / (m * harmFreqY m A)) * Real.sin (harmFreqY m A * t) := by
  rw [posY_eq_normalModeMotion_of_trajectory hm hA hγ t,
    normalModeMotion_of_ne_zero (harmFreqY_pos hm hA).ne']
  simp only [smul_eq_mul]; ring

/-- Exact `p_x`-solution along an `H^{(1)}`-trajectory. -/
theorem momX_eq_of_trajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    momX (γ t) = momX (γ 0) * Real.cos (harmFreqX m * t) -
      (m * harmFreqX m * posX (γ 0)) * Real.sin (harmFreqX m * t) := by
  rw [congrFun (trajectory_eq_harmTrajectory hm hA hγ) t, harmTrajectory_def, momX_phasePoint,
    normalModeMotion_of_ne_zero (harmFreqX_pos hm).ne']
  simp only [smul_eq_mul]
  have hmω : m * harmFreqX m = (harmFreqX m)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [mul_assoc, ← sq, harmFreqX_sq hm.le, mul_one_div_cancel hm.ne']
  rw [hmω]; ring

/-- Exact `p_y`-solution along an `H^{(1)}`-trajectory. -/
theorem momY_eq_of_trajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    momY (γ t) = momY (γ 0) * Real.cos (harmFreqY m A * t) -
      (m * harmFreqY m A * posY (γ 0)) * Real.sin (harmFreqY m A * t) := by
  rw [congrFun (trajectory_eq_harmTrajectory hm hA hγ) t, harmTrajectory_def, momY_phasePoint,
    normalModeMotion_of_ne_zero (harmFreqY_pos hm hA).ne']
  simp only [smul_eq_mul]
  have hmω : m * harmFreqY m A = A * (harmFreqY m A)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (harmFreqY_pos hm hA).ne', mul_assoc, ← sq,
      harmFreqY_sq hm.le hA.le, mul_div_cancel₀ _ hm.ne']
  rw [hmω]; ring

/-- Oscillation amplitude `R_x = √(x^2 + (p_x / (m ω_x))^2)` of the `x`-mode. -/
noncomputable def harmAmpX (m : ℝ) (z : PhaseSpace) : ℝ :=
  √(posX z ^ 2 + (momX z / (m * harmFreqX m)) ^ 2)

/-- Unfolding lemma for `harmAmpX`. -/
theorem harmAmpX_def (m : ℝ) (z : PhaseSpace) :
    harmAmpX m z = √(posX z ^ 2 + (momX z / (m * harmFreqX m)) ^ 2) := by rw [harmAmpX]

/-- Evaluation of `harmAmpX` on `phasePoint`. -/
@[simp]
theorem harmAmpX_phasePoint (m x y px py : ℝ) :
    harmAmpX m (phasePoint x y px py) = √(x ^ 2 + (px / (m * harmFreqX m)) ^ 2) := by
  rw [harmAmpX_def, posX_phasePoint, momX_phasePoint]

/-- Oscillation amplitude `R_y = √(y^2 + (p_y / (m ω_y))^2)` of the `y`-mode. -/
noncomputable def harmAmpY (m A : ℝ) (z : PhaseSpace) : ℝ :=
  √(posY z ^ 2 + (momY z / (m * harmFreqY m A)) ^ 2)

/-- Unfolding lemma for `harmAmpY`. -/
theorem harmAmpY_def (m A : ℝ) (z : PhaseSpace) :
    harmAmpY m A z = √(posY z ^ 2 + (momY z / (m * harmFreqY m A)) ^ 2) := by rw [harmAmpY]

/-- Evaluation of `harmAmpY` on `phasePoint`. -/
@[simp]
theorem harmAmpY_phasePoint (m A x y px py : ℝ) :
    harmAmpY m A (phasePoint x y px py) = √(y ^ 2 + (py / (m * harmFreqY m A)) ^ 2) := by
  rw [harmAmpY_def, posY_phasePoint, momY_phasePoint]

/-- Nonnegativity of `harmAmpX`. -/
theorem harmAmpX_nonneg (m : ℝ) (z : PhaseSpace) : 0 ≤ harmAmpX m z := by
  rw [harmAmpX_def]; exact Real.sqrt_nonneg _

/-- Nonnegativity of `harmAmpY`. -/
theorem harmAmpY_nonneg (m A : ℝ) (z : PhaseSpace) : 0 ≤ harmAmpY m A z := by
  rw [harmAmpY_def]; exact Real.sqrt_nonneg _

/-- Squared amplitude identity `R_x^2 = 2 H_x^{(1)}` for `m > 0`. -/
theorem harmAmpX_sq_eq_two_mul_partialEnergyX {m : ℝ} (hm : 0 < m) (z : PhaseSpace) :
    harmAmpX m z ^ 2 = 2 * partialEnergyX 1 m z := by
  rw [harmAmpX_def, Real.sq_sqrt (by positivity), partialEnergyX_one_eq]
  have hω : (m * harmFreqX m) ^ 2 = m := by rw [mul_pow, harmFreqX_sq hm.le]; field_simp
  rw [div_pow, hω]; field_simp; ring

/-- Squared amplitude identity `R_y^2 = 2 H_y^{(1)} / A` for `m > 0` and `A > 0`. -/
theorem harmAmpY_sq_eq_two_mul_partialEnergyY_div {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    (z : PhaseSpace) :
    harmAmpY m A z ^ 2 = 2 * partialEnergyY 1 m A z / A := by
  rw [harmAmpY_def, Real.sq_sqrt (by positivity), partialEnergyY_one_eq]
  have hω : (m * harmFreqY m A) ^ 2 = m * A := by
    rw [mul_pow, harmFreqY_sq hm.le hA.le]; field_simp
  rw [div_pow, hω]; field_simp; ring

/-- Characterization `0 < harmAmpX m z ↔ 0 < partialEnergyX 1 m z` for `m > 0`. -/
theorem harmAmpX_pos_iff {m : ℝ} (hm : 0 < m) (z : PhaseSpace) :
    0 < harmAmpX m z ↔ 0 < partialEnergyX 1 m z := by
  rw [harmAmpX_def, Real.sqrt_pos, ← Real.sq_sqrt (by positivity :
      0 ≤ posX z ^ 2 + (momX z / (m * harmFreqX m)) ^ 2), ← harmAmpX_def,
    harmAmpX_sq_eq_two_mul_partialEnergyX hm]
  exact mul_pos_iff_of_pos_left two_pos

/-- Characterization `0 < harmAmpY m A z ↔ 0 < partialEnergyY 1 m A z` for `m > 0, A > 0`. -/
theorem harmAmpY_pos_iff {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (z : PhaseSpace) :
    0 < harmAmpY m A z ↔ 0 < partialEnergyY 1 m A z := by
  rw [harmAmpY_def, Real.sqrt_pos, ← Real.sq_sqrt (by positivity :
      0 ≤ posY z ^ 2 + (momY z / (m * harmFreqY m A)) ^ 2), ← harmAmpY_def,
    harmAmpY_sq_eq_two_mul_partialEnergyY_div hm hA, div_pos_iff_of_pos_right hA]
  exact mul_pos_iff_of_pos_left two_pos

/-- Conservation of `harmAmpX` along every `H^{(1)}`-trajectory. -/
theorem harmAmpX_const_of_trajectory {m A : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    harmAmpX m (γ t) = harmAmpX m (γ 0) :=
  (sq_eq_sq₀ (harmAmpX_nonneg m (γ t)) (harmAmpX_nonneg m (γ 0))).1 <| by
    rw [harmAmpX_sq_eq_two_mul_partialEnergyX hm, harmAmpX_sq_eq_two_mul_partialEnergyX hm,
      partialEnergyX_const_of_trajectory hγ t]

/-- Conservation of `harmAmpY` along every `H^{(1)}`-trajectory. -/
theorem harmAmpY_const_of_trajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    harmAmpY m A (γ t) = harmAmpY m A (γ 0) :=
  (sq_eq_sq₀ (harmAmpY_nonneg m A (γ t)) (harmAmpY_nonneg m A (γ 0))).1 <| by
    rw [harmAmpY_sq_eq_two_mul_partialEnergyY_div hm hA,
      harmAmpY_sq_eq_two_mul_partialEnergyY_div hm hA,
      partialEnergyY_const_of_trajectory hγ t]

private lemma exists_cos_sin_eq_of_sq_add_sq (a b : ℝ) :
    ∃ δ : ℝ, a = √(a ^ 2 + b ^ 2) * Real.cos δ ∧ b = √(a ^ 2 + b ^ 2) * Real.sin δ := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne
    have hpos : 0 < -a := neg_pos.mpr ha
    have hsqrt : √(1 + (b / a) ^ 2) = √(a ^ 2 + b ^ 2) / (-a) := by
      rw [div_pow, one_add_div ha2.ne', ← neg_sq, Real.sqrt_div (by positivity),
        Real.sqrt_sq hpos.le]
    have hr : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨Real.arctan (b / a) + π, ?_, ?_⟩
    · rw [Real.cos_add_pi, Real.cos_arctan, hsqrt]; field_simp
    · rw [Real.sin_add_pi, Real.sin_arctan, hsqrt]; field_simp [ha.ne]
  · rcases le_or_gt 0 b with hb | hb
    · exact ⟨π / 2, by simp, by simp [Real.sqrt_sq hb]⟩
    · exact ⟨-(π / 2), by simp, by simp [Real.sqrt_sq_eq_abs, abs_of_neg hb]⟩
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne'
    have hsqrt : √(1 + (b / a) ^ 2) = √(a ^ 2 + b ^ 2) / a := by
      rw [div_pow, one_add_div ha2.ne', Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
    have hr : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨Real.arctan (b / a), ?_, ?_⟩
    · rw [Real.cos_arctan, hsqrt]; field_simp
    · rw [Real.sin_arctan, hsqrt]; field_simp

/-- Tangent formula `tan δ = v₀ / x₀` whenever `x₀ = R cos δ`, `v₀ = R sin δ`, and `x₀ ≠ 0`. -/
theorem tan_eq_div_of_cos_sin {R x₀ v₀ δ : ℝ} (hx : x₀ = R * Real.cos δ)
    (hv : v₀ = R * Real.sin δ) (hx0 : x₀ ≠ 0) : Real.tan δ = v₀ / x₀ := by
  have hR : R ≠ 0 := fun h ↦ by rw [h, zero_mul] at hx; exact hx0 hx
  have hcos : Real.cos δ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hx; exact hx0 hx
  rw [Real.tan_eq_sin_div_cos, hv, hx]; field_simp

/-- Existence of phase offsets `(δ_x, δ_y)` putting any `H^{(1)}`-trajectory into
amplitude-phase form `x(t) = R_x cos(ω_x t - δ_x)`, `y(t) = R_y cos(ω_y t - δ_y)`. -/
theorem harmPhase_exists {m A : ℝ} (hm : 0 < m) (hA : 0 < A) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) :
    ∃ δx δy : ℝ,
      (∀ t : ℝ, posX (γ t) = harmAmpX m (γ 0) * Real.cos (harmFreqX m * t - δx)) ∧
      (∀ t : ℝ, posY (γ t) = harmAmpY m A (γ 0) * Real.cos (harmFreqY m A * t - δy)) ∧
      (∀ t : ℝ, momX (γ t) =
        -(m * harmFreqX m * harmAmpX m (γ 0) * Real.sin (harmFreqX m * t - δx))) ∧
      (∀ t : ℝ, momY (γ t) =
        -(m * harmFreqY m A * harmAmpY m A (γ 0) * Real.sin (harmFreqY m A * t - δy))) ∧
      (posX (γ 0) ≠ 0 → Real.tan δx = momX (γ 0) / (m * harmFreqX m * posX (γ 0))) ∧
      (posY (γ 0) ≠ 0 → Real.tan δy = momY (γ 0) / (m * harmFreqY m A * posY (γ 0))) := by
  obtain ⟨δx, hx0, hvx0⟩ := exists_cos_sin_eq_of_sq_add_sq
    (posX (γ 0)) (momX (γ 0) / (m * harmFreqX m))
  obtain ⟨δy, hy0, hvy0⟩ := exists_cos_sin_eq_of_sq_add_sq
    (posY (γ 0)) (momY (γ 0) / (m * harmFreqY m A))
  rw [← harmAmpX_def] at hx0 hvx0; rw [← harmAmpY_def] at hy0 hvy0
  have hωx_ne : harmFreqX m ≠ 0 := (harmFreqX_pos hm).ne'
  have hωy_ne : harmFreqY m A ≠ 0 := (harmFreqY_pos hm hA).ne'
  refine ⟨δx, δy, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun hxne ↦ ?_, fun hyne ↦ ?_⟩
  · rw [posX_eq_of_trajectory hm hA hγ t, Real.cos_sub, hx0, hvx0]; ring
  · rw [posY_eq_of_trajectory hm hA hγ t, Real.cos_sub, hy0, hvy0]; ring
  · rw [momX_eq_of_trajectory hm hA hγ t, Real.sin_sub]
    have hpx : momX (γ 0) = m * harmFreqX m * (harmAmpX m (γ 0) * Real.sin δx) := by
      rw [← hvx0]; field_simp [hm.ne', hωx_ne]
    rw [hx0, hpx]; ring
  · rw [momY_eq_of_trajectory hm hA hγ t, Real.sin_sub]
    have hpy : momY (γ 0) = m * harmFreqY m A * (harmAmpY m A (γ 0) * Real.sin δy) := by
      rw [← hvy0]; field_simp [hm.ne', hωy_ne]
    rw [hy0, hpy]; ring
  · rw [tan_eq_div_of_cos_sin hx0 hvx0 hxne]; ring
  · rw [tan_eq_div_of_cos_sin hy0 hvy0 hyne]; ring

/-! ### 3. Rational Periodicity vs. Irrational Dense Rectangle Filling -/

/-- Period identity `2π p / ω_x = 2π q / ω_y` when `ω_x / ω_y = p / q`. -/
theorem harmPeriod_eq_of_ratio {m A : ℝ} (hm : 0 < m) (hA : 0 < A) {p q : ℕ}
    (hq : 0 < q) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q) :
    2 * π * p / harmFreqX m = 2 * π * q / harmFreqY m A := by
  have hωx : harmFreqX m ≠ 0 := (harmFreqX_pos hm).ne'
  have hωy : harmFreqY m A ≠ 0 := (harmFreqY_pos hm hA).ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [div_eq_div_iff hωy hq0] at hr
  rw [div_eq_div_iff hωx hωy]
  linear_combination -2 * π * hr

/-- Rational frequency ratio `ω_x / ω_y = p / q` implies periodicity with period
`T = 2π p / ω_x = 2π q / ω_y`. -/
theorem periodic_of_harmFreq_ratio_eq {m A : ℝ} (hm : 0 < m) (hA : 0 < A) {p q : ℕ}
    (hq : 0 < q) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) :
    Function.Periodic γ (2 * π * p / harmFreqX m) := by
  set T : ℝ := 2 * π * p / harmFreqX m
  have hT_y : T = 2 * π * q / harmFreqY m A := harmPeriod_eq_of_ratio hm hA hq hr
  have hωx : harmFreqX m ≠ 0 := (harmFreqX_pos hm).ne'
  have hωy : harmFreqY m A ≠ 0 := (harmFreqY_pos hm hA).ne'
  have hwxT : harmFreqX m * T = p * (2 * π) := by simp only [T]; field_simp
  have hwyT : harmFreqY m A * T = q * (2 * π) := by rw [hT_y]; field_simp
  intro t
  apply phasePoint_ext
  · rw [posX_eq_of_trajectory hm hA hγ (t + T), posX_eq_of_trajectory hm hA hγ t, mul_add, hwxT,
      Real.cos_periodic.nat_mul p, Real.sin_periodic.nat_mul p]
  · rw [posY_eq_of_trajectory hm hA hγ (t + T), posY_eq_of_trajectory hm hA hγ t, mul_add, hwyT,
      Real.cos_periodic.nat_mul q, Real.sin_periodic.nat_mul q]
  · rw [momX_eq_of_trajectory hm hA hγ (t + T), momX_eq_of_trajectory hm hA hγ t, mul_add, hwxT,
      Real.cos_periodic.nat_mul p, Real.sin_periodic.nat_mul p]
  · rw [momY_eq_of_trajectory hm hA hγ (t + T), momY_eq_of_trajectory hm hA hγ t, mul_add, hwyT,
      Real.cos_periodic.nat_mul q, Real.sin_periodic.nat_mul q]

/-- When `p, q > 0` are coprime and both modes are non-degenerate (`R_x > 0, R_y > 0`),
`T = 2π p / ω_x` is the least positive period of `γ`. -/
theorem isLeast_period_of_harmFreq_ratio_eq {m A : ℝ} (hm : 0 < m) (hA : 0 < A) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ)
    (hRx : 0 < harmAmpX m (γ 0)) (hRy : 0 < harmAmpY m A (γ 0)) :
    IsLeast {τ : ℝ | 0 < τ ∧ Function.Periodic γ τ} (2 * π * p / harmFreqX m) := by
  have hωx : 0 < harmFreqX m := harmFreqX_pos hm
  have hωy : 0 < harmFreqY m A := harmFreqY_pos hm hA
  refine ⟨⟨by positivity, periodic_of_harmFreq_ratio_eq hm hA hq hr hγ⟩, ?_⟩
  rintro τ ⟨hτ, hper⟩
  obtain ⟨δx, δy, hx, hy, hpx, hpy, _, _⟩ := harmPhase_exists hm hA hγ
  have mode_int : ∀ {ω R δ : ℝ}, 0 < ω → 0 < R →
      R * Real.cos (ω * τ - δ) = R * Real.cos (-δ) →
      -(m * ω * (R * Real.sin (ω * τ - δ))) = -(m * ω * (R * Real.sin (-δ))) →
      ∃ n : ℕ, 0 < n ∧ ω * τ = n * (2 * π) := fun {ω R δ} hω hR hc hs ↦ by
    have hc' : Real.cos (ω * τ - δ) = Real.cos (-δ) := mul_left_cancel₀ hR.ne' hc
    have hs' : Real.sin (ω * τ - δ) = Real.sin (-δ) :=
      mul_left_cancel₀ hR.ne' (mul_left_cancel₀ (mul_ne_zero hm.ne' hω.ne') (neg_inj.mp hs))
    have hcos1 : Real.cos (ω * τ) = 1 := by
      have hsub := Real.cos_sub (ω * τ - δ) (-δ)
      rw [show ω * τ - δ - -δ = ω * τ by ring, hc', hs', ← sq, ← sq] at hsub
      exact hsub.trans (Real.cos_sq_add_sin_sq (-δ))
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos1
    have hk_pos : (0 : ℤ) < k := Int.cast_pos.mp
      ((mul_pos_iff_of_pos_right (by positivity)).mp (hk ▸ mul_pos hω hτ))
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
    exact ⟨n, by omega, by rw [← hk, hn]; norm_cast⟩
  obtain ⟨a, ha_pos, ha_eq⟩ := mode_int hωx hRx (by simpa [hx] using congrArg posX (hper 0))
    (by have h0 := congrArg momX (hper 0); rw [zero_add, hpx τ, hpx 0, mul_zero, zero_sub] at h0
        linarith)
  obtain ⟨b, hb_pos, hb_eq⟩ := mode_int hωy hRy (by simpa [hy] using congrArg posY (hper 0))
    (by have h0 := congrArg momY (hper 0); rw [zero_add, hpy τ, hpy 0, mul_zero, zero_sub] at h0
        linarith)
  have hratio : (p : ℝ) / q = (a : ℝ) / b := by
    rw [← hr, show harmFreqX m / harmFreqY m A = (harmFreqX m * τ) / (harmFreqY m A * τ) by
      field_simp [hτ.ne'], ha_eq, hb_eq]
    have hpi : (2 * π) ≠ 0 := by positivity
    field_simp
  have hmul : p * b = a * q := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hb_pos.ne')] at hratio
    exact_mod_cast hratio
  have hple : (p : ℝ) ≤ (a : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd ha_pos (hcop.dvd_of_dvd_mul_right ⟨b, hmul.symm⟩))
  rw [div_le_iff₀ hωx, mul_comm τ (harmFreqX m), ha_eq]
  nlinarith [Real.pi_pos]

private lemma exists_cos_eq_of_abs_le {R x : ℝ} (hR : 0 ≤ R) (hx : x ∈ Set.Icc (-R) R) :
    ∃ θ : ℝ, R * Real.cos θ = x := by
  rcases hR.eq_or_lt with rfl | hRp
  · simp only [neg_zero, Set.Icc_self, Set.mem_singleton_iff] at hx; exact ⟨0, by simp [hx]⟩
  · refine ⟨Real.arccos (x / R), ?_⟩
    have hmem : x / R ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ hRp, div_le_iff₀ hRp]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.cos_arccos hmem.1 hmem.2]; field_simp

/-- When `ω_x / ω_y ∉ ℚ`, the configuration-space trajectory densely fills the rectangle
`[-R_x, R_x] × [-R_y, R_y]`. -/
theorem closure_range_pos_eq_Icc_prod_of_irrational {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    (hirr : Irrational (harmFreqX m / harmFreqY m A)) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) :
    closure (Set.range (fun t ↦ (posX (γ t), posY (γ t)))) =
      Set.Icc (-harmAmpX m (γ 0)) (harmAmpX m (γ 0)) ×ˢ
        Set.Icc (-harmAmpY m A (γ 0)) (harmAmpY m A (γ 0)) := by
  obtain ⟨δx, δy, hx, hy, _, _, _, _⟩ := harmPhase_exists hm hA hγ
  set Rx := harmAmpX m (γ 0); set Ry := harmAmpY m A (γ 0)
  have hRx : 0 ≤ Rx := harmAmpX_nonneg m (γ 0); have hRy : 0 ≤ Ry := harmAmpY_nonneg m A (γ 0)
  have hωx : 0 < harmFreqX m := harmFreqX_pos hm
  have hωy : 0 < harmFreqY m A := harmFreqY_pos hm hA
  apply Set.Subset.antisymm
  · refine (isClosed_Icc.prod isClosed_Icc).closure_subset_iff.mpr ?_
    rintro _ ⟨t, rfl⟩
    have hcx := abs_le.mp (Real.abs_cos_le_one (harmFreqX m * t - δx))
    have hcy := abs_le.mp (Real.abs_cos_le_one (harmFreqY m A * t - δy))
    dsimp only
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> [rw [hx t]; rw [hx t]; rw [hy t]; rw [hy t]] <;> nlinarith
  · rintro ⟨x, y⟩ ⟨hx_mem, hy_mem⟩
    obtain ⟨α, hα⟩ := exists_cos_eq_of_abs_le hRx hx_mem
    obtain ⟨β, hβ⟩ := exists_cos_eq_of_abs_le hRy hy_mem
    let a : ℝ := (2 * π) * (harmFreqY m A / harmFreqX m)
    have hdense : DenseRange (· • a : ℤ → AddCircle (2 * π)) := by
      rw [AddCircle.denseRange_zsmul_coe_iff,
        show a / (2 * π) = (harmFreqX m / harmFreqY m A)⁻¹ by
          simp only [a]; field_simp [Real.pi_pos.ne']]
      exact hirr.inv
    let shift : ℝ := harmFreqY m A / harmFreqX m * (α + δx) - δy
    let Φ : AddCircle (2 * π) → ℝ × ℝ :=
      fun u ↦ (x, Ry * Real.cos_periodic.lift (u + (shift : AddCircle (2 * π))))
    have hΦ_cont : Continuous Φ := continuous_const.prodMk (continuous_const.mul
      ((Continuous.quotient_lift Real.continuous_cos _).comp
        (continuous_id.add continuous_const)))
    let c : AddCircle (2 * π) := ↑(β - shift)
    have hΦc : Φ c = (x, y) := by
      simp only [Φ, c, ← AddCircle.coe_add, sub_add_cancel, Function.Periodic.lift_coe, hβ]
    have hsub : Φ '' Set.range (· • a : ℤ → AddCircle (2 * π)) ⊆
        Set.range (fun t ↦ (posX (γ t), posY (γ t))) := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨(α + δx + k * (2 * π)) / harmFreqX m, Prod.ext ?_ ?_⟩
      · dsimp only
        rw [hx, show harmFreqX m * ((α + δx + k * (2 * π)) / harmFreqX m) - δx =
          α + k * (2 * π) by field_simp; ring, Real.cos_periodic.int_mul k, hα]
      · simp only [Φ]
        rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, Function.Periodic.lift_coe, hy]
        congr 1; apply congrArg Real.cos
        simp only [a, shift, zsmul_eq_mul]; field_simp; ring
    rw [← hΦc]
    exact closure_mono hsub (image_closure_subset_closure_image hΦ_cont
      ⟨c, by rw [hdense.closure_range]; trivial, rfl⟩)

/-! ### 4. Lissajous Orbit Relation, Source Erratum, and Explicit Algebraic Curves -/

/-- Counterexample refuting Eq. `(eq:lissajous_orbit_general)` in `arXiv:2606.25145v2`:
for `m = 1, A = 1, p = q = 1` and initial data `(0, 1, 1, 0)` (`R_x = R_y = 1`), at `t = 3π/2`
the identity `cos(q arccos(x(t)/R_x)) = cos(p arccos(y(t)/R_y) - Δ)` fails for every `(δ_x, δ_y)`
representing the amplitude-phase form (`-1 ≠ 1`), and specifically for `δ_x = π/2, δ_y = 0`. -/
theorem erratum_lissajous_orbit_counterexample :
    let z₀ : PhaseSpace := phasePoint 0 1 1 0
    let γ : ℝ → PhaseSpace := harmTrajectory 1 1 z₀
    IsHamiltonianTrajectory 1 1 1 γ ∧
      γ 0 = z₀ ∧
      harmFreqX 1 / harmFreqY 1 1 = (1 : ℕ) / (1 : ℕ) ∧
      harmAmpX 1 (γ 0) = 1 ∧
      harmAmpY 1 1 (γ 0) = 1 ∧
      (∀ t : ℝ, posX (γ t) = 1 * Real.cos (harmFreqX 1 * t - π / 2)) ∧
      (∀ t : ℝ, posY (γ t) = 1 * Real.cos (harmFreqY 1 1 * t - 0)) ∧
      Real.cos ((1 : ℕ) * Real.arccos (posX (γ (3 * π / 2)) / harmAmpX 1 (γ 0))) = -1 ∧
      Real.cos ((1 : ℕ) * Real.arccos (posY (γ (3 * π / 2)) / harmAmpY 1 1 (γ 0)) -
        ((1 : ℕ) * (π / 2) - (1 : ℕ) * 0)) = 1 ∧
      ∀ δx δy : ℝ,
        (∀ t : ℝ, posX (γ t) = harmAmpX 1 (γ 0) * Real.cos (harmFreqX 1 * t - δx)) →
        (∀ t : ℝ, posY (γ t) = harmAmpY 1 1 (γ 0) * Real.cos (harmFreqY 1 1 * t - δy)) →
        Real.cos ((1 : ℕ) * Real.arccos (posX (γ (3 * π / 2)) / harmAmpX 1 (γ 0))) ≠
          Real.cos ((1 : ℕ) * Real.arccos (posY (γ (3 * π / 2)) / harmAmpY 1 1 (γ 0)) -
            ((1 : ℕ) * δx - (1 : ℕ) * δy)) := by
  intro z₀ γ
  have hγ : IsHamiltonianTrajectory 1 1 1 γ :=
    harmTrajectory_isHamiltonianTrajectory one_pos zero_le_one z₀
  have hγ0 : γ 0 = z₀ := harmTrajectory_zero 1 1 z₀
  have hωx : harmFreqX 1 = 1 := by simp [harmFreqX_def]
  have hωy : harmFreqY 1 1 = 1 := by simp [harmFreqY_def]
  have hRx : harmAmpX 1 (γ 0) = 1 := by simp [hγ0, z₀, hωx]
  have hRy : harmAmpY 1 1 (γ 0) = 1 := by simp [hγ0, z₀, hωy]
  have hxt : ∀ t : ℝ, posX (γ t) = Real.sin t := fun t ↦ by
    rw [posX_eq_of_trajectory one_pos one_pos hγ t, hγ0]; simp [z₀, hωx]
  have hyt : ∀ t : ℝ, posY (γ t) = Real.cos t := fun t ↦ by
    rw [posY_eq_of_trajectory one_pos one_pos hγ t, hγ0]; simp [z₀, hωy]
  have h3x : posX (γ (3 * π / 2)) = -1 := by
    rw [hxt, show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have h3y : posY (γ (3 * π / 2)) = 0 := by
    rw [hyt, show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]
  refine ⟨hγ, hγ0, by simp [hωx, hωy], hRx, hRy,
    fun t ↦ by rw [hxt, hωx, one_mul, one_mul, Real.cos_sub_pi_div_two],
    fun t ↦ by rw [hyt, hωy, one_mul, one_mul, sub_zero],
    by simp [hRx, h3x, Real.arccos_neg_one], by simp [hRy, h3y, Real.arccos_zero], ?_⟩
  intro δx δy hdx hdy
  have hcos_dx : Real.cos δx = 0 := by
    have h0 := hdx 0
    rw [hRx, hωx, mul_zero, zero_sub, Real.cos_neg, hxt 0, Real.sin_zero] at h0; linarith
  have hsin_dx : Real.sin δx = 1 := by
    have h1 := hdx (π / 2)
    rw [hRx, hωx, one_mul, one_mul, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
      hxt (π / 2), Real.sin_pi_div_two] at h1
    linarith
  have hcos_dy : Real.cos δy = 1 := by
    have h0 := hdy 0
    rw [hRy, hωy, mul_zero, zero_sub, Real.cos_neg, hyt 0, Real.cos_zero] at h0; linarith
  rw [hRx, hRy, h3x, h3y]
  simp only [Nat.cast_one, one_mul, div_one, Real.arccos_neg_one, Real.cos_pi, Real.arccos_zero]
  rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add,
    Real.sin_sub, hsin_dx, hcos_dy, hcos_dx, zero_mul, mul_one, sub_zero]
  norm_num

private lemma cos_sin_nat_mul_eq_of_cos_sin_eq {n : ℕ} {α β : ℝ}
    (hc : Real.cos α = Real.cos β) (hs : Real.sin α = Real.sin β) :
    Real.cos ((n : ℝ) * α) = Real.cos ((n : ℝ) * β) ∧
      Real.sin ((n : ℝ) * α) = Real.sin ((n : ℝ) * β) := by
  have hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  have hpow := congrArg (· ^ n) hexp
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at hpow
  have hpow' : Complex.exp ((((n : ℝ) * α : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((n : ℝ) * β : ℝ) : ℂ) * Complex.I) := by simpa [mul_assoc] using hpow
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hpow'
  have hre := congrArg Complex.re hpow'; have him := congrArg Complex.im hpow'
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  exact ⟨hre, him⟩

private lemma cos_nat_mul_arccos_cos (n : ℕ) (θ : ℝ) :
    Real.cos ((n : ℝ) * Real.arccos (Real.cos θ)) = Real.cos ((n : ℝ) * θ) := by
  rw [show (n : ℝ) * Real.arccos (Real.cos θ) = ((n : ℤ) : ℝ) * Real.arccos (Real.cos θ) by
    norm_cast, ← Polynomial.Chebyshev.T_real_cos,
    Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ),
    Polynomial.Chebyshev.T_real_cos]
  norm_cast

private lemma lissajous_phase_comm {m A δx δy t : ℝ} {p q : ℕ} (hm : 0 < m) (hA : 0 < A)
    (hq : 0 < q) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q) :
    (q : ℝ) * (harmFreqX m * t - δx) =
      (p : ℝ) * (harmFreqY m A * t - δy) - ((q : ℝ) * δx - (p : ℝ) * δy) := by
  have hωy : 0 < harmFreqY m A := harmFreqY_pos hm hA
  have hcomm : (q : ℝ) * harmFreqX m = (p : ℝ) * harmFreqY m A := by
    rw [div_eq_div_iff hωy.ne' (Nat.cast_ne_zero.mpr hq.ne')] at hr; linarith
  linear_combination t * hcomm

private lemma arccos_cos_branch {θ s : ℝ} (hs : s * Real.sin θ = |Real.sin θ|)
    (hs2 : s = 1 ∨ s = -1) (p : ℕ) :
    Real.cos ((p : ℝ) * Real.arccos (Real.cos θ)) = Real.cos ((p : ℝ) * θ) ∧
      Real.sin ((p : ℝ) * Real.arccos (Real.cos θ)) = s * Real.sin ((p : ℝ) * θ) := by
  have hc : Real.cos (Real.arccos (Real.cos θ)) = Real.cos (s * θ) := by
    rcases hs2 with rfl | rfl <;>
      simp [Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)]
  have hsin : Real.sin (Real.arccos (Real.cos θ)) = Real.sin (s * θ) := by
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [Real.sin_arccos, h1, Real.sqrt_sq_eq_abs, ← hs]
    rcases hs2 with rfl | rfl <;> simp
  obtain ⟨hcp, hsp⟩ := cos_sin_nat_mul_eq_of_cos_sin_eq (n := p) hc hsin
  rcases hs2 with rfl | rfl <;> simp [hcp, hsp]

/-- Repaired implicit Lissajous orbit identity on the upper half-cycle `0 ≤ sin(ω_y t - δ_y)`. -/
theorem lissajous_orbit_cos_sub_of_sin_nonneg {m A R_x R_y δx δy t : ℝ} {p q : ℕ}
    (hm : 0 < m) (hA : 0 < A) (hq : 0 < q) (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q) {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m A * t - δy))
    (hsin : 0 ≤ Real.sin (harmFreqY m A * t - δy)) :
    Real.cos ((q : ℝ) * Real.arccos (posX (γ t) / R_x)) =
      Real.cos ((p : ℝ) * Real.arccos (posY (γ t) / R_y) -
        ((q : ℝ) * δx - (p : ℝ) * δy)) := by
  obtain ⟨hcp, hsp⟩ := arccos_cos_branch (θ := harmFreqY m A * t - δy) (s := 1)
    (by rw [one_mul, abs_of_nonneg hsin]) (Or.inl rfl) p
  rw [show posX (γ t) / R_x = Real.cos (harmFreqX m * t - δx) by rw [hx]; field_simp [hRx.ne'],
    show posY (γ t) / R_y = Real.cos (harmFreqY m A * t - δy) by rw [hy]; field_simp [hRy.ne'],
    cos_nat_mul_arccos_cos, lissajous_phase_comm hm hA hq hr (δy := δy)]
  (conv_lhs => rw [Real.cos_sub]); (conv_rhs => rw [Real.cos_sub])
  rw [hcp, hsp, one_mul]

/-- Repaired implicit Lissajous orbit identity on the lower half-cycle `sin(ω_y t - δ_y) ≤ 0`. -/
theorem lissajous_orbit_cos_add_of_sin_nonpos {m A R_x R_y δx δy t : ℝ} {p q : ℕ}
    (hm : 0 < m) (hA : 0 < A) (hq : 0 < q) (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q) {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m A * t - δy))
    (hsin : Real.sin (harmFreqY m A * t - δy) ≤ 0) :
    Real.cos ((q : ℝ) * Real.arccos (posX (γ t) / R_x)) =
      Real.cos ((p : ℝ) * Real.arccos (posY (γ t) / R_y) +
        ((q : ℝ) * δx - (p : ℝ) * δy)) := by
  obtain ⟨hcp, hsp⟩ := arccos_cos_branch (θ := harmFreqY m A * t - δy) (s := -1)
    (by rw [neg_one_mul, abs_of_nonpos hsin]) (Or.inr rfl) p
  rw [show posX (γ t) / R_x = Real.cos (harmFreqX m * t - δx) by rw [hx]; field_simp [hRx.ne'],
    show posY (γ t) / R_y = Real.cos (harmFreqY m A * t - δy) by rw [hy]; field_simp [hRy.ne'],
    cos_nat_mul_arccos_cos, lissajous_phase_comm hm hA hq hr (δy := δy)]
  (conv_lhs => rw [Real.cos_sub]); (conv_rhs => rw [Real.cos_add])
  rw [hcp, hsp]; ring

/-- When `Δ = q δ_x - p δ_y ∈ πℤ`, the original implicit Lissajous relation holds unconditionally
for all `t`. -/
theorem lissajous_orbit_eq_of_phaseDiff_eq_int_mul_pi {m A R_x R_y δx δy t : ℝ} {p q : ℕ}
    (hm : 0 < m) (hA : 0 < A) (hq : 0 < q) (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q) {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m A * t - δy))
    {k : ℤ} (hΔ : (q : ℝ) * δx - (p : ℝ) * δy = k * π) :
    Real.cos ((q : ℝ) * Real.arccos (posX (γ t) / R_x)) =
      Real.cos ((p : ℝ) * Real.arccos (posY (γ t) / R_y) -
        ((q : ℝ) * δx - (p : ℝ) * δy)) := by
  rcases le_total 0 (Real.sin (harmFreqY m A * t - δy)) with hnonneg | hnonpos
  · exact lissajous_orbit_cos_sub_of_sin_nonneg hm hA hq hRx hRy hr hx hy hnonneg
  · rw [lissajous_orbit_cos_add_of_sin_nonpos hm hA hq hRx hRy hr hx hy hnonpos]
    (conv_lhs => rw [Real.cos_add]); (conv_rhs => rw [Real.cos_sub])
    rw [hΔ, Real.sin_int_mul_pi]; ring

/-- Special case `Δ = 0` of `lissajous_orbit_eq_of_phaseDiff_eq_int_mul_pi`. -/
theorem lissajous_orbit_eq_of_phaseDiff_eq_zero {m A R_x R_y δx δy t : ℝ} {p q : ℕ}
    (hm : 0 < m) (hA : 0 < A) (hq : 0 < q) (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q) {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m A * t - δy))
    (hΔ : (q : ℝ) * δx - (p : ℝ) * δy = 0) :
    Real.cos ((q : ℝ) * Real.arccos (posX (γ t) / R_x)) =
      Real.cos ((p : ℝ) * Real.arccos (posY (γ t) / R_y)) := by
  simpa [hΔ] using lissajous_orbit_eq_of_phaseDiff_eq_int_mul_pi hm hA hq hRx hRy hr hx hy
    (k := 0) (by simpa using hΔ)

/-- Global Chebyshev polynomial Lissajous orbit identity valid for all `t` and all relative phases
`Δ = q δ_x - p δ_y`:
`(T_q(x/R_x) - cos Δ · T_p(y/R_y))^2 = sin^2 Δ · (1 - T_p(y/R_y)^2)`. -/
theorem lissajous_chebyshev_orbit_sq_eq {m A R_x R_y δx δy t : ℝ} {p q : ℕ}
    (hm : 0 < m) (hA : 0 < A) (hq : 0 < q) (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q) {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m A * t - δy)) :
    ((Polynomial.Chebyshev.T ℝ q).eval (posX (γ t) / R_x) -
        Real.cos ((q : ℝ) * δx - (p : ℝ) * δy) *
          (Polynomial.Chebyshev.T ℝ p).eval (posY (γ t) / R_y)) ^ 2 =
      Real.sin ((q : ℝ) * δx - (p : ℝ) * δy) ^ 2 *
        (1 - ((Polynomial.Chebyshev.T ℝ p).eval (posY (γ t) / R_y)) ^ 2) := by
  have hphase : ((q : ℤ) : ℝ) * (harmFreqX m * t - δx) =
      ((p : ℤ) : ℝ) * (harmFreqY m A * t - δy) - ((q : ℝ) * δx - (p : ℝ) * δy) := by
    simpa only [Int.cast_natCast] using lissajous_phase_comm hm hA hq hr
  rw [show posX (γ t) / R_x = Real.cos (harmFreqX m * t - δx) by rw [hx]; field_simp [hRx.ne'],
    show posY (γ t) / R_y = Real.cos (harmFreqY m A * t - δy) by rw [hy]; field_simp [hRy.ne'],
    Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos, hphase, Real.cos_sub,
    show ∀ a b c : ℝ, (a * b + c * Real.sin ((q : ℝ) * δx - (p : ℝ) * δy)) - b * a =
      c * Real.sin ((q : ℝ) * δx - (p : ℝ) * δy) from fun _ _ _ ↦ by ring,
    mul_pow, Real.sin_sq]
  ring

/-- Global Chebyshev orbit identity `T_q(x/R_x) = T_p(y/R_y)` when `Δ = 0`. -/
theorem lissajous_chebyshev_orbit_eq_of_phaseDiff_eq_zero {m A R_x R_y δx δy t : ℝ} {p q : ℕ}
    (hm : 0 < m) (hA : 0 < A) (hq : 0 < q) (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q) {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m A * t - δy))
    (hΔ : (q : ℝ) * δx - (p : ℝ) * δy = 0) :
    (Polynomial.Chebyshev.T ℝ q).eval (posX (γ t) / R_x) =
      (Polynomial.Chebyshev.T ℝ p).eval (posY (γ t) / R_y) := by
  have hsq := lissajous_chebyshev_orbit_sq_eq hm hA hq hRx hRy hr hx hy
  exact sub_eq_zero.mp (by simpa [hΔ] using hsq)

/-- General `1 : n` (`A = n^2`) Chebyshev curve `T_n(x / R_x) = y / R_y` for `Δ = 0`. -/
theorem lissajous_chebyshev_natSq_eq {m R_x R_y δx δy t : ℝ} {n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hRx : 0 < R_x) (hRy : 0 < R_y) {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m ((n : ℝ) ^ 2) * t - δy))
    (hΔ : (n : ℝ) * δx - δy = 0) :
    (Polynomial.Chebyshev.T ℝ n).eval (posX (γ t) / R_x) = posY (γ t) / R_y := by
  have hA : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hr : harmFreqX m / harmFreqY m ((n : ℝ) ^ 2) = (1 : ℕ) / (n : ℕ) := by
    rw [harmFreqX_div_harmFreqY hm, Real.sqrt_sq (Nat.cast_nonneg n)]; simp
  simpa [Polynomial.Chebyshev.T_one] using
    lissajous_chebyshev_orbit_eq_of_phaseDiff_eq_zero hm hA hn hRx hRy hr hx hy
      (by simpa using hΔ)

/-- Explicit `Δ = 0` algebraic orbit polynomial `f₁(x, y) = R_y x - R_x y` for `A = 1`. -/
def harmOrbitPolyA1 (Rx Ry x y : ℝ) : ℝ := Ry * x - Rx * y

/-- Unfolding lemma for `harmOrbitPolyA1`. -/
theorem harmOrbitPolyA1_def (Rx Ry x y : ℝ) :
    harmOrbitPolyA1 Rx Ry x y = Ry * x - Rx * y := by rw [harmOrbitPolyA1]

/-- Explicit `Δ = 0` algebraic orbit polynomial `f₄(x, y) = 2 R_y x^2 - R_x^2 y - R_x^2 R_y`
for `A = 4`. -/
def harmOrbitPolyA4 (Rx Ry x y : ℝ) : ℝ := 2 * Ry * x ^ 2 - Rx ^ 2 * y - Rx ^ 2 * Ry

/-- Unfolding lemma for `harmOrbitPolyA4`. -/
theorem harmOrbitPolyA4_def (Rx Ry x y : ℝ) :
    harmOrbitPolyA4 Rx Ry x y = 2 * Ry * x ^ 2 - Rx ^ 2 * y - Rx ^ 2 * Ry := by
  rw [harmOrbitPolyA4]

/-- Explicit `Δ = 0` algebraic orbit polynomial
`f₉(x, y) = 4 R_y x^3 - 3 R_y R_x^2 x - R_x^3 y` for `A = 9`. -/
def harmOrbitPolyA9 (Rx Ry x y : ℝ) : ℝ :=
  4 * Ry * x ^ 3 - 3 * Ry * Rx ^ 2 * x - Rx ^ 3 * y

/-- Unfolding lemma for `harmOrbitPolyA9`. -/
theorem harmOrbitPolyA9_def (Rx Ry x y : ℝ) :
    harmOrbitPolyA9 Rx Ry x y = 4 * Ry * x ^ 3 - 3 * Ry * Rx ^ 2 * x - Rx ^ 3 * y := by
  rw [harmOrbitPolyA9]

/-- Vanishing of `f₁` along `Δ = 0` trajectories with `A = 1`. -/
theorem harmOrbitPolyA1_eq_zero_of_trajectory {m R_x R_y δx δy t : ℝ} {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m 1 * t - δy))
    (hΔ : δx - δy = 0) :
    harmOrbitPolyA1 R_x R_y (posX (γ t)) (posY (γ t)) = 0 := by
  have hω : harmFreqY m 1 = harmFreqX m := by rw [harmFreqX_def, harmFreqY_def]
  have hδ : δy = δx := by linarith
  rw [harmOrbitPolyA1_def, hx, hy, hω, hδ]; ring

/-- Vanishing of `f₄` along `Δ = 0` trajectories with `A = 4`. -/
theorem harmOrbitPolyA4_eq_zero_of_trajectory {m R_x R_y δx δy t : ℝ} {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m 4 * t - δy))
    (hΔ : 2 * δx - δy = 0) :
    harmOrbitPolyA4 R_x R_y (posX (γ t)) (posY (γ t)) = 0 := by
  have hω : harmFreqY m 4 = 2 * harmFreqX m := by
    rw [show (4 : ℝ) = ((2 : ℕ) : ℝ) ^ 2 by norm_num, harmFreqY_nat_sq]; norm_num
  have harg : harmFreqY m 4 * t - δy = 2 * (harmFreqX m * t - δx) := by
    rw [hω, show δy = 2 * δx by linarith]; ring
  rw [harmOrbitPolyA4_def, hx, hy, harg, Real.cos_two_mul]; ring

/-- Vanishing of `f₉` along `Δ = 0` trajectories with `A = 9`. -/
theorem harmOrbitPolyA9_eq_zero_of_trajectory {m R_x R_y δx δy t : ℝ} {γ : ℝ → PhaseSpace}
    (hx : posX (γ t) = R_x * Real.cos (harmFreqX m * t - δx))
    (hy : posY (γ t) = R_y * Real.cos (harmFreqY m 9 * t - δy))
    (hΔ : 3 * δx - δy = 0) :
    harmOrbitPolyA9 R_x R_y (posX (γ t)) (posY (γ t)) = 0 := by
  have hω : harmFreqY m 9 = 3 * harmFreqX m := by
    rw [show (9 : ℝ) = ((3 : ℕ) : ℝ) ^ 2 by norm_num, harmFreqY_nat_sq]; norm_num
  have harg : harmFreqY m 9 * t - δy = 3 * (harmFreqX m * t - δx) := by
    rw [hω, show δy = 3 * δx by linarith]; ring
  rw [harmOrbitPolyA9_def, hx, hy, harg, Real.cos_three_mul]; ring

/-! ### 5. Third Global Integral `I_3` and Maximal Superintegrability -/

/-- Real part of the complex polynomial Jauch–Hill ladder invariant
`((p_x + i m ω_x x)^q (p_y - i m ω_y y)^p)`. -/
noncomputable def harmComplexIntegralRe (p q : ℕ) (m A : ℝ) (z : PhaseSpace) : ℝ :=
  (((momX z : ℂ) + Complex.I * (m * harmFreqX m * posX z)) ^ q *
    ((momY z : ℂ) - Complex.I * (m * harmFreqY m A * posY z)) ^ p).re

/-- Unfolding lemma for `harmComplexIntegralRe`. -/
theorem harmComplexIntegralRe_def (p q : ℕ) (m A : ℝ) (z : PhaseSpace) :
    harmComplexIntegralRe p q m A z =
      (((momX z : ℂ) + Complex.I * (m * harmFreqX m * posX z)) ^ q *
        ((momY z : ℂ) - Complex.I * (m * harmFreqY m A * posY z)) ^ p).re := by
  rw [harmComplexIntegralRe]

/-- Evaluation of `harmComplexIntegralRe` on `phasePoint`. -/
@[simp]
theorem harmComplexIntegralRe_phasePoint (p q : ℕ) (m A x y px py : ℝ) :
    harmComplexIntegralRe p q m A (phasePoint x y px py) =
      (((px : ℂ) + Complex.I * (m * harmFreqX m * x)) ^ q *
        ((py : ℂ) - Complex.I * (m * harmFreqY m A * y)) ^ p).re := by
  rw [harmComplexIntegralRe_def, posX_phasePoint, posY_phasePoint,
    momX_phasePoint, momY_phasePoint]

/-- Imaginary part of the complex polynomial Jauch–Hill ladder invariant
`((p_x + i m ω_x x)^q (p_y - i m ω_y y)^p)`. -/
noncomputable def harmComplexIntegralIm (p q : ℕ) (m A : ℝ) (z : PhaseSpace) : ℝ :=
  (((momX z : ℂ) + Complex.I * (m * harmFreqX m * posX z)) ^ q *
    ((momY z : ℂ) - Complex.I * (m * harmFreqY m A * posY z)) ^ p).im

/-- Unfolding lemma for `harmComplexIntegralIm`. -/
theorem harmComplexIntegralIm_def (p q : ℕ) (m A : ℝ) (z : PhaseSpace) :
    harmComplexIntegralIm p q m A z =
      (((momX z : ℂ) + Complex.I * (m * harmFreqX m * posX z)) ^ q *
        ((momY z : ℂ) - Complex.I * (m * harmFreqY m A * posY z)) ^ p).im := by
  rw [harmComplexIntegralIm]

/-- Evaluation of `harmComplexIntegralIm` on `phasePoint`. -/
@[simp]
theorem harmComplexIntegralIm_phasePoint (p q : ℕ) (m A x y px py : ℝ) :
    harmComplexIntegralIm p q m A (phasePoint x y px py) =
      (((px : ℂ) + Complex.I * (m * harmFreqX m * x)) ^ q *
        ((py : ℂ) - Complex.I * (m * harmFreqY m A * y)) ^ p).im := by
  rw [harmComplexIntegralIm_def, posX_phasePoint, posY_phasePoint,
    momX_phasePoint, momY_phasePoint]

private noncomputable def harmComplexIntegral (p q : ℕ) (m A : ℝ) (z : PhaseSpace) : ℂ :=
  ((momX z : ℂ) + Complex.I * (m * harmFreqX m * posX z)) ^ q *
    ((momY z : ℂ) - Complex.I * (m * harmFreqY m A * posY z)) ^ p

private lemma hasFDerivAt_harmComplexIntegral (p q : ℕ) (m A : ℝ) (z : PhaseSpace) :
    let ax : PhaseSpace → ℂ :=
      fun w ↦ (momX w : ℂ) + Complex.I * ((m : ℂ) * (harmFreqX m : ℂ) * (posX w : ℂ))
    let ay : PhaseSpace → ℂ :=
      fun w ↦ (momY w : ℂ) - Complex.I * ((m : ℂ) * (harmFreqY m A : ℂ) * (posY w : ℂ))
    let dax : PhaseSpace →L[ℝ] ℂ := Complex.ofRealCLM.comp momXCLM +
      (Complex.I * ((m : ℂ) * (harmFreqX m : ℂ))) • (Complex.ofRealCLM.comp posXCLM)
    let day : PhaseSpace →L[ℝ] ℂ := Complex.ofRealCLM.comp momYCLM -
      (Complex.I * ((m : ℂ) * (harmFreqY m A : ℂ))) • (Complex.ofRealCLM.comp posYCLM)
    HasFDerivAt (harmComplexIntegral p q m A)
      (((q : ℂ) * ax z ^ (q - 1) * ay z ^ p) • dax +
        ((p : ℂ) * ax z ^ q * ay z ^ (p - 1)) • day) z := by
  intro ax ay dax day
  have mkFD : ∀ (c : ℂ) (L : PhaseSpace →L[ℝ] ℝ) (f : PhaseSpace → ℝ),
      HasFDerivAt f L z → HasFDerivAt (fun w ↦ Complex.I * (c * (f w : ℂ)))
        ((Complex.I * c) • (Complex.ofRealCLM.comp L)) z := fun c L f hf ↦
    ((Complex.ofRealCLM.hasFDerivAt.comp z hf).const_mul (Complex.I * c)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [mul_assoc])
  have hax : HasFDerivAt ax dax z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_momX z)).add
      (mkFD _ posXCLM posX (hasFDerivAt_posX z))
  have hay : HasFDerivAt ay day z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_momY z)).sub
      (mkFD _ posYCLM posY (hasFDerivAt_posY z))
  have hmul := (by simpa [smul_smul, nsmul_eq_mul] using hax.pow q :
      HasFDerivAt (fun w ↦ ax w ^ q) (((q : ℂ) * ax z ^ (q - 1)) • dax) z).mul
    (by simpa [smul_smul, nsmul_eq_mul] using hay.pow p :
      HasFDerivAt (fun w ↦ ay w ^ p) (((p : ℂ) * ay z ^ (p - 1)) • day) z)
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma harmComplexIntegral_fderiv_XH_eq_zero {p q : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q)
    (z : PhaseSpace) :
    fderiv ℝ (harmComplexIntegral p q m A) z
      ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (anisoPowerHamiltonian 1 m A) z) = 0 := by
  rw [(hasFDerivAt_harmComplexIntegral p q m A z).fderiv,
    hamiltonianVectorField_anisoPowerHamiltonian]
  simp only [Nat.cast_one, Nat.add_one_sub_one, pow_one, one_mul, mul_one,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    posXCLM_apply, posYCLM_apply, momXCLM_apply, momYCLM_apply, posX_phasePoint, posY_phasePoint,
    momX_phasePoint, momY_phasePoint, smul_eq_mul]
  have hpos : 0 < harmFreqX m / harmFreqY m A := div_pos (harmFreqX_pos hm) (harmFreqY_pos hm hA)
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Nat.cast_zero, div_zero] at hr; linarith
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, Nat.cast_zero, zero_div] at hr; linarith
  have hwx : (m : ℂ) * (harmFreqX m : ℂ) ^ 2 = 1 := by
    exact_mod_cast show m * harmFreqX m ^ 2 = 1 by rw [harmFreqX_sq hm.le]; field_simp
  have hwy : (m : ℂ) * (harmFreqY m A : ℂ) ^ 2 = (A : ℂ) := by
    exact_mod_cast show m * harmFreqY m A ^ 2 = A by rw [harmFreqY_sq hm.le hA.le]; field_simp
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hcomm : (q : ℂ) * (harmFreqX m : ℂ) = (p : ℂ) * (harmFreqY m A : ℂ) := by
    exact_mod_cast show (q : ℝ) * harmFreqX m = (p : ℝ) * harmFreqY m A by
      rw [div_eq_div_iff (harmFreqY_pos hm hA).ne' (Nat.cast_ne_zero.mpr hq0)] at hr; linarith
  set u : ℂ := (momX z : ℂ) + Complex.I * ((m : ℂ) * (harmFreqX m : ℂ) * (posX z : ℂ))
  set v : ℂ := (momY z : ℂ) - Complex.I * ((m : ℂ) * (harmFreqY m A : ℂ) * (posY z : ℂ))
  have hdx : ((-posX z : ℝ) : ℂ) +
      Complex.I * ((m : ℂ) * (harmFreqX m : ℂ)) * ((momX z / m : ℝ) : ℂ) =
      Complex.I * (harmFreqX m : ℂ) * u := by
    simp only [u]; push_cast; field_simp [hmC]
    linear_combination (posX z : ℂ) * Complex.I_sq.symm - Complex.I ^ 2 * (posX z : ℂ) * hwx
  have hdy : ((-(A * posY z) : ℝ) : ℂ) -
      Complex.I * ((m : ℂ) * (harmFreqY m A : ℂ)) * ((momY z / m : ℝ) : ℂ) =
      -(Complex.I * (harmFreqY m A : ℂ) * v) := by
    simp only [v]; push_cast; field_simp [hmC]
    linear_combination (A : ℂ) * (posY z : ℂ) * Complex.I_sq.symm -
      Complex.I ^ 2 * (posY z : ℂ) * hwy
  have hq1 : u ^ (q - 1) * u = u ^ q := by
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0), pow_succ]
  have hp1 : v ^ (p - 1) * v = v ^ p := by
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0), pow_succ]
  rw [hdx, hdy]
  calc (q : ℂ) * u ^ (q - 1) * v ^ p * (Complex.I * (harmFreqX m : ℂ) * u) +
        (p : ℂ) * u ^ q * v ^ (p - 1) * -(Complex.I * (harmFreqY m A : ℂ) * v)
      = Complex.I * ((q : ℂ) * (harmFreqX m : ℂ)) * ((u ^ (q - 1) * u) * v ^ p) -
          Complex.I * ((p : ℂ) * (harmFreqY m A : ℂ)) * (u ^ q * (v ^ (p - 1) * v)) := by ring
    _ = 0 := by rw [hq1, hp1, hcomm, sub_self]

private lemma poissonBracket_harmComplexIntegral_comp {p q : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q)
    (L : ℂ →L[ℝ] ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 1 m A) (L ∘ harmComplexIntegral p q m A) z = 0 := by
  have hC := hasFDerivAt_harmComplexIntegral p q m A z
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, (L.hasFDerivAt.comp z hC).fderiv,
    ContinuousLinearMap.comp_apply, ← hC.fderiv, harmComplexIntegral_fderiv_XH_eq_zero hm hA hr z]
  simp

/-- Global Poisson involution `{H^{(1)}, harmComplexIntegralRe} = 0` identically on `PhaseSpace`
when `ω_x / ω_y = p / q`. -/
theorem poissonBracket_anisoPowerHamiltonian_harmComplexIntegralRe {p q : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q)
    (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 1 m A) (harmComplexIntegralRe p q m A) z = 0 :=
  poissonBracket_harmComplexIntegral_comp hm hA hr Complex.reCLM z

/-- Global Poisson involution `{H^{(1)}, harmComplexIntegralIm} = 0` identically on `PhaseSpace`
when `ω_x / ω_y = p / q`. -/
theorem poissonBracket_anisoPowerHamiltonian_harmComplexIntegralIm {p q : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q)
    (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 1 m A) (harmComplexIntegralIm p q m A) z = 0 :=
  poissonBracket_harmComplexIntegral_comp hm hA hr Complex.imCLM z

private lemma const_of_poissonBracket_zero {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m A γ) {F : PhaseSpace → ℝ}
    (hdiff : ∀ s : ℝ, DifferentiableAt ℝ F (γ s))
    (hpb : ∀ z : PhaseSpace, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 1 m A) F z = 0) (t : ℝ) :
    F (γ t) = F (γ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (F ∘ γ) 0 s := fun s ↦ by
    have h0 := hasDerivAt_comp_trajectory_eq_neg_poissonBracket hγ (hdiff s)
    rwa [hpb, neg_zero] at h0
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Conservation of `harmComplexIntegralRe` along every resonant `H^{(1)}`-trajectory. -/
theorem harmComplexIntegralRe_const_of_trajectory {p q : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    harmComplexIntegralRe p q m A (γ t) = harmComplexIntegralRe p q m A (γ 0) :=
  const_of_poissonBracket_zero hγ
    (fun s ↦ (Complex.reCLM.hasFDerivAt.comp (γ s)
      (hasFDerivAt_harmComplexIntegral p q m A (γ s))).differentiableAt)
    (poissonBracket_anisoPowerHamiltonian_harmComplexIntegralRe hm hA hr) t

/-- Conservation of `harmComplexIntegralIm` along every resonant `H^{(1)}`-trajectory. -/
theorem harmComplexIntegralIm_const_of_trajectory {p q : ℕ} {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hr : harmFreqX m / harmFreqY m A = (p : ℝ) / q)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 1 m A γ) (t : ℝ) :
    harmComplexIntegralIm p q m A (γ t) = harmComplexIntegralIm p q m A (γ 0) :=
  const_of_poissonBracket_zero hγ
    (fun s ↦ (Complex.imCLM.hasFDerivAt.comp (γ s)
      (hasFDerivAt_harmComplexIntegral p q m A (γ s))).differentiableAt)
    (poissonBracket_anisoPowerHamiltonian_harmComplexIntegralIm hm hA hr) t

private lemma coprod_innerSL_apply (a b c d : ℝ) (w : PhaseSpace) :
    ((innerSL ℝ (WithLp.toLp 2 ![a, b])).coprod (innerSL ℝ (WithLp.toLp 2 ![c, d]))) w =
      a * posX w + b * posY w + c * momX w + d * momY w := by
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    conj_trivial, posX_def, posY_def, momX_def, momY_def]
  ring

private lemma partialEnergy_fderiv_eval {m A : ℝ} (z w : PhaseSpace) :
    fderiv ℝ (partialEnergyX 1 m) z w = posX z * posX w + (momX z / m) * momX w ∧
      fderiv ℝ (partialEnergyY 1 m A) z w = A * posY z * posY w + (momY z / m) * momY w := by
  rw [(hasFDerivAt_partialEnergyX 1 m z).fderiv, (hasFDerivAt_partialEnergyY 1 m A z).fderiv,
    coprod_innerSL_apply, coprod_innerSL_apply]
  simp only [Nat.cast_one, Nat.add_one_sub_one, pow_one, one_mul, mul_one, zero_mul, add_zero,
    zero_add, and_self]

private lemma linearIndependent_partialEnergy_of_v3 {m A : ℝ} (hm : 0 < m)
    {z : PhaseSpace} (hx : 0 < partialEnergyX 1 m z) (hy : 0 < partialEnergyY 1 m A z)
    {F : PhaseSpace → ℝ} (hFv₃ : fderiv ℝ F z (phasePoint (-momX z) 0 (m * posX z) 0) ≠ 0) :
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) z,
      fderiv ℝ (partialEnergyY 1 m A) z,
      fderiv ℝ F z] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hs : ∀ w, g 0 * fderiv ℝ (partialEnergyX 1 m) z w +
      g 1 * fderiv ℝ (partialEnergyY 1 m A) z w + g 2 * fderiv ℝ F z w = 0 := fun w ↦ by
    simpa [Fin.sum_univ_three, smul_eq_mul] using DFunLike.congr_fun hg w
  have hE (a b c d : ℝ) := partialEnergy_fderiv_eval (m := m) (A := A) z (phasePoint a b c d)
  simp only [posX_phasePoint, posY_phasePoint, momX_phasePoint, momY_phasePoint] at hE
  have hg2 : g 2 = 0 := by
    have h3 := hs (phasePoint (-momX z) 0 (m * posX z) 0)
    rw [(hE _ _ _ _).1, (hE _ _ _ _).2,
      show posX z * -momX z + momX z / m * (m * posX z) = 0 by field_simp [hm.ne']; ring] at h3
    exact (mul_eq_zero.mp (by simpa using h3)).resolve_right hFv₃
  have hg0 : g 0 = 0 := by
    have h1 := hs (phasePoint (posX z) 0 (momX z) 0)
    rw [(hE _ _ _ _).1, (hE _ _ _ _).2, hg2,
      show posX z * posX z + momX z / m * momX z = 2 * partialEnergyX 1 m z by
        rw [partialEnergyX_one_eq]; field_simp [hm.ne']; ring] at h1
    exact (mul_eq_zero.mp (by simpa using h1)).resolve_right (by linarith)
  have hg1 : g 1 = 0 := by
    have h2 := hs (phasePoint 0 (posY z) 0 (momY z))
    rw [(hE _ _ _ _).1, (hE _ _ _ _).2, hg0, hg2,
      show A * posY z * posY z + momY z / m * momY z = 2 * partialEnergyY 1 m A z by
        rw [partialEnergyY_one_eq]; field_simp [hm.ne']; ring] at h2
    exact (mul_eq_zero.mp (by simpa using h2)).resolve_right (by linarith)
  intro i; fin_cases i <;> assumption

private lemma harmComplexIntegral_fderiv_v3 {p q : ℕ} {m A : ℝ}
    (hm : 0 < m) (hq : 0 < q) (z : PhaseSpace) :
    fderiv ℝ (harmComplexIntegral p q m A) z (phasePoint (-momX z) 0 (m * posX z) 0) =
      -(Complex.I * ((q : ℂ) * (m : ℂ) * (harmFreqX m : ℂ)) *
        harmComplexIntegral p q m A z) := by
  rw [(hasFDerivAt_harmComplexIntegral p q m A z).fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, posXCLM_apply, posYCLM_apply, momXCLM_apply, momYCLM_apply,
    posX_phasePoint, posY_phasePoint, momX_phasePoint, momY_phasePoint, smul_eq_mul]
  have hwx : (m : ℂ) * (harmFreqX m : ℂ) ^ 2 = 1 := by
    exact_mod_cast show m * harmFreqX m ^ 2 = 1 by rw [harmFreqX_sq hm.le]; field_simp
  set u : ℂ := (momX z : ℂ) + Complex.I * ((m : ℂ) * (harmFreqX m : ℂ) * (posX z : ℂ))
  set v : ℂ := (momY z : ℂ) - Complex.I * ((m : ℂ) * (harmFreqY m A : ℂ) * (posY z : ℂ))
  have hdx : ((m * posX z : ℝ) : ℂ) +
      Complex.I * ((m : ℂ) * (harmFreqX m : ℂ)) * ((-momX z : ℝ) : ℂ) =
      -(Complex.I * ((m : ℂ) * (harmFreqX m : ℂ)) * u) := by
    simp only [u]; push_cast
    linear_combination -(posX z : ℂ) * (m : ℂ) * Complex.I_sq.symm +
      Complex.I ^ 2 * (m : ℂ) * (posX z : ℂ) * hwx
  have hq1 : u ^ (q - 1) * u = u ^ q := by conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ]
  rw [hdx, show ((0 : ℝ) : ℂ) - Complex.I * ((m : ℂ) * (harmFreqY m A : ℂ)) * ((0 : ℝ) : ℂ) =
    0 by simp, mul_zero, add_zero]
  calc (q : ℂ) * u ^ (q - 1) * v ^ p * -(Complex.I * ((m : ℂ) * (harmFreqX m : ℂ)) * u)
      = -(Complex.I * ((q : ℂ) * (m : ℂ) * (harmFreqX m : ℂ)) *
          ((u ^ (q - 1) * u) * v ^ p)) := by ring
    _ = -(Complex.I * ((q : ℂ) * (m : ℂ) * (harmFreqX m : ℂ)) *
          harmComplexIntegral p q m A z) := by rw [hq1]; rfl

private lemma harmComplexIntegral_comp_v3 {p q : ℕ} {m A : ℝ}
    (hm : 0 < m) (hq : 0 < q) (L : ℂ →L[ℝ] ℝ) (z : PhaseSpace) :
    fderiv ℝ (L ∘ harmComplexIntegral p q m A) z (phasePoint (-momX z) 0 (m * posX z) 0) =
      L (-(Complex.I * ((q : ℂ) * (m : ℂ) * (harmFreqX m : ℂ)) *
        harmComplexIntegral p q m A z)) := by
  have hC := hasFDerivAt_harmComplexIntegral p q m A z
  rw [(L.hasFDerivAt.comp z hC).fderiv, ContinuousLinearMap.comp_apply, ← hC.fderiv,
    harmComplexIntegral_fderiv_v3 hm hq z]

/-- Functional independence of `(H_x^{(1)}, H_y^{(1)}, harmComplexIntegralRe)` wherever
`H_x^{(1)} > 0`, `H_y^{(1)} > 0`, and `harmComplexIntegralIm ≠ 0`. -/
theorem harmComplexIntegralRe_fderiv_linearIndependent {p q : ℕ} {m A : ℝ}
    (hq : 0 < q) (hm : 0 < m) {z : PhaseSpace}
    (hx : 0 < partialEnergyX 1 m z) (hy : 0 < partialEnergyY 1 m A z)
    (him : harmComplexIntegralIm p q m A z ≠ 0) :
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) z,
      fderiv ℝ (partialEnergyY 1 m A) z,
      fderiv ℝ (harmComplexIntegralRe p q m A) z] := by
  refine linearIndependent_partialEnergy_of_v3 hm hx hy ?_
  rw [show harmComplexIntegralRe p q m A = Complex.reCLM ∘ harmComplexIntegral p q m A from rfl,
    harmComplexIntegral_comp_v3 hm hq Complex.reCLM z]
  have hval : Complex.reCLM (-(Complex.I * ((q : ℂ) * (m : ℂ) * (harmFreqX m : ℂ)) *
      harmComplexIntegral p q m A z)) =
      (q : ℝ) * m * harmFreqX m * harmComplexIntegralIm p q m A z := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    change (-(Complex.I * (((q : ℝ) * m * harmFreqX m : ℝ) : ℂ) *
      harmComplexIntegral p q m A z)).re = _
    simp [Complex.mul_re, harmComplexIntegralIm_def, harmComplexIntegral, mul_comm]
  rw [hval]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') hm.ne')
    (harmFreqX_pos hm).ne') him

/-- Functional independence of `(H_x^{(1)}, H_y^{(1)}, harmComplexIntegralIm)` wherever
`H_x^{(1)} > 0`, `H_y^{(1)} > 0`, and `harmComplexIntegralRe ≠ 0`. -/
theorem harmComplexIntegralIm_fderiv_linearIndependent {p q : ℕ} {m A : ℝ}
    (hq : 0 < q) (hm : 0 < m) {z : PhaseSpace}
    (hx : 0 < partialEnergyX 1 m z) (hy : 0 < partialEnergyY 1 m A z)
    (hre : harmComplexIntegralRe p q m A z ≠ 0) :
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) z,
      fderiv ℝ (partialEnergyY 1 m A) z,
      fderiv ℝ (harmComplexIntegralIm p q m A) z] := by
  refine linearIndependent_partialEnergy_of_v3 hm hx hy ?_
  rw [show harmComplexIntegralIm p q m A = Complex.imCLM ∘ harmComplexIntegral p q m A from rfl,
    harmComplexIntegral_comp_v3 hm hq Complex.imCLM z]
  have hval : Complex.imCLM (-(Complex.I * ((q : ℂ) * (m : ℂ) * (harmFreqX m : ℂ)) *
      harmComplexIntegral p q m A z)) =
      -((q : ℝ) * m * harmFreqX m * harmComplexIntegralRe p q m A z) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    change (-(Complex.I * (((q : ℝ) * m * harmFreqX m : ℝ) : ℂ) *
      harmComplexIntegral p q m A z)).im = _
    simp [Complex.mul_im, harmComplexIntegralRe_def, harmComplexIntegral]
  rw [hval]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne')
    hm.ne') (harmFreqX_pos hm).ne') hre)

/-- Everywhere on `{z | partialEnergyX 1 m z > 0 ∧ partialEnergyY 1 m A z > 0}`, at least one
of `harmComplexIntegralRe` or `harmComplexIntegralIm` yields three `ℝ`-linearly independent
Fréchet derivatives with `(H_x^{(1)}, H_y^{(1)})`. -/
theorem harmComplexIntegral_fderiv_linearIndependent {p q : ℕ} {m A : ℝ}
    (hq : 0 < q) (hm : 0 < m) (hA : 0 < A) {z : PhaseSpace}
    (hx : 0 < partialEnergyX 1 m z) (hy : 0 < partialEnergyY 1 m A z) :
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) z,
      fderiv ℝ (partialEnergyY 1 m A) z,
      fderiv ℝ (harmComplexIntegralRe p q m A) z] ∨
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) z,
      fderiv ℝ (partialEnergyY 1 m A) z,
      fderiv ℝ (harmComplexIntegralIm p q m A) z] := by
  have hneC : ∀ {a b : ℝ}, (a = 0 → b = 0 → False) →
      (a : ℂ) + Complex.I * (b : ℂ) ≠ 0 := fun hab h ↦
    hab (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h)
  have hu : (momX z : ℂ) + Complex.I * (m * harmFreqX m * posX z) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    refine hneC fun hmx him' ↦ ?_
    have hx0 : posX z = 0 :=
      (mul_eq_zero.mp him').resolve_left (mul_ne_zero hm.ne' (harmFreqX_pos hm).ne')
    rw [partialEnergyX_one_eq, hmx, hx0] at hx; simp at hx
  have hv : (momY z : ℂ) - Complex.I * (m * harmFreqY m A * posY z) ≠ 0 := by
    rw [sub_eq_add_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← mul_neg, ← Complex.ofReal_neg]
    refine hneC fun hmy him' ↦ ?_
    have hy0 : posY z = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp him')).resolve_left
        (mul_ne_zero hm.ne' (harmFreqY_pos hm hA).ne')
    rw [partialEnergyY_one_eq, hmy, hy0] at hy; simp at hy
  have hne : harmComplexIntegral p q m A z ≠ 0 :=
    mul_ne_zero (pow_ne_zero q hu) (pow_ne_zero p hv)
  by_cases him : harmComplexIntegralIm p q m A z = 0
  · exact Or.inr (harmComplexIntegralIm_fderiv_linearIndependent hq hm hx hy
      (fun hre ↦ hne (Complex.ext hre him)))
  · exact Or.inl (harmComplexIntegralRe_fderiv_linearIndependent hq hm hx hy him)

private lemma linearIndependent_of_diag_eval {f₀ f₁ f₂ : PhaseSpace →L[ℝ] ℝ}
    {v₀ v₁ v₂ : PhaseSpace}
    (h₀₀ : f₀ v₀ ≠ 0) (h₀₁ : f₁ v₀ = 0) (h₀₂ : f₂ v₀ = 0)
    (h₁₀ : f₀ v₁ = 0) (h₁₁ : f₁ v₁ ≠ 0) (h₁₂ : f₂ v₁ = 0)
    (h₂₀ : f₀ v₂ = 0) (h₂₁ : f₁ v₂ = 0) (h₂₂ : f₂ v₂ ≠ 0) :
    LinearIndependent ℝ ![f₀, f₁, f₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hs : ∀ w, g 0 * f₀ w + g 1 * f₁ w + g 2 * f₂ w = 0 := fun w ↦ by
    simpa [Fin.sum_univ_three, smul_eq_mul] using DFunLike.congr_fun hg w
  have g0 : g 0 = 0 := (mul_eq_zero.mp (by simpa [h₀₁, h₀₂] using hs v₀)).resolve_right h₀₀
  have g1 : g 1 = 0 := (mul_eq_zero.mp (by simpa [h₁₀, h₁₂] using hs v₁)).resolve_right h₁₁
  have g2 : g 2 = 0 := (mul_eq_zero.mp (by simpa [h₂₀, h₂₁] using hs v₂)).resolve_right h₂₂
  intro i; fin_cases i <;> assumption

/-- For `A = 1` (`1:1` resonance), angular momentum `L_z` satisfies `{H^{(1)}, L_z} = 0`
identically on `PhaseSpace`. -/
theorem poissonBracket_anisoPowerHamiltonian_one_angularMomentum_eq_zero
    (m : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 1 m 1) angularMomentum z = 0 := by
  rw [poissonBracket_anisoPowerHamiltonian_one_angularMomentum le_rfl]; simp

/-- Conservation of `L_z` along every isotropic (`A = 1`) harmonic trajectory. -/
theorem angularMomentum_const_of_trajectory {m : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m 1 γ) (t : ℝ) :
    angularMomentum (γ t) = angularMomentum (γ 0) :=
  const_of_poissonBracket_zero hγ
    (fun s ↦ (hasFDerivAt_angularMomentum (γ s)).differentiableAt)
    (poissonBracket_anisoPowerHamiltonian_one_angularMomentum_eq_zero m) t

/-- Explicit functional independence witness for `(H_x^{(1)}, H_y^{(1)}, L_z)` (`A = 1`) at
`z = (1, 1, 0, 0)`. -/
theorem angularMomentum_fderiv_linearIndependent_witness (m : ℝ) :
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) (phasePoint 1 1 0 0),
      fderiv ℝ (partialEnergyY 1 m 1) (phasePoint 1 1 0 0),
      fderiv ℝ angularMomentum (phasePoint 1 1 0 0)] := by
  have hE := fun w ↦ partialEnergy_fderiv_eval (m := m) (A := 1) (phasePoint 1 1 0 0) w
  have hL : ∀ w, fderiv ℝ angularMomentum (phasePoint 1 1 0 0) w = momY w - momX w := fun w ↦ by
    rw [(hasFDerivAt_angularMomentum (phasePoint 1 1 0 0)).fderiv, coprod_innerSL_apply]
    simp; ring
  refine linearIndependent_of_diag_eval (v₀ := phasePoint 1 0 0 0) (v₁ := phasePoint 0 1 0 0)
    (v₂ := phasePoint 0 0 0 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [(hE _).1, (hE _).2, hL]

private lemma linearIndependent_at_0110 {m A : ℝ} (hm : m ≠ 0) (hA : A ≠ 0) {F : PhaseSpace → ℝ}
    (hF : ∀ w : PhaseSpace, fderiv ℝ F (phasePoint 0 1 1 0) w = A * m * posX w + momY w) :
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) (phasePoint 0 1 1 0),
      fderiv ℝ (partialEnergyY 1 m A) (phasePoint 0 1 1 0),
      fderiv ℝ F (phasePoint 0 1 1 0)] := by
  have hE := fun w ↦ partialEnergy_fderiv_eval (m := m) (A := A) (phasePoint 0 1 1 0) w
  refine linearIndependent_of_diag_eval (v₀ := phasePoint 0 0 1 0) (v₁ := phasePoint 0 1 0 0)
    (v₂ := phasePoint 0 0 0 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [(hE _).1, (hE _).2, hF, hm, hA]

/-- Explicit cubic global integral `I_3 = p_x^2 p_y + 4 m x y p_x - m x^2 p_y` for `A = 4`
(`1:2` resonance). -/
def harmIntegralA4 (m : ℝ) (z : PhaseSpace) : ℝ :=
  momX z ^ 2 * momY z + 4 * m * posX z * posY z * momX z - m * posX z ^ 2 * momY z

/-- Unfolding lemma for `harmIntegralA4`. -/
theorem harmIntegralA4_def (m : ℝ) (z : PhaseSpace) :
    harmIntegralA4 m z =
      momX z ^ 2 * momY z + 4 * m * posX z * posY z * momX z - m * posX z ^ 2 * momY z := by
  rw [harmIntegralA4]

/-- Evaluation of `harmIntegralA4` on `phasePoint`. -/
@[simp]
theorem harmIntegralA4_phasePoint (m x y px py : ℝ) :
    harmIntegralA4 m (phasePoint x y px py) =
      px ^ 2 * py + 4 * m * x * y * px - m * x ^ 2 * py := by
  rw [harmIntegralA4_def, posX_phasePoint, posY_phasePoint, momX_phasePoint, momY_phasePoint]

/-- Identification of `harmIntegralA4` with `harmComplexIntegralRe 1 2 m 4` for `0 ≤ m`. -/
theorem harmIntegralA4_eq_harmComplexIntegralRe {m : ℝ} (hm : 0 ≤ m) (z : PhaseSpace) :
    harmIntegralA4 m z = harmComplexIntegralRe 1 2 m 4 z := by
  have ha : m ^ 2 * harmFreqX m ^ 2 = m := by
    rw [harmFreqX_sq hm]; rcases hm.eq_or_lt with rfl | _ <;> [simp; field_simp]
  have hω4 : harmFreqY m 4 = 2 * harmFreqX m := by
    rw [show (4 : ℝ) = ((2 : ℕ) : ℝ) ^ 2 by norm_num, harmFreqY_nat_sq]; norm_num
  rw [harmIntegralA4_def, harmComplexIntegralRe_def, hω4]
  simp only [pow_two, pow_one, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, add_zero, sub_zero, zero_add, zero_sub]
  linear_combination posX z ^ 2 * momY z * ha - 4 * posX z * posY z * momX z * ha

/-- Fréchet derivative of `harmIntegralA4` in `innerSL` coprod form. -/
theorem hasFDerivAt_harmIntegralA4 (m : ℝ) (z : PhaseSpace) :
    HasFDerivAt (harmIntegralA4 m)
      ((innerSL ℝ (WithLp.toLp 2 ![4 * m * posY z * momX z - 2 * m * posX z * momY z,
        4 * m * posX z * momX z])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![2 * momX z * momY z + 4 * m * posX z * posY z,
          momX z ^ 2 - m * posX z ^ 2]))) z := by
  refine hasFDerivAt_of_partials ?_
  have hpx := hasFDerivAt_momX z; have hpy := hasFDerivAt_momY z
  have hx := hasFDerivAt_posX z; have hy := hasFDerivAt_posY z
  refine ((((hpx.pow 2).mul hpy).add (((hx.const_mul (4 * m)).mul hy).mul hpx)).sub
    (((hx.pow 2).const_mul m).mul hpy) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by simp [harmIntegralA4_def])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [Pi.mul_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, posXCLM_apply, posYCLM_apply, momXCLM_apply, momYCLM_apply]
  ring

/-- Global Poisson involution `{H^{(1)}_{A=4}, harmIntegralA4} = 0` identically on `PhaseSpace`
for `m ≠ 0`. -/
theorem poissonBracket_anisoPowerHamiltonian_harmIntegralA4 {m : ℝ} (hm : m ≠ 0)
    (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 1 m 4) (harmIntegralA4 m) z = 0 := by
  rw [stdSymplecticForm_poissonBracket
    (hasFDerivAt_anisoPowerHamiltonian 1 m 4 z) (hasFDerivAt_harmIntegralA4 m z)]
  simp only [Nat.cast_one, Nat.add_one_sub_one, pow_one, one_mul, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  field_simp [hm]; ring

/-- Conservation of `harmIntegralA4` along every `A = 4` harmonic trajectory (`m ≠ 0`). -/
theorem harmIntegralA4_const_of_trajectory {m : ℝ} (hm : m ≠ 0) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m 4 γ) (t : ℝ) :
    harmIntegralA4 m (γ t) = harmIntegralA4 m (γ 0) :=
  const_of_poissonBracket_zero hγ
    (fun s ↦ (hasFDerivAt_harmIntegralA4 m (γ s)).differentiableAt)
    (poissonBracket_anisoPowerHamiltonian_harmIntegralA4 hm) t

/-- Explicit functional independence witness for `(H_x^{(1)}, H_y^{(1)}, harmIntegralA4)` at
`z = (0, 1, 1, 0)` (`m ≠ 0`). -/
theorem harmIntegralA4_fderiv_linearIndependent_witness {m : ℝ} (hm : m ≠ 0) :
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) (phasePoint 0 1 1 0),
      fderiv ℝ (partialEnergyY 1 m 4) (phasePoint 0 1 1 0),
      fderiv ℝ (harmIntegralA4 m) (phasePoint 0 1 1 0)] :=
  linearIndependent_at_0110 hm (by norm_num) fun w ↦ by
    rw [(hasFDerivAt_harmIntegralA4 m (phasePoint 0 1 1 0)).fderiv, coprod_innerSL_apply]
    simp

/-- Explicit quartic global integral
`I_3 = p_x^3 p_y + 9 m x y p_x^2 - 3 m x^2 p_x p_y - 3 m^2 x^3 y` for `A = 9` (`1:3` resonance).
-/
def harmIntegralA9 (m : ℝ) (z : PhaseSpace) : ℝ :=
  momX z ^ 3 * momY z + 9 * m * posX z * posY z * momX z ^ 2 -
    3 * m * posX z ^ 2 * momX z * momY z - 3 * m ^ 2 * posX z ^ 3 * posY z

/-- Unfolding lemma for `harmIntegralA9`. -/
theorem harmIntegralA9_def (m : ℝ) (z : PhaseSpace) :
    harmIntegralA9 m z =
      momX z ^ 3 * momY z + 9 * m * posX z * posY z * momX z ^ 2 -
        3 * m * posX z ^ 2 * momX z * momY z - 3 * m ^ 2 * posX z ^ 3 * posY z := by
  rw [harmIntegralA9]

/-- Evaluation of `harmIntegralA9` on `phasePoint`. -/
@[simp]
theorem harmIntegralA9_phasePoint (m x y px py : ℝ) :
    harmIntegralA9 m (phasePoint x y px py) =
      px ^ 3 * py + 9 * m * x * y * px ^ 2 - 3 * m * x ^ 2 * px * py - 3 * m ^ 2 * x ^ 3 * y := by
  rw [harmIntegralA9_def, posX_phasePoint, posY_phasePoint, momX_phasePoint, momY_phasePoint]

/-- Identification of `harmIntegralA9` with `harmComplexIntegralRe 1 3 m 9` for `0 ≤ m`. -/
theorem harmIntegralA9_eq_harmComplexIntegralRe {m : ℝ} (hm : 0 ≤ m) (z : PhaseSpace) :
    harmIntegralA9 m z = harmComplexIntegralRe 1 3 m 9 z := by
  have ha : m ^ 2 * harmFreqX m ^ 2 = m := by
    rw [harmFreqX_sq hm]; rcases hm.eq_or_lt with rfl | _ <;> [simp; field_simp]
  have ha4 : m ^ 4 * harmFreqX m ^ 4 = m ^ 2 := by
    rw [show m ^ 4 * harmFreqX m ^ 4 = (m ^ 2 * harmFreqX m ^ 2) ^ 2 by ring, ha]
  have hω9 : harmFreqY m 9 = 3 * harmFreqX m := by
    rw [show (9 : ℝ) = ((3 : ℕ) : ℝ) ^ 2 by norm_num, harmFreqY_nat_sq]; norm_num
  rw [harmIntegralA9_def, harmComplexIntegralRe_def, hω9]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, add_zero, sub_zero, zero_add, zero_sub]
  linear_combination 3 * posX z ^ 2 * momX z * momY z * ha -
    9 * posX z * posY z * momX z ^ 2 * ha + 3 * posX z ^ 3 * posY z * ha4

/-- Fréchet derivative of `harmIntegralA9` in `innerSL` coprod form. -/
theorem hasFDerivAt_harmIntegralA9 (m : ℝ) (z : PhaseSpace) :
    HasFDerivAt (harmIntegralA9 m)
      ((innerSL ℝ (WithLp.toLp 2 ![
        9 * m * posY z * momX z ^ 2 - 6 * m * posX z * momX z * momY z -
          9 * m ^ 2 * posX z ^ 2 * posY z,
        9 * m * posX z * momX z ^ 2 - 3 * m ^ 2 * posX z ^ 3])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![
          3 * momX z ^ 2 * momY z + 18 * m * posX z * posY z * momX z -
            3 * m * posX z ^ 2 * momY z,
          momX z ^ 3 - 3 * m * posX z ^ 2 * momX z]))) z := by
  refine hasFDerivAt_of_partials ?_
  have hpx := hasFDerivAt_momX z; have hpy := hasFDerivAt_momY z
  have hx := hasFDerivAt_posX z; have hy := hasFDerivAt_posY z
  refine (((((hpx.pow 3).mul hpy).add (((hx.const_mul (9 * m)).mul hy).mul (hpx.pow 2))).sub
    ((((hx.pow 2).const_mul (3 * m)).mul hpx).mul hpy)).sub
    (((hx.pow 3).const_mul (3 * m ^ 2)).mul hy) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [harmIntegralA9_def])).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [Pi.mul_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, posXCLM_apply, posYCLM_apply, momXCLM_apply, momYCLM_apply]
  ring

/-- Global Poisson involution `{H^{(1)}_{A=9}, harmIntegralA9} = 0` identically on `PhaseSpace`
for `m ≠ 0`. -/
theorem poissonBracket_anisoPowerHamiltonian_harmIntegralA9 {m : ℝ} (hm : m ≠ 0)
    (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 1 m 9) (harmIntegralA9 m) z = 0 := by
  rw [stdSymplecticForm_poissonBracket
    (hasFDerivAt_anisoPowerHamiltonian 1 m 9 z) (hasFDerivAt_harmIntegralA9 m z)]
  simp only [Nat.cast_one, Nat.add_one_sub_one, pow_one, one_mul, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  field_simp [hm]; ring

/-- Conservation of `harmIntegralA9` along every `A = 9` harmonic trajectory (`m ≠ 0`). -/
theorem harmIntegralA9_const_of_trajectory {m : ℝ} (hm : m ≠ 0) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 1 m 9 γ) (t : ℝ) :
    harmIntegralA9 m (γ t) = harmIntegralA9 m (γ 0) :=
  const_of_poissonBracket_zero hγ
    (fun s ↦ (hasFDerivAt_harmIntegralA9 m (γ s)).differentiableAt)
    (poissonBracket_anisoPowerHamiltonian_harmIntegralA9 hm) t

/-- Explicit functional independence witness for `(H_x^{(1)}, H_y^{(1)}, harmIntegralA9)` at
`z = (0, 1, 1, 0)` (`m ≠ 0`). -/
theorem harmIntegralA9_fderiv_linearIndependent_witness {m : ℝ} (hm : m ≠ 0) :
    LinearIndependent ℝ ![
      fderiv ℝ (partialEnergyX 1 m) (phasePoint 0 1 1 0),
      fderiv ℝ (partialEnergyY 1 m 9) (phasePoint 0 1 1 0),
      fderiv ℝ (harmIntegralA9 m) (phasePoint 0 1 1 0)] :=
  linearIndependent_at_0110 hm (by norm_num) fun w ↦ by
    rw [(hasFDerivAt_harmIntegralA9 m (phasePoint 0 1 1 0)).fderiv, coprod_innerSL_apply]
    simp

end Papers.arxiv_2606_25145
