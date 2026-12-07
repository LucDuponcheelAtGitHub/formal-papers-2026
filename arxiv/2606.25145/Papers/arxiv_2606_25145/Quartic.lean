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

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Multiplication
public import Papers.arxiv_2606_25145.ActionAngle
public import Papers.arxiv_2606_25145.Defs
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Case N = 2: 2D Quartic Anisotropic Anharmonic Oscillator

Formalization of Section 3 (`N = 2`, 2D quartic anisotropic anharmonic oscillator) of
`arXiv:2606.25145v2` under standard Lean axioms.

## Main declarations

- Equations of motion & turning points: `anisoPowerHamiltonian_two_eq`,
  `isHamiltonianTrajectory_two_iff`, `secondDeriv_posX_quartic`, `secondDeriv_posY_quartic`,
  `deriv_posX_sq_quartic`, `deriv_posY_sq_quartic`, `turningPointX_two_eq`,
  `turningPointY_two_eq`.
- Jacobi elliptic solutions & frequencies: `hasDerivAt_deriv_jacobiCn_lemniscatic`,
  `quarticAlphaX`, `quarticAlphaY`, `quarticCnTrajectory`, `exists_quartic_jacobiCn_trajectory`,
  `quarticFreqConst`, `angularFreqX_two_eq`, `angularFreqY_two_eq`,
  `angularFreqX_div_angularFreqY_two`.
- Particular integral `J^{(p,q)}`: `quartic_angularFreq_ratio_eq_iff`,
  `poissonBracket_quartic_resonantPhaseCos`, `poissonBracket_quartic_resonantPhaseSin`,
  `poissonBracket_quartic_resonantPhase_eq_zero_iff`,
  `quartic_resonantPhase_const_of_trajectory_of_resonant`, non-globality witnesses.
- Resonant `1 : n` (`E_x = E_y = 1`, `A = n^4`, `Δ = 0`) curves & `I^{(0)}_{1:n}`:
  `quarticResonantTrajectoryCond`, `quarticResonantOrbitPoly`, `quarticOrbitPoly1`,
  `quarticOrbitPoly16`, `quarticOrbitPoly81`, `quarticParticular12`, `quarticParticular13`,
  `quarticParticularGeneral`.

## Source correspondence & errata

From `arXiv:2606.25145v2` (`main.tex`, Section 3):
`\label{eq:Hquartic}`–`\label{eq:turningpoints}` (EOM & turning points),
`\label{eq:x_quartic_sol}`–`\label{eq:nonlinear_ratio}` (elliptic solutions),
`\label{subsec:particular}`–`\label{eq:resonance_condition_quartic}` (`J^{(p,q)}`), and
`\label{eq:A_n4}`–`\label{eq:I13_particular}` (resonant orbits and `I^{(0)}_{1:n}`).
Source discrepancies: None for Section 3.
-/

public section

namespace Papers.arxiv_2606_25145

open Real Filter

/-! ### 1. Quartic Equations of Motion and Turning Points -/

/-- Explicit quartic Hamiltonian `H^{(2)} = (p_x^2 + p_y^2)/(2m) + (x^4 + A y^4)/2`. -/
theorem anisoPowerHamiltonian_two_eq (m A : ℝ) (z : PhaseSpace) :
    anisoPowerHamiltonian 2 m A z =
      (momX z ^ 2 + momY z ^ 2) / (2 * m) + (posX z ^ 4 + A * posY z ^ 4) / 2 := by
  rw [anisoPowerHamiltonian_def]

/-- Explicit quartic `x`-partial energy `H_x^{(2)} = p_x^2/(2m) + x^4/2`. -/
theorem partialEnergyX_two_eq (m : ℝ) (z : PhaseSpace) :
    partialEnergyX 2 m z = momX z ^ 2 / (2 * m) + posX z ^ 4 / 2 := by rw [partialEnergyX_def]

/-- Explicit quartic `y`-partial energy `H_y^{(2)} = p_y^2/(2m) + A y^4/2`. -/
theorem partialEnergyY_two_eq (m A : ℝ) (z : PhaseSpace) :
    partialEnergyY 2 m A z = momY z ^ 2 / (2 * m) + A * posY z ^ 4 / 2 := by
  rw [partialEnergyY_def]

/-- Hamilton's equations for the quartic oscillator `N = 2`:
`x' = p_x / m`, `y' = p_y / m`, `p_x' = -2 x^3`, `p_y' = -2 A y^3`. -/
theorem isHamiltonianTrajectory_two_iff {m A : ℝ} {γ : ℝ → PhaseSpace} :
    IsHamiltonianTrajectory 2 m A γ ↔
      (∀ t : ℝ, HasDerivAt (posX ∘ γ) (momX (γ t) / m) t) ∧
      (∀ t : ℝ, HasDerivAt (posY ∘ γ) (momY (γ t) / m) t) ∧
      (∀ t : ℝ, HasDerivAt (momX ∘ γ) (-2 * posX (γ t) ^ 3) t) ∧
      (∀ t : ℝ, HasDerivAt (momY ∘ γ) (-2 * A * posY (γ t) ^ 3) t) := by
  rw [isHamiltonianTrajectory_iff]; simp only [Nat.cast_ofNat, show 2 * 2 - 1 = 3 from rfl]
  constructor <;> rintro ⟨hx, hy, hpx, hpy⟩ <;>
    exact ⟨hx, hy, fun t ↦ (hpx t).congr_deriv (by ring), fun t ↦ (hpy t).congr_deriv (by ring)⟩

/-- Second-order quartic `x`-ODE: `HasDerivAt (deriv (posX ∘ γ)) (-(2 / m) * x^3) t`. -/
theorem secondDeriv_posX_quartic {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m A γ) (t : ℝ) :
    HasDerivAt (deriv (posX ∘ γ)) (-(2 / m) * posX (γ t) ^ 3) t := by
  simpa using secondDeriv_posX_of_trajectory (N := 2) hγ t

/-- Second-order quartic `y`-ODE: `HasDerivAt (deriv (posY ∘ γ)) (-(2 * A / m) * y^3) t`. -/
theorem secondDeriv_posY_quartic {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m A γ) (t : ℝ) :
    HasDerivAt (deriv (posY ∘ γ)) (-(2 * A / m) * posY (γ t) ^ 3) t :=
  (secondDeriv_posY_of_trajectory (N := 2) hγ t).congr_deriv (by
    simp only [Nat.cast_ofNat, show 2 * 2 - 1 = 3 from rfl]; ring)

/-- Second-order quartic `x`-ODE in standard form `x'' + (2/m) x^3 = 0`. -/
theorem secondDeriv_posX_quartic_eq_zero {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m A γ) (t : ℝ) :
    deriv (deriv (posX ∘ γ)) t + 2 / m * posX (γ t) ^ 3 = 0 := by
  rw [(secondDeriv_posX_quartic hγ t).deriv]; ring

/-- Second-order quartic `y`-ODE in standard form `y'' + (2A/m) y^3 = 0`. -/
theorem secondDeriv_posY_quartic_eq_zero {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m A γ) (t : ℝ) :
    deriv (deriv (posY ∘ γ)) t + 2 * A / m * posY (γ t) ^ 3 = 0 := by
  rw [(secondDeriv_posY_quartic hγ t).deriv]; ring

/-- First-order quartic `x`-energy relation `(x')^2 = (2 E_x - x^4) / m`. -/
theorem deriv_posX_sq_quartic {m A : ℝ} (hm : m ≠ 0) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m A γ) (t : ℝ) :
    deriv (posX ∘ γ) t ^ 2 = (2 * partialEnergyX 2 m (γ 0) - posX (γ t) ^ 4) / m := by
  simpa using deriv_posX_sq_of_trajectory (N := 2) hm hγ t

/-- First-order quartic `y`-energy relation `(y')^2 = (2 E_y - A y^4) / m`. -/
theorem deriv_posY_sq_quartic {m A : ℝ} (hm : m ≠ 0) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m A γ) (t : ℝ) :
    deriv (posY ∘ γ) t ^ 2 = (2 * partialEnergyY 2 m A (γ 0) - A * posY (γ t) ^ 4) / m := by
  simpa using deriv_posY_sq_of_trajectory (N := 2) hm hγ t

/-- Explicit quartic `x`-turning point `x_{\max} = (2 E_x)^{1/4}`. -/
theorem turningPointX_two_eq (Ex : ℝ) : turningPointX 2 Ex = (2 * Ex) ^ (1 / 4 : ℝ) := by
  rw [turningPointX_def]; norm_num

/-- Explicit quartic `y`-turning point `y_{\max} = (2 E_y / A)^{1/4}`. -/
theorem turningPointY_two_eq (A Ey : ℝ) : turningPointY 2 A Ey = (2 * Ey / A) ^ (1 / 4 : ℝ) := by
  rw [turningPointY_def]; norm_num

/-- Quartic `x`-turning-point bound `|x(t)| ≤ (2 E_x)^{1/4}`. -/
theorem abs_posX_le_turningPoint_quartic {m A : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m A γ) (t : ℝ) :
    |posX (γ t)| ≤ turningPointX 2 (partialEnergyX 2 m (γ 0)) :=
  turningPointX_def 2 (partialEnergyX 2 m (γ 0)) ▸
    abs_posX_le_turningPoint (N := 2) (by decide) hm hγ t

/-- Quartic `y`-turning-point bound `|y(t)| ≤ (2 E_y / A)^{1/4}`. -/
theorem abs_posY_le_turningPoint_quartic {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 2 m A γ) (t : ℝ) :
    |posY (γ t)| ≤ turningPointY 2 A (partialEnergyY 2 m A (γ 0)) :=
  turningPointY_def 2 A (partialEnergyY 2 m A (γ 0)) ▸
    abs_posY_le_turningPoint (N := 2) (by decide) hm hA hγ t

/-! ### 2. Exact Jacobi Elliptic Solutions and Nonlinear Frequency Scaling -/

private lemma one_div_sqrt_two_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, sq_sqrt zero_le_two]

private lemma one_div_sqrt_two_sq_lt_one : (1 / √2 : ℝ) ^ 2 < 1 := by
  rw [one_div_sqrt_two_sq]; norm_num

private lemma hasDerivAt_jacobiSn_mul_jacobiDn_of_sq_eq_half {k : ℝ} (hk : k ^ 2 = 1 / 2)
    (u : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.Real.jacobiSn k s * TauCeti.Real.jacobiDn k s)
      (TauCeti.Real.jacobiCn k u ^ 3) u := by
  have hk_lt : k ^ 2 < 1 := by linarith
  refine ((TauCeti.Real.hasDerivAt_jacobiSn hk_lt u).mul
    (TauCeti.Real.hasDerivAt_jacobiDn hk_lt u)).congr_deriv ?_
  have hdn2 := TauCeti.Real.jacobiDn_sq hk_lt.le u
  have hsn2 := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k u
  have hcn2 : TauCeti.Real.jacobiDn k u ^ 2 - k ^ 2 * TauCeti.Real.jacobiSn k u ^ 2 =
      TauCeti.Real.jacobiCn k u ^ 2 := by rw [hdn2, hk]; linarith
  linear_combination TauCeti.Real.jacobiCn k u * hcn2

/-- Second-order elliptic ODE `d^2/du^2 cn(u, k) = -cn(u, k)^3` whenever `k^2 = 1 / 2`. -/
theorem secondDeriv_jacobiCn_of_sq_eq_half {k : ℝ} (hk : k ^ 2 = 1 / 2) (u : ℝ) :
    HasDerivAt (deriv (TauCeti.Real.jacobiCn k)) (-TauCeti.Real.jacobiCn k u ^ 3) u := by
  have hk_lt : k ^ 2 < 1 := by linarith
  have hderiv : deriv (TauCeti.Real.jacobiCn k) =
      fun s ↦ -(TauCeti.Real.jacobiSn k s * TauCeti.Real.jacobiDn k s) :=
    funext fun s ↦ by rw [(TauCeti.Real.hasDerivAt_jacobiCn hk_lt s).deriv]; ring
  rw [hderiv]; exact (hasDerivAt_jacobiSn_mul_jacobiDn_of_sq_eq_half hk u).neg

/-- Lemniscatic second-order ODE `d^2/du^2 cn(u, 1/√2) = -cn(u, 1/√2)^3`. -/
theorem hasDerivAt_deriv_jacobiCn_lemniscatic (u : ℝ) :
    HasDerivAt (deriv (TauCeti.Real.jacobiCn (1 / √2)))
      (-TauCeti.Real.jacobiCn (1 / √2) u ^ 3) u :=
  secondDeriv_jacobiCn_of_sq_eq_half one_div_sqrt_two_sq u

/-- Elliptic argument rate `α_x = 2^{3/4} E_x^{1/4} / √m` inside `cn(α_x t + φ_x, 1/√2)`. -/
noncomputable def quarticAlphaX (m Ex : ℝ) : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ) * Ex ^ (1 / 4 : ℝ) / √m

/-- Unfolding lemma for `quarticAlphaX`. -/
theorem quarticAlphaX_def (m Ex : ℝ) :
    quarticAlphaX m Ex = (2 : ℝ) ^ (3 / 4 : ℝ) * Ex ^ (1 / 4 : ℝ) / √m := by rw [quarticAlphaX]

/-- Positivity of `quarticAlphaX` for `m > 0` and `E_x > 0`. -/
theorem quarticAlphaX_pos {m Ex : ℝ} (hm : 0 < m) (hEx : 0 < Ex) : 0 < quarticAlphaX m Ex :=
  quarticAlphaX_def m Ex ▸
    div_pos (mul_pos (rpow_pos_of_pos two_pos _) (rpow_pos_of_pos hEx _)) (sqrt_pos.mpr hm)

private lemma sqrt_two_mul_two_rpow_quarter :
    √2 * (2 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← rpow_add two_pos]; congr 1; norm_num

/-- Relation `quarticAlphaX m Ex = √2 * angularSpeedX 2 m Ex` for `E_x ≥ 0`. -/
theorem quarticAlphaX_eq_sqrt_two_mul_angularSpeedX (m : ℝ) {Ex : ℝ} (hEx : 0 ≤ Ex) :
    quarticAlphaX m Ex = √2 * angularSpeedX 2 m Ex := by
  rw [quarticAlphaX_def, angularSpeedX_def,
    show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = (1 / 4 : ℝ) by norm_num,
    mul_rpow zero_le_two hEx, mul_div_assoc', ← mul_assoc, sqrt_two_mul_two_rpow_quarter]

/-- Relation `quarticAlphaX m Ex = √(2 / m) * turningPointX 2 Ex` for `E_x ≥ 0`. -/
theorem quarticAlphaX_eq_sqrt_mul_turningPointX {m Ex : ℝ} (hEx : 0 ≤ Ex) :
    quarticAlphaX m Ex = √(2 / m) * turningPointX 2 Ex := by
  rw [quarticAlphaX_def, turningPointX_two_eq, sqrt_div zero_le_two,
    mul_rpow zero_le_two hEx, div_mul_eq_mul_div, ← mul_assoc, sqrt_two_mul_two_rpow_quarter]

/-- Elliptic argument rate `α_y = 2^{3/4} (A E_y)^{1/4} / √m` inside `cn(α_y t + φ_y, 1/√2)`. -/
noncomputable def quarticAlphaY (m A Ey : ℝ) : ℝ :=
  (2 : ℝ) ^ (3 / 4 : ℝ) * (A * Ey) ^ (1 / 4 : ℝ) / √m

/-- Unfolding lemma for `quarticAlphaY`. -/
theorem quarticAlphaY_def (m A Ey : ℝ) :
    quarticAlphaY m A Ey = (2 : ℝ) ^ (3 / 4 : ℝ) * (A * Ey) ^ (1 / 4 : ℝ) / √m := by
  rw [quarticAlphaY]

/-- Positivity of `quarticAlphaY` for `m > 0`, `A > 0`, and `E_y > 0`. -/
theorem quarticAlphaY_pos {m A Ey : ℝ} (hm : 0 < m) (hA : 0 < A) (hEy : 0 < Ey) :
    0 < quarticAlphaY m A Ey :=
  quarticAlphaY_def m A Ey ▸ div_pos (mul_pos (rpow_pos_of_pos two_pos _)
    (rpow_pos_of_pos (mul_pos hA hEy) _)) (sqrt_pos.mpr hm)

/-- Relation `quarticAlphaY m A Ey = √2 * angularSpeedY 2 m A Ey` for `A ≥ 0`, `E_y ≥ 0`. -/
theorem quarticAlphaY_eq_sqrt_two_mul_angularSpeedY (m : ℝ) {A Ey : ℝ}
    (hA : 0 ≤ A) (hEy : 0 ≤ Ey) :
    quarticAlphaY m A Ey = √2 * angularSpeedY 2 m A Ey := by
  rw [quarticAlphaY_def, angularSpeedY_def,
    show (1 / (2 * ((2 : ℕ) : ℝ))) = (1 / 4 : ℝ) by norm_num,
    show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = (1 / 4 : ℝ) by norm_num,
    mul_rpow hA hEy, mul_rpow zero_le_two hEy, ← sqrt_two_mul_two_rpow_quarter]; ring

/-- Relation `quarticAlphaY m A Ey = √(2 * A / m) * turningPointY 2 A Ey` for `A > 0`,
`E_y ≥ 0`. -/
theorem quarticAlphaY_eq_sqrt_mul_turningPointY {m A Ey : ℝ} (hA : 0 < A) (hEy : 0 ≤ Ey) :
    quarticAlphaY m A Ey = √(2 * A / m) * turningPointY 2 A Ey := by
  have hAs : √A = A ^ (1 / 4 : ℝ) * A ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hA]; congr 1; norm_num
  rw [quarticAlphaY_def, turningPointY_two_eq, sqrt_div (by positivity), sqrt_mul zero_le_two,
    div_rpow (by positivity) hA.le, mul_rpow zero_le_two hEy, mul_rpow hA.le hEy,
    ← sqrt_two_mul_two_rpow_quarter, hAs]
  field_simp [(rpow_pos_of_pos hA _).ne']

/-- Exact global `jacobiCn(·, 1/√2)` solution representation for any quartic trajectory with
positive partial energies `E_x > 0` and `E_y > 0`. -/
theorem exists_quartic_jacobiCn_trajectory {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory 2 m A γ)
    (hEx : 0 < partialEnergyX 2 m (γ 0)) (hEy : 0 < partialEnergyY 2 m A (γ 0)) :
    ∃ φx φy : ℝ, ∀ t : ℝ,
      posX (γ t) = turningPointX 2 (partialEnergyX 2 m (γ 0)) *
        TauCeti.Real.jacobiCn (1 / √2) (quarticAlphaX m (partialEnergyX 2 m (γ 0)) * t + φx) ∧
      posY (γ t) = turningPointY 2 A (partialEnergyY 2 m A (γ 0)) *
        TauCeti.Real.jacobiCn (1 / √2)
          (quarticAlphaY m A (partialEnergyY 2 m A (γ 0)) * t + φy) := by
  obtain ⟨ux, uy, hu⟩ := exists_powerCos_trajectory (N := 2) (by decide) hm hA hγ hEx hEy
  refine ⟨√2 * ux, √2 * uy, fun t ↦ ?_⟩
  obtain ⟨hx, hy, _, _⟩ := hu t
  rw [powerCos_two_eq_jacobiCn, mul_add, ← mul_assoc,
    ← quarticAlphaX_eq_sqrt_two_mul_angularSpeedX m hEx.le] at hx
  rw [powerCos_two_eq_jacobiCn, mul_add, ← mul_assoc,
    ← quarticAlphaY_eq_sqrt_two_mul_angularSpeedY m hA.le hEy.le] at hy
  exact ⟨hx, hy⟩

/-- Explicit global `jacobiCn(·, 1/√2)` trajectory in `PhaseSpace` with energies `(Ex, Ey)` and
phases `(φx, φy)`. -/
noncomputable def quarticCnTrajectory (m A Ex Ey φx φy t : ℝ) : PhaseSpace :=
  let ux := quarticAlphaX m Ex * t + φx
  let uy := quarticAlphaY m A Ey * t + φy
  phasePoint (turningPointX 2 Ex * TauCeti.Real.jacobiCn (1 / √2) ux)
    (turningPointY 2 A Ey * TauCeti.Real.jacobiCn (1 / √2) uy)
    (-(m * turningPointX 2 Ex * quarticAlphaX m Ex *
      TauCeti.Real.jacobiSn (1 / √2) ux * TauCeti.Real.jacobiDn (1 / √2) ux))
    (-(m * turningPointY 2 A Ey * quarticAlphaY m A Ey *
      TauCeti.Real.jacobiSn (1 / √2) uy * TauCeti.Real.jacobiDn (1 / √2) uy))

/-- Unfolding lemma for `quarticCnTrajectory`. -/
theorem quarticCnTrajectory_def (m A Ex Ey φx φy t : ℝ) :
    quarticCnTrajectory m A Ex Ey φx φy t = phasePoint
      (turningPointX 2 Ex * TauCeti.Real.jacobiCn (1 / √2) (quarticAlphaX m Ex * t + φx))
      (turningPointY 2 A Ey * TauCeti.Real.jacobiCn (1 / √2) (quarticAlphaY m A Ey * t + φy))
      (-(m * turningPointX 2 Ex * quarticAlphaX m Ex *
        TauCeti.Real.jacobiSn (1 / √2) (quarticAlphaX m Ex * t + φx) *
        TauCeti.Real.jacobiDn (1 / √2) (quarticAlphaX m Ex * t + φx)))
      (-(m * turningPointY 2 A Ey * quarticAlphaY m A Ey *
        TauCeti.Real.jacobiSn (1 / √2) (quarticAlphaY m A Ey * t + φy) *
        TauCeti.Real.jacobiDn (1 / √2) (quarticAlphaY m A Ey * t + φy))) := by
  rw [quarticCnTrajectory]

@[simp]
theorem posX_quarticCnTrajectory (m A Ex Ey φx φy t : ℝ) :
    posX (quarticCnTrajectory m A Ex Ey φx φy t) =
      turningPointX 2 Ex * TauCeti.Real.jacobiCn (1 / √2) (quarticAlphaX m Ex * t + φx) := by
  rw [quarticCnTrajectory_def, posX_phasePoint]

@[simp]
theorem posY_quarticCnTrajectory (m A Ex Ey φx φy t : ℝ) :
    posY (quarticCnTrajectory m A Ex Ey φx φy t) =
      turningPointY 2 A Ey * TauCeti.Real.jacobiCn (1 / √2) (quarticAlphaY m A Ey * t + φy) := by
  rw [quarticCnTrajectory_def, posY_phasePoint]

@[simp]
theorem momX_quarticCnTrajectory (m A Ex Ey φx φy t : ℝ) :
    momX (quarticCnTrajectory m A Ex Ey φx φy t) =
      -(m * turningPointX 2 Ex * quarticAlphaX m Ex *
        TauCeti.Real.jacobiSn (1 / √2) (quarticAlphaX m Ex * t + φx) *
        TauCeti.Real.jacobiDn (1 / √2) (quarticAlphaX m Ex * t + φx)) := by
  rw [quarticCnTrajectory_def, momX_phasePoint]

@[simp]
theorem momY_quarticCnTrajectory (m A Ex Ey φx φy t : ℝ) :
    momY (quarticCnTrajectory m A Ex Ey φx φy t) =
      -(m * turningPointY 2 A Ey * quarticAlphaY m A Ey *
        TauCeti.Real.jacobiSn (1 / √2) (quarticAlphaY m A Ey * t + φy) *
        TauCeti.Real.jacobiDn (1 / √2) (quarticAlphaY m A Ey * t + φy)) := by
  rw [quarticCnTrajectory_def, momY_phasePoint]

private lemma quartic_scale_sq_x {m Ex : ℝ} (hm : 0 < m) (hEx : 0 ≤ Ex) :
    m * turningPointX 2 Ex * quarticAlphaX m Ex ^ 2 = 2 * turningPointX 2 Ex ^ 3 := by
  rw [quarticAlphaX_eq_sqrt_mul_turningPointX hEx, mul_pow,
    sq_sqrt (div_nonneg zero_le_two hm.le), pow_succ _ 2]; field_simp [hm.ne']

private lemma quartic_scale_sq_y {m A Ey : ℝ} (hm : 0 < m) (hA : 0 < A) (hEy : 0 ≤ Ey) :
    m * turningPointY 2 A Ey * quarticAlphaY m A Ey ^ 2 = 2 * A * turningPointY 2 A Ey ^ 3 := by
  rw [quarticAlphaY_eq_sqrt_mul_turningPointY hA hEy, mul_pow,
    sq_sqrt (div_nonneg (mul_nonneg zero_le_two hA.le) hm.le), pow_succ _ 2]; field_simp [hm.ne']

private lemma jacobi_quartic_energy_identity (u : ℝ) :
    TauCeti.Real.jacobiSn (1 / √2) u ^ 2 * TauCeti.Real.jacobiDn (1 / √2) u ^ 2 +
      TauCeti.Real.jacobiCn (1 / √2) u ^ 4 / 2 = 1 / 2 := by
  have hdn2 := TauCeti.Real.jacobiDn_sq one_div_sqrt_two_sq_lt_one.le u
  have hsn2 := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq (1 / √2) u
  have hcn2 :
      TauCeti.Real.jacobiCn (1 / √2) u ^ 2 = 1 - TauCeti.Real.jacobiSn (1 / √2) u ^ 2 := by
    linarith
  rw [hdn2, one_div_sqrt_two_sq, show TauCeti.Real.jacobiCn (1 / √2) u ^ 4 =
    (TauCeti.Real.jacobiCn (1 / √2) u ^ 2) ^ 2 by ring, hcn2]; ring

/-- `quarticCnTrajectory` satisfies Hamilton's equations for `H^{(2)}` whenever `m > 0`, `A > 0`,
`E_x ≥ 0`, `E_y ≥ 0`. -/
theorem isHamiltonianTrajectory_quarticCnTrajectory {m A Ex Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEx : 0 ≤ Ex) (hEy : 0 ≤ Ey) (φx φy : ℝ) :
    IsHamiltonianTrajectory 2 m A (quarticCnTrajectory m A Ex Ey φx φy) := by
  rw [isHamiltonianTrajectory_two_iff]
  have hlin : ∀ a b t, HasDerivAt (fun s : ℝ ↦ a * s + b) a t := fun a b t ↦ by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul a).add_const b
  have hcn : ∀ c α φ t, HasDerivAt (fun s ↦ c * TauCeti.Real.jacobiCn (1 / √2) (α * s + φ))
      (-(c * α * TauCeti.Real.jacobiSn (1 / √2) (α * t + φ) *
        TauCeti.Real.jacobiDn (1 / √2) (α * t + φ))) t := fun c α φ t ↦
    (((TauCeti.Real.hasDerivAt_jacobiCn one_div_sqrt_two_sq_lt_one _).comp t
      (hlin α φ t)).const_mul c).congr_deriv (by ring)
  have hsndn : ∀ c α φ t, HasDerivAt
      (fun s ↦ -(c * TauCeti.Real.jacobiSn (1 / √2) (α * s + φ) *
        TauCeti.Real.jacobiDn (1 / √2) (α * s + φ)))
      (-(c * α * TauCeti.Real.jacobiCn (1 / √2) (α * t + φ) ^ 3)) t := fun c α φ t ↦
    ((((hasDerivAt_jacobiSn_mul_jacobiDn_of_sq_eq_half one_div_sqrt_two_sq _).comp t
      (hlin α φ t)).const_mul (-c)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)).congr_deriv (by ring)
  refine ⟨fun t ↦ ((hcn (turningPointX 2 Ex) (quarticAlphaX m Ex) φx t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [posX_quarticCnTrajectory])).congr_deriv ?_,
    fun t ↦ ((hcn (turningPointY 2 A Ey) (quarticAlphaY m A Ey) φy t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [posY_quarticCnTrajectory])).congr_deriv ?_,
    fun t ↦ ((hsndn (m * turningPointX 2 Ex * quarticAlphaX m Ex)
        (quarticAlphaX m Ex) φx t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [momX_quarticCnTrajectory])).congr_deriv ?_,
    fun t ↦ ((hsndn (m * turningPointY 2 A Ey * quarticAlphaY m A Ey)
        (quarticAlphaY m A Ey) φy t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [momY_quarticCnTrajectory])).congr_deriv ?_⟩
  · simp only [momX_quarticCnTrajectory]; field_simp [hm.ne']
  · simp only [momY_quarticCnTrajectory]; field_simp [hm.ne']
  · simp only [posX_quarticCnTrajectory, mul_pow]
    linear_combination -(TauCeti.Real.jacobiCn (1 / √2) (quarticAlphaX m Ex * t + φx) ^ 3) *
      quartic_scale_sq_x hm hEx
  · simp only [posY_quarticCnTrajectory, mul_pow]
    linear_combination -(TauCeti.Real.jacobiCn (1 / √2) (quarticAlphaY m A Ey * t + φy) ^ 3) *
      quartic_scale_sq_y hm hA hEy

private lemma quartic_energy_cn_identity {m C R α : ℝ} (hm : m ≠ 0) (u : ℝ)
    (hs : m * R * α ^ 2 = 2 * C * R ^ 3) :
    (-(m * R * α * TauCeti.Real.jacobiSn (1 / √2) u *
        TauCeti.Real.jacobiDn (1 / √2) u)) ^ 2 / (2 * m) +
      C * (R * TauCeti.Real.jacobiCn (1 / √2) u) ^ 4 / 2 = C * R ^ 4 / 2 := by
  have he := congrArg (C * R ^ 4 * ·) (jacobi_quartic_energy_identity u)
  rw [show (-(m * R * α * TauCeti.Real.jacobiSn (1 / √2) u *
      TauCeti.Real.jacobiDn (1 / √2) u)) ^ 2 / (2 * m) = (m * R * α ^ 2) *
      (R * TauCeti.Real.jacobiSn (1 / √2) u ^ 2 *
        TauCeti.Real.jacobiDn (1 / √2) u ^ 2 / 2) by field_simp [hm], hs]
  linear_combination he

/-- Partial `x`-energy along `quarticCnTrajectory` equals `Ex`. -/
theorem partialEnergyX_quarticCnTrajectory {m A Ex Ey : ℝ}
    (hm : 0 < m) (hEx : 0 ≤ Ex) (φx φy t : ℝ) :
    partialEnergyX 2 m (quarticCnTrajectory m A Ex Ey φx φy t) = Ex := by
  have h := quartic_energy_cn_identity (C := 1) hm.ne' (quarticAlphaX m Ex * t + φx)
    (by simpa using quartic_scale_sq_x hm hEx)
  simp only [one_mul] at h
  rw [partialEnergyX_two_eq, posX_quarticCnTrajectory, momX_quarticCnTrajectory, h,
    turningPointX_pow (N := 2) (by decide) hEx]; ring

/-- Partial `y`-energy along `quarticCnTrajectory` equals `Ey`. -/
theorem partialEnergyY_quarticCnTrajectory {m A Ex Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEy : 0 ≤ Ey) (φx φy t : ℝ) :
    partialEnergyY 2 m A (quarticCnTrajectory m A Ex Ey φx φy t) = Ey := by
  rw [partialEnergyY_two_eq, posY_quarticCnTrajectory, momY_quarticCnTrajectory,
    quartic_energy_cn_identity hm.ne' (quarticAlphaY m A Ey * t + φy)
      (quartic_scale_sq_y hm hA hEy),
    turningPointY_pow (N := 2) (by decide) hA hEy]
  field_simp [hA.ne']

/-- Dimensionless quartic frequency scaling constant `C = π 2^{-1/4} / K(1/√2)`. -/
noncomputable def quarticFreqConst : ℝ :=
  π * (2 : ℝ) ^ (-1 / 4 : ℝ) / TauCeti.Real.legendreK (1 / √2)

/-- Unfolding lemma for `quarticFreqConst`. -/
theorem quarticFreqConst_def :
    quarticFreqConst = π * (2 : ℝ) ^ (-1 / 4 : ℝ) / TauCeti.Real.legendreK (1 / √2) := by
  rw [quarticFreqConst]

/-- Positivity of `quarticFreqConst`. -/
theorem quarticFreqConst_pos : 0 < quarticFreqConst :=
  quarticFreqConst_def ▸ div_pos (mul_pos pi_pos (rpow_pos_of_pos two_pos _))
    (TauCeti.Real.legendreK_pos one_div_sqrt_two_sq_lt_one)

/-- Quarter period `K_2 = K(1/√2) / √2`. -/
theorem powerCosQuarterPeriod_two_eq_legendreK :
    Real.powerCosQuarterPeriod 2 = TauCeti.Real.legendreK (1 / √2) / √2 := by
  rw [Real.powerCosQuarterPeriod_two, TauCeti.Real.lemniscateConstant_eq_sqrt_two_mul_legendreK]
  field_simp [(sqrt_pos.mpr two_pos).ne']; rw [sq_sqrt zero_le_two]; ring

/-- Equality of the `N = 2` general scaling constant `freqScaleConst 2` and `quarticFreqConst`. -/
theorem freqScaleConst_two_eq : freqScaleConst 2 = quarticFreqConst := by
  rw [freqScaleConst_def, powerCosQuarterPeriod_two_eq_legendreK, quarticFreqConst_def,
    div_div_eq_mul_div, mul_assoc, show (2 : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) /
      (2 * ((2 : ℕ) : ℝ)) - 1) * √2 = (2 : ℝ) ^ (-1 / 4 : ℝ) by
      rw [Real.sqrt_eq_rpow, ← rpow_add two_pos]; congr 1; norm_num]

private lemma two_rpow_neg_quarter_eq :
    (2 : ℝ) ^ (-1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) / 2 := by
  rw [eq_div_iff two_ne_zero, show (2 : ℝ) ^ (-1 / 4 : ℝ) * 2 =
    (2 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (1 : ℝ) by norm_num, ← rpow_add two_pos]; norm_num

/-- Physical quartic `x`-angular frequency `Ω_x = (π / (2 K(1/√2))) α_x`. -/
theorem angularFreqX_two_eq_mul_alphaX (m Ex : ℝ) :
    angularFreqX 2 m Ex = (π / (2 * TauCeti.Real.legendreK (1 / √2))) * quarticAlphaX m Ex := by
  rw [angularFreqX_def, freqScaleConst_two_eq, quarticFreqConst_def, quarticAlphaX_def,
    two_rpow_neg_quarter_eq,
    show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = (1 / 4 : ℝ) by norm_num]
  field_simp [(TauCeti.Real.legendreK_pos one_div_sqrt_two_sq_lt_one).ne']

/-- Physical quartic `x`-angular frequency `Ω_x = C E_x^{1/4} / √m`. -/
theorem angularFreqX_two_eq (m Ex : ℝ) :
    angularFreqX 2 m Ex = quarticFreqConst * Ex ^ (1 / 4 : ℝ) / √m := by
  rw [angularFreqX_def, freqScaleConst_two_eq]; congr 2; congr 1; norm_num

/-- Physical quartic `y`-angular frequency `Ω_y = (π / (2 K(1/√2))) α_y`. -/
theorem angularFreqY_two_eq_mul_alphaY (m : ℝ) {A Ey : ℝ} (hA : 0 ≤ A) (hEy : 0 ≤ Ey) :
    angularFreqY 2 m A Ey =
      (π / (2 * TauCeti.Real.legendreK (1 / √2))) * quarticAlphaY m A Ey := by
  rw [angularFreqY_def, freqScaleConst_two_eq, quarticFreqConst_def, quarticAlphaY_def,
    two_rpow_neg_quarter_eq, mul_rpow hA hEy,
    show (1 / (2 * ((2 : ℕ) : ℝ))) = (1 / 4 : ℝ) by norm_num,
    show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = (1 / 4 : ℝ) by norm_num]
  field_simp [(TauCeti.Real.legendreK_pos one_div_sqrt_two_sq_lt_one).ne']

/-- Physical quartic `y`-angular frequency `Ω_y = C (A E_y)^{1/4} / √m` for `A ≥ 0`, `E_y ≥ 0`. -/
theorem angularFreqY_two_eq (m : ℝ) {A Ey : ℝ} (hA : 0 ≤ A) (hEy : 0 ≤ Ey) :
    angularFreqY 2 m A Ey = quarticFreqConst * (A * Ey) ^ (1 / 4 : ℝ) / √m := by
  rw [angularFreqY_def, freqScaleConst_two_eq, mul_rpow hA hEy,
    show (1 / (2 * ((2 : ℕ) : ℝ))) = (1 / 4 : ℝ) by norm_num,
    show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = (1 / 4 : ℝ) by norm_num]

/-- Nonlinear frequency ratio `Ω_x / Ω_y = (E_x / (A E_y))^{1/4}` for `m, A, E_x, E_y > 0`. -/
theorem angularFreqX_div_angularFreqY_two {m A Ex Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    angularFreqX 2 m Ex / angularFreqY 2 m A Ey = (Ex / (A * Ey)) ^ (1 / 4 : ℝ) := by
  rw [angularFreqX_div_angularFreqY (N := 2) (by decide) hm hA hEx hEy,
    div_rpow hEx.le (mul_pos hA hEy).le, mul_rpow hA.le hEy.le, div_rpow hEx.le hEy.le,
    show (-(1 / (2 * ((2 : ℕ) : ℝ)))) = -(1 / 4 : ℝ) by norm_num,
    show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = (1 / 4 : ℝ) by norm_num, rpow_neg hA.le]
  ring

/-- Quartic `x`-period `T_x = 4 K(1/√2) / α_x` for `m > 0`, `E_x > 0`. -/
theorem periodX_two_eq {m Ex : ℝ} (hm : 0 < m) (hEx : 0 < Ex) :
    periodX 2 m Ex = 4 * TauCeti.Real.legendreK (1 / √2) / quarticAlphaX m Ex := by
  have hω := angularFreqX_eq_two_pi_div_periodX (N := 2) (by decide) hm hEx
  have hK := (TauCeti.Real.legendreK_pos one_div_sqrt_two_sq_lt_one).ne'
  rw [angularFreqX_two_eq_mul_alphaX] at hω
  field_simp [hK, (periodX_pos (N := 2) (by decide) hm hEx).ne',
    (quarticAlphaX_pos hm hEx).ne', pi_ne_zero] at hω ⊢
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hω; linarith

/-- Quartic `y`-period `T_y = 4 K(1/√2) / α_y` for `m > 0`, `A > 0`, `E_y > 0`. -/
theorem periodY_two_eq {m A Ey : ℝ} (hm : 0 < m) (hA : 0 < A) (hEy : 0 < Ey) :
    periodY 2 m A Ey = 4 * TauCeti.Real.legendreK (1 / √2) / quarticAlphaY m A Ey := by
  have hω := angularFreqY_eq_two_pi_div_periodY (N := 2) (by decide) hm hA hEy
  have hK := (TauCeti.Real.legendreK_pos one_div_sqrt_two_sq_lt_one).ne'
  rw [angularFreqY_two_eq_mul_alphaY m hA.le hEy.le] at hω
  field_simp [hK, (periodY_pos (N := 2) (by decide) hm hA hEy).ne',
    (quarticAlphaY_pos hm hA hEy).ne', pi_ne_zero] at hω ⊢
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hω; linarith

/-! ### 3. Particular Integral `J^{(p,q)}` and Nonlinear Resonance Condition -/

/-- Exact equivalence between `(E_x / (A E_y))^{1/4} = p / q` and `p Ω_y = q Ω_x`. -/
theorem quartic_angularFreq_ratio_eq_iff {p q : ℕ} (hq : q ≠ 0)
    {m A Ex Ey : ℝ} (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    (Ex / (A * Ey)) ^ (1 / 4 : ℝ) = (p : ℝ) / (q : ℝ) ↔
      (p : ℝ) * angularFreqY 2 m A Ey = (q : ℝ) * angularFreqX 2 m Ex := by
  have hΩy := (angularFreqY_pos (N := 2) (by decide) hm hA hEy).ne'
  rw [← angularFreqX_div_angularFreqY_two hm hA hEx hEy,
    div_eq_div_iff hΩy (Nat.cast_ne_zero.mpr hq)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma quartic_resonance_pow_four_iff (p q : ℕ) {m A Ex Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    (p : ℝ) * angularFreqY 2 m A Ey = (q : ℝ) * angularFreqX 2 m Ex ↔
      (q : ℝ) ^ 4 * Ex = A * (p : ℝ) ^ 4 * Ey := by
  rw [angularFreqX_two_eq, angularFreqY_two_eq m hA.le hEy.le]
  have hfac : quarticFreqConst / √m ≠ 0 :=
    div_ne_zero quarticFreqConst_pos.ne' (sqrt_pos.mpr hm).ne'
  rw [show (p : ℝ) * (quarticFreqConst * (A * Ey) ^ (1 / 4 : ℝ) / √m) =
      (quarticFreqConst / √m) * ((p : ℝ) * (A * Ey) ^ (1 / 4 : ℝ)) by ring,
    show (q : ℝ) * (quarticFreqConst * Ex ^ (1 / 4 : ℝ) / √m) =
      (quarticFreqConst / √m) * ((q : ℝ) * Ex ^ (1 / 4 : ℝ)) by ring,
    mul_right_inj' hfac, ← pow_left_inj₀ (by positivity) (by positivity) (by decide : 4 ≠ 0),
    mul_pow, mul_pow, ← rpow_natCast ((A * Ey) ^ _), ← rpow_natCast (Ex ^ _),
    ← rpow_mul (by positivity), ← rpow_mul hEx.le]
  norm_num [rpow_one]; constructor <;> intro h <;> linarith

/-- Exact Poisson bracket `{H^{(2)}, I^{(2,p,q)}_{Δ,c}} = (p Ω_y - q Ω_x) I^{(2,p,q)}_{Δ,s}`
on `{H_x > 0 ∧ H_y > 0}`. -/
theorem poissonBracket_quartic_resonantPhaseCos (p q : ℕ) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    (Δ : ℝ) {z : PhaseSpace} (hEx : 0 < partialEnergyX 2 m z)
    (hEy : 0 < partialEnergyY 2 m A z) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m A) (resonantPhaseCos 2 p q m A Δ) z =
      ((p : ℝ) * angularFreqY 2 m A (partialEnergyY 2 m A z) -
          (q : ℝ) * angularFreqX 2 m (partialEnergyX 2 m z)) *
        resonantPhaseSin 2 p q m A Δ z :=
  poissonBracket_anisoPowerHamiltonian_resonantPhaseCos (N := 2) (by decide) p q hm hA Δ hEx hEy

/-- Exact Poisson bracket `{H^{(2)}, I^{(2,p,q)}_{Δ,s}} = -(p Ω_y - q Ω_x) I^{(2,p,q)}_{Δ,c}`
on `{H_x > 0 ∧ H_y > 0}`. -/
theorem poissonBracket_quartic_resonantPhaseSin (p q : ℕ) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    (Δ : ℝ) {z : PhaseSpace} (hEx : 0 < partialEnergyX 2 m z)
    (hEy : 0 < partialEnergyY 2 m A z) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m A) (resonantPhaseSin 2 p q m A Δ) z =
      -((p : ℝ) * angularFreqY 2 m A (partialEnergyY 2 m A z) -
          (q : ℝ) * angularFreqX 2 m (partialEnergyX 2 m z)) *
        resonantPhaseCos 2 p q m A Δ z :=
  poissonBracket_anisoPowerHamiltonian_resonantPhaseSin (N := 2) (by decide) p q hm hA Δ hEx hEy

/-- Vanishing of both `J^{(p,q)}` representative Poisson brackets is equivalent to the quartic
nonlinear resonance condition `(E_x / (A E_y))^{1/4} = p / q`. -/
theorem poissonBracket_quartic_resonantPhase_eq_zero_iff (p q : ℕ) (hq : q ≠ 0) {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX 2 m z) (hEy : 0 < partialEnergyY 2 m A z) :
    ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian 2 m A) (resonantPhaseCos 2 p q m A Δ) z = 0 ∧
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian 2 m A) (resonantPhaseSin 2 p q m A Δ) z = 0) ↔
      (partialEnergyX 2 m z / (A * partialEnergyY 2 m A z)) ^ (1 / 4 : ℝ) =
        (p : ℝ) / (q : ℝ) := by
  rw [poissonBracket_resonantPhase_eq_zero_iff (N := 2) (by decide) p q hq hm hA Δ hEx hEy,
    angularFreqX_div_angularFreqY_two hm hA hEx hEy]

/-- Conservation of `resonantPhaseCos 2` and `resonantPhaseSin 2` along any quartic Hamiltonian
trajectory satisfying `p Ω_y = q Ω_x`. -/
theorem quartic_resonantPhase_const_of_trajectory_of_resonant (p q : ℕ) {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m A γ)
    (hEx : 0 < partialEnergyX 2 m (γ 0)) (hEy : 0 < partialEnergyY 2 m A (γ 0))
    (hres : (p : ℝ) * angularFreqY 2 m A (partialEnergyY 2 m A (γ 0)) =
      (q : ℝ) * angularFreqX 2 m (partialEnergyX 2 m (γ 0))) (t : ℝ) :
    resonantPhaseCos 2 p q m A Δ (γ t) = resonantPhaseCos 2 p q m A Δ (γ 0) ∧
      resonantPhaseSin 2 p q m A Δ (γ t) = resonantPhaseSin 2 p q m A Δ (γ 0) :=
  resonantPhase_const_of_trajectory_of_resonant (N := 2) (by decide) p q hm hA Δ hγ hEx hEy hres t

/-- Non-globality of `resonantPhaseCos 2 p q m A Δ` for all `p ≠ 0 ∨ q ≠ 0`. -/
theorem exists_poissonBracket_quartic_resonantPhaseCos_ne_zero (p q : ℕ) (hpq : p ≠ 0 ∨ q ≠ 0)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) :
    ∃ z : PhaseSpace, 0 < partialEnergyX 2 m z ∧ 0 < partialEnergyY 2 m A z ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m A) (resonantPhaseCos 2 p q m A Δ) z ≠ 0 :=
  exists_poissonBracket_resonantPhaseCos_ne_zero (N := 2) (by decide) p q hpq hm hA Δ

/-- Non-globality of `resonantPhaseSin 2 p q m A Δ` for all `p ≠ 0 ∨ q ≠ 0`. -/
theorem exists_poissonBracket_quartic_resonantPhaseSin_ne_zero (p q : ℕ) (hpq : p ≠ 0 ∨ q ≠ 0)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) :
    ∃ z : PhaseSpace, 0 < partialEnergyX 2 m z ∧ 0 < partialEnergyY 2 m A z ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m A) (resonantPhaseSin 2 p q m A Δ) z ≠ 0 :=
  exists_poissonBracket_resonantPhaseSin_ne_zero (N := 2) (by decide) p q hpq hm hA Δ

/-- Explicit turning-point witness showing `{H^{(2)}, resonantPhaseSin 2 p q m A 0} ≠ 0` off
the resonant shell. -/
theorem poissonBracket_quartic_resonantPhaseSin_witness_ne_zero (p q : ℕ) (hpq : p ≠ 0 ∨ q ≠ 0)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) :
    let Ex : ℝ := if A * (p : ℝ) ^ 4 = (q : ℝ) ^ 4 then 2 else 1
    let z := phasePoint (turningPointX 2 Ex) (turningPointY 2 A 1) 0 0
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m A) (resonantPhaseSin 2 p q m A 0) z ≠ 0 := by
  intro Ex z
  have hEx_pos : 0 < Ex := by dsimp [Ex]; split_ifs <;> positivity
  have hEx_val : partialEnergyX 2 m z = Ex := by
    rw [partialEnergyX_two_eq]; simp only [z, posX_phasePoint, momX_phasePoint,
      zero_pow two_ne_zero, zero_div, zero_add, turningPointX_pow (N := 2) (by decide) hEx_pos.le]
    ring
  have hEy_val : partialEnergyY 2 m A z = 1 := by
    rw [partialEnergyY_two_eq]; simp only [z, posY_phasePoint, momY_phasePoint,
      zero_pow two_ne_zero, zero_div, zero_add,
      turningPointY_pow (N := 2) (by decide) hA zero_le_one]
    field_simp [hA.ne']
  have hθx : phaseAngleX 2 m z = 0 := by
    rw [phaseAngleX_def, powerPhaseAngle1D_def]
    simp only [z, posX_phasePoint, momX_phasePoint, le_refl, ↓reduceIte, zero_pow two_ne_zero,
      zero_div, zero_add, show turningPointX 2 Ex ^ (2 * 2) / 2 = Ex by
        rw [turningPointX_pow (N := 2) (by decide) hEx_pos.le]; ring,
      div_self (turningPointX_pos 2 hEx_pos).ne', Real.powerArcCos_one]
  have hθy : phaseAngleY 2 m A z = 0 := by
    have hA4 : A ^ (1 / (2 * ((2 : ℕ) : ℝ))) * turningPointY 2 A 1 = turningPointX 2 1 := by
      rw [turningPointY_two_eq, turningPointX_two_eq, mul_one, div_rpow zero_le_two hA.le,
        show (1 / (2 * ((2 : ℕ) : ℝ))) = (1 / 4 : ℝ) by norm_num]
      field_simp [(rpow_pos_of_pos hA _).ne']
    rw [phaseAngleY_def, powerPhaseAngle1D_def]
    simp only [z, posY_phasePoint, momY_phasePoint, mul_zero, le_refl, ↓reduceIte,
      zero_pow two_ne_zero, zero_div, zero_add, hA4, show turningPointX 2 1 ^ (2 * 2) / 2 = 1 by
        rw [turningPointX_pow (N := 2) (by decide) zero_le_one]; norm_num,
      div_self (turningPointX_pos 2 one_pos).ne', Real.powerArcCos_one]
  have hcos : resonantPhaseCos 2 p q m A 0 z = 1 := by
    rw [resonantPhaseCos_def, hθx, hθy]; simp
  rw [poissonBracket_quartic_resonantPhaseSin p q hm hA 0 (hEx_val.symm ▸ hEx_pos)
    (hEy_val.symm ▸ one_pos), hcos, mul_one, hEx_val, hEy_val, neg_ne_zero, sub_ne_zero]
  intro hres
  rw [quartic_resonance_pow_four_iff p q hm hA hEx_pos one_pos, mul_one] at hres
  dsimp only [Ex] at hres
  split_ifs at hres with heq
  · have hq0 : q ≠ 0 := fun hqz ↦ by
      subst hqz; simp only [Nat.cast_zero, zero_pow (by decide : 4 ≠ 0), mul_eq_zero, hA.ne',
        false_or, pow_eq_zero_iff (by decide : 4 ≠ 0), Nat.cast_eq_zero] at heq; omega
    linarith [show (0 : ℝ) < (q : ℝ) ^ 4 by positivity]
  · exact heq (by simpa using hres.symm)

/-! ### 4. Equal-Energy Resonant Family (`E_x = E_y = 1`, `A = n^4`) and Orbit Curves -/

/-- Dimensionless `x`-variable `ξ = x / 2^{1/4}` for the `E_x = 1` quartic branch. -/
noncomputable def quarticDimlessX (x : ℝ) : ℝ := x / (2 : ℝ) ^ (1 / 4 : ℝ)

/-- Unfolding lemma for `quarticDimlessX`. -/
theorem quarticDimlessX_def (x : ℝ) : quarticDimlessX x = x / (2 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [quarticDimlessX]

/-- Dimensionless `y`-variable `η = n y / 2^{1/4}` for the `E_y = 1, A = n^4` quartic branch. -/
noncomputable def quarticDimlessY (n : ℕ) (y : ℝ) : ℝ := (n : ℝ) * y / (2 : ℝ) ^ (1 / 4 : ℝ)

/-- Unfolding lemma for `quarticDimlessY`. -/
theorem quarticDimlessY_def (n : ℕ) (y : ℝ) :
    quarticDimlessY n y = (n : ℝ) * y / (2 : ℝ) ^ (1 / 4 : ℝ) := by rw [quarticDimlessY]

private lemma two_rpow_quarter_pow_two : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √2 := by
  rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul zero_le_two]; congr 1; norm_num

private lemma two_rpow_quarter_pow_four : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
  rw [← rpow_natCast, ← rpow_mul zero_le_two]; norm_num

private lemma two_rpow_three_quarters_eq :
    (2 : ℝ) ^ (3 / 4 : ℝ) = 2 / (2 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [eq_div_iff (rpow_pos_of_pos two_pos _).ne', ← rpow_add two_pos]; norm_num

private lemma nat_pow_four_rpow_quarter (n : ℕ) : ((n : ℝ) ^ 4) ^ (1 / 4 : ℝ) = n := by
  rw [← rpow_natCast (n : ℝ), ← rpow_mul (Nat.cast_nonneg n)]; norm_num

private lemma quarticDimlessX_pow_four (x : ℝ) : quarticDimlessX x ^ 4 = x ^ 4 / 2 := by
  rw [quarticDimlessX_def, div_pow, two_rpow_quarter_pow_four]

/-- Equal-energy `x`-turning point `x_{\max} = 2^{1/4}` at `E_x = 1`. -/
theorem turningPointX_two_one : turningPointX 2 1 = (2 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [turningPointX_two_eq, mul_one]

/-- Equal-energy `y`-turning point `y_{\max} = 2^{1/4} / n` at `A = n^4, E_y = 1`. -/
theorem turningPointY_two_nat_pow_four (n : ℕ) :
    turningPointY 2 ((n : ℝ) ^ 4) 1 = (2 : ℝ) ^ (1 / 4 : ℝ) / n := by
  rw [turningPointY_two_eq, mul_one, div_rpow zero_le_two (by positivity),
    nat_pow_four_rpow_quarter]

/-- Resonant speed ratio `α_y = n α_x` at `A = n^4, E_x = E_y = 1`. -/
theorem quarticAlphaY_nat_pow_four (n : ℕ) (m : ℝ) :
    quarticAlphaY m ((n : ℝ) ^ 4) 1 = n * quarticAlphaX m 1 := by
  rw [quarticAlphaY_def, quarticAlphaX_def, mul_one, nat_pow_four_rpow_quarter, one_rpow,
    mul_one]; ring

/-- Resonant `angularSpeed` ratio at `A = n^4, E_x = E_y = 1`. -/
theorem angularSpeedY_two_nat_pow_four (n : ℕ) (m : ℝ) :
    angularSpeedY 2 m ((n : ℝ) ^ 4) 1 = n * angularSpeedX 2 m 1 := by
  have h1 := quarticAlphaY_eq_sqrt_two_mul_angularSpeedY m (pow_nonneg (Nat.cast_nonneg n) 4)
    zero_le_one
  rw [quarticAlphaY_nat_pow_four, quarticAlphaX_eq_sqrt_two_mul_angularSpeedX m zero_le_one] at h1
  exact mul_left_cancel₀ (sqrt_pos.mpr two_pos).ne' (by linarith)

/-- Equal-energy `1 : n` frequency ratio `Ω_x / Ω_y = 1 / n` at `A = n^4, E_x = E_y = 1`. -/
theorem angularFreqX_div_angularFreqY_nat_pow_four {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    angularFreqX 2 m 1 / angularFreqY 2 m ((n : ℝ) ^ 4) 1 = 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hn) 4
  rw [angularFreqX_div_angularFreqY_two hm hn0 one_pos one_pos, mul_one, one_div,
    inv_rpow (pow_nonneg (Nat.cast_nonneg n) 4), nat_pow_four_rpow_quarter, one_div]

/-- General phase-locked (`Δ = 0`) equal-energy `1 : n` resonant orbit polynomial:
`F_{n^4}^{(0)}(x, y) = η Q_n(ξ) - P_n(ξ)` with `ξ = x / 2^{1/4}`, `η = n y / 2^{1/4}`. -/
noncomputable def quarticResonantOrbitPoly (n : ℕ) (x y : ℝ) : ℝ :=
  quarticDimlessY n y * (Real.jacobiCnMulDen (1 / √2) n).eval (quarticDimlessX x) -
    (Real.jacobiCnMulNum (1 / √2) n).eval (quarticDimlessX x)

/-- Unfolding lemma for `quarticResonantOrbitPoly`. -/
theorem quarticResonantOrbitPoly_def (n : ℕ) (x y : ℝ) :
    quarticResonantOrbitPoly n x y =
      quarticDimlessY n y * (Real.jacobiCnMulDen (1 / √2) n).eval (quarticDimlessX x) -
        (Real.jacobiCnMulNum (1 / √2) n).eval (quarticDimlessX x) := by
  rw [quarticResonantOrbitPoly]

/-- Predicate selecting equal-energy (`E_x = E_y = 1`, `A = n^4`) phase-locked (`Δ = 0`)
`1 : n` resonant trajectories of `H^{(2)}`. -/
def quarticResonantTrajectoryCond (n : ℕ) (m : ℝ) (γ : ℝ → PhaseSpace) : Prop :=
  IsHamiltonianTrajectory 2 m ((n : ℝ) ^ 4) γ ∧
    partialEnergyX 2 m (γ 0) = 1 ∧
    partialEnergyY 2 m ((n : ℝ) ^ 4) (γ 0) = 1 ∧
    (phaseAngleY 2 m ((n : ℝ) ^ 4) (γ 0) : AddCircle (4 * Real.powerCosQuarterPeriod 2)) =
      n • (phaseAngleX 2 m (γ 0) : AddCircle (4 * Real.powerCosQuarterPeriod 2))

/-- Unfolding lemma for `quarticResonantTrajectoryCond`. -/
theorem quarticResonantTrajectoryCond_def (n : ℕ) (m : ℝ) (γ : ℝ → PhaseSpace) :
    quarticResonantTrajectoryCond n m γ =
      (IsHamiltonianTrajectory 2 m ((n : ℝ) ^ 4) γ ∧
        partialEnergyX 2 m (γ 0) = 1 ∧
        partialEnergyY 2 m ((n : ℝ) ^ 4) (γ 0) = 1 ∧
        (phaseAngleY 2 m ((n : ℝ) ^ 4) (γ 0) : AddCircle (4 * Real.powerCosQuarterPeriod 2)) =
          n • (phaseAngleX 2 m (γ 0) : AddCircle (4 * Real.powerCosQuarterPeriod 2))) := by
  rw [quarticResonantTrajectoryCond]

private lemma powerCos_eq_of_addCircle_eq {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (h : (a : AddCircle (4 * Real.powerCosQuarterPeriod N)) =
      (b : AddCircle (4 * Real.powerCosQuarterPeriod N))) :
    Real.powerCos N a = Real.powerCos N b ∧
      deriv (Real.powerCos N) a = deriv (Real.powerCos N) b := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  exact (powerCos_eq_and_deriv_eq_iff hN a b).2
    ⟨-k, by rw [zsmul_eq_mul] at hk; push_cast; linarith⟩

private lemma quartic_mom0_powerCos {m E : ℝ} (hm : m ≠ 0) {g : ℝ → ℝ} {c a u0 p0 : ℝ}
    (hg : HasDerivAt g (p0 / m) 0) (hfg : g = fun t ↦ c * Real.powerCos 2 (a * t + u0))
    (hsc : m * c * a = √(2 * m * E)) :
    p0 = √(2 * m * E) * deriv (Real.powerCos 2) u0 := by
  have hd := ((Real.hasDerivAt_powerCos (n := 2) (by decide) _).comp 0
    (((hasDerivAt_id 0).const_mul a).add_const u0)).const_mul c
  rw [hfg] at hg
  have h1 := congrArg (m * ·) (hg.unique hd)
  simp only [id_eq, mul_zero, zero_add, mul_one, mul_div_cancel₀ _ hm] at h1
  rw [h1, ← hsc]; ring

/-- The explicit `quarticCnTrajectory` with `A = n^4`, `E_x = E_y = 1`, and `φy = n * φ` satisfies
`quarticResonantTrajectoryCond n m`. -/
theorem quarticResonantTrajectoryCond_quarticCnTrajectory {n : ℕ} (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) (φ : ℝ) :
    quarticResonantTrajectoryCond n m
      (quarticCnTrajectory m ((n : ℝ) ^ 4) 1 1 φ ((n : ℝ) * φ)) := by
  set γ := quarticCnTrajectory m ((n : ℝ) ^ 4) 1 1 φ ((n : ℝ) * φ)
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hn) 4
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hγ := isHamiltonianTrajectory_quarticCnTrajectory hm hn4 zero_le_one zero_le_one
    φ ((n : ℝ) * φ)
  have hEx : partialEnergyX 2 m (γ 0) = 1 :=
    partialEnergyX_quarticCnTrajectory hm zero_le_one _ _ 0
  have hEy : partialEnergyY 2 m ((n : ℝ) ^ 4) (γ 0) = 1 :=
    partialEnergyY_quarticCnTrajectory hm hn4 zero_le_one _ _ 0
  set u0 := φ / √2
  have hφu : √2 * u0 = φ := mul_div_cancel₀ φ (sqrt_pos.mpr two_pos).ne'
  have hpos_x : (posX ∘ γ) = fun t ↦
      turningPointX 2 1 * Real.powerCos 2 (angularSpeedX 2 m 1 * t + u0) := funext fun t ↦ by
    dsimp only [Function.comp_def]
    rw [posX_quarticCnTrajectory, powerCos_two_eq_jacobiCn, mul_add, ← mul_assoc,
      ← quarticAlphaX_eq_sqrt_two_mul_angularSpeedX m zero_le_one, hφu]
  have hpos_y : (posY ∘ γ) = fun t ↦ turningPointY 2 ((n : ℝ) ^ 4) 1 *
      Real.powerCos 2 ((n : ℝ) * angularSpeedX 2 m 1 * t + (n : ℝ) * u0) := funext fun t ↦ by
    dsimp only [Function.comp_def]
    rw [posY_quarticCnTrajectory, quarticAlphaY_nat_pow_four, powerCos_two_eq_jacobiCn,
      show √2 * ((n : ℝ) * angularSpeedX 2 m 1 * t + (n : ℝ) * u0) =
        (n : ℝ) * (√2 * angularSpeedX 2 m 1 * t + √2 * u0) by ring,
      ← quarticAlphaX_eq_sqrt_two_mul_angularSpeedX m zero_le_one, hφu]; ring_nf
  obtain ⟨hx, hy, _, _⟩ := isHamiltonianTrajectory_two_iff.1 hγ
  have hax : angularSpeedX 2 m 1 = (2 : ℝ) ^ (1 / 4 : ℝ) / √m := by
    rw [angularSpeedX_def,
      show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = (1 / 4 : ℝ) by norm_num, mul_one]
  have hsc : m * (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) / √m) = √(2 * m * 1) := by
    rw [show m * (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) / √m) =
        (m / √m) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 by ring,
      (show m / √m = √m by rw [div_eq_iff (sqrt_pos.mpr hm).ne', mul_self_sqrt hm.le]),
      two_rpow_quarter_pow_two, ← sqrt_mul hm.le]; ring_nf
  have hmx := quartic_mom0_powerCos (E := 1) hm.ne' (hx 0) hpos_x
    (by rw [turningPointX_two_one, hax, hsc])
  have hmy := quartic_mom0_powerCos (E := 1) hm.ne' (hy 0) hpos_y
    (by rw [turningPointY_two_nat_pow_four n, hax]; convert hsc using 1; field_simp [hnR])
  have hrecX := powerCos_phaseAngleX (N := 2) (by decide) hm (hEx.symm ▸ one_pos)
  have hrecY := powerCos_phaseAngleY (N := 2) (by decide) hm hn4 (hEy.symm ▸ one_pos)
  rw [hEx, show posX (γ 0) = _ from by simpa using congrFun hpos_x 0, hmx] at hrecX
  rw [hEy, show posY (γ 0) = _ from by simpa using congrFun hpos_y 0, hmy] at hrecY
  obtain ⟨kx, hkx⟩ := (powerCos_eq_and_deriv_eq_iff (N := 2) (by decide) _ _).1
    ⟨mul_left_cancel₀ (turningPointX_pos 2 one_pos).ne' hrecX.1,
     mul_left_cancel₀ (sqrt_pos.mpr (by positivity : 0 < 2 * m * 1)).ne' hrecX.2⟩
  obtain ⟨ky, hky⟩ := (powerCos_eq_and_deriv_eq_iff (N := 2) (by decide) _ _).1
    ⟨mul_left_cancel₀ (turningPointY_pos 2 hn4 one_pos).ne' hrecY.1,
     mul_left_cancel₀ (sqrt_pos.mpr (by positivity : 0 < 2 * m * 1)).ne' hrecY.2⟩
  have hc : ∀ (θ u : ℝ) (k : ℤ), θ = u + k * (4 * Real.powerCosQuarterPeriod 2) →
      (θ : AddCircle (4 * Real.powerCosQuarterPeriod 2)) = u := fun θ u k hk ↦ by
    rw [hk, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, add_zero]
  refine ⟨hγ, hEx, hEy, ?_⟩
  rw [hc _ _ kx hkx, hc _ _ ky hky, ← nsmul_eq_mul n, AddCircle.coe_nsmul]

/-- Equivalence between `quarticResonantTrajectoryCond n m γ` and having a global phase-locked
Jacobi elliptic form `x(t) = 2^{1/4} cn(α_x t + φ)`, `y(t) = (2^{1/4}/n) cn(n(α_x t + φ))`. -/
theorem quarticResonantTrajectoryCond_iff_exists_phase {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} :
    quarticResonantTrajectoryCond n m γ ↔
      IsHamiltonianTrajectory 2 m ((n : ℝ) ^ 4) γ ∧
        ∃ φ : ℝ, ∀ t : ℝ,
          posX (γ t) = (2 : ℝ) ^ (1 / 4 : ℝ) *
            TauCeti.Real.jacobiCn (1 / √2) (quarticAlphaX m 1 * t + φ) ∧
          posY (γ t) = ((2 : ℝ) ^ (1 / 4 : ℝ) / n) *
            TauCeti.Real.jacobiCn (1 / √2) ((n : ℝ) * (quarticAlphaX m 1 * t + φ)) := by
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hn) 4
  constructor
  · rintro ⟨hγ, hEx, hEy, hΔ⟩
    refine ⟨hγ, √2 * phaseAngleX 2 m (γ 0), fun t ↦ ?_⟩
    set ux := phaseAngleX 2 m (γ 0)
    have hEx_t := (partialEnergyX_const_of_trajectory hγ t).trans hEx
    have hEy_t := (partialEnergyY_const_of_trajectory hγ t).trans hEy
    have hrecX := powerCos_phaseAngleX (N := 2) (by decide) hm (hEx_t.symm ▸ one_pos)
    have hrecY := powerCos_phaseAngleY (N := 2) (by decide) hm hn4 (hEy_t.symm ▸ one_pos)
    have hAx := phaseAngleX_trajectory (N := 2) (by decide) hm hγ (hEx.symm ▸ one_pos) t
    have hAy := phaseAngleY_trajectory (N := 2) (by decide) hm hn4 hγ (hEy.symm ▸ one_pos) t
    rw [hEx] at hAx; rw [hEy, angularSpeedY_two_nat_pow_four] at hAy
    have hcX := (powerCos_eq_of_addCircle_eq (N := 2) (by decide) (by
      rw [hAx, add_comm, AddCircle.coe_add] :
        (phaseAngleX 2 m (γ t) : AddCircle (4 * Real.powerCosQuarterPeriod 2)) =
          ((angularSpeedX 2 m 1 * t + ux : ℝ) : _))).1
    have hcY := (powerCos_eq_of_addCircle_eq (N := 2) (by decide) (by
      rw [hAy, hΔ, ← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul]; congr 1; ring :
        (phaseAngleY 2 m ((n : ℝ) ^ 4) (γ t) : AddCircle (4 * Real.powerCosQuarterPeriod 2)) =
          (((n : ℝ) * (angularSpeedX 2 m 1 * t + ux) : ℝ) : _))).1
    refine ⟨?_, ?_⟩
    · rw [← hrecX.1, hEx_t, turningPointX_two_one, hcX, powerCos_two_eq_jacobiCn,
        mul_add, ← mul_assoc, ← quarticAlphaX_eq_sqrt_two_mul_angularSpeedX m zero_le_one]
    · rw [← hrecY.1, hEy_t, turningPointY_two_nat_pow_four n, hcY, powerCos_two_eq_jacobiCn,
        show √2 * ((n : ℝ) * (angularSpeedX 2 m 1 * t + ux)) =
          (n : ℝ) * (√2 * angularSpeedX 2 m 1 * t + √2 * ux) by ring,
        ← quarticAlphaX_eq_sqrt_two_mul_angularSpeedX m zero_le_one]
  · rintro ⟨hγ, φ, hφ⟩
    set γ' := quarticCnTrajectory m ((n : ℝ) ^ 4) 1 1 φ ((n : ℝ) * φ)
    have hres' := quarticResonantTrajectoryCond_quarticCnTrajectory hn hm φ
    have hpx : (posX ∘ γ) = (posX ∘ γ') := funext fun t ↦ by
      dsimp [Function.comp_def]; rw [(hφ t).1, posX_quarticCnTrajectory, turningPointX_two_one]
    have hpy : (posY ∘ γ) = (posY ∘ γ') := funext fun t ↦ by
      dsimp [Function.comp_def]; rw [(hφ t).2, posY_quarticCnTrajectory,
        turningPointY_two_nat_pow_four n, quarticAlphaY_nat_pow_four]; ring_nf
    obtain ⟨hx, hy, _, _⟩ := isHamiltonianTrajectory_two_iff.1 hγ
    obtain ⟨hx', hy', _, _⟩ := isHamiltonianTrajectory_two_iff.1 hres'.1
    have hmom : ∀ {f g : ℝ → ℝ} {p1 p2 : ℝ}, HasDerivAt f (p1 / m) 0 →
        HasDerivAt g (p2 / m) 0 → f = g → p1 = p2 := fun h1 h2 hfg ↦ by
      have h := congrArg (m * ·) (h1.unique (hfg ▸ h2))
      rwa [mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne'] at h
    rw [quarticResonantTrajectoryCond_def, phasePoint_ext (congrFun hpx 0) (congrFun hpy 0)
      (hmom (hx 0) (hx' 0) hpx) (hmom (hy 0) (hy' 0) hpy)]
    exact ⟨hγ, hres'.2.1, hres'.2.2.1, hres'.2.2.2⟩

/-- Existence of phase-locked equal-energy `1 : n` resonant trajectories for every `n ≥ 1`,
`m > 0`, and phase `φ : ℝ`. -/
theorem exists_quarticResonantTrajectory {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) (φ : ℝ) :
    ∃ γ : ℝ → PhaseSpace, quarticResonantTrajectoryCond n m γ :=
  ⟨quarticCnTrajectory m ((n : ℝ) ^ 4) 1 1 φ ((n : ℝ) * φ),
    quarticResonantTrajectoryCond_quarticCnTrajectory hn hm φ⟩

/-- Parametric vanishing of `quarticResonantOrbitPoly n` on `x = 2^{1/4} cn(u, 1/√2)`,
`y = (2^{1/4}/n) cn(n u, 1/√2)`. -/
theorem quarticResonantOrbitPoly_eq_zero_of_cn {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    quarticResonantOrbitPoly n
      ((2 : ℝ) ^ (1 / 4 : ℝ) * TauCeti.Real.jacobiCn (1 / √2) u)
      (((2 : ℝ) ^ (1 / 4 : ℝ) / n) * TauCeti.Real.jacobiCn (1 / √2) ((n : ℝ) * u)) = 0 := by
  have h2 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hden := (Real.jacobiCnMulDen_pos one_div_sqrt_two_sq_lt_one n u).ne'
  rw [quarticResonantOrbitPoly_def, quarticDimlessX_def, quarticDimlessY_def,
    mul_div_cancel_left₀ _ h2,
    show (n : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) / n * TauCeti.Real.jacobiCn (1 / √2) ((n : ℝ) * u)) /
      (2 : ℝ) ^ (1 / 4 : ℝ) = TauCeti.Real.jacobiCn (1 / √2) ((n : ℝ) * u) by
      field_simp [h2, hnR],
    Real.jacobiCn_nat_mul one_div_sqrt_two_sq_lt_one n u, div_mul_cancel₀ _ hden, sub_self]

/-- Vanishing of `quarticResonantOrbitPoly n` along every phase-locked equal-energy `1 : n`
trajectory. -/
theorem quarticResonantOrbitPoly_eq_zero_of_trajectory {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : quarticResonantTrajectoryCond n m γ) (t : ℝ) :
    quarticResonantOrbitPoly n (posX (γ t)) (posY (γ t)) = 0 := by
  obtain ⟨_, φ, hφ⟩ := (quarticResonantTrajectoryCond_iff_exists_phase hn hm).1 hγ
  rw [(hφ t).1, (hφ t).2]
  exact quarticResonantOrbitPoly_eq_zero_of_cn hn (quarticAlphaX m 1 * t + φ)

/-- Explicit `1 : 1` (`A = 1`) phase-locked orbit polynomial `F_1^{(0)}(x, y) = y - x`. -/
def quarticOrbitPoly1 (x y : ℝ) : ℝ := y - x

/-- Unfolding lemma for `quarticOrbitPoly1`. -/
theorem quarticOrbitPoly1_def (x y : ℝ) : quarticOrbitPoly1 x y = y - x := by
  rw [quarticOrbitPoly1]

/-- Scaling relation `quarticOrbitPoly1 x y = 2^{1/4} * quarticResonantOrbitPoly 1 x y`. -/
theorem quarticOrbitPoly1_eq_scale_resonantOrbitPoly (x y : ℝ) :
    quarticOrbitPoly1 x y = (2 : ℝ) ^ (1 / 4 : ℝ) * quarticResonantOrbitPoly 1 x y := by
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [quarticOrbitPoly1_def, quarticResonantOrbitPoly_def, Real.jacobiCnMulDen_one,
    Real.jacobiCnMulNum_one, Polynomial.eval_one, Polynomial.eval_X,
    quarticDimlessX_def, quarticDimlessY_def]
  simp only [Nat.cast_one, one_mul, mul_one]; field_simp [h2]

/-- Vanishing of `quarticOrbitPoly1` along every phase-locked `1 : 1` trajectory. -/
theorem quarticOrbitPoly1_eq_zero_of_trajectory {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : quarticResonantTrajectoryCond 1 m γ) (t : ℝ) :
    quarticOrbitPoly1 (posX (γ t)) (posY (γ t)) = 0 := by
  rw [quarticOrbitPoly1_eq_scale_resonantOrbitPoly,
    quarticResonantOrbitPoly_eq_zero_of_trajectory (by decide) hm hγ t, mul_zero]

/-- Explicit `1 : 2` (`A = 16`) phase-locked orbit polynomial
`F_{16}^{(0)}(x, y) = 2^{3/4} y (2 + 2 √2 x^2 - x^4) - x^4 - 2 √2 x^2 + 2`. -/
noncomputable def quarticOrbitPoly16 (x y : ℝ) : ℝ :=
  (2 : ℝ) ^ (3 / 4 : ℝ) * y * (2 + 2 * √2 * x ^ 2 - x ^ 4) - x ^ 4 - 2 * √2 * x ^ 2 + 2

/-- Unfolding lemma for `quarticOrbitPoly16`. -/
theorem quarticOrbitPoly16_def (x y : ℝ) :
    quarticOrbitPoly16 x y =
      (2 : ℝ) ^ (3 / 4 : ℝ) * y * (2 + 2 * √2 * x ^ 2 - x ^ 4) -
        x ^ 4 - 2 * √2 * x ^ 2 + 2 := by
  rw [quarticOrbitPoly16]

private lemma jacobiCnMulDen_two_lemniscatic_eq :
    Real.jacobiCnMulDen (1 / √2) 2 =
      Polynomial.C (1 / 2 : ℝ) + Polynomial.X ^ 2 -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 4 := by
  apply Polynomial.funext; intro x; rw [Real.jacobiCnMulDen_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, one_div_sqrt_two_sq]; ring

private lemma jacobiCnMulNum_two_lemniscatic_eq :
    Real.jacobiCnMulNum (1 / √2) 2 =
      Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 4 + Polynomial.X ^ 2 -
        Polynomial.C (1 / 2 : ℝ) := by
  apply Polynomial.funext; intro x; rw [Real.jacobiCnMulNum_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, one_div_sqrt_two_sq]; ring

/-- Scaling relation `quarticOrbitPoly16 x y = 4 * quarticResonantOrbitPoly 2 x y`. -/
theorem quarticOrbitPoly16_eq_scale_resonantOrbitPoly (x y : ℝ) :
    quarticOrbitPoly16 x y = 4 * quarticResonantOrbitPoly 2 x y := by
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [quarticOrbitPoly16_def, quarticResonantOrbitPoly_def, jacobiCnMulDen_two_lemniscatic_eq,
    jacobiCnMulNum_two_lemniscatic_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [quarticDimlessX_def, quarticDimlessY_def, div_pow, div_pow, two_rpow_quarter_pow_two,
    two_rpow_quarter_pow_four, two_rpow_three_quarters_eq]
  simp only [Nat.cast_ofNat]; field_simp [h2, (sqrt_pos.mpr two_pos).ne']
  ring_nf; rw [sq_sqrt zero_le_two]; ring

/-- Vanishing of `quarticOrbitPoly16` along every phase-locked `1 : 2` trajectory. -/
theorem quarticOrbitPoly16_eq_zero_of_trajectory {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : quarticResonantTrajectoryCond 2 m γ) (t : ℝ) :
    quarticOrbitPoly16 (posX (γ t)) (posY (γ t)) = 0 := by
  rw [quarticOrbitPoly16_eq_scale_resonantOrbitPoly,
    quarticResonantOrbitPoly_eq_zero_of_trajectory (by decide) hm hγ t, mul_zero]

/-- Explicit `1 : 3` (`A = 81`) phase-locked orbit polynomial
`F_{81}^{(0)}(x, y) = 3 y (4 + 12 x^4 - 3 x^8) - x (x^8 + 12 x^4 - 12)`. -/
def quarticOrbitPoly81 (x y : ℝ) : ℝ :=
  3 * y * (4 + 12 * x ^ 4 - 3 * x ^ 8) - x * (x ^ 8 + 12 * x ^ 4 - 12)

/-- Unfolding lemma for `quarticOrbitPoly81`. -/
theorem quarticOrbitPoly81_def (x y : ℝ) :
    quarticOrbitPoly81 x y =
      3 * y * (4 + 12 * x ^ 4 - 3 * x ^ 8) - x * (x ^ 8 + 12 * x ^ 4 - 12) := by
  rw [quarticOrbitPoly81]

private lemma jacobiCnMulDen_three_lemniscatic_eq :
    Real.jacobiCnMulDen (1 / √2) 3 =
      Polynomial.C (1 / 4 : ℝ) + Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 4 -
        Polynomial.C (3 / 4 : ℝ) * Polynomial.X ^ 8 := by
  apply Polynomial.funext; intro x
  rw [show Real.jacobiCnMulDen (1 / √2) 3 = Real.jacobiCnMulDen (1 / √2) (2 + 1) from rfl,
    Real.jacobiCnMulDen_succ, Real.jacobiCnMulNum_two, Real.jacobiCnMulDen_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, one_div_sqrt_two_sq]; ring

private lemma jacobiCnMulNum_three_lemniscatic_eq :
    Real.jacobiCnMulNum (1 / √2) 3 =
      Polynomial.C (-(3 / 4 : ℝ)) * Polynomial.X + Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 5 +
        Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 9 := by
  apply Polynomial.funext; intro x
  rw [show Real.jacobiCnMulNum (1 / √2) 3 = Real.jacobiCnMulNum (1 / √2) (2 + 1) from rfl,
    Real.jacobiCnMulNum_succ, Real.jacobiCnMulNum_two, Real.jacobiCnMulDen_two,
    Real.jacobiSnDnMulNum_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    one_div_sqrt_two_sq]; ring

/-- Scaling relation `quarticOrbitPoly81 x y = 16 * 2^{1/4} * quarticResonantOrbitPoly 3 x y`. -/
theorem quarticOrbitPoly81_eq_scale_resonantOrbitPoly (x y : ℝ) :
    quarticOrbitPoly81 x y = 16 * (2 : ℝ) ^ (1 / 4 : ℝ) * quarticResonantOrbitPoly 3 x y := by
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [quarticOrbitPoly81_def, quarticResonantOrbitPoly_def, jacobiCnMulDen_three_lemniscatic_eq,
    jacobiCnMulNum_three_lemniscatic_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  rw [quarticDimlessX_def, quarticDimlessY_def,
    show (x / (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 5 = x / (2 : ℝ) ^ (1 / 4 : ℝ) * _ by rw [pow_succ'],
    show (x / (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 9 = x / (2 : ℝ) ^ (1 / 4 : ℝ) * _ by rw [pow_succ'],
    show (x / (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 8 = ((x / (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4) ^ 2 by ring,
    div_pow, two_rpow_quarter_pow_four]
  simp only [Nat.cast_ofNat]; field_simp [h2]; ring

/-- Vanishing of `quarticOrbitPoly81` along every phase-locked `1 : 3` trajectory. -/
theorem quarticOrbitPoly81_eq_zero_of_trajectory {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : quarticResonantTrajectoryCond 3 m γ) (t : ℝ) :
    quarticOrbitPoly81 (posX (γ t)) (posY (γ t)) = 0 := by
  rw [quarticOrbitPoly81_eq_scale_resonantOrbitPoly,
    quarticResonantOrbitPoly_eq_zero_of_trajectory (by decide) hm hγ t, mul_zero]

/-! ### 5. Phase-Space Representatives `I^{(0)}_{1:n}` and Particular Integrability -/

private lemma poissonBracket_eq_zero_of_const_zero {m A : ℝ} {γ : ℝ → PhaseSpace}
    {f : PhaseSpace → ℝ} {t : ℝ} (hγ : IsHamiltonianTrajectory 2 m A γ)
    (hf : ∀ s : ℝ, f (γ s) = 0) (hd : DifferentiableAt ℝ f (γ t)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m A) f (γ t) = 0 := by
  have hd1 := hasDerivAt_comp_trajectory_eq_neg_poissonBracket hγ hd
  have hd2 : HasDerivAt (f ∘ γ) 0 t := by
    rw [show (f ∘ γ) = fun _ ↦ 0 from funext hf]; exact hasDerivAt_const t (0 : ℝ)
  linarith [hd1.unique hd2]

/-- `n = 1, A = 1`: along every phase-locked `1 : 1` trajectory, angular momentum `L_z` vanishes
and `{H^{(2)}_{A=1}, L_z} = 0` identically. -/
theorem angularMomentum_eq_zero_of_resonantTrajectory_one {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : quarticResonantTrajectoryCond 1 m γ) (t : ℝ) :
    posX (γ t) = posY (γ t) ∧ momX (γ t) = momY (γ t) ∧ angularMomentum (γ t) = 0 := by
  obtain ⟨hγ_tr, φ, hφ⟩ := (quarticResonantTrajectoryCond_iff_exists_phase (by decide) hm).1 hγ
  have heq : (posX ∘ γ) = (posY ∘ γ) := funext fun s ↦ by
    have hs := hφ s; simp only [Function.comp_def, Nat.cast_one, one_mul, div_one] at hs ⊢
    rw [hs.1, hs.2]
  obtain ⟨hx, hy, _, _⟩ := isHamiltonianTrajectory_two_iff.1 hγ_tr
  have hmul := congrArg (m * ·) ((hx 0).unique (heq ▸ hy 0))
  rw [mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne'] at hmul
  rw [show ((1 : ℕ) : ℝ) ^ 4 = 1 by norm_num] at hγ_tr
  exact diagPos_invariant_of_trajectory (N := 2) (by decide) hm hγ_tr (congrFun heq 0) hmul t

/-- `n = 1, A = 1`: `{H^{(2)}_{A=1}, L_z} = 0` along every phase-locked `1 : 1` trajectory. -/
theorem poissonBracket_quartic_one_angularMomentum_eq_zero_of_trajectory {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : quarticResonantTrajectoryCond 1 m γ) (t : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m 1) angularMomentum (γ t) = 0 :=
  poissonBracket_anisoPowerHamiltonian_one_angularMomentum_eq_zero_of_abs_eq (N := 2)
    (by decide) m (Or.inl (angularMomentum_eq_zero_of_resonantTrajectory_one hm hγ t).1)

/-- `n = 1, A = 1`: along any trajectory starting on `x = ±y, p_x = ±p_y`, `L_z` vanishes and
`{H^{(2)}_{A=1}, L_z} = 0`. -/
theorem angularMomentum_eq_zero_of_diag_pm {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory 2 m 1 γ)
    (h0 : (posX (γ 0) = posY (γ 0) ∧ momX (γ 0) = momY (γ 0)) ∨
      (posX (γ 0) = -posY (γ 0) ∧ momX (γ 0) = -momY (γ 0))) (t : ℝ) :
    angularMomentum (γ t) = 0 ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m 1) angularMomentum (γ t) = 0 := by
  rcases h0 with ⟨hx, hp⟩ | ⟨hx, hp⟩
  · have h := diagPos_invariant_of_trajectory (N := 2) (by decide) hm hγ hx hp t
    exact ⟨h.2.2, poissonBracket_anisoPowerHamiltonian_one_angularMomentum_eq_zero_of_abs_eq
      (N := 2) (by decide) m (Or.inl h.1)⟩
  · have h := diagNeg_invariant_of_trajectory (N := 2) (by decide) hm hγ hx hp t
    exact ⟨h.2.2, poissonBracket_anisoPowerHamiltonian_one_angularMomentum_eq_zero_of_abs_eq
      (N := 2) (by decide) m (Or.inr h.1)⟩

/-- `n = 1, A = 1`: `L_z` is NOT a global integral of `H^{(2)}_{A=1}`. -/
theorem poissonBracket_quartic_one_angularMomentum_ne_zero (m : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m 1) angularMomentum (phasePoint 1 2 0 0) ≠ 0 :=
  poissonBracket_anisoPowerHamiltonian_one_angularMomentum_ne_zero (N := 2) (by decide) m

private lemma poissonBracket_const_mul_right {f g : PhaseSpace → ℝ} {c : ℝ} {z : PhaseSpace}
    (hg : DifferentiableAt ℝ g z) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        f (fun w ↦ c * g w) z =
      c * (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket f g z := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    (hg.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul, mul_neg]

/-- Phase-space representative `I^{(0)}_{1:2}` for the `1 : 2` (`A = 16`) resonance:
`I^{(0)}_{1:2}(x, y, p_x) = 2^{3/4} y (p_x^2 / m + 2 √2 x^2) + p_x^2 / m - 2 √2 x^2`. -/
noncomputable def quarticParticular12 (m : ℝ) (z : PhaseSpace) : ℝ :=
  (2 : ℝ) ^ (3 / 4 : ℝ) * posY z * (momX z ^ 2 / m + 2 * √2 * posX z ^ 2) +
    momX z ^ 2 / m - 2 * √2 * posX z ^ 2

/-- Unfolding lemma for `quarticParticular12`. -/
theorem quarticParticular12_def (m : ℝ) (z : PhaseSpace) :
    quarticParticular12 m z =
      (2 : ℝ) ^ (3 / 4 : ℝ) * posY z * (momX z ^ 2 / m + 2 * √2 * posX z ^ 2) +
        momX z ^ 2 / m - 2 * √2 * posX z ^ 2 := by rw [quarticParticular12]

@[simp]
theorem quarticParticular12_phasePoint (m x y px py : ℝ) :
    quarticParticular12 m (phasePoint x y px py) =
      (2 : ℝ) ^ (3 / 4 : ℝ) * y * (px ^ 2 / m + 2 * √2 * x ^ 2) +
        px ^ 2 / m - 2 * √2 * x ^ 2 := by
  rw [quarticParticular12_def, posX_phasePoint, posY_phasePoint, momX_phasePoint]

/-- Energy-shell agreement `I^{(0)}_{1:2} = F_{16}^{(0)}` whenever `H_x^{(2)} = 1`. -/
theorem quarticParticular12_eq_orbitPoly16_of_energy {m : ℝ} {z : PhaseSpace}
    (hEx : partialEnergyX 2 m z = 1) :
    quarticParticular12 m z = quarticOrbitPoly16 (posX z) (posY z) := by
  rw [partialEnergyX_two_eq, show momX z ^ 2 / (2 * m) = (momX z ^ 2 / m) / 2 by ring] at hEx
  have hx4 : posX z ^ 4 = 2 - momX z ^ 2 / m := by linarith
  rw [quarticParticular12_def, quarticOrbitPoly16_def, hx4]; ring

/-- Vanishing of `I^{(0)}_{1:2}` along every phase-locked `1 : 2` trajectory. -/
theorem quarticParticular12_eq_zero_of_trajectory {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : quarticResonantTrajectoryCond 2 m γ) (t : ℝ) : quarticParticular12 m (γ t) = 0 := by
  rw [quarticParticular12_eq_orbitPoly16_of_energy
    ((partialEnergyX_const_of_trajectory hγ.1 t).trans hγ.2.1),
    quarticOrbitPoly16_eq_zero_of_trajectory hm hγ t]

/-- Phase-space representative `I^{(0)}_{1:3}` for the `1 : 3` (`A = 81`) resonance:
`I^{(0)}_{1:3}(x, y, p_x) = 3y (16 - 3 (p_x^2 / m)^2) - x (16 - 16 p_x^2 / m + (p_x^2 / m)^2)`. -/
noncomputable def quarticParticular13 (m : ℝ) (z : PhaseSpace) : ℝ :=
  3 * posY z * (16 - 3 * (momX z ^ 2 / m) ^ 2) -
    posX z * (16 - 16 * (momX z ^ 2 / m) + (momX z ^ 2 / m) ^ 2)

/-- Unfolding lemma for `quarticParticular13`. -/
theorem quarticParticular13_def (m : ℝ) (z : PhaseSpace) :
    quarticParticular13 m z =
      3 * posY z * (16 - 3 * (momX z ^ 2 / m) ^ 2) -
        posX z * (16 - 16 * (momX z ^ 2 / m) + (momX z ^ 2 / m) ^ 2) := by
  rw [quarticParticular13]

@[simp]
theorem quarticParticular13_phasePoint (m x y px py : ℝ) :
    quarticParticular13 m (phasePoint x y px py) =
      3 * y * (16 - 3 * (px ^ 2 / m) ^ 2) -
        x * (16 - 16 * (px ^ 2 / m) + (px ^ 2 / m) ^ 2) := by
  rw [quarticParticular13_def, posX_phasePoint, posY_phasePoint, momX_phasePoint]

/-- Energy-shell agreement `I^{(0)}_{1:3} = F_{81}^{(0)}` whenever `H_x^{(2)} = 1`. -/
theorem quarticParticular13_eq_orbitPoly81_of_energy {m : ℝ} {z : PhaseSpace}
    (hEx : partialEnergyX 2 m z = 1) :
    quarticParticular13 m z = quarticOrbitPoly81 (posX z) (posY z) := by
  rw [partialEnergyX_two_eq, show momX z ^ 2 / (2 * m) = (momX z ^ 2 / m) / 2 by ring] at hEx
  have hx4 : posX z ^ 4 = 2 - momX z ^ 2 / m := by linarith
  have hx8 : posX z ^ 8 = (2 - momX z ^ 2 / m) ^ 2 := by
    rw [show posX z ^ 8 = (posX z ^ 4) ^ 2 by ring, hx4]
  rw [quarticParticular13_def, quarticOrbitPoly81_def, hx8, hx4]; ring

/-- Vanishing of `I^{(0)}_{1:3}` along every phase-locked `1 : 3` trajectory. -/
theorem quarticParticular13_eq_zero_of_trajectory {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : quarticResonantTrajectoryCond 3 m γ) (t : ℝ) :
    quarticParticular13 m (γ t) = 0 := by
  rw [quarticParticular13_eq_orbitPoly81_of_energy
    ((partialEnergyX_const_of_trajectory hγ.1 t).trans hγ.2.1),
    quarticOrbitPoly81_eq_zero_of_trajectory hm hγ t]

/-- Evaluate a polynomial `p ∈ ℝ[X]` after replacing `X^{4k + r}` (`r < 4`) by `w^k x^r`. -/
noncomputable def quarticReducePowFour (p : Polynomial ℝ) (w x : ℝ) : ℝ :=
  ∑ i ∈ p.support, p.coeff i * w ^ (i / 4) * x ^ (i % 4)

/-- Unfolding lemma for `quarticReducePowFour`. -/
theorem quarticReducePowFour_def (p : Polynomial ℝ) (w x : ℝ) :
    quarticReducePowFour p w x = ∑ i ∈ p.support, p.coeff i * w ^ (i / 4) * x ^ (i % 4) := by
  rw [quarticReducePowFour]

/-- On `w = x^4`, `quarticReducePowFour p (x^4) x` equals `p.eval x`. -/
theorem quarticReducePowFour_eq_eval (p : Polynomial ℝ) (x : ℝ) :
    quarticReducePowFour p (x ^ 4) x = p.eval x := by
  rw [quarticReducePowFour_def, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_assoc, ← pow_add, Nat.div_add_mod i 4]

private lemma quarticReducePowFour_eq_sum_subset (p : Polynomial ℝ) {S : Finset ℕ}
    (hS : p.support ⊆ S) (w x : ℝ) :
    quarticReducePowFour p w x = ∑ i ∈ S, p.coeff i * w ^ (i / 4) * x ^ (i % 4) :=
  quarticReducePowFour_def p w x ▸
    Finset.sum_subset hS fun _ _ hi ↦ by rw [Polynomial.notMem_support_iff.mp hi]; ring

private lemma quarticReducePowFour_add (p q : Polynomial ℝ) (w x : ℝ) :
    quarticReducePowFour (p + q) w x =
      quarticReducePowFour p w x + quarticReducePowFour q w x := by
  rw [quarticReducePowFour_eq_sum_subset (p + q) Polynomial.support_add,
    quarticReducePowFour_eq_sum_subset p Finset.subset_union_left,
    quarticReducePowFour_eq_sum_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_add]; ring

private lemma quarticReducePowFour_sub (p q : Polynomial ℝ) (w x : ℝ) :
    quarticReducePowFour (p - q) w x =
      quarticReducePowFour p w x - quarticReducePowFour q w x := by
  have hsub : (p - q).support ⊆ p.support ∪ q.support := by
    simpa only [sub_eq_add_neg, Polynomial.support_neg] using
      Polynomial.support_add (p := p) (q := -q)
  rw [quarticReducePowFour_eq_sum_subset (p - q) hsub,
    quarticReducePowFour_eq_sum_subset p Finset.subset_union_left,
    quarticReducePowFour_eq_sum_subset q Finset.subset_union_right, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_sub]; ring

private lemma quarticReducePowFour_C_mul_X_pow (a : ℝ) (k : ℕ) (w x : ℝ) :
    quarticReducePowFour (Polynomial.C a * Polynomial.X ^ k) w x =
      a * w ^ (k / 4) * x ^ (k % 4) := by
  have hsub : (Polynomial.C a * Polynomial.X ^ k).support ⊆ {k} := fun i hi ↦ by
    rw [Finset.mem_singleton]; rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul_X_pow] at hi
    split_ifs at hi with h <;> [exact h; exact absurd rfl hi]
  rw [quarticReducePowFour_eq_sum_subset _ hsub, Finset.sum_singleton,
    Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma quarticReducePowFour_C (a w x : ℝ) :
    quarticReducePowFour (Polynomial.C a) w x = a := by
  simpa using quarticReducePowFour_C_mul_X_pow a 0 w x

private lemma quarticReducePowFour_X_pow (k : ℕ) (w x : ℝ) :
    quarticReducePowFour (Polynomial.X ^ k) w x = w ^ (k / 4) * x ^ (k % 4) := by
  simpa using quarticReducePowFour_C_mul_X_pow 1 k w x

private lemma quarticReducePowFour_C_mul_X (a w x : ℝ) :
    quarticReducePowFour (Polynomial.C a * Polynomial.X) w x = a * x := by
  simpa using quarticReducePowFour_C_mul_X_pow a 1 w x

/-- General phase-space particular integral `I^{(0)}_{1:n}` on `PhaseSpace` obtained from
`quarticResonantOrbitPoly n` by the energy-shell substitution `ξ^4 ↦ 1 - p_x^2 / (2 m)`. -/
noncomputable def quarticParticularGeneral (n : ℕ) (m : ℝ) (z : PhaseSpace) : ℝ :=
  quarticDimlessY n (posY z) *
      quarticReducePowFour (Real.jacobiCnMulDen (1 / √2) n)
        (1 - momX z ^ 2 / (2 * m)) (quarticDimlessX (posX z)) -
    quarticReducePowFour (Real.jacobiCnMulNum (1 / √2) n)
      (1 - momX z ^ 2 / (2 * m)) (quarticDimlessX (posX z))

/-- Unfolding lemma for `quarticParticularGeneral`. -/
theorem quarticParticularGeneral_def (n : ℕ) (m : ℝ) (z : PhaseSpace) :
    quarticParticularGeneral n m z =
      quarticDimlessY n (posY z) *
          quarticReducePowFour (Real.jacobiCnMulDen (1 / √2) n)
            (1 - momX z ^ 2 / (2 * m)) (quarticDimlessX (posX z)) -
        quarticReducePowFour (Real.jacobiCnMulNum (1 / √2) n)
          (1 - momX z ^ 2 / (2 * m)) (quarticDimlessX (posX z)) := by
  rw [quarticParticularGeneral]

@[simp]
theorem quarticParticularGeneral_phasePoint (n : ℕ) (m x y px py : ℝ) :
    quarticParticularGeneral n m (phasePoint x y px py) =
      quarticDimlessY n y *
          quarticReducePowFour (Real.jacobiCnMulDen (1 / √2) n)
            (1 - px ^ 2 / (2 * m)) (quarticDimlessX x) -
        quarticReducePowFour (Real.jacobiCnMulNum (1 / √2) n)
          (1 - px ^ 2 / (2 * m)) (quarticDimlessX x) := by
  rw [quarticParticularGeneral_def, posX_phasePoint, posY_phasePoint, momX_phasePoint]

/-- Exact global relation `I^{(0)}_{1:2} = 4 * quarticParticularGeneral 2` on `PhaseSpace`. -/
theorem quarticParticular12_eq_four_mul_general (m : ℝ) (z : PhaseSpace) :
    quarticParticular12 m z = 4 * quarticParticularGeneral 2 m z := by
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [quarticParticular12_def, quarticParticularGeneral_def, jacobiCnMulDen_two_lemniscatic_eq,
    jacobiCnMulNum_two_lemniscatic_eq, quarticReducePowFour_sub, quarticReducePowFour_add,
    quarticReducePowFour_C, quarticReducePowFour_X_pow, quarticReducePowFour_C_mul_X_pow,
    quarticReducePowFour_sub, quarticReducePowFour_add, quarticReducePowFour_C_mul_X_pow,
    quarticReducePowFour_X_pow, quarticReducePowFour_C]
  norm_num
  rw [quarticDimlessX_def, quarticDimlessY_def, div_pow, two_rpow_quarter_pow_two,
    two_rpow_three_quarters_eq]
  simp only [Nat.cast_ofNat]; field_simp [h2, (sqrt_pos.mpr two_pos).ne']
  ring_nf; rw [sq_sqrt zero_le_two]; ring

/-- Exact global relation `I^{(0)}_{1:3} = 16 * 2^{1/4} * quarticParticularGeneral 3`
on `PhaseSpace`. -/
theorem quarticParticular13_eq_mul_general (m : ℝ) (z : PhaseSpace) :
    quarticParticular13 m z = 16 * (2 : ℝ) ^ (1 / 4 : ℝ) * quarticParticularGeneral 3 m z := by
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [quarticParticular13_def, quarticParticularGeneral_def, jacobiCnMulDen_three_lemniscatic_eq,
    jacobiCnMulNum_three_lemniscatic_eq, quarticReducePowFour_sub, quarticReducePowFour_add,
    quarticReducePowFour_C, quarticReducePowFour_C_mul_X_pow, quarticReducePowFour_C_mul_X_pow,
    quarticReducePowFour_add, quarticReducePowFour_add, quarticReducePowFour_C_mul_X,
    quarticReducePowFour_C_mul_X_pow, quarticReducePowFour_C_mul_X_pow]
  norm_num; rw [quarticDimlessX_def, quarticDimlessY_def]; simp only [Nat.cast_ofNat]
  field_simp [h2]; ring

/-- Energy-shell agreement `quarticParticularGeneral n m z = quarticResonantOrbitPoly n x y`
whenever `H_x^{(2)}(z) = 1`. -/
theorem quarticParticularGeneral_eq_resonantOrbitPoly_of_energy (n : ℕ) {m : ℝ} {z : PhaseSpace}
    (hEx : partialEnergyX 2 m z = 1) :
    quarticParticularGeneral n m z = quarticResonantOrbitPoly n (posX z) (posY z) := by
  rw [partialEnergyX_two_eq] at hEx
  have hw : 1 - momX z ^ 2 / (2 * m) = quarticDimlessX (posX z) ^ 4 := by
    rw [quarticDimlessX_pow_four]; linarith
  rw [quarticParticularGeneral_def, quarticResonantOrbitPoly_def, hw,
    quarticReducePowFour_eq_eval, quarticReducePowFour_eq_eval]

/-- Vanishing of `quarticParticularGeneral n m` along every phase-locked `1 : n` trajectory. -/
theorem quarticParticularGeneral_eq_zero_of_trajectory {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : quarticResonantTrajectoryCond n m γ) (t : ℝ) :
    quarticParticularGeneral n m (γ t) = 0 := by
  rw [quarticParticularGeneral_eq_resonantOrbitPoly_of_energy n
    ((partialEnergyX_const_of_trajectory hγ.1 t).trans hγ.2.1),
    quarticResonantOrbitPoly_eq_zero_of_trajectory hn hm hγ t]

private lemma hasFDerivAt_quarticReducePowFour_shell (p : Polynomial ℝ) (m : ℝ)
    (z : PhaseSpace) :
    HasFDerivAt (fun v : PhaseSpace ↦
        quarticReducePowFour p (1 - momX v ^ 2 / (2 * m)) (quarticDimlessX (posX v)))
      ((∑ i ∈ p.support, p.coeff i * (1 - momX z ^ 2 / (2 * m)) ^ (i / 4) * ((i % 4 : ℕ) : ℝ) *
          quarticDimlessX (posX z) ^ (i % 4 - 1) * (2 : ℝ) ^ (-1 / 4 : ℝ)) • posXCLM +
        (momX z * ∑ i ∈ p.support, -(p.coeff i * quarticDimlessX (posX z) ^ (i % 4) *
          ((i / 4 : ℕ) : ℝ) * (1 - momX z ^ 2 / (2 * m)) ^ (i / 4 - 1) / m)) • momXCLM) z := by
  have hw : HasFDerivAt (fun v : PhaseSpace ↦ 1 - momX v ^ 2 / (2 * m))
      ((-(momX z / m)) • momXCLM) z :=
    ((((hasFDerivAt_momX z).pow 2).const_mul (-(1 / (2 * m)))).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring) |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring)
  have hxi : HasFDerivAt (fun v : PhaseSpace ↦ quarticDimlessX (posX v))
      ((2 : ℝ) ^ (-1 / 4 : ℝ) • posXCLM) z :=
    ((hasFDerivAt_posX z).const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp; rw [quarticDimlessX_def, div_eq_mul_inv, show (2 : ℝ) ^ (-1 / 4 : ℝ) =
        ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ by rw [← rpow_neg zero_le_two]; norm_num]; ring)
  refine ((HasFDerivAt.sum fun i (_ : i ∈ p.support) ↦
      ((hw.pow (i / 4)).const_mul (p.coeff i)).mul (hxi.pow (i % 4))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp only [Finset.sum_apply, Pi.mul_apply, quarticReducePowFour_def])).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Global Fréchet derivative of `quarticParticularGeneral n m` in `innerSL` coprod form. -/
theorem hasFDerivAt_quarticParticularGeneral (n : ℕ) (m : ℝ) (z : PhaseSpace) :
    let w := 1 - momX z ^ 2 / (2 * m)
    let xi := quarticDimlessX (posX z)
    let dx := fun p : Polynomial ℝ ↦ ∑ i ∈ p.support,
      p.coeff i * w ^ (i / 4) * ((i % 4 : ℕ) : ℝ) * xi ^ (i % 4 - 1) * (2 : ℝ) ^ (-1 / 4 : ℝ)
    let dp := fun p : Polynomial ℝ ↦ ∑ i ∈ p.support,
      -(p.coeff i * xi ^ (i % 4) * ((i / 4 : ℕ) : ℝ) * w ^ (i / 4 - 1) / m)
    let ax := quarticDimlessY n (posY z) * dx (Real.jacobiCnMulDen (1 / √2) n) -
      dx (Real.jacobiCnMulNum (1 / √2) n)
    let ay := (n : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) *
      quarticReducePowFour (Real.jacobiCnMulDen (1 / √2) n) w xi
    let bpx := momX z * (quarticDimlessY n (posY z) * dp (Real.jacobiCnMulDen (1 / √2) n) -
      dp (Real.jacobiCnMulNum (1 / √2) n))
    HasFDerivAt (quarticParticularGeneral n m)
      ((innerSL ℝ (WithLp.toLp 2 ![ax, ay])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![bpx, 0]))) z := by
  intro w xi dx dp ax ay bpx
  have hy : HasFDerivAt (fun v : PhaseSpace ↦ quarticDimlessY n (posY v))
      (((n : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ)) • posYCLM) z :=
    ((hasFDerivAt_posY z).const_mul _).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; rw [quarticDimlessY_def]; ring)
  refine hasFDerivAt_of_partials (((hy.mul (hasFDerivAt_quarticReducePowFour_shell _ m z)).sub
    (hasFDerivAt_quarticReducePowFour_shell _ m z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; rw [quarticParticularGeneral_def]) |>.congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ax, ay, bpx, dx, dp, w, xi]
        ring))

/-- Particular conservation `{H^{(2)}_{A=n^4}, I^{(0)}_{1:n}}(γ(t)) = 0` along every
phase-locked `1 : n` trajectory. -/
theorem poissonBracket_quartic_quarticParticularGeneral_eq_zero_of_trajectory {n : ℕ} (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace} (hγ : quarticResonantTrajectoryCond n m γ) (t : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m ((n : ℝ) ^ 4)) (quarticParticularGeneral n m) (γ t) = 0 :=
  poissonBracket_eq_zero_of_const_zero hγ.1
    (quarticParticularGeneral_eq_zero_of_trajectory hn hm hγ)
    (hasFDerivAt_quarticParticularGeneral n m (γ t)).differentiableAt

private lemma jacobiCnMulDen_eval_one (k : ℝ) (n : ℕ) :
    (Real.jacobiCnMulDen k n).eval 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Real.jacobiCnMulDen_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, ih]; ring

/-- Exact non-zero Poisson bracket of `quarticParticularGeneral n m` at the off-resonant point
`(2^{1/4}, 0, 0, 1)`. -/
theorem poissonBracket_quartic_quarticParticularGeneral_witness (n : ℕ) (m : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m ((n : ℝ) ^ 4)) (quarticParticularGeneral n m)
        (phasePoint ((2 : ℝ) ^ (1 / 4 : ℝ)) 0 0 1) =
      -((n : ℝ) / (m * (2 : ℝ) ^ (1 / 4 : ℝ))) := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_anisoPowerHamiltonian 2 m _ _)
    (hasFDerivAt_quarticParticularGeneral n m _)]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, posX_phasePoint, posY_phasePoint, momX_phasePoint,
    momY_phasePoint, zero_mul, mul_zero, zero_pow two_ne_zero, zero_div, sub_zero, add_zero,
    zero_add]
  have hden1 : quarticReducePowFour (Real.jacobiCnMulDen (1 / √2) n) 1 1 = 1 := by
    simpa [one_pow, jacobiCnMulDen_eval_one] using
      quarticReducePowFour_eq_eval (Real.jacobiCnMulDen (1 / √2) n) 1
  rw [quarticDimlessX_def, div_self (rpow_pos_of_pos two_pos _).ne', hden1, mul_one]; ring

/-- Global non-globality of `I^{(0)}_{1:n}` for every `n ≥ 1` and `m ≠ 0`:
`{H^{(2)}_{A=n^4}, I^{(0)}_{1:n}}(2^{1/4}, 0, 0, 1) ≠ 0`. -/
theorem poissonBracket_quartic_quarticParticularGeneral_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {m : ℝ} (hm : m ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m ((n : ℝ) ^ 4)) (quarticParticularGeneral n m)
      (phasePoint ((2 : ℝ) ^ (1 / 4 : ℝ)) 0 0 1) ≠ 0 := by
  rw [poissonBracket_quartic_quarticParticularGeneral_witness, neg_ne_zero]
  exact div_ne_zero (Nat.cast_pos.mpr hn).ne'
    (mul_ne_zero hm (rpow_pos_of_pos two_pos _).ne')

private lemma poissonBracket_scale_particular {n : ℕ} {m c : ℝ} {f : PhaseSpace → ℝ}
    (hf : ∀ z, f z = c * quarticParticularGeneral n m z) (z : PhaseSpace) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m ((n : ℝ) ^ 4)) f z =
      c * (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m ((n : ℝ) ^ 4)) (quarticParticularGeneral n m) z := by
  rw [funext hf,
    poissonBracket_const_mul_right (hasFDerivAt_quarticParticularGeneral n m z).differentiableAt]

/-- Particular conservation `{H^{(2)}_{A=16}, I^{(0)}_{1:2}}(γ(t)) = 0` along every phase-locked
`1 : 2` trajectory. -/
theorem poissonBracket_quartic_quarticParticular12_eq_zero_of_trajectory {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : quarticResonantTrajectoryCond 2 m γ) (t : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m ((2 : ℝ) ^ 4)) (quarticParticular12 m) (γ t) = 0 := by
  rw [show (2 : ℝ) ^ 4 = ((2 : ℕ) : ℝ) ^ 4 by norm_num,
    poissonBracket_scale_particular (quarticParticular12_eq_four_mul_general m),
    poissonBracket_quartic_quarticParticularGeneral_eq_zero_of_trajectory (by decide) hm hγ t,
    mul_zero]

/-- Non-globality witness for `I^{(0)}_{1:2}`:
`{H^{(2)}_{A=16}, I^{(0)}_{1:2}}(2^{1/4}, 0, 0, 1) ≠ 0` for `m ≠ 0`. -/
theorem poissonBracket_quartic_quarticParticular12_ne_zero {m : ℝ} (hm : m ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m ((2 : ℝ) ^ 4)) (quarticParticular12 m)
      (phasePoint ((2 : ℝ) ^ (1 / 4 : ℝ)) 0 0 1) ≠ 0 := by
  rw [show (2 : ℝ) ^ 4 = ((2 : ℕ) : ℝ) ^ 4 by norm_num,
    poissonBracket_scale_particular (quarticParticular12_eq_four_mul_general m)]
  exact mul_ne_zero (by norm_num)
    (poissonBracket_quartic_quarticParticularGeneral_ne_zero (by decide) hm)

/-- Particular conservation `{H^{(2)}_{A=81}, I^{(0)}_{1:3}}(γ(t)) = 0` along every phase-locked
`1 : 3` trajectory. -/
theorem poissonBracket_quartic_quarticParticular13_eq_zero_of_trajectory {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : quarticResonantTrajectoryCond 3 m γ) (t : ℝ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m ((3 : ℝ) ^ 4)) (quarticParticular13 m) (γ t) = 0 := by
  rw [show (3 : ℝ) ^ 4 = ((3 : ℕ) : ℝ) ^ 4 by norm_num,
    poissonBracket_scale_particular (quarticParticular13_eq_mul_general m),
    poissonBracket_quartic_quarticParticularGeneral_eq_zero_of_trajectory (by decide) hm hγ t,
    mul_zero]

/-- Non-globality witness for `I^{(0)}_{1:3}`:
`{H^{(2)}_{A=81}, I^{(0)}_{1:3}}(2^{1/4}, 0, 0, 1) ≠ 0` for `m ≠ 0`. -/
theorem poissonBracket_quartic_quarticParticular13_ne_zero {m : ℝ} (hm : m ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian 2 m ((3 : ℝ) ^ 4)) (quarticParticular13 m)
      (phasePoint ((2 : ℝ) ^ (1 / 4 : ℝ)) 0 0 1) ≠ 0 := by
  rw [show (3 : ℝ) ^ 4 = ((3 : ℕ) : ℝ) ^ 4 by norm_num,
    poissonBracket_scale_particular (quarticParticular13_eq_mul_general m)]
  exact mul_ne_zero (by positivity)
    (poissonBracket_quartic_quarticParticularGeneral_ne_zero (by decide) hm)

end Papers.arxiv_2606_25145
