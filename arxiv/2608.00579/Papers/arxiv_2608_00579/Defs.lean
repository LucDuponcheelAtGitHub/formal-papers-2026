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

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Core RSJ Model Definitions, Symmetries, and Fold Regimes

This module defines the fundamental functions, differential equations, potentials, regular
planar linear system, critical curve branches, fold points, and parameter-space regime
classifications for the resistively shunted Josephson junction (RSJ) model studied in
`main.tex` (`arXiv:2608.00579v3`).

## Main declarations

* `Papers.arxiv_2608_00579.rsjForce`, `Papers.arxiv_2608_00579.rsjFPlus`,
  `Papers.arxiv_2608_00579.rsjFMinus` (and complex extensions `rsjForceC`, `rsjFPlusC`,
  `rsjFMinusC`): driving force $q(\tau) = B + A\cos\tau$ and coefficients $f_\pm(\tau)$.
* `Papers.arxiv_2608_00579.rsjPotentialZero`, `Papers.arxiv_2608_00579.rsjGaugePotential`,
  `Papers.arxiv_2608_00579.rsjPotential`, `Papers.arxiv_2608_00579.rsjClassicalMomentum`,
  `Papers.arxiv_2608_00579.rsjActionIntegrand`, `Papers.arxiv_2608_00579.rsjLinearMatrix`:
  Schrödinger potentials, classical momentum, action integrand, and $2\times 2$ regular matrix.
* `Papers.arxiv_2608_00579.rsjTorus_shift_equiv`, `Papers.arxiv_2608_00579.rsjRiccati_of_torus`,
  `Papers.arxiv_2608_00579.rsjRiccati_mirror_symm`,
  `Papers.arxiv_2608_00579.rsjRiccati_inv_symm`: half-angle Riccati reduction and symmetries.
* `Papers.arxiv_2608_00579.rsjStableBranch`, `Papers.arxiv_2608_00579.rsjUnstableBranch`,
  `Papers.arxiv_2608_00579.rsjFoldMinus`, `Papers.arxiv_2608_00579.rsjFoldPlus`: critical
  branches and real fold points.
* `Papers.arxiv_2608_00579.IsTwoFoldRegime`, `Papers.arxiv_2608_00579.IsSingleFoldRegime`,
  `Papers.arxiv_2608_00579.IsNoFoldDiamond`, `Papers.arxiv_2608_00579.IsNoFoldTails`,
  `Papers.arxiv_2608_00579.IsNoFoldRegime`, `Papers.arxiv_2608_00579.rsjComplexFoldTailPlus`,
  `Papers.arxiv_2608_00579.rsjComplexFoldTailMinus`,
  `Papers.arxiv_2608_00579.rsjComplexFoldDiamondPlus`,
  `Papers.arxiv_2608_00579.rsjComplexFoldDiamondMinus`: complete regime partition and real/complex
  fold-point root theorems.

## Source correspondence

* `main.tex` (`\label{eq:RSJ-model}`,
  and lines 366–375).

## Formalization Notes

* On `main.tex:374`, the `NFP-c` complex fold-point formula writes `\arccosh((1\mp B)/A)`,
  which fails to solve `B + A \cos \tau_\pm = \mp 1` (e.g., at `A = 0.3, B = 0.2`);
  `rsjComplexFoldDiamondPlus` and `rsjComplexFoldDiamondMinus` use the corrected argument
  `(1 \pm B) / |A|`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real Pointwise

/-! ### 1. RSJ driving term and coefficients -/

/-- Time-periodic driving force `q(τ) = B + A * cos τ` in the RSJ model. -/
def rsjForce (A B τ : ℝ) : ℝ := B + A * Real.cos τ

/-- Unfolding definition of `rsjForce`. -/
theorem rsjForce_def : rsjForce = fun A B τ ↦ B + A * Real.cos τ := by
  unfold rsjForce; rfl

/-- Pointwise evaluation of `rsjForce`. -/
@[simp] theorem rsjForce_apply (A B τ : ℝ) : rsjForce A B τ = B + A * Real.cos τ := by
  unfold rsjForce; rfl

/-- Complexified driving force `q(τ) = B + A * cos τ` on `ℂ`. -/
def rsjForceC (A B : ℝ) (τ : ℂ) : ℂ := (B : ℂ) + (A : ℂ) * Complex.cos τ

/-- Unfolding definition of `rsjForceC`. -/
theorem rsjForceC_def :
    rsjForceC = fun (A B : ℝ) (τ : ℂ) ↦ (B : ℂ) + (A : ℂ) * Complex.cos τ := by
  unfold rsjForceC; rfl

/-- Pointwise evaluation of `rsjForceC`. -/
@[simp] theorem rsjForceC_apply (A B : ℝ) (τ : ℂ) :
    rsjForceC A B τ = (B : ℂ) + (A : ℂ) * Complex.cos τ := by
  unfold rsjForceC; rfl

theorem rsjForceC_ofReal (A B τ : ℝ) : rsjForceC A B (τ : ℂ) = (rsjForce A B τ : ℂ) := by
  simp [Complex.ofReal_cos]

/-- Upper Riccati coefficient `f₊(τ) = (1 + B + A cos τ) / 2`. -/
def rsjFPlus (A B τ : ℝ) : ℝ := (1 + (B + A * Real.cos τ)) / 2

/-- Unfolding definition of `rsjFPlus`. -/
theorem rsjFPlus_def : rsjFPlus = fun A B τ ↦ (1 + (B + A * Real.cos τ)) / 2 := by
  unfold rsjFPlus; rfl

/-- Pointwise evaluation of `rsjFPlus`. -/
@[simp] theorem rsjFPlus_apply (A B τ : ℝ) : rsjFPlus A B τ = (1 + (B + A * Real.cos τ)) / 2 := by
  unfold rsjFPlus; rfl

/-- Expression of `rsjFPlus` in terms of `rsjForce`. -/
theorem rsjFPlus_eq_force (A B τ : ℝ) : rsjFPlus A B τ = (1 + rsjForce A B τ) / 2 := by
  unfold rsjFPlus rsjForce; rfl

/-- Lower Riccati coefficient `f₋(τ) = (1 - B - A cos τ) / 2`. -/
def rsjFMinus (A B τ : ℝ) : ℝ := (1 - (B + A * Real.cos τ)) / 2

/-- Unfolding definition of `rsjFMinus`. -/
theorem rsjFMinus_def : rsjFMinus = fun A B τ ↦ (1 - (B + A * Real.cos τ)) / 2 := by
  unfold rsjFMinus; rfl

/-- Pointwise evaluation of `rsjFMinus`. -/
@[simp] theorem rsjFMinus_apply (A B τ : ℝ) : rsjFMinus A B τ = (1 - (B + A * Real.cos τ)) / 2 := by
  unfold rsjFMinus; rfl

/-- Expression of `rsjFMinus` in terms of `rsjForce`. -/
theorem rsjFMinus_eq_force (A B τ : ℝ) : rsjFMinus A B τ = (1 - rsjForce A B τ) / 2 := by
  unfold rsjFMinus rsjForce; rfl

/-- Complexified upper Riccati coefficient `f₊(τ)` on `ℂ`. -/
def rsjFPlusC (A B : ℝ) (τ : ℂ) : ℂ := (1 + ((B : ℂ) + (A : ℂ) * Complex.cos τ)) / 2

/-- Unfolding definition of `rsjFPlusC`. -/
theorem rsjFPlusC_def :
    rsjFPlusC = fun (A B : ℝ) (τ : ℂ) ↦ (1 + ((B : ℂ) + (A : ℂ) * Complex.cos τ)) / 2 := by
  unfold rsjFPlusC; rfl

/-- Pointwise evaluation of `rsjFPlusC`. -/
@[simp] theorem rsjFPlusC_apply (A B : ℝ) (τ : ℂ) :
    rsjFPlusC A B τ = (1 + ((B : ℂ) + (A : ℂ) * Complex.cos τ)) / 2 := by
  unfold rsjFPlusC; rfl

/-- Complexified lower Riccati coefficient `f₋(τ)` on `ℂ`. -/
def rsjFMinusC (A B : ℝ) (τ : ℂ) : ℂ := (1 - ((B : ℂ) + (A : ℂ) * Complex.cos τ)) / 2

/-- Unfolding definition of `rsjFMinusC`. -/
theorem rsjFMinusC_def :
    rsjFMinusC = fun (A B : ℝ) (τ : ℂ) ↦ (1 - ((B : ℂ) + (A : ℂ) * Complex.cos τ)) / 2 := by
  unfold rsjFMinusC; rfl

/-- Pointwise evaluation of `rsjFMinusC`. -/
@[simp] theorem rsjFMinusC_apply (A B : ℝ) (τ : ℂ) :
    rsjFMinusC A B τ = (1 - ((B : ℂ) + (A : ℂ) * Complex.cos τ)) / 2 := by
  unfold rsjFMinusC; rfl

theorem rsjFPlus_add_rsjFMinus (A B τ : ℝ) : rsjFPlus A B τ + rsjFMinus A B τ = 1 := by
  simp only [rsjFPlus_apply, rsjFMinus_apply]; ring

theorem rsjFPlus_sub_rsjFMinus (A B τ : ℝ) :
    rsjFPlus A B τ - rsjFMinus A B τ = rsjForce A B τ := by
  simp only [rsjFPlus_apply, rsjFMinus_apply, rsjForce_apply]; ring

theorem rsjFPlus_mul_rsjFMinus (A B τ : ℝ) :
    rsjFMinus A B τ * rsjFPlus A B τ = (1 - rsjForce A B τ ^ 2) / 4 := by
  simp only [rsjFPlus_apply, rsjFMinus_apply, rsjForce_apply]; ring

theorem rsjFPlusC_add_rsjFMinusC (A B : ℝ) (τ : ℂ) : rsjFPlusC A B τ + rsjFMinusC A B τ = 1 := by
  simp only [rsjFPlusC_apply, rsjFMinusC_apply]; ring

theorem rsjFPlusC_mul_rsjFMinusC (A B : ℝ) (τ : ℂ) :
    rsjFMinusC A B τ * rsjFPlusC A B τ = (1 - rsjForceC A B τ ^ 2) / 4 := by
  simp only [rsjFPlusC_apply, rsjFMinusC_apply, rsjForceC_apply]; ring

theorem rsjForce_neg (A B τ : ℝ) : rsjForce A B (-τ) = rsjForce A B τ := by
  simp [Real.cos_neg]

theorem rsjFPlus_neg (A B τ : ℝ) : rsjFPlus A B (-τ) = rsjFPlus A B τ := by
  simp [Real.cos_neg]

theorem rsjFMinus_neg (A B τ : ℝ) : rsjFMinus A B (-τ) = rsjFMinus A B τ := by
  simp [Real.cos_neg]

theorem rsjForce_periodic (A B : ℝ) : Function.Periodic (rsjForce A B) (2 * π) := fun τ ↦ by
  simp [Real.cos_add_two_pi]

theorem rsjFPlus_periodic (A B : ℝ) : Function.Periodic (rsjFPlus A B) (2 * π) := fun τ ↦ by
  simp [Real.cos_add_two_pi]

theorem rsjFMinus_periodic (A B : ℝ) : Function.Periodic (rsjFMinus A B) (2 * π) := fun τ ↦ by
  simp [Real.cos_add_two_pi]

theorem rsjForce_neg_B_pi_sub (A B τ : ℝ) : rsjForce A (-B) (π - τ) = -rsjForce A B τ := by
  simp [Real.cos_pi_sub]; ring

theorem rsjFPlus_neg_B_pi_sub (A B τ : ℝ) : rsjFPlus A (-B) (π - τ) = rsjFMinus A B τ := by
  simp [Real.cos_pi_sub]; ring

theorem rsjFMinus_neg_B_pi_sub (A B τ : ℝ) : rsjFMinus A (-B) (π - τ) = rsjFPlus A B τ := by
  simp [Real.cos_pi_sub]; ring

theorem rsjForce_neg_A_add_pi (A B τ : ℝ) : rsjForce (-A) B (τ + π) = rsjForce A B τ := by
  simp [Real.cos_add_pi]

theorem rsjFPlus_neg_A_add_pi (A B τ : ℝ) : rsjFPlus (-A) B (τ + π) = rsjFPlus A B τ := by
  simp [Real.cos_add_pi]

theorem rsjFMinus_neg_A_add_pi (A B τ : ℝ) : rsjFMinus (-A) B (τ + π) = rsjFMinus A B τ := by
  simp [Real.cos_add_pi]

theorem hasDerivAt_rsjForce (A B τ : ℝ) :
    HasDerivAt (rsjForce A B) (-A * Real.sin τ) τ := by
  have h : HasDerivAt (fun t ↦ B + A * Real.cos t) (0 + A * (-Real.sin τ)) τ :=
    (hasDerivAt_const τ B).add ((Real.hasDerivAt_cos τ).const_mul A)
  simpa [rsjForce_def] using h.congr_deriv (by ring)

theorem hasDerivAt_rsjFPlus (A B τ : ℝ) :
    HasDerivAt (rsjFPlus A B) (-(A / 2) * Real.sin τ) τ := by
  have h : HasDerivAt (fun t ↦ (1 + (B + A * Real.cos t)) / 2)
      ((0 + (0 + A * (-Real.sin τ))) / 2) τ :=
    ((hasDerivAt_const τ 1).add ((hasDerivAt_const τ B).add
      ((Real.hasDerivAt_cos τ).const_mul A))).div_const 2
  simpa [rsjFPlus_def] using h.congr_deriv (by ring)

theorem hasDerivAt_rsjFMinus (A B τ : ℝ) :
    HasDerivAt (rsjFMinus A B) ((A / 2) * Real.sin τ) τ := by
  have h : HasDerivAt (fun t ↦ (1 - (B + A * Real.cos t)) / 2)
      ((0 - (0 + A * (-Real.sin τ))) / 2) τ :=
    ((hasDerivAt_const τ 1).sub ((hasDerivAt_const τ B).add
      ((Real.hasDerivAt_cos τ).const_mul A))).div_const 2
  simpa [rsjFMinus_def] using h.congr_deriv (by ring)

theorem deriv_rsjFPlus (A B τ : ℝ) : deriv (rsjFPlus A B) τ = -(A / 2) * Real.sin τ :=
  (hasDerivAt_rsjFPlus A B τ).deriv

theorem deriv_rsjFMinus (A B τ : ℝ) : deriv (rsjFMinus A B) τ = (A / 2) * Real.sin τ :=
  (hasDerivAt_rsjFMinus A B τ).deriv

theorem deriv_deriv_rsjFPlus (A B τ : ℝ) :
    deriv (deriv (rsjFPlus A B)) τ = -(A / 2) * Real.cos τ := by
  have hfun : deriv (rsjFPlus A B) = fun t ↦ -(A / 2) * Real.sin t := funext (deriv_rsjFPlus A B)
  have h := (Real.hasDerivAt_sin τ).const_mul (-(A / 2))
  rw [hfun]
  exact h.deriv

theorem contDiff_rsjFPlus (A B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rsjFPlus A B) := by
  have h : rsjFPlus A B = fun t ↦ (1 + (B + A * Real.cos t)) / 2 := funext (rsjFPlus_apply A B)
  rw [h]
  exact ((contDiff_const.add (contDiff_const.add
    (contDiff_const.mul Real.contDiff_cos)))).div_const 2

theorem contDiff_rsjFMinus (A B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rsjFMinus A B) := by
  have h : rsjFMinus A B = fun t ↦ (1 - (B + A * Real.cos t)) / 2 := funext (rsjFMinus_apply A B)
  rw [h]
  exact ((contDiff_const.sub (contDiff_const.add
    (contDiff_const.mul Real.contDiff_cos)))).div_const 2

/-! ### 2. Potentials, classical momentum, and regular linear system -/

/-- Classical Schrödinger potential `V₀(τ) = f₋(τ) * f₊(τ)`. -/
def rsjPotentialZero (A B τ : ℝ) : ℝ := rsjFMinus A B τ * rsjFPlus A B τ

/-- Unfolding definition of `rsjPotentialZero`. -/
theorem rsjPotentialZero_def :
    rsjPotentialZero = fun A B τ ↦ rsjFMinus A B τ * rsjFPlus A B τ := by
  unfold rsjPotentialZero; rfl

/-- Explicit algebraic form of `rsjPotentialZero`. -/
@[simp] theorem rsjPotentialZero_apply (A B τ : ℝ) :
    rsjPotentialZero A B τ = (1 - (B + A * Real.cos τ) ^ 2) / 4 := by
  unfold rsjPotentialZero
  rw [rsjFPlus_mul_rsjFMinus, rsjForce_apply]

/-- Complexified classical potential `V₀(τ) = f₋(τ) * f₊(τ)` on `ℂ`. -/
def rsjPotentialZeroC (A B : ℝ) (τ : ℂ) : ℂ := rsjFMinusC A B τ * rsjFPlusC A B τ

/-- Unfolding definition of `rsjPotentialZeroC`. -/
theorem rsjPotentialZeroC_def :
    rsjPotentialZeroC = fun (A B : ℝ) (τ : ℂ) ↦ rsjFMinusC A B τ * rsjFPlusC A B τ := by
  unfold rsjPotentialZeroC; rfl

@[simp] theorem rsjPotentialZeroC_apply (A B : ℝ) (τ : ℂ) :
    rsjPotentialZeroC A B τ = (1 - ((B : ℂ) + (A : ℂ) * Complex.cos τ) ^ 2) / 4 := by
  unfold rsjPotentialZeroC
  rw [rsjFPlusC_mul_rsjFMinusC, rsjForceC_apply]

/-- Quantum gauge potential `U(τ) = (3/4)(f₊'/f₊)² - f₊''/(2 f₊)` arising from `x = √f₊ ψ`. -/
def rsjGaugePotential (A B τ : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (deriv (rsjFPlus A B) τ / rsjFPlus A B τ) ^ 2 -
    deriv (deriv (rsjFPlus A B)) τ / (2 * rsjFPlus A B τ)

/-- Unfolding definition of `rsjGaugePotential`. -/
theorem rsjGaugePotential_def :
    rsjGaugePotential = fun A B τ ↦
      (3 / 4 : ℝ) * (deriv (rsjFPlus A B) τ / rsjFPlus A B τ) ^ 2 -
        deriv (deriv (rsjFPlus A B)) τ / (2 * rsjFPlus A B τ) := by
  unfold rsjGaugePotential; rfl

/-- Explicit trigonometric formula for `rsjGaugePotential`. -/
theorem rsjGaugePotential_eq_trig (A B τ : ℝ) :
    rsjGaugePotential A B τ =
      (3 / 16 : ℝ) * (A * Real.sin τ) ^ 2 / rsjFPlus A B τ ^ 2 +
        (A * Real.cos τ) / (4 * rsjFPlus A B τ) := by
  unfold rsjGaugePotential
  rw [deriv_rsjFPlus, deriv_deriv_rsjFPlus]
  ring

/-- Full Schrödinger potential `V(τ) = V₀(τ) + ω² U(τ)`. -/
def rsjPotential (A B ω τ : ℝ) : ℝ := rsjPotentialZero A B τ + ω ^ 2 * rsjGaugePotential A B τ

/-- Unfolding definition of `rsjPotential`. -/
theorem rsjPotential_def :
    rsjPotential = fun A B ω τ ↦ rsjPotentialZero A B τ + ω ^ 2 * rsjGaugePotential A B τ := by
  unfold rsjPotential; rfl

/-- Evaluation of `rsjPotential`. -/
theorem rsjPotential_apply (A B ω τ : ℝ) :
    rsjPotential A B ω τ = rsjPotentialZero A B τ + ω ^ 2 * rsjGaugePotential A B τ := by
  unfold rsjPotential; rfl

/-- Classical momentum `p₀(τ) = √(-V₀(τ)) = √(-f₋(τ) f₊(τ))`. -/
def rsjClassicalMomentum (A B τ : ℝ) : ℝ := Real.sqrt (-rsjPotentialZero A B τ)

/-- Unfolding definition of `rsjClassicalMomentum`. -/
theorem rsjClassicalMomentum_def :
    rsjClassicalMomentum = fun A B τ ↦ Real.sqrt (-rsjPotentialZero A B τ) := by
  unfold rsjClassicalMomentum; rfl

@[simp] theorem rsjClassicalMomentum_apply (A B τ : ℝ) :
    rsjClassicalMomentum A B τ = Real.sqrt (-((1 - (B + A * Real.cos τ) ^ 2) / 4)) := by
  unfold rsjClassicalMomentum; simp

/-- Action 1-form integrand `2 √(f₋(τ) f₊(τ)) = √(1 - (B + A cos τ)²)`. -/
def rsjActionIntegrand (A B τ : ℝ) : ℝ := 2 * Real.sqrt (rsjFMinus A B τ * rsjFPlus A B τ)

/-- Unfolding definition of `rsjActionIntegrand`. -/
theorem rsjActionIntegrand_def :
    rsjActionIntegrand = fun A B τ ↦ 2 * Real.sqrt (rsjFMinus A B τ * rsjFPlus A B τ) := by
  unfold rsjActionIntegrand; rfl

theorem rsjActionIntegrand_eq_sqrt (A B τ : ℝ) :
    rsjActionIntegrand A B τ = Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) := by
  unfold rsjActionIntegrand
  rw [rsjFPlus_mul_rsjFMinus, rsjForce_apply]
  have h2 : (2 : ℝ) = Real.sqrt 4 := by norm_num
  rw [h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1; ring

/-- Trace-free `2 × 2` coefficient matrix `C(τ) / ω` of the regular linear system
`Y' = (C(τ) / ω) Y`. -/
def rsjLinearMatrix (A B ω τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then rsjFPlus A B τ / ω
    else if i = 1 ∧ j = 0 then rsjFMinus A B τ / ω
    else 0

/-- Unfolding definition of `rsjLinearMatrix`. -/
theorem rsjLinearMatrix_def :
    rsjLinearMatrix = fun A B ω τ ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then rsjFPlus A B τ / ω
      else if i = 1 ∧ j = 0 then rsjFMinus A B τ / ω
      else 0 := by
  unfold rsjLinearMatrix; rfl

theorem rsjLinearMatrix_zero_zero (A B ω τ : ℝ) : rsjLinearMatrix A B ω τ 0 0 = 0 := by
  unfold rsjLinearMatrix; simp

theorem rsjLinearMatrix_zero_one (A B ω τ : ℝ) :
    rsjLinearMatrix A B ω τ 0 1 = rsjFPlus A B τ / ω := by
  unfold rsjLinearMatrix; simp

theorem rsjLinearMatrix_one_zero (A B ω τ : ℝ) :
    rsjLinearMatrix A B ω τ 1 0 = rsjFMinus A B τ / ω := by
  unfold rsjLinearMatrix; simp

theorem rsjLinearMatrix_one_one (A B ω τ : ℝ) : rsjLinearMatrix A B ω τ 1 1 = 0 := by
  unfold rsjLinearMatrix; simp

@[simp] theorem rsjLinearMatrix_trace (A B ω τ : ℝ) : (rsjLinearMatrix A B ω τ).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, rsjLinearMatrix_zero_zero, rsjLinearMatrix_one_one]

theorem rsjLinearMatrix_det (A B ω τ : ℝ) :
    (rsjLinearMatrix A B ω τ).det = -rsjPotentialZero A B τ / ω ^ 2 := by
  rw [Matrix.det_fin_two, rsjLinearMatrix_zero_zero, rsjLinearMatrix_zero_one,
    rsjLinearMatrix_one_zero, rsjLinearMatrix_one_one]
  unfold rsjPotentialZero; ring

theorem rsjLinearMatrix_periodic (A B ω : ℝ) :
    Function.Periodic (rsjLinearMatrix A B ω) (2 * π) := fun τ ↦ by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rsjLinearMatrix_def, Real.cos_add_two_pi]

theorem continuous_rsjLinearMatrix (A B ω : ℝ) : Continuous (rsjLinearMatrix A B ω) := by
  refine continuous_matrix fun i j ↦ ?_
  unfold rsjLinearMatrix rsjFPlus rsjFMinus
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, one_ne_zero, zero_ne_one,
      and_self, and_true, and_false, ↓reduceIte] <;>
    fun_prop

/-! ### 3. Torus equations, Riccati reduction, and symmetries -/

/-- Unshifted RSJ torus vector field `φ̇ = -sin φ + B + A cos τ`. -/
def rsjOriginalTorusRHS (A B φ τ : ℝ) : ℝ := -Real.sin φ + rsjForce A B τ

/-- Unfolding definition of `rsjOriginalTorusRHS`. -/
theorem rsjOriginalTorusRHS_def :
    rsjOriginalTorusRHS = fun A B φ τ ↦ -Real.sin φ + rsjForce A B τ := by
  unfold rsjOriginalTorusRHS; rfl

/-- Shifted RSJ torus vector field `φ̇ = -cos φ + B + A cos τ` after `φ ↦ φ + π / 2`. -/
def rsjTorusRHS (A B φ τ : ℝ) : ℝ := -Real.cos φ + rsjForce A B τ

/-- Unfolding definition of `rsjTorusRHS`. -/
theorem rsjTorusRHS_def : rsjTorusRHS = fun A B φ τ ↦ -Real.cos φ + rsjForce A B τ := by
  unfold rsjTorusRHS; rfl

/-- Riccati vector field `f₊(τ) Φ² - f₋(τ)`. -/
def rsjRiccatiRHS (A B Φ τ : ℝ) : ℝ := rsjFPlus A B τ * Φ ^ 2 - rsjFMinus A B τ

/-- Unfolding definition of `rsjRiccatiRHS`. -/
theorem rsjRiccatiRHS_def :
    rsjRiccatiRHS = fun A B Φ τ ↦ rsjFPlus A B τ * Φ ^ 2 - rsjFMinus A B τ := by
  unfold rsjRiccatiRHS; rfl

/-- Equivalence between the unshifted RSJ model and the shifted torus ODE under `φ ↦ φ + π/2`. -/
theorem rsjTorus_shift_equiv {A B ω : ℝ} {S : Set ℝ} {ψ : ℝ → ℝ} :
    (∀ τ ∈ S, HasDerivWithinAt (fun t ↦ ψ t + π / 2)
      (rsjOriginalTorusRHS A B (ψ τ + π / 2) τ / ω) S τ) ↔
    (∀ τ ∈ S, HasDerivWithinAt ψ (rsjTorusRHS A B (ψ τ) τ / ω) S τ) := by
  constructor <;> intro h τ hτ
  · have hd : HasDerivWithinAt (fun t ↦ ψ t + π / 2 - π / 2)
        (rsjTorusRHS A B (ψ τ) τ / ω) S τ := by
      refine ((h τ hτ).sub_const (π / 2)).congr_deriv ?_
      unfold rsjOriginalTorusRHS rsjTorusRHS; simp only [Real.sin_add_pi_div_two]
    simpa only [add_sub_cancel_right] using hd
  · refine ((h τ hτ).add_const (π / 2)).congr_deriv ?_
    unfold rsjOriginalTorusRHS rsjTorusRHS; simp only [Real.sin_add_pi_div_two]

/-- Half-angle substitution `Φ(τ) = tan(φ(τ) / 2)` transforms solutions of the shifted torus
equation `ω φ' = -cos φ + B + A cos τ` (where `cos(φ / 2) ≠ 0`) into solutions of the RSJ
Riccati equation `ω Φ' = f₊(τ) Φ² - f₋(τ)`. -/
theorem rsjRiccati_of_torus {A B ω : ℝ} (hω : ω ≠ 0) {S : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ τ ∈ S, HasDerivWithinAt φ (rsjTorusRHS A B (φ τ) τ / ω) S τ)
    (hcos : ∀ τ ∈ S, Real.cos (φ τ / 2) ≠ 0) :
    ODE.IsRiccatiSolOn (fun τ ↦ -rsjFMinus A B τ / ω) 0 (fun τ ↦ rsjFPlus A B τ / ω)
      (fun τ ↦ Real.tan (φ τ / 2)) S := by
  rw [ODE.isRiccatiSolOn_iff]
  intro τ hτ
  have hhalf : HasDerivWithinAt (fun t ↦ φ t / 2) ((rsjTorusRHS A B (φ τ) τ / ω) / 2) S τ :=
    (hφ τ hτ).div_const 2
  have htan : HasDerivAt Real.tan (1 / Real.cos (φ τ / 2) ^ 2) (φ τ / 2) :=
    Real.hasDerivAt_tan (hcos τ hτ)
  refine (htan.comp_hasDerivWithinAt τ hhalf).congr_deriv ?_
  have hc : Real.cos (φ τ / 2) ≠ 0 := hcos τ hτ
  have hsq : Real.sin (φ τ / 2) ^ 2 + Real.cos (φ τ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (φ τ / 2)
  have hdouble : Real.cos (φ τ) = Real.cos (φ τ / 2) ^ 2 - Real.sin (φ τ / 2) ^ 2 := by
    have h2 : φ τ = 2 * (φ τ / 2) := by ring
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul']
  unfold rsjTorusRHS
  rw [Pi.zero_apply, zero_mul, add_zero, hdouble, Real.tan_eq_sin_div_cos,
    rsjFPlus_eq_force, rsjFMinus_eq_force]
  field_simp [hω, hc]
  linear_combination rsjForce A B τ * hsq.symm

/-- Exact Riccati reduction in terms of `rsjRiccatiRHS`. -/
theorem rsjRiccati_of_torus_hasDerivWithinAt {A B ω : ℝ} (hω : ω ≠ 0) {S : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ τ ∈ S, HasDerivWithinAt φ (rsjTorusRHS A B (φ τ) τ / ω) S τ)
    (hcos : ∀ τ ∈ S, Real.cos (φ τ / 2) ≠ 0) :
    ∀ τ ∈ S, HasDerivWithinAt (fun t ↦ Real.tan (φ t / 2))
      (rsjRiccatiRHS A B (Real.tan (φ τ / 2)) τ / ω) S τ := by
  have hric := rsjRiccati_of_torus hω hφ hcos
  rw [ODE.isRiccatiSolOn_iff] at hric
  intro τ hτ
  refine (hric τ hτ).congr_deriv ?_
  unfold rsjRiccatiRHS; simp only [Pi.zero_apply, zero_mul, add_zero]; ring

/-- Time-inversion mirror symmetry `(τ, Φ) ↦ (-τ, -Φ)` of the RSJ Riccati equation. -/
theorem rsjRiccati_mirror_symm {A B ω : ℝ} {S : Set ℝ} {Φ : ℝ → ℝ}
    (hΦ : ODE.IsRiccatiSolOn (fun τ ↦ -rsjFMinus A B τ / ω) 0 (fun τ ↦ rsjFPlus A B τ / ω) Φ S) :
    ODE.IsRiccatiSolOn (fun τ ↦ -rsjFMinus A B τ / ω) 0 (fun τ ↦ rsjFPlus A B τ / ω)
      (fun τ ↦ -Φ (-τ)) (-S) := by
  rw [ODE.isRiccatiSolOn_iff] at hΦ ⊢
  intro τ hτ
  have hmτ : -τ ∈ S := Set.mem_neg.mp hτ
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (-S) τ :=
    (hasDerivAt_neg τ).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ ↦ -t) (-S) S := fun _ ht ↦ Set.mem_neg.mp ht
  have hcomp := (hΦ (-τ) hmτ).comp τ hneg hmaps
  have hnegcomp := hcomp.neg
  refine hnegcomp.congr_deriv ?_
  simp only [Pi.zero_apply, zero_mul, add_zero, rsjFPlus_neg, rsjFMinus_neg]
  ring

/-- Reciprocal symmetry `Φ ↦ 1 / Φ` of the RSJ Riccati equation, swapping `f₋` and `f₊`. -/
theorem rsjRiccati_inv_symm {A B ω : ℝ} {S : Set ℝ} {Φ : ℝ → ℝ}
    (hΦ : ODE.IsRiccatiSolOn (fun τ ↦ -rsjFMinus A B τ / ω) 0 (fun τ ↦ rsjFPlus A B τ / ω) Φ S)
    (hne : ∀ τ ∈ S, Φ τ ≠ 0) :
    ODE.IsRiccatiSolOn (fun τ ↦ -rsjFPlus A B τ / ω) 0 (fun τ ↦ rsjFMinus A B τ / ω)
      (fun τ ↦ (Φ τ)⁻¹) S := by
  rw [ODE.isRiccatiSolOn_iff] at hΦ ⊢
  intro τ hτ
  have hinv := (hΦ τ hτ).inv (hne τ hτ)
  refine hinv.congr_deriv ?_
  have hneτ : Φ τ ≠ 0 := hne τ hτ
  simp only [Pi.zero_apply, zero_mul, add_zero]
  field_simp [hneτ]
  ring

/-! ### 4. Critical curve branches and fold points -/

/-- Stable branch `Φ₀⁻(τ) = -√(f₋(τ) / f₊(τ))` of the critical curve. -/
def rsjStableBranch (A B τ : ℝ) : ℝ := -Real.sqrt (rsjFMinus A B τ / rsjFPlus A B τ)

/-- Unfolding definition of `rsjStableBranch`. -/
theorem rsjStableBranch_def :
    rsjStableBranch = fun A B τ ↦ -Real.sqrt (rsjFMinus A B τ / rsjFPlus A B τ) := by
  unfold rsjStableBranch; rfl

/-- Unstable branch `Φ₀⁺(τ) = +√(f₋(τ) / f₊(τ))` of the critical curve. -/
def rsjUnstableBranch (A B τ : ℝ) : ℝ := Real.sqrt (rsjFMinus A B τ / rsjFPlus A B τ)

/-- Unfolding definition of `rsjUnstableBranch`. -/
theorem rsjUnstableBranch_def :
    rsjUnstableBranch = fun A B τ ↦ Real.sqrt (rsjFMinus A B τ / rsjFPlus A B τ) := by
  unfold rsjUnstableBranch; rfl

/-- Leading-order instantaneous Floquet exponent `μ₀(τ) = 2 √(f₋(τ) f₊(τ))`. -/
def rsjLeadingFloquetExp (A B τ : ℝ) : ℝ := 2 * Real.sqrt (rsjFMinus A B τ * rsjFPlus A B τ)

/-- Unfolding definition of `rsjLeadingFloquetExp`. -/
theorem rsjLeadingFloquetExp_def :
    rsjLeadingFloquetExp = fun A B τ ↦ 2 * Real.sqrt (rsjFMinus A B τ * rsjFPlus A B τ) := by
  unfold rsjLeadingFloquetExp; rfl

theorem rsjRiccatiRHS_unstableBranch {A B τ : ℝ} (hp : 0 < rsjFPlus A B τ)
    (hm : 0 ≤ rsjFMinus A B τ) : rsjRiccatiRHS A B (rsjUnstableBranch A B τ) τ = 0 := by
  unfold rsjRiccatiRHS rsjUnstableBranch
  rw [Real.sq_sqrt (div_nonneg hm hp.le)]
  field_simp [hp.ne']; ring

theorem rsjRiccatiRHS_stableBranch {A B τ : ℝ} (hp : 0 < rsjFPlus A B τ)
    (hm : 0 ≤ rsjFMinus A B τ) : rsjRiccatiRHS A B (rsjStableBranch A B τ) τ = 0 := by
  unfold rsjRiccatiRHS rsjStableBranch
  rw [neg_sq, Real.sq_sqrt (div_nonneg hm hp.le)]
  field_simp [hp.ne']; ring

theorem two_mul_fPlus_mul_unstableBranch {A B τ : ℝ} (hp : 0 < rsjFPlus A B τ) :
    2 * rsjFPlus A B τ * rsjUnstableBranch A B τ = rsjLeadingFloquetExp A B τ := by
  unfold rsjUnstableBranch rsjLeadingFloquetExp
  rw [Real.sqrt_div' _ hp.le]
  have hp_ne : Real.sqrt (rsjFPlus A B τ) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  calc 2 * rsjFPlus A B τ * (Real.sqrt (rsjFMinus A B τ) / Real.sqrt (rsjFPlus A B τ))
      = 2 * (Real.sqrt (rsjFPlus A B τ) * Real.sqrt (rsjFPlus A B τ)) *
          (Real.sqrt (rsjFMinus A B τ) / Real.sqrt (rsjFPlus A B τ)) := by
        rw [Real.mul_self_sqrt hp.le]
    _ = 2 * (Real.sqrt (rsjFMinus A B τ) * Real.sqrt (rsjFPlus A B τ)) := by
        field_simp [hp_ne]
    _ = 2 * Real.sqrt (rsjFMinus A B τ * rsjFPlus A B τ) := by
        rw [Real.sqrt_mul' _ hp.le]

/-- Principal real fold point `τ₋ = arccos((1 - B) / A)` where `f₋(τ₋) = 0`. -/
def rsjFoldMinus (A B : ℝ) : ℝ := Real.arccos ((1 - B) / A)

/-- Unfolding definition of `rsjFoldMinus`. -/
theorem rsjFoldMinus_def : rsjFoldMinus = fun A B ↦ Real.arccos ((1 - B) / A) := by
  unfold rsjFoldMinus; rfl

@[simp] theorem rsjFoldMinus_apply (A B : ℝ) :
    rsjFoldMinus A B = Real.arccos ((1 - B) / A) := by
  unfold rsjFoldMinus; rfl

/-- Principal real fold point `τ₊ = arccos((-1 - B) / A)` where `f₊(τ₊) = 0`. -/
def rsjFoldPlus (A B : ℝ) : ℝ := Real.arccos ((-1 - B) / A)

/-- Unfolding definition of `rsjFoldPlus`. -/
theorem rsjFoldPlus_def : rsjFoldPlus = fun A B ↦ Real.arccos ((-1 - B) / A) := by
  unfold rsjFoldPlus; rfl

@[simp] theorem rsjFoldPlus_apply (A B : ℝ) :
    rsjFoldPlus A B = Real.arccos ((-1 - B) / A) := by
  unfold rsjFoldPlus; rfl

theorem rsjFMinus_rsjFoldMinus {A B : ℝ} (hA : A ≠ 0) (h1 : |(1 - B) / A| ≤ 1) :
    rsjFMinus A B (rsjFoldMinus A B) = 0 := by
  unfold rsjFoldMinus
  rw [rsjFMinus_apply, Real.cos_arccos (abs_le.mp h1).1 (abs_le.mp h1).2]
  field_simp [hA]; ring

theorem rsjFPlus_rsjFoldPlus {A B : ℝ} (hA : A ≠ 0) (h1 : |(-1 - B) / A| ≤ 1) :
    rsjFPlus A B (rsjFoldPlus A B) = 0 := by
  unfold rsjFoldPlus
  rw [rsjFPlus_apply, Real.cos_arccos (abs_le.mp h1).1 (abs_le.mp h1).2]
  field_simp [hA]; ring

theorem rsjFPlus_rsjFoldMinus {A B : ℝ} (hA : A ≠ 0) (h1 : |(1 - B) / A| ≤ 1) :
    rsjFPlus A B (rsjFoldMinus A B) = 1 := by
  have h := rsjFPlus_add_rsjFMinus A B (rsjFoldMinus A B)
  rw [rsjFMinus_rsjFoldMinus hA h1, add_zero] at h
  exact h

theorem rsjFMinus_rsjFoldPlus {A B : ℝ} (hA : A ≠ 0) (h1 : |(-1 - B) / A| ≤ 1) :
    rsjFMinus A B (rsjFoldPlus A B) = 1 := by
  have h := rsjFPlus_add_rsjFMinus A B (rsjFoldPlus A B)
  rw [rsjFPlus_rsjFoldPlus hA h1, zero_add] at h
  exact h

/-! ### 5. Fold-point regimes (`tab:FP-regimes`) and complex fold roots -/

/-- Strict two-fold-point regime (`2FP`): `|A| - |B| > 1`. -/
def IsTwoFoldRegime (A B : ℝ) : Prop := 1 < |A| - |B|

/-- Closed two-fold-point regime condition from `tab:FP-regimes`: `|A| - |B| ≥ 1`. -/
def IsTwoFoldRegimeClosed (A B : ℝ) : Prop := 1 ≤ |A| - |B|

/-- Strict single-fold-point regime (`SFP`): either `|1 - B| < |A| < 1 + B` with `B > 0`, or
`|1 + B| < |A| < 1 - B` with `B < 0`. -/
def IsSingleFoldRegime (A B : ℝ) : Prop :=
  (0 < B ∧ |1 - B| < |A| ∧ |A| < 1 + B) ∨ (B < 0 ∧ |1 + B| < |A| ∧ |A| < 1 - B)

/-- Closed single-fold-point regime condition from `tab:FP-regimes`. -/
def IsSingleFoldRegimeClosed (A B : ℝ) : Prop :=
  (0 < B ∧ |1 - B| ≤ |A| ∧ |A| ≤ 1 + B) ∨ (B < 0 ∧ |1 + B| ≤ |A| ∧ |A| ≤ 1 - B)

/-- Central-diamond no-fold-point regime (`NFP-c`): `|A| + |B| < 1`. -/
def IsNoFoldDiamond (A B : ℝ) : Prop := |A| + |B| < 1

/-- Tail no-fold-point regime (`NFP-t`): `|A| < |B| - 1`. -/
def IsNoFoldTails (A B : ℝ) : Prop := |A| < |B| - 1

/-- Strict no-fold-point regime (`NFP`): `|A| < |(|B| - 1)|`. -/
def IsNoFoldRegime (A B : ℝ) : Prop := |A| < |(|B| - 1)|

/-- Closed no-fold-point regime condition from `tab:FP-regimes`: `|A| ≤ |(|B| - 1)|`. -/
def IsNoFoldRegimeClosed (A B : ℝ) : Prop := |A| ≤ |(|B| - 1)|

theorem isTwoFoldRegime_def (A B : ℝ) : IsTwoFoldRegime A B = (1 < |A| - |B|) := by
  unfold IsTwoFoldRegime; rfl
theorem isTwoFoldRegime_iff {A B : ℝ} : IsTwoFoldRegime A B ↔ 1 < |A| - |B| := by
  unfold IsTwoFoldRegime; rfl
theorem isTwoFoldRegimeClosed_iff {A B : ℝ} : IsTwoFoldRegimeClosed A B ↔ 1 ≤ |A| - |B| := by
  unfold IsTwoFoldRegimeClosed; rfl
theorem isSingleFoldRegime_iff {A B : ℝ} :
    IsSingleFoldRegime A B ↔
      (0 < B ∧ |1 - B| < |A| ∧ |A| < 1 + B) ∨ (B < 0 ∧ |1 + B| < |A| ∧ |A| < 1 - B) := by
  unfold IsSingleFoldRegime; rfl
theorem isSingleFoldRegimeClosed_iff {A B : ℝ} :
    IsSingleFoldRegimeClosed A B ↔
      (0 < B ∧ |1 - B| ≤ |A| ∧ |A| ≤ 1 + B) ∨ (B < 0 ∧ |1 + B| ≤ |A| ∧ |A| ≤ 1 - B) := by
  unfold IsSingleFoldRegimeClosed; rfl
theorem isNoFoldDiamond_iff {A B : ℝ} : IsNoFoldDiamond A B ↔ |A| + |B| < 1 := by
  unfold IsNoFoldDiamond; rfl
theorem isNoFoldTails_iff {A B : ℝ} : IsNoFoldTails A B ↔ |A| < |B| - 1 := by
  unfold IsNoFoldTails; rfl
theorem isNoFoldRegime_iff {A B : ℝ} : IsNoFoldRegime A B ↔ |A| < |(|B| - 1)| := by
  unfold IsNoFoldRegime; rfl
theorem isNoFoldRegimeClosed_iff {A B : ℝ} : IsNoFoldRegimeClosed A B ↔ |A| ≤ |(|B| - 1)| := by
  unfold IsNoFoldRegimeClosed; rfl

/-- `IsNoFoldRegime` splits cleanly into the central diamond `NFP-c` and the two tails `NFP-t`. -/
theorem isNoFoldRegime_iff_diamond_or_tails (A B : ℝ) :
    IsNoFoldRegime A B ↔ IsNoFoldDiamond A B ∨ IsNoFoldTails A B := by
  simp only [isNoFoldRegime_iff, isNoFoldDiamond_iff, isNoFoldTails_iff]
  rcases le_or_gt |B| 1 with hB | hB
  · rw [abs_of_nonpos (sub_nonpos.mpr hB)]
    constructor
    · intro h; left; linarith
    · rintro (h | h) <;> linarith [abs_nonneg A]
  · rw [abs_of_pos (sub_pos.mpr hB)]
    constructor
    · intro h; right; exact h
    · rintro (h | h)
      · linarith [abs_nonneg A]
      · exact h

/-- Regime invariance under `(A, B) ↦ (-A, B)` and `(A, B) ↦ (A, -B)`. -/
theorem isTwoFoldRegime_neg (A B : ℝ) :
    IsTwoFoldRegime (-A) B ↔ IsTwoFoldRegime A B := by
  simp [isTwoFoldRegime_iff, abs_neg]

theorem isTwoFoldRegime_neg_B (A B : ℝ) :
    IsTwoFoldRegime A (-B) ↔ IsTwoFoldRegime A B := by
  simp [isTwoFoldRegime_iff, abs_neg]

theorem isSingleFoldRegime_neg_B (A B : ℝ) :
    IsSingleFoldRegime A (-B) ↔ IsSingleFoldRegime A B := by
  simp only [isSingleFoldRegime_iff]
  have heq1 : |1 - -B| = |1 + B| := by rw [sub_neg_eq_add]
  have heq2 : |1 + -B| = |1 - B| := by rw [← sub_eq_add_neg]
  rw [heq1, heq2]
  constructor <;> rintro (⟨hB, h1, h2⟩ | ⟨hB, h1, h2⟩)
  · right; exact ⟨by linarith, h1, by linarith⟩
  · left; exact ⟨by linarith, h1, by linarith⟩
  · right; exact ⟨by linarith, h1, by linarith⟩
  · left; exact ⟨by linarith, h1, by linarith⟩

/-- Mutual disjointness of the three strict regimes `2FP`, `SFP`, `NFP`. -/
theorem regime_disjoint_twoFold_singleFold {A B : ℝ}
    (h2 : IsTwoFoldRegime A B) (h1 : IsSingleFoldRegime A B) : False := by
  rw [isTwoFoldRegime_iff] at h2
  rw [isSingleFoldRegime_iff] at h1
  rcases h1 with ⟨hB, _, hlt⟩ | ⟨hB, _, hlt⟩
  · rw [abs_of_pos hB] at h2; linarith
  · rw [abs_of_neg hB] at h2; linarith

theorem regime_disjoint_twoFold_noFold {A B : ℝ}
    (h2 : IsTwoFoldRegime A B) (h0 : IsNoFoldRegime A B) : False := by
  rw [isTwoFoldRegime_iff] at h2
  rw [isNoFoldRegime_iff_diamond_or_tails] at h0
  rcases h0 with hD | hT
  · rw [isNoFoldDiamond_iff] at hD; linarith [abs_nonneg B]
  · rw [isNoFoldTails_iff] at hT; linarith [abs_nonneg B]

theorem regime_disjoint_singleFold_noFold {A B : ℝ}
    (h1 : IsSingleFoldRegime A B) (h0 : IsNoFoldRegime A B) : False := by
  rw [isSingleFoldRegime_iff] at h1
  rw [isNoFoldRegime_iff_diamond_or_tails] at h0
  rcases h1 with ⟨hB, hgt, _⟩ | ⟨hB, hgt, _⟩ <;> rcases h0 with hD | hT
  · rw [isNoFoldDiamond_iff, abs_of_pos hB] at hD
    have : 1 - B ≤ |1 - B| := le_abs_self _
    linarith
  · rw [isNoFoldTails_iff, abs_of_pos hB] at hT
    have : B - 1 ≤ |1 - B| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · rw [isNoFoldDiamond_iff, abs_of_neg hB] at hD
    have : 1 + B ≤ |1 + B| := le_abs_self _
    linarith
  · rw [isNoFoldTails_iff, abs_of_neg hB] at hT
    have : -B - 1 ≤ |1 + B| := by
      rw [show -B - 1 = -(1 + B) by ring]; exact neg_le_abs _
    linarith

/-- Exhaustiveness of `2FP ∪ SFP ∪ NFP` off the regime boundaries `|A| = |1 - B|` and
`|A| = |1 + B|`. -/
theorem regime_trichotomy {A B : ℝ} (hm : |A| ≠ |1 - B|) (hp : |A| ≠ |1 + B|) :
    IsTwoFoldRegime A B ∨ IsSingleFoldRegime A B ∨ IsNoFoldRegime A B := by
  rcases le_or_gt 0 B with hB | hB
  · rcases eq_or_lt_of_le hB with rfl | hBp
    · simp only [sub_zero, abs_one] at hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · right; right; rw [isNoFoldRegime_iff_diamond_or_tails]; left
        rw [isNoFoldDiamond_iff]; simpa using hlt
      · left; rw [isTwoFoldRegime_iff]; simpa using hgt
    · have h1p : |1 + B| = 1 + B := abs_of_pos (by linarith)
      rw [h1p] at hp
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · rcases lt_or_gt_of_ne hm with hltm | hgtm
        · right; right; rw [isNoFoldRegime_iff_diamond_or_tails]
          rcases le_or_gt B 1 with hB1 | hB1
          · left; rw [isNoFoldDiamond_iff, abs_of_pos hBp]
            rw [abs_of_nonneg (sub_nonneg.mpr hB1)] at hltm; linarith
          · right; rw [isNoFoldTails_iff, abs_of_pos hBp]
            rw [abs_of_neg (sub_neg.mpr hB1)] at hltm; linarith
        · right; left; rw [isSingleFoldRegime_iff]; left; exact ⟨hBp, hgtm, hlt⟩
      · left; rw [isTwoFoldRegime_iff, abs_of_pos hBp]; linarith
  · have h1m : |1 - B| = 1 - B := abs_of_pos (by linarith)
    rw [h1m] at hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rcases lt_or_gt_of_ne hp with hltp | hgtp
      · right; right; rw [isNoFoldRegime_iff_diamond_or_tails]
        rcases le_or_gt (-B) 1 with hB1 | hB1
        · left; rw [isNoFoldDiamond_iff, abs_of_neg hB]
          rw [abs_of_nonneg (by linarith : 0 ≤ 1 + B)] at hltp; linarith
        · right; rw [isNoFoldTails_iff, abs_of_neg hB]
          rw [abs_of_neg (by linarith : 1 + B < 0)] at hltp; linarith
      · right; left; rw [isSingleFoldRegime_iff]; right; exact ⟨hB, hgtp, hlt⟩
    · left; rw [isTwoFoldRegime_iff, abs_of_neg hB]; linarith

private lemma abs_one_sub_le (B : ℝ) : |1 - B| ≤ 1 + |B| := by
  have h := abs_sub_le (1 : ℝ) 0 B
  simpa only [sub_zero, zero_sub, abs_neg, abs_one] using h

private lemma abs_neg_one_sub_le (B : ℝ) : |-1 - B| ≤ 1 + |B| := by
  have h : |-1 - B| = |1 + B| := by rw [← abs_neg]; ring_nf
  rw [h]; simpa only [abs_one] using abs_add_le (1 : ℝ) B

/-- Ordering `0 < τ₋ < τ₊ < π` in the positive-`A` 2FP domain `1 + |B| < A`. -/
theorem twoFold_ordering {A B : ℝ} (hA : 1 + |B| < A) :
    0 < rsjFoldMinus A B ∧ rsjFoldMinus A B < rsjFoldPlus A B ∧ rsjFoldPlus A B < π := by
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hBm : |1 - B| < A := (abs_one_sub_le B).trans_lt hA
  have hBp : |-1 - B| < A := (abs_neg_one_sub_le B).trans_lt hA
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]; exact hBm
  have hp_abs : |(-1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]; exact hBp
  have hm_lt_hp : (-1 - B) / A < (1 - B) / A := by
    apply div_lt_div_of_pos_right _ hAp; linarith
  have h0m : 0 < rsjFoldMinus A B :=
    Real.arccos_pos.mpr (abs_lt.mp hm_abs).2
  have hmp : rsjFoldMinus A B < rsjFoldPlus A B :=
    Real.arccos_lt_arccos (abs_lt.mp hp_abs).1.le hm_lt_hp (abs_lt.mp hm_abs).2.le
  have hpp : rsjFoldPlus A B < π :=
    Real.arccos_lt_pi.mpr (abs_lt.mp hp_abs).1
  exact ⟨h0m, hmp, hpp⟩

theorem twoFold_fMinus_neg_on {A B τ : ℝ} (hA : 1 + |B| < A) (hτ0 : 0 ≤ τ)
    (hτm : τ < rsjFoldMinus A B) : rsjFMinus A B τ < 0 := by
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hτπ : τ ≤ π := hτm.le.trans (Real.arccos_le_pi _)
  have hmπ : rsjFoldMinus A B ≤ π := Real.arccos_le_pi _
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]
    exact (abs_one_sub_le B).trans_lt hA
  have hcos : Real.cos (rsjFoldMinus A B) < Real.cos τ :=
    Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hτ0, hτπ⟩)
      (Set.mem_Icc.mpr ⟨(twoFold_ordering hA).1.le, hmπ⟩) hτm
  have hcos_m : Real.cos (rsjFoldMinus A B) = (1 - B) / A := by
    unfold rsjFoldMinus
    exact Real.cos_arccos (abs_lt.mp hm_abs).1.le (abs_lt.mp hm_abs).2.le
  rw [hcos_m] at hcos
  have hmul : 1 - B < A * Real.cos τ := by
    have := (div_lt_iff₀ hAp).mp hcos; linarith
  rw [rsjFMinus_apply]; linarith

theorem twoFold_fPlus_pos_on_Icc {A B τ : ℝ} (hA : 1 + |B| < A) (hτ0 : 0 ≤ τ)
    (hτp : τ < rsjFoldPlus A B) : 0 < rsjFPlus A B τ := by
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hτπ : τ ≤ π := hτp.le.trans (Real.arccos_le_pi _)
  have hp_abs : |(-1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]
    exact (abs_neg_one_sub_le B).trans_lt hA
  have hcos : Real.cos (rsjFoldPlus A B) < Real.cos τ :=
    Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hτ0, hτπ⟩)
      (Set.mem_Icc.mpr ⟨(twoFold_ordering hA).1.le.trans (twoFold_ordering hA).2.1.le,
        Real.arccos_le_pi _⟩) hτp
  have hcos_p : Real.cos (rsjFoldPlus A B) = (-1 - B) / A := by
    unfold rsjFoldPlus
    exact Real.cos_arccos (abs_lt.mp hp_abs).1.le (abs_lt.mp hp_abs).2.le
  rw [hcos_p] at hcos
  have hmul : -1 - B < A * Real.cos τ := by
    have := (div_lt_iff₀ hAp).mp hcos; linarith
  rw [rsjFPlus_apply]; linarith

theorem twoFold_fPlus_neg_on {A B τ : ℝ} (hA : 1 + |B| < A)
    (hτp : rsjFoldPlus A B < τ) (hτπ : τ ≤ π) : rsjFPlus A B τ < 0 := by
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hp_abs : |(-1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]
    exact (abs_neg_one_sub_le B).trans_lt hA
  have hcos : Real.cos τ < Real.cos (rsjFoldPlus A B) :=
    Real.strictAntiOn_cos
      (Set.mem_Icc.mpr ⟨(twoFold_ordering hA).1.le.trans (twoFold_ordering hA).2.1.le,
        Real.arccos_le_pi _⟩)
      (Set.mem_Icc.mpr ⟨(twoFold_ordering hA).1.le.trans
        ((twoFold_ordering hA).2.1.le.trans hτp.le), hτπ⟩) hτp
  have hcos_p : Real.cos (rsjFoldPlus A B) = (-1 - B) / A := by
    unfold rsjFoldPlus
    exact Real.cos_arccos (abs_lt.mp hp_abs).1.le (abs_lt.mp hp_abs).2.le
  rw [hcos_p] at hcos
  have hmul : A * Real.cos τ < -1 - B := by
    have := (lt_div_iff₀ hAp).mp hcos; linarith
  rw [rsjFPlus_apply]; linarith

theorem twoFold_fMinus_pos_on_Ioi {A B τ : ℝ} (hA : 1 + |B| < A)
    (hτm : rsjFoldMinus A B < τ) (hτπ : τ ≤ π) : 0 < rsjFMinus A B τ := by
  have hAp : 0 < A := by linarith [abs_nonneg B]
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]
    exact (abs_one_sub_le B).trans_lt hA
  have hcos : Real.cos τ < Real.cos (rsjFoldMinus A B) :=
    Real.strictAntiOn_cos
      (Set.mem_Icc.mpr ⟨(twoFold_ordering hA).1.le, Real.arccos_le_pi _⟩)
      (Set.mem_Icc.mpr ⟨(twoFold_ordering hA).1.le.trans hτm.le, hτπ⟩) hτm
  have hcos_m : Real.cos (rsjFoldMinus A B) = (1 - B) / A := by
    unfold rsjFoldMinus
    exact Real.cos_arccos (abs_lt.mp hm_abs).1.le (abs_lt.mp hm_abs).2.le
  rw [hcos_m] at hcos
  have hmul : A * Real.cos τ < 1 - B := by
    have := (lt_div_iff₀ hAp).mp hcos; linarith
  rw [rsjFMinus_apply]; linarith

theorem singleFold_posB_fPlus_pos {A B : ℝ} (hB : 0 < B) (hS : IsSingleFoldRegime A B)
    (τ : ℝ) : 0 < rsjFPlus A B τ := by
  have h2 : |A| < 1 + B := by
    rw [isSingleFoldRegime_iff] at hS
    rcases hS with ⟨_, _, h⟩ | ⟨hBn, _, _⟩
    · exact h
    · exact False.elim (hB.not_gt hBn)
  rw [rsjFPlus_apply]
  have hcos : |A * Real.cos τ| ≤ |A| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one τ)
  linarith [(abs_lt.mp (hcos.trans_lt h2)).1]

/-- Complex fold point `τ₊` in the `NFP-t` tail regime (`|A| < |B| - 1`, `A ≠ 0`). -/
def rsjComplexFoldTailPlus (A B : ℝ) : ℂ :=
  if 0 < A * B then (π : ℂ) + Complex.I * (Real.arcosh |(B + 1) / A| : ℂ)
  else -Complex.I * (Real.arcosh |(B + 1) / A| : ℂ)

/-- Complex fold point `τ₋` in the `NFP-t` tail regime (`|A| < |B| - 1`, `A ≠ 0`). -/
def rsjComplexFoldTailMinus (A B : ℝ) : ℂ :=
  if 0 < A * B then (π : ℂ) + Complex.I * (Real.arcosh |(B - 1) / A| : ℂ)
  else -Complex.I * (Real.arcosh |(B - 1) / A| : ℂ)

/-- Corrected complex fold point `τ₊` in the `NFP-c` diamond regime (`|A| + |B| < 1`, `A ≠ 0`),
using `arcosh ((1 + B) / |A|)` in place of `main.tex:374`'s `arcosh ((1 - B) / A)`. -/
def rsjComplexFoldDiamondPlus (A B : ℝ) : ℂ :=
  let δ : ℝ := if 0 < A then 1 else -1
  ((π * (1 + δ) / 2 : ℝ) : ℂ) -
    Complex.I * (δ : ℂ) * (Real.arcosh ((1 + B) / |A|) : ℂ)

/-- Corrected complex fold point `τ₋` in the `NFP-c` diamond regime (`|A| + |B| < 1`, `A ≠ 0`),
using `arcosh ((1 - B) / |A|)` in place of `main.tex:374`'s `arcosh ((1 + B) / A)`. -/
def rsjComplexFoldDiamondMinus (A B : ℝ) : ℂ :=
  let δ : ℝ := if 0 < A then 1 else -1
  ((π * (1 - δ) / 2 : ℝ) : ℂ) +
    Complex.I * (δ : ℂ) * (Real.arcosh ((1 - B) / |A|) : ℂ)

private lemma complex_cos_pi_add_mul_I (y : ℝ) :
    Complex.cos ((π : ℂ) + Complex.I * (y : ℂ)) = -(Real.cosh y : ℂ) := by
  rw [Complex.cos_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
  simp [mul_comm Complex.I (y : ℂ), Complex.cos_mul_I, Complex.ofReal_cosh]

private lemma complex_cos_neg_mul_I (y : ℝ) :
    Complex.cos (-Complex.I * (y : ℂ)) = (Real.cosh y : ℂ) := by
  rw [show -Complex.I * (y : ℂ) = (-y : ℝ) * Complex.I by push_cast; ring,
    Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_neg]

private lemma complex_cos_mul_I (y : ℝ) :
    Complex.cos (Complex.I * (y : ℂ)) = (Real.cosh y : ℂ) := by
  rw [mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]

private lemma complex_cos_pi_sub_mul_I (y : ℝ) :
    Complex.cos ((π : ℂ) - Complex.I * (y : ℂ)) = -(Real.cosh y : ℂ) := by
  rw [Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi,
    mul_comm Complex.I _, Complex.cos_mul_I]
  simp [Complex.ofReal_cosh]

private lemma tails_B_trichotomy {A B : ℝ} (hT : |A| < |B| - 1) : 1 < B ∨ B < -1 := by
  have hB1 : 1 < |B| := by linarith [abs_nonneg A]
  have hB0 : B ≠ 0 := by intro h0; subst h0; rw [abs_zero] at hB1; linarith
  rcases lt_or_gt_of_ne hB0 with hBn | hBp
  · right; rw [abs_of_neg hBn] at hB1; linarith
  · left; rw [abs_of_pos hBp] at hB1; exact hB1

theorem rsjFPlusC_rsjComplexFoldTailPlus {A B : ℝ} (hT : IsNoFoldTails A B) (hA : A ≠ 0) :
    rsjFPlusC A B (rsjComplexFoldTailPlus A B) = 0 := by
  rw [isNoFoldTails_iff] at hT
  have hB_dich := tails_B_trichotomy hT
  have hge : 1 ≤ |(B + 1) / A| := by
    rw [abs_div, one_le_div (abs_pos.mpr hA)]
    rcases hB_dich with hBp | hBn
    · have hB0 : 0 < B := by linarith
      rw [abs_of_pos hB0] at hT; rw [abs_of_nonneg (by linarith : 0 ≤ B + 1)]; linarith
    · have hB0 : B < 0 := by linarith
      rw [abs_of_neg hB0] at hT; rw [abs_of_nonpos (by linarith : B + 1 ≤ 0)]; linarith
  have hcosh : Real.cosh (Real.arcosh |(B + 1) / A|) = |(B + 1) / A| :=
    Real.cosh_arcosh hge
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  unfold rsjComplexFoldTailPlus
  rw [rsjFPlusC_apply]
  split_ifs with hAB
  · rw [complex_cos_pi_add_mul_I, hcosh]
    have hsign : (B + 1) / A > 0 := by
      rcases lt_or_gt_of_ne hA with hAn | hAp <;> rcases hB_dich with hBp | hBn
      · nlinarith
      · exact div_pos_of_neg_of_neg (by linarith) hAn
      · exact div_pos (by linarith) hAp
      · nlinarith
    rw [abs_of_pos hsign]; push_cast; field_simp [hAc]; ring
  · have hABn : A * B < 0 := by
      rcases hB_dich with hBp | hBn <;>
        exact lt_of_le_of_ne (not_lt.mp hAB) (mul_ne_zero hA (by linarith))
    rw [complex_cos_neg_mul_I, hcosh]
    have hsign : (B + 1) / A < 0 := by
      rcases lt_or_gt_of_ne hA with hAn | hAp <;> rcases hB_dich with hBp | hBn
      · exact div_neg_of_pos_of_neg (by linarith) hAn
      · nlinarith
      · nlinarith
      · exact div_neg_of_neg_of_pos (by linarith) hAp
    rw [abs_of_neg hsign]; push_cast; field_simp [hAc]; ring

theorem rsjFMinusC_rsjComplexFoldTailMinus {A B : ℝ} (hT : IsNoFoldTails A B) (hA : A ≠ 0) :
    rsjFMinusC A B (rsjComplexFoldTailMinus A B) = 0 := by
  rw [isNoFoldTails_iff] at hT
  have hB_dich := tails_B_trichotomy hT
  have hge : 1 ≤ |(B - 1) / A| := by
    rw [abs_div, one_le_div (abs_pos.mpr hA)]
    rcases hB_dich with hBp | hBn
    · have hB0 : 0 < B := by linarith
      rw [abs_of_pos hB0] at hT; rw [abs_of_nonneg (by linarith : 0 ≤ B - 1)]; linarith
    · have hB0 : B < 0 := by linarith
      rw [abs_of_neg hB0] at hT; rw [abs_of_nonpos (by linarith : B - 1 ≤ 0)]; linarith
  have hcosh : Real.cosh (Real.arcosh |(B - 1) / A|) = |(B - 1) / A| :=
    Real.cosh_arcosh hge
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  unfold rsjComplexFoldTailMinus
  rw [rsjFMinusC_apply]
  split_ifs with hAB
  · rw [complex_cos_pi_add_mul_I, hcosh]
    have hsign : (B - 1) / A > 0 := by
      rcases lt_or_gt_of_ne hA with hAn | hAp <;> rcases hB_dich with hBp | hBn
      · nlinarith
      · exact div_pos_of_neg_of_neg (by linarith) hAn
      · exact div_pos (by linarith) hAp
      · nlinarith
    rw [abs_of_pos hsign]; push_cast; field_simp [hAc]; ring
  · have hABn : A * B < 0 := by
      rcases hB_dich with hBp | hBn <;>
        exact lt_of_le_of_ne (not_lt.mp hAB) (mul_ne_zero hA (by linarith))
    rw [complex_cos_neg_mul_I, hcosh]
    have hsign : (B - 1) / A < 0 := by
      rcases lt_or_gt_of_ne hA with hAn | hAp <;> rcases hB_dich with hBp | hBn
      · exact div_neg_of_pos_of_neg (by linarith) hAn
      · nlinarith
      · nlinarith
      · exact div_neg_of_neg_of_pos (by linarith) hAp
    rw [abs_of_neg hsign]; push_cast; field_simp [hAc]; ring

theorem rsjFPlusC_rsjComplexFoldDiamondPlus {A B : ℝ} (hD : IsNoFoldDiamond A B) (hA : A ≠ 0) :
    rsjFPlusC A B (rsjComplexFoldDiamondPlus A B) = 0 := by
  rw [isNoFoldDiamond_iff] at hD
  have h1B : 1 + B > |A| := by linarith [neg_le_abs B]
  have hge : 1 ≤ (1 + B) / |A| := (one_le_div (abs_pos.mpr hA)).mpr h1B.le
  have hcosh : Real.cosh (Real.arcosh ((1 + B) / |A|)) = (1 + B) / |A| :=
    Real.cosh_arcosh hge
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  unfold rsjComplexFoldDiamondPlus
  rw [rsjFPlusC_apply]
  split_ifs with hAp <;> dsimp only
  · have hpi : (π * (1 + (1 : ℝ)) / 2 : ℝ) = π := by ring
    rw [hpi, Complex.ofReal_one, mul_one, complex_cos_pi_sub_mul_I, hcosh, abs_of_pos hAp]
    push_cast; field_simp [hAc]; ring
  · have hAn : A < 0 := lt_of_le_of_ne (not_lt.mp hAp) hA
    have h0 : (π * (1 + (-1 : ℝ)) / 2 : ℝ) = 0 := by ring
    rw [h0, Complex.ofReal_zero, zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
      mul_neg, mul_one, neg_mul, neg_neg, complex_cos_mul_I, hcosh, abs_of_neg hAn]
    push_cast; field_simp [hAc]; ring

theorem rsjFMinusC_rsjComplexFoldDiamondMinus {A B : ℝ} (hD : IsNoFoldDiamond A B) (hA : A ≠ 0) :
    rsjFMinusC A B (rsjComplexFoldDiamondMinus A B) = 0 := by
  rw [isNoFoldDiamond_iff] at hD
  have h1B : 1 - B > |A| := by linarith [le_abs_self B]
  have hge : 1 ≤ (1 - B) / |A| := (one_le_div (abs_pos.mpr hA)).mpr h1B.le
  have hcosh : Real.cosh (Real.arcosh ((1 - B) / |A|)) = (1 - B) / |A| :=
    Real.cosh_arcosh hge
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  unfold rsjComplexFoldDiamondMinus
  rw [rsjFMinusC_apply]
  split_ifs with hAp <;> dsimp only
  · have h0 : (π * (1 - (1 : ℝ)) / 2 : ℝ) = 0 := by ring
    rw [h0, Complex.ofReal_zero, zero_add, Complex.ofReal_one, mul_one, complex_cos_mul_I, hcosh,
      abs_of_pos hAp]
    push_cast; field_simp [hAc]; ring
  · have hAn : A < 0 := lt_of_le_of_ne (not_lt.mp hAp) hA
    have hpi : (π * (1 - (-1 : ℝ)) / 2 : ℝ) = π := by ring
    rw [hpi, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_mul, ← sub_eq_add_neg,
      complex_cos_pi_sub_mul_I, hcosh, abs_of_neg hAn]
    push_cast; field_simp [hAc]; ring

end Papers.arxiv_2608_00579

end
