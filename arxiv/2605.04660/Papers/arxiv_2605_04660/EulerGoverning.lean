module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Two-Dimensional Compressible Euler Governing Equations and Lagrangian Moving Flux

Formalization of the ideal-gas 2D compressible Euler governing equations, flux tensor and
moving-frame Jacobian eigenstructure, and Lagrangian moving control volume flux identity from
Zhang, Wang, Shen, and Yang, *A third-order multi-moment cell-centered Lagrangian scheme for
hydrodynamics with an accurate 2D nodal solver* (`main.tex`).

## Main declarations

- **State & EOS**: `Papers.arxiv_2605_04660.Euler2D.eulerDensity`,
  `Papers.arxiv_2605_04660.Euler2D.eulerVelocity`,
  `Papers.arxiv_2605_04660.Euler2D.eulerEnergy`,
  `Papers.arxiv_2605_04660.Euler2D.eulerInternalEnergy`,
  `Papers.arxiv_2605_04660.Euler2D.eulerPressure`,
  `Papers.arxiv_2605_04660.Euler2D.eulerConservative`,
  `Papers.arxiv_2605_04660.Euler2D.soundSpeed`,
  `Papers.arxiv_2605_04660.Euler2D.acousticImpedance`,
  `Papers.arxiv_2605_04660.Euler2D.eulerPressure_eq_of_ne_zero`,
  `Papers.arxiv_2605_04660.Euler2D.acousticImpedance_eq_sqrt`,
  `Papers.arxiv_2605_04660.Euler2D.soundSpeed_pos`,
  `Papers.arxiv_2605_04660.Euler2D.acousticImpedance_pos`,
  `Papers.arxiv_2605_04660.Euler2D.eulerVelocity_eulerConservative`,
  `Papers.arxiv_2605_04660.Euler2D.eulerPressure_eulerConservative`,
  `Papers.arxiv_2605_04660.Euler2D.eulerConservative_inverse`.
- **Fluxes, Jacobians & eigenstructure**: `Papers.arxiv_2605_04660.Euler2D.eulerFluxX`,
  `Papers.arxiv_2605_04660.Euler2D.eulerFluxY`,
  `Papers.arxiv_2605_04660.Euler2D.eulerFluxNormal`,
  `Papers.arxiv_2605_04660.Euler2D.eulerFluxJacobianX`,
  `Papers.arxiv_2605_04660.Euler2D.eulerFluxJacobianY`,
  `Papers.arxiv_2605_04660.Euler2D.eulerMovingFluxJacobian`,
  `Papers.arxiv_2605_04660.Euler2D.eulerRightEigenvectors`,
  `Papers.arxiv_2605_04660.Euler2D.hasFDerivAt_eulerFluxX`,
  `Papers.arxiv_2605_04660.Euler2D.hasFDerivAt_eulerFluxY`,
  `Papers.arxiv_2605_04660.Euler2D.hasFDerivAt_eulerFluxNormal`,
  `Papers.arxiv_2605_04660.Euler2D.eulerMovingFluxJacobian_eigenvector`,
  `Papers.arxiv_2605_04660.Euler2D.eulerMovingFluxJacobian_eigenvector_eulerConservative`,
  `Papers.arxiv_2605_04660.Euler2D.linearIndependent_eulerRightEigenvectors`,
  `Papers.arxiv_2605_04660.Euler2D.eulerFluxNormal_sub_smul_of_ne_zero`,
  `Papers.arxiv_2605_04660.Euler2D.eulerFluxNormal_sub_smul_eulerConservative`.

## Source correspondence

- `main.tex`: Sec. 2 (lines 300–350), Sec. 3.4 (lines 604–643), Sec. 4.3 (line 796).

## Formalization Notes

None (analytical benchmark notes are documented in `AnalyticalBenchmarks.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace Euler2D

open Filter Set
open scoped Matrix RealInnerProductSpace Topology

private lemma norm_sq_euclideanSpace_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma inner_euclideanSpace_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  refine (hf.mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_fderiv ?_
  · simp [div_eq_mul_inv]
  · ext h; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-! ### 1. Ideal-Gas 2D Euler State and Equation of State -/

/-- Fluid density `ρ = U₀` extracted from a 2D conservative state `U : Fin 4 → ℝ`. -/
def eulerDensity (U : Fin 4 → ℝ) : ℝ := U 0
theorem eulerDensity_def (U : Fin 4 → ℝ) : eulerDensity U = U 0 := by rfl

/-- Fluid velocity `v = (U₁ / U₀, U₂ / U₀)` in `EuclideanSpace ℝ (Fin 2)`. -/
def eulerVelocity (U : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![U 1 / U 0, U 2 / U 0]
theorem eulerVelocity_def (U : Fin 4 → ℝ) :
    eulerVelocity U = WithLp.toLp 2 ![U 1 / U 0, U 2 / U 0] := by rfl
@[simp, grind =] theorem eulerVelocity_zero (U : Fin 4 → ℝ) : eulerVelocity U 0 = U 1 / U 0 :=
  by rfl
@[simp, grind =] theorem eulerVelocity_one (U : Fin 4 → ℝ) : eulerVelocity U 1 = U 2 / U 0 := by rfl

/-- Specific total energy `E = U₃ / U₀` extracted from a conservative state `U`. -/
def eulerEnergy (U : Fin 4 → ℝ) : ℝ := U 3 / U 0
theorem eulerEnergy_def (U : Fin 4 → ℝ) : eulerEnergy U = U 3 / U 0 := by rfl

/-- Specific internal energy `e = U₃ / U₀ - (1 / 2) * ‖v‖²`. -/
def eulerInternalEnergy (U : Fin 4 → ℝ) : ℝ := U 3 / U 0 - (1 / 2) * ‖eulerVelocity U‖ ^ 2
theorem eulerInternalEnergy_def (U : Fin 4 → ℝ) :
    eulerInternalEnergy U = U 3 / U 0 - (1 / 2) * ‖eulerVelocity U‖ ^ 2 := by rfl

/-- Ideal-gas pressure `P = (γ - 1) * ρ * e`. -/
def eulerPressure (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := (γ - 1) * U 0 * eulerInternalEnergy U
theorem eulerPressure_def (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerPressure γ U = (γ - 1) * U 0 * eulerInternalEnergy U := by rfl

/-- Squared Euclidean speed `‖eulerVelocity U‖² = (U₁ / U₀)² + (U₂ / U₀)²`. -/
theorem norm_sq_eulerVelocity (U : Fin 4 → ℝ) :
    ‖eulerVelocity U‖ ^ 2 = (U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2 := by
  rw [norm_sq_euclideanSpace_fin2, eulerVelocity_zero, eulerVelocity_one]

/-- Algebraic expansion of ideal-gas pressure for `U₀ ≠ 0`. -/
theorem eulerPressure_eq_of_ne_zero (γ : ℝ) {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    eulerPressure γ U = (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0)) := by
  rw [eulerPressure_def, eulerInternalEnergy_def, norm_sq_eulerVelocity]; field_simp [hU]

/-- Conservative state vector `![ρ, ρ v₀, ρ v₁, P / (γ - 1) + (1 / 2) * ρ * ‖v‖²]`. -/
def eulerConservative (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) : Fin 4 → ℝ :=
  ![ρ, ρ * v 0, ρ * v 1, P / (γ - 1) + (1 / 2) * ρ * ‖v‖ ^ 2]
theorem eulerConservative_def (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) :
    eulerConservative γ ρ v P =
      ![ρ, ρ * v 0, ρ * v 1, P / (γ - 1) + (1 / 2) * ρ * ‖v‖ ^ 2] := by rfl
@[simp, grind =] theorem eulerConservative_zero (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (P : ℝ) : eulerConservative γ ρ v P 0 = ρ := by rfl
@[simp, grind =] theorem eulerConservative_one (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (P : ℝ) : eulerConservative γ ρ v P 1 = ρ * v 0 := by rfl
@[simp, grind =] theorem eulerConservative_two (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (P : ℝ) : eulerConservative γ ρ v P 2 = ρ * v 1 := by rfl
@[simp, grind =] theorem eulerConservative_three (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (P : ℝ) : eulerConservative γ ρ v P 3 = P / (γ - 1) + (1 / 2) * ρ * ‖v‖ ^ 2 := by rfl

/-- Ideal-gas sound speed `c = √(γ * P / ρ)`. -/
def soundSpeed (γ ρ P : ℝ) : ℝ := Real.sqrt (γ * P / ρ)
theorem soundSpeed_def (γ ρ P : ℝ) : soundSpeed γ ρ P = Real.sqrt (γ * P / ρ) := by rfl

/-- Acoustic impedance `α = ρ * c`. -/
def acousticImpedance (γ ρ P : ℝ) : ℝ := ρ * soundSpeed γ ρ P
theorem acousticImpedance_def (γ ρ P : ℝ) :
    acousticImpedance γ ρ P = ρ * soundSpeed γ ρ P := by rfl

/-- Squared sound speed identity `c² = γ * P / ρ` under `0 ≤ γ`, `0 < ρ`, and `0 ≤ P`. -/
theorem soundSpeed_sq (γ ρ P : ℝ) (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hP : 0 ≤ P) :
    soundSpeed γ ρ P ^ 2 = γ * P / ρ := by
  rw [soundSpeed_def]; exact Real.sq_sqrt (div_nonneg (mul_nonneg hγ hP) hρ.le)

/-- Acoustic impedance identity `ρ * √(γ * P / ρ) = √(γ * ρ * P)` for `0 < ρ`, `0 ≤ γ`,
`0 ≤ P`. -/
theorem acousticImpedance_eq_sqrt (γ ρ P : ℝ) (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hP : 0 ≤ P) :
    acousticImpedance γ ρ P = Real.sqrt (γ * ρ * P) := by
  have hnonneg : 0 ≤ γ * P / ρ := div_nonneg (mul_nonneg hγ hP) hρ.le
  calc acousticImpedance γ ρ P
      = Real.sqrt (ρ ^ 2) * Real.sqrt (γ * P / ρ) := by
          rw [acousticImpedance_def, soundSpeed_def, Real.sqrt_sq hρ.le]
    _ = Real.sqrt (ρ ^ 2 * (γ * P / ρ)) := (Real.sqrt_mul' (ρ ^ 2) hnonneg).symm
    _ = Real.sqrt (γ * ρ * P) := by congr 1; field_simp [hρ.ne']

/-- Positivity of sound speed for `0 < γ`, `0 < ρ`, and `0 < P`. -/
theorem soundSpeed_pos (γ ρ P : ℝ) (hγ : 0 < γ) (hρ : 0 < ρ) (hP : 0 < P) :
    0 < soundSpeed γ ρ P := by
  rw [soundSpeed_def]; exact Real.sqrt_pos.mpr (div_pos (mul_pos hγ hP) hρ)

/-- Positivity of acoustic impedance for `0 < γ`, `0 < ρ`, and `0 < P`. -/
theorem acousticImpedance_pos (γ ρ P : ℝ) (hγ : 0 < γ) (hρ : 0 < ρ) (hP : 0 < P) :
    0 < acousticImpedance γ ρ P := mul_pos hρ (soundSpeed_pos γ ρ P hγ hρ hP)

@[simp, grind =] theorem eulerDensity_eulerConservative (γ ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (P : ℝ) : eulerDensity (eulerConservative γ ρ v P) = ρ := by rfl

/-- Recovery of velocity from `eulerConservative` when `ρ ≠ 0`. -/
theorem eulerVelocity_eulerConservative (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) : eulerVelocity (eulerConservative γ ρ v P) = v := by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hρ]

/-- Recovery of ideal-gas pressure from `eulerConservative` when `γ ≠ 1` and `ρ ≠ 0`. -/
theorem eulerPressure_eulerConservative {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) :
    eulerPressure γ (eulerConservative γ ρ v P) = P := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [eulerPressure_def, eulerInternalEnergy_def, eulerVelocity_eulerConservative γ hρ v P]
  simp only [eulerConservative_zero, eulerConservative_three]; field_simp [hγ1, hρ]; ring

/-- Exact round-trip reconstruction of a conservative state `U` with `U₀ ≠ 0` and `γ ≠ 1`. -/
theorem eulerConservative_inverse {γ : ℝ} (hγ : γ ≠ 1) {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    eulerConservative γ (eulerDensity U) (eulerVelocity U) (eulerPressure γ U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i; fin_cases i
  · rfl
  · simp [eulerDensity_def, mul_div_cancel₀ _ hU]
  · simp [eulerDensity_def, mul_div_cancel₀ _ hU]
  · simp only [Fin.reduceFinMk, Fin.isValue, eulerConservative_three, eulerDensity_def,
      eulerPressure_def, eulerInternalEnergy_def]; field_simp [hγ1, hU]; ring

/-! ### 2. 2D Euler Flux Tensor, Flux Jacobians, and Moving-Frame Eigenstructure -/

/-- First spatial flux component `F(U) = ![ρ v_x, ρ v_x² + P, ρ v_x v_y, (ρ E + P) v_x]`. -/
def eulerFluxX (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 1, U 1 * (U 1 / U 0) + eulerPressure γ U, U 1 * (U 2 / U 0),
    (U 3 + eulerPressure γ U) * (U 1 / U 0)]
theorem eulerFluxX_def (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxX γ U = ![U 1, U 1 * (U 1 / U 0) + eulerPressure γ U,
      U 1 * (U 2 / U 0), (U 3 + eulerPressure γ U) * (U 1 / U 0)] := by rfl
@[simp, grind =] theorem eulerFluxX_zero (γ : ℝ) (U : Fin 4 → ℝ) : eulerFluxX γ U 0 = U 1 := by rfl
@[simp, grind =] theorem eulerFluxX_one (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxX γ U 1 = U 1 * (U 1 / U 0) + eulerPressure γ U := by rfl
@[simp, grind =] theorem eulerFluxX_two (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxX γ U 2 = U 1 * (U 2 / U 0) := by rfl
@[simp, grind =] theorem eulerFluxX_three (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxX γ U 3 = (U 3 + eulerPressure γ U) * (U 1 / U 0) := by rfl

/-- Second spatial flux component `G(U) = ![ρ v_y, ρ v_x v_y, ρ v_y² + P, (ρ E + P) v_y]`. -/
def eulerFluxY (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 2, U 1 * (U 2 / U 0), U 2 * (U 2 / U 0) + eulerPressure γ U,
    (U 3 + eulerPressure γ U) * (U 2 / U 0)]
theorem eulerFluxY_def (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxY γ U = ![U 2, U 1 * (U 2 / U 0),
      U 2 * (U 2 / U 0) + eulerPressure γ U, (U 3 + eulerPressure γ U) * (U 2 / U 0)] := by rfl
@[simp, grind =] theorem eulerFluxY_zero (γ : ℝ) (U : Fin 4 → ℝ) : eulerFluxY γ U 0 = U 2 := by rfl
@[simp, grind =] theorem eulerFluxY_one (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxY γ U 1 = U 1 * (U 2 / U 0) := by rfl
@[simp, grind =] theorem eulerFluxY_two (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxY γ U 2 = U 2 * (U 2 / U 0) + eulerPressure γ U := by rfl
@[simp, grind =] theorem eulerFluxY_three (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxY γ U 3 = (U 3 + eulerPressure γ U) * (U 2 / U 0) := by rfl

/-- Directional normal flux `𝔽(U) n = n₀ F(U) + n₁ G(U)`. -/
def eulerFluxNormal (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  n 0 • eulerFluxX γ U + n 1 • eulerFluxY γ U
theorem eulerFluxNormal_def (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    eulerFluxNormal γ U n = n 0 • eulerFluxX γ U + n 1 • eulerFluxY γ U := by rfl
@[simp, grind =] theorem eulerFluxNormal_apply (γ : ℝ) (U : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    eulerFluxNormal γ U n i = n 0 * eulerFluxX γ U i + n 1 * eulerFluxY γ U i := by rfl

/-- Explicit `x`-flux evaluation on a primitive-variable conservative state `eulerConservative`. -/
theorem eulerFluxX_eulerConservative {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) :
    eulerFluxX γ (eulerConservative γ ρ v P) = ![ρ * v 0, ρ * v 0 ^ 2 + P, ρ * v 0 * v 1,
      (P / (γ - 1) + (1 / 2) * ρ * ‖v‖ ^ 2 + P) * v 0] := by
  have hP := eulerPressure_eulerConservative hγ hρ v P
  ext i; fin_cases i <;> simp [hP, mul_div_cancel_left₀ _ hρ]; ring

/-- Explicit `y`-flux evaluation on a primitive-variable conservative state `eulerConservative`. -/
theorem eulerFluxY_eulerConservative {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) :
    eulerFluxY γ (eulerConservative γ ρ v P) = ![ρ * v 1, ρ * v 0 * v 1, ρ * v 1 ^ 2 + P,
      (P / (γ - 1) + (1 / 2) * ρ * ‖v‖ ^ 2 + P) * v 1] := by
  have hP := eulerPressure_eulerConservative hγ hρ v P
  ext i; fin_cases i <;> simp [hP, mul_div_cancel_left₀ _ hρ]; ring

/-- Flux Jacobian matrix `∂F / ∂U` of the `x`-flux `eulerFluxX γ` at `U`. -/
def eulerFluxJacobianX (γ : ℝ) (U : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let vx := U 1 / U 0; let vy := U 2 / U 0
  let k := (1 / 2) * (vx ^ 2 + vy ^ 2); let H := (U 3 + eulerPressure γ U) / U 0
  Matrix.of ![ ![0, 1, 0, 0], ![(γ - 1) * k - vx ^ 2, (3 - γ) * vx, -(γ - 1) * vy, γ - 1],
    ![-vx * vy, vy, vx, 0],
    ![vx * ((γ - 1) * k - H), H - (γ - 1) * vx ^ 2, -(γ - 1) * vx * vy, γ * vx] ]
theorem eulerFluxJacobianX_def (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxJacobianX γ U =
      let vx := U 1 / U 0; let vy := U 2 / U 0
      let k := (1 / 2) * (vx ^ 2 + vy ^ 2); let H := (U 3 + eulerPressure γ U) / U 0
      Matrix.of ![ ![0, 1, 0, 0], ![(γ - 1) * k - vx ^ 2, (3 - γ) * vx, -(γ - 1) * vy, γ - 1],
        ![-vx * vy, vy, vx, 0],
        ![vx * ((γ - 1) * k - H), H - (γ - 1) * vx ^ 2, -(γ - 1) * vx * vy, γ * vx] ] := by rfl

/-- Flux Jacobian matrix `∂G / ∂U` of the `y`-flux `eulerFluxY γ` at `U`. -/
def eulerFluxJacobianY (γ : ℝ) (U : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let vx := U 1 / U 0; let vy := U 2 / U 0
  let k := (1 / 2) * (vx ^ 2 + vy ^ 2); let H := (U 3 + eulerPressure γ U) / U 0
  Matrix.of ![ ![0, 0, 1, 0], ![-vx * vy, vy, vx, 0],
    ![(γ - 1) * k - vy ^ 2, -(γ - 1) * vx, (3 - γ) * vy, γ - 1],
    ![vy * ((γ - 1) * k - H), -(γ - 1) * vx * vy, H - (γ - 1) * vy ^ 2, γ * vy] ]
theorem eulerFluxJacobianY_def (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFluxJacobianY γ U =
      let vx := U 1 / U 0; let vy := U 2 / U 0
      let k := (1 / 2) * (vx ^ 2 + vy ^ 2); let H := (U 3 + eulerPressure γ U) / U 0
      Matrix.of ![ ![0, 0, 1, 0], ![-vx * vy, vy, vx, 0],
        ![(γ - 1) * k - vy ^ 2, -(γ - 1) * vx, (3 - γ) * vy, γ - 1],
        ![vy * ((γ - 1) * k - H), -(γ - 1) * vx * vy, H - (γ - 1) * vy ^ 2, γ * vy] ] := by rfl

private abbrev stateProj (j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j
private lemma hasFDerivAt_coord (j : Fin 4) (U : Fin 4 → ℝ) :
    HasFDerivAt (fun Y : Fin 4 → ℝ ↦ Y j) (stateProj j) U := hasFDerivAt_apply j U

private lemma hasFDerivAt_fluxDiag (γ : ℝ) {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) {j₁ j₂ : Fin 4}
    (hj : (j₁ = 1 ∧ j₂ = 2) ∨ (j₁ = 2 ∧ j₂ = 1)) (L : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (hL : ∀ h : Fin 4 → ℝ, L h =
      ((γ - 1) * ((1 / 2) * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2)) - (U j₁ / U 0) ^ 2) * h 0 +
        (3 - γ) * (U j₁ / U 0) * h j₁ - (γ - 1) * (U j₂ / U 0) * h j₂ + (γ - 1) * h 3) :
    HasFDerivAt (fun Y : Fin 4 → ℝ ↦ Y j₁ * (Y j₁ / Y 0) + eulerPressure γ Y) L U := by
  have hne : ∀ᶠ Y : Fin 4 → ℝ in 𝓝 U, Y 0 ≠ 0 := (continuous_apply 0).continuousAt.eventually_ne hU
  refine ((((hasFDerivAt_div_real ((hasFDerivAt_coord j₁ U).pow 2) (hasFDerivAt_coord 0 U)
      hU).const_mul ((3 - γ) / 2)).sub ((hasFDerivAt_div_real ((hasFDerivAt_coord j₂ U).pow 2)
      (hasFDerivAt_coord 0 U) hU).const_mul ((γ - 1) / 2))).add
      ((hasFDerivAt_coord 3 U).const_mul (γ - 1))).congr_of_eventuallyEq
      (hne.mono fun Y hY ↦ ?_) |>.congr_fderiv ?_
  · simp only [eulerPressure_eq_of_ne_zero γ hY, Pi.add_apply, Pi.sub_apply]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp [hY] <;> ring
  · ext h; simp only [hL h, add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, ContinuousLinearMap.proj_apply]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp [hU] <;> ring

private lemma hasFDerivAt_fluxOff {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) (L : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (hL : ∀ h : Fin 4 → ℝ, L h =
      (-(U 1 / U 0) * (U 2 / U 0)) * h 0 + (U 2 / U 0) * h 1 + (U 1 / U 0) * h 2) :
    HasFDerivAt (fun Y : Fin 4 → ℝ ↦ Y 1 * (Y 2 / Y 0)) L U := by
  refine (hasFDerivAt_div_real ((hasFDerivAt_coord 1 U).mul (hasFDerivAt_coord 2 U))
    (hasFDerivAt_coord 0 U) hU).congr_of_eventuallyEq (Eventually.of_forall fun Y ↦ ?_)
    |>.congr_fderiv ?_
  · simp only [Pi.mul_apply]; ring
  · ext h; simp only [hL h, sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
      ContinuousLinearMap.proj_apply]; field_simp [hU]; ring

private lemma hasFDerivAt_fluxEnergy (γ : ℝ) {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) {j₁ j₂ : Fin 4}
    (hj : (j₁ = 1 ∧ j₂ = 2) ∨ (j₁ = 2 ∧ j₂ = 1)) (L : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (hL : ∀ h : Fin 4 → ℝ, L h =
      (U j₁ / U 0) * ((γ - 1) * ((1 / 2) * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2)) -
        (U 3 + eulerPressure γ U) / U 0) * h 0 +
      ((U 3 + eulerPressure γ U) / U 0 - (γ - 1) * (U j₁ / U 0) ^ 2) * h j₁ -
      (γ - 1) * (U j₁ / U 0) * (U j₂ / U 0) * h j₂ + γ * (U j₁ / U 0) * h 3) :
    HasFDerivAt (fun Y : Fin 4 → ℝ ↦ (Y 3 + eulerPressure γ Y) * (Y j₁ / Y 0)) L U := by
  have hne : ∀ᶠ Y : Fin 4 → ℝ in 𝓝 U, Y 0 ≠ 0 := (continuous_apply 0).continuousAt.eventually_ne hU
  have hq13 := hasFDerivAt_div_real ((hasFDerivAt_coord j₁ U).mul (hasFDerivAt_coord 3 U))
    (hasFDerivAt_coord 0 U) hU
  have hq12 := hasFDerivAt_div_real
    ((hasFDerivAt_coord j₁ U).mul (((hasFDerivAt_coord j₁ U).pow 2).add
      ((hasFDerivAt_coord j₂ U).pow 2)))
    ((hasFDerivAt_coord 0 U).pow 2) (pow_ne_zero 2 hU)
  refine ((hq13.const_mul γ).sub (hq12.const_mul ((γ - 1) / 2))).congr_of_eventuallyEq
    (hne.mono fun Y hY ↦ ?_) |>.congr_fderiv ?_
  · simp only [eulerPressure_eq_of_ne_zero γ hY, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp [hY] <;> ring
  · ext h; simp only [hL h, eulerPressure_eq_of_ne_zero γ hU, sub_apply, add_apply, smul_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.add_apply,
      ContinuousLinearMap.proj_apply]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp [hU] <;> ring

/-- Fréchet differentiability of the `x`-flux `eulerFluxX γ` at any `U` with `U₀ ≠ 0`, with
derivative given by `eulerFluxJacobianX γ U`. -/
theorem hasFDerivAt_eulerFluxX (γ : ℝ) {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt (eulerFluxX γ) (eulerFluxJacobianX γ U).mulVecLin.toContinuousLinearMap U := by
  refine hasFDerivAt_pi'' fun i ↦ ?_; fin_cases i
  · exact (hasFDerivAt_apply 1 U).congr_fderiv
      (by ext h; simp [eulerFluxJacobianX_def, dotProduct, Fin.sum_univ_four])
  · exact hasFDerivAt_fluxDiag γ hU (Or.inl ⟨rfl, rfl⟩) _ fun h ↦ by
      simp [eulerFluxJacobianX_def, dotProduct, Fin.sum_univ_four]; ring
  · exact hasFDerivAt_fluxOff hU _ fun h ↦ by
      simp [eulerFluxJacobianX_def, dotProduct, Fin.sum_univ_four]
  · exact hasFDerivAt_fluxEnergy γ hU (Or.inl ⟨rfl, rfl⟩) _ fun h ↦ by
      simp [eulerFluxJacobianX_def, dotProduct, Fin.sum_univ_four]; ring

/-- Fréchet differentiability of the `y`-flux `eulerFluxY γ` at any `U` with `U₀ ≠ 0`, with
derivative given by `eulerFluxJacobianY γ U`. -/
theorem hasFDerivAt_eulerFluxY (γ : ℝ) {U : Fin 4 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt (eulerFluxY γ) (eulerFluxJacobianY γ U).mulVecLin.toContinuousLinearMap U := by
  refine hasFDerivAt_pi'' fun i ↦ ?_; fin_cases i
  · exact (hasFDerivAt_apply 2 U).congr_fderiv
      (by ext h; simp [eulerFluxJacobianY_def, dotProduct, Fin.sum_univ_four])
  · exact hasFDerivAt_fluxOff hU _ fun h ↦ by
      simp [eulerFluxJacobianY_def, dotProduct, Fin.sum_univ_four]
  · exact hasFDerivAt_fluxDiag γ hU (Or.inr ⟨rfl, rfl⟩) _ fun h ↦ by
      simp [eulerFluxJacobianY_def, dotProduct, Fin.sum_univ_four]; ring
  · exact hasFDerivAt_fluxEnergy γ hU (Or.inr ⟨rfl, rfl⟩) _ fun h ↦ by
      simp [eulerFluxJacobianY_def, dotProduct, Fin.sum_univ_four]; ring

/-- Fréchet differentiability of the directional normal flux `U ↦ eulerFluxNormal γ U n`. -/
theorem hasFDerivAt_eulerFluxNormal (γ : ℝ) {U : Fin 4 → ℝ} (hU : U 0 ≠ 0)
    (n : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun Y ↦ eulerFluxNormal γ Y n)
      (n 0 • eulerFluxJacobianX γ U + n 1 • eulerFluxJacobianY γ U).mulVecLin.toContinuousLinearMap
      U := by
  refine (((hasFDerivAt_eulerFluxX γ hU).const_smul (n 0)).add
    ((hasFDerivAt_eulerFluxY γ hU).const_smul (n 1))).congr_fderiv ?_
  ext h i; simp

/-- Directional moving-frame flux Jacobian `n₀ (∂F/∂U - w₀ I₄) + n₁ (∂G/∂U - w₁ I₄)`. -/
def eulerMovingFluxJacobian (γ : ℝ) (U : Fin 4 → ℝ) (n w : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  n 0 • (eulerFluxJacobianX γ U - w 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) +
    n 1 • (eulerFluxJacobianY γ U - w 1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))
theorem eulerMovingFluxJacobian_def (γ : ℝ) (U : Fin 4 → ℝ) (n w : EuclideanSpace ℝ (Fin 2)) :
    eulerMovingFluxJacobian γ U n w =
      n 0 • (eulerFluxJacobianX γ U - w 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) +
        n 1 • (eulerFluxJacobianY γ U - w 1 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by rfl

/-- Decomposition of the moving-frame Jacobian into normal flux Jacobian minus `⟨w, n⟩ I₄`. -/
theorem eulerMovingFluxJacobian_eq_sub (γ : ℝ) (U : Fin 4 → ℝ) (n w : EuclideanSpace ℝ (Fin 2)) :
    eulerMovingFluxJacobian γ U n w =
      n 0 • eulerFluxJacobianX γ U + n 1 • eulerFluxJacobianY γ U -
        (inner ℝ w n) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [eulerMovingFluxJacobian_def, inner_euclideanSpace_fin2]
  simp only [smul_sub, smul_smul, add_smul, mul_comm (w _) (n _)]; abel

/-- Explicit family of four right eigenvectors of the 2D Euler directional flux Jacobian along
direction `n`: acoustic (`-c`), entropy, shear/vorticity, and acoustic (`+c`) waves. -/
def eulerRightEigenvectors (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    Fin 4 → Fin 4 → ℝ :=
  let v := eulerVelocity U; let c := soundSpeed γ (eulerDensity U) (eulerPressure γ U)
  let H := (U 3 + eulerPressure γ U) / U 0; let vn := inner ℝ v n
  ![ ![1, v 0 - c * n 0, v 1 - c * n 1, H - c * vn], ![1, v 0, v 1, (1 / 2) * ‖v‖ ^ 2],
     ![0, -n 1, n 0, v 1 * n 0 - v 0 * n 1], ![1, v 0 + c * n 0, v 1 + c * n 1, H + c * vn] ]
theorem eulerRightEigenvectors_def (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    eulerRightEigenvectors γ U n =
      let v := eulerVelocity U; let c := soundSpeed γ (eulerDensity U) (eulerPressure γ U)
      let H := (U 3 + eulerPressure γ U) / U 0; let vn := inner ℝ v n
      ![ ![1, v 0 - c * n 0, v 1 - c * n 1, H - c * vn], ![1, v 0, v 1, (1 / 2) * ‖v‖ ^ 2],
         ![0, -n 1, n 0, v 1 * n 0 - v 0 * n 1],
         ![1, v 0 + c * n 0, v 1 + c * n 1, H + c * vn] ] := by rfl

private lemma normalFluxJacobian_eigenvector {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < eulerDensity U) (hP : 0 < eulerPressure γ U)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (i : Fin 4) :
    (n 0 • eulerFluxJacobianX γ U + n 1 • eulerFluxJacobianY γ U) *ᵥ
        eulerRightEigenvectors γ U n i =
      (inner ℝ (eulerVelocity U) n +
        ![-soundSpeed γ (eulerDensity U) (eulerPressure γ U), 0, 0,
          soundSpeed γ (eulerDensity U) (eulerPressure γ U)] i) •
        eulerRightEigenvectors γ U n i := by
  have hU0 : U 0 ≠ 0 := hρ.ne'
  have hγ1 : γ - 1 ≠ 0 := by
    intro h; rw [eulerPressure_def, h, zero_mul, zero_mul] at hP; exact lt_irrefl 0 hP
  have hn2 : (WithLp.ofLp n) 0 ^ 2 = 1 - (WithLp.ofLp n) 1 ^ 2 := by
    have : n 0 ^ 2 + n 1 ^ 2 = 1 := by rw [← norm_sq_euclideanSpace_fin2, hn, one_pow]
    linarith
  have hH : (U 3 + eulerPressure γ U) / U 0 =
      soundSpeed γ (eulerDensity U) (eulerPressure γ U) ^ 2 / (γ - 1) +
        (1 / 2) * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2) := by
    rw [soundSpeed_sq γ (eulerDensity U) (eulerPressure γ U) hγ.le hρ hP.le,
      eulerDensity_def, eulerPressure_eq_of_ne_zero γ hU0]; field_simp [hU0, hγ1]; ring
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  ext j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerFluxJacobianX_def,
      eulerFluxJacobianY_def, eulerRightEigenvectors_def, inner_euclideanSpace_fin2,
      norm_sq_eulerVelocity, eulerVelocity_zero, eulerVelocity_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals try rw [hH]
  all_goals field_simp [hγ1]
  all_goals ring_nf
  all_goals rw [hn2]
  all_goals ring

/-- Exact eigenvalue identity for the four right eigenvectors of the moving-frame directional flux
Jacobian: `uₙ - wₙ - c`, `uₙ - wₙ`, `uₙ - wₙ`, and `uₙ - wₙ + c`. -/
theorem eulerMovingFluxJacobian_eigenvector {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < eulerDensity U) (hP : 0 < eulerPressure γ U)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    (eulerMovingFluxJacobian γ U n w) *ᵥ eulerRightEigenvectors γ U n i =
      (inner ℝ (eulerVelocity U) n - inner ℝ w n +
        ![-soundSpeed γ (eulerDensity U) (eulerPressure γ U), 0, 0,
          soundSpeed γ (eulerDensity U) (eulerPressure γ U)] i) •
        eulerRightEigenvectors γ U n i := by
  rw [eulerMovingFluxJacobian_eq_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    normalFluxJacobian_eigenvector hγ hρ hP hn i]; module

/-- Eigenvalue specialization of `eulerMovingFluxJacobian_eigenvector` for primitive variables
`U = eulerConservative γ ρ v P` (`0 < γ`, `γ ≠ 1`, `0 < ρ`, `0 < P`, `‖n‖ = 1`). -/
theorem eulerMovingFluxJacobian_eigenvector_eulerConservative {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (v : EuclideanSpace ℝ (Fin 2)) {P : ℝ} (hP : 0 < P)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    let U := eulerConservative γ ρ v P
    (eulerMovingFluxJacobian γ U n w) *ᵥ eulerRightEigenvectors γ U n i =
      (inner ℝ v n - inner ℝ w n + ![-soundSpeed γ ρ P, 0, 0, soundSpeed γ ρ P] i) •
        eulerRightEigenvectors γ U n i := by
  intro U
  have hρU : 0 < eulerDensity U := by simpa [U] using hρ
  have hPU : 0 < eulerPressure γ U := by
    simpa [U, eulerPressure_eulerConservative hγ1 hρ.ne' v P] using hP
  simpa [U, eulerVelocity_eulerConservative γ hρ.ne' v P,
    eulerPressure_eulerConservative hγ1 hρ.ne' v P] using
    eulerMovingFluxJacobian_eigenvector hγ hρU hPU hn w i

/-- The four explicit right eigenvectors of the directional 2D Euler flux Jacobian are linearly
independent whenever `0 < γ`, `0 < eulerDensity U`, `0 < eulerPressure γ U`, and `‖n‖ = 1`. -/
theorem linearIndependent_eulerRightEigenvectors {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < eulerDensity U) (hP : 0 < eulerPressure γ U)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    LinearIndependent ℝ (eulerRightEigenvectors γ U n) := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  set c := soundSpeed γ (eulerDensity U) (eulerPressure γ U)
  set vx := eulerVelocity U 0; set vy := eulerVelocity U 1
  set H := (U 3 + eulerPressure γ U) / U 0; set k := (1 / 2) * ‖eulerVelocity U‖ ^ 2
  have hU0 : U 0 ≠ 0 := hρ.ne'
  have hc_pos : 0 < c := soundSpeed_pos γ (eulerDensity U) (eulerPressure γ U) hγ hρ hP
  have hγ1 : γ - 1 ≠ 0 := by
    intro h; rw [eulerPressure_def, h, zero_mul, zero_mul] at hP; exact lt_irrefl 0 hP
  have hn2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by rw [← norm_sq_euclideanSpace_fin2, hn, one_pow]
  have hHk : H - k ≠ 0 := by
    have hdiff : (γ - 1) * (H - k) = c ^ 2 := by
      simp only [H, k]; rw [soundSpeed_sq γ (eulerDensity U) (eulerPressure γ U) hγ.le hρ hP.le,
        eulerDensity_def, norm_sq_eulerVelocity, eulerPressure_eq_of_ne_zero γ hU0]
      field_simp [hU0, hγ1]; ring
    intro hz; rw [hz, mul_zero] at hdiff; exact (pow_pos hc_pos 2).ne' hdiff.symm
  have hcomp (i : Fin 4) : (∑ j : Fin 4, f j • eulerRightEigenvectors γ U n j) i = 0 :=
    congrFun hf i
  have h0 := hcomp 0; have h1 := hcomp 1; have h2 := hcomp 2; have h3 := hcomp 3
  simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero,
    add_zero, eulerRightEigenvectors_def, inner_euclideanSpace_fin2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  change f 0 + f 1 + f 3 = 0 at h0
  change f 0 * (vx - c * n 0) + f 1 * vx + f 2 * -n 1 + f 3 * (vx + c * n 0) = 0 at h1
  change f 0 * (vy - c * n 1) + f 1 * vy + f 2 * n 0 + f 3 * (vy + c * n 1) = 0 at h2
  change f 0 * (H - c * (vx * n 0 + vy * n 1)) + f 1 * k +
    f 2 * (vy * n 0 - vx * n 1) + f 3 * (H + c * (vx * n 0 + vy * n 1)) = 0 at h3
  have hf2 : f 2 = 0 := by
    have hcomb : (n 0 ^ 2 + n 1 ^ 2) * f 2 = 0 := by
      linear_combination -n 1 * h1 + n 0 * h2 - (vy * n 0 - vx * n 1) * h0
    rwa [hn2, one_mul] at hcomb
  have hf30 : f 3 = f 0 := by
    have hcomb : c * (n 0 ^ 2 + n 1 ^ 2) * (f 3 - f 0) = 0 := by
      linear_combination n 0 * h1 + n 1 * h2 - (vx * n 0 + vy * n 1) * h0
    rw [hn2, mul_one] at hcomb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hc_pos.ne')
  have hf1 : f 1 = -(2 * f 0) := by linarith
  have hf0 : f 0 = 0 := by
    have hcomb : 2 * f 0 * (H - k) = 0 := by
      calc 2 * f 0 * (H - k) = f 0 * (H - c * (vx * n 0 + vy * n 1)) + f 1 * k +
          f 2 * (vy * n 0 - vx * n 1) + f 3 * (H + c * (vx * n 0 + vy * n 1)) := by
            rw [hf2, hf30, hf1]; ring
        _ = 0 := h3
    exact ((mul_eq_zero.mp hcomb).resolve_right hHk |> mul_eq_zero.mp).resolve_left two_ne_zero
  intro i; fin_cases i <;> simp [hf0, hf1, hf2, hf30]

/-! ### 3. Lagrangian Moving Control Volume Flux Identity -/

/-- General Lagrangian moving control volume flux identity:
`𝔽(U) n - (v · n) U = ![0, P n₀, P n₁, P (v · n)]` for `U₀ ≠ 0`. -/
theorem eulerFluxNormal_sub_smul_of_ne_zero (γ : ℝ) {U : Fin 4 → ℝ} (hU : U 0 ≠ 0)
    (n : EuclideanSpace ℝ (Fin 2)) :
    eulerFluxNormal γ U n - (inner ℝ (eulerVelocity U) n) • U =
      ![0, eulerPressure γ U * n 0, eulerPressure γ U * n 1,
        eulerPressure γ U * inner ℝ (eulerVelocity U) n] := by
  ext i; fin_cases i <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    eulerFluxNormal_apply, inner_euclideanSpace_fin2, eulerVelocity_zero, eulerVelocity_one]
  · simp [eulerFluxX_zero, eulerFluxY_zero]; field_simp [hU]; ring
  · simp [eulerFluxX_one, eulerFluxY_one]; field_simp [hU]; ring
  · simp [eulerFluxX_two, eulerFluxY_two]; field_simp [hU]; ring
  · simp [eulerFluxX_three, eulerFluxY_three]; field_simp [hU]; ring

/-- Lagrangian moving control volume flux identity on conservative states `eulerConservative`:
`𝔽(U) n - (v · n) U = ![0, P n₀, P n₁, P (v · n)]` for `ρ ≠ 0` and `γ ≠ 1`. -/
theorem eulerFluxNormal_sub_smul_eulerConservative {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    eulerFluxNormal γ (eulerConservative γ ρ v P) n -
        (inner ℝ v n) • eulerConservative γ ρ v P = ![0, P * n 0, P * n 1, P * inner ℝ v n] := by
  have hU : (eulerConservative γ ρ v P) 0 ≠ 0 := by simp [hρ]
  have hres := eulerFluxNormal_sub_smul_of_ne_zero γ hU n
  rwa [eulerVelocity_eulerConservative γ hρ v P,
    eulerPressure_eulerConservative hγ hρ v P] at hres

end Euler2D

end Papers.arxiv_2605_04660

end
