module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_22189.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Riemann-Invariant Formulation of the Hydraulic-Structural ODE-PDE System

This module formalizes Section 3.1 of `arXiv:2610.22189v3`: the
characteristic impedances, wave-speed matrices, `2 × 2` subsystem and `8 × 8` assembled Riemann
transformation matrices, exact matrix and vector inversion identities, structural velocity-to-norm
gain `C_v = 1 / √2`, ODE and PDE source terms in Riemann variables, and classical equivalence with
the physical PDEs.

## Main declarations

* `Papers.arxiv_2610_22189.WellboreGeometry.Zf`, `WellboreGeometry.Zs`,
  `WellboreGeometry.waveSpeed`, `WellboreGeometry.lambda0Matrix`, `WellboreGeometry.lambdaMatrix`:
  characteristic impedances and transport wave-speed matrices.
* `Papers.arxiv_2610_22189.WellboreGeometry.RkMatrix`, `WellboreGeometry.LkMatrix`,
  `WellboreGeometry.RsMatrix`, `WellboreGeometry.LsMatrix`, `WellboreGeometry.RMatrix`,
  `WellboreGeometry.LMatrix`, `WellboreGeometry.riemannEquiv`: subsystem and assembled `8 × 8`
  Riemann transformation matrices and their exact inversion identities.
* `Papers.arxiv_2610_22189.wPos`, `wNeg`, `riemannPair`, `riemannVelCoeff`,
  `abs_vel_le_riemannVelCoeff_mul_norm`: outgoing/ingoing characteristic projections, subsystem
  Euclidean pairs, and the structural velocity bound `|v| ≤ (1 / √2) ‖w_4‖_{ℓ^2}`.
* `Papers.arxiv_2610_22189.frbdRiemannSource`, `WellboreGeometry.pdeRiemannSource`,
  `WellboreGeometry.pdeBaseSource`, `WellboreGeometry.IsClassicalRiemannPDESolution`,
  `WellboreGeometry.isClassicalRiemannPDESolution_of_isPhysicalPDESolution`: ODE and PDE source
  terms in Riemann variables and classical transformation from physical PDEs.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.1
  (, lines 479–565) and Section 3.2.2 (, lines
  658–677).

## Formalization Notes

See `Papers/arxiv_2610_22189/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix

/-! ### 1. Characteristic impedances and transport wave-speed matrices -/

namespace WellboreGeometry

variable (G : WellboreGeometry)

/-- Hydraulic characteristic impedance `Z_f = √(β ρ) > 0`. -/
@[expose] def Zf : ℝ := Real.sqrt (G.β * G.ρ)

/-- Structural drillstring characteristic impedance `Z_s = √(E ρ_s) > 0`.
-/
@[expose] def Zs : ℝ := Real.sqrt (G.E * G.ρs)

/-- Strict positivity of hydraulic impedance `Z_f`. -/
theorem hZf_pos : 0 < G.Zf := Real.sqrt_pos.mpr (mul_pos G.hβ G.hρ)

/-- Strict positivity of structural impedance `Z_s`. -/
theorem hZs_pos : 0 < G.Zs := Real.sqrt_pos.mpr (mul_pos G.hE G.hρs)

/-- Positive transport wave speeds `[c_p, c_a, c_b, c_s]` on the rescaled unit interval `[0, 1]`
(Eq. (32), line 537). -/
@[expose] def waveSpeed : Fin 4 → ℝ
  | 0 => Real.sqrt (G.β / G.ρ) / G.Ls
  | 1 => Real.sqrt (G.β / G.ρ) / G.Ls
  | 2 => Real.sqrt (G.β / G.ρ) / G.Lb
  | 3 => Real.sqrt (G.E / G.ρs) / G.Ls

/-- Every characteristic wave speed `λ_i` (`i ∈ {0, 1, 2, 3}`) is strictly positive. -/
theorem waveSpeed_pos (i : Fin 4) : 0 < G.waveSpeed i := by
  fin_cases i <;> simp only [waveSpeed]
  · exact div_pos (Real.sqrt_pos.mpr (div_pos G.hβ G.hρ)) G.hLs
  · exact div_pos (Real.sqrt_pos.mpr (div_pos G.hβ G.hρ)) G.hLs
  · exact div_pos (Real.sqrt_pos.mpr (div_pos G.hβ G.hρ)) G.hLb
  · exact div_pos (Real.sqrt_pos.mpr (div_pos G.hE G.hρs)) G.hLs

/-- Positive-definite `4 × 4` diagonal wave-speed matrix `Λ_0 = diag(c_p, c_a, c_b, c_s)`
(Eq. (31), line 529). -/
@[expose] def lambda0Matrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal G.waveSpeed

/-- Signed `8 × 8` characteristic entries `[λ_1, λ_2, λ_3, λ_4, -λ_1, -λ_2, -λ_3, -λ_4]`. -/
@[expose] def lambdaDiag : Fin 8 → ℝ := fun m ↦
  if h : m.1 < 4 then G.waveSpeed ⟨m.1, h⟩ else -G.waveSpeed ⟨m.1 - 4, by omega⟩

/-- Full `8 × 8` diagonal transport matrix `Λ = diag(Λ_0, -Λ_0)` (Eq. (31), line 528). -/
@[expose] def lambdaMatrix : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal G.lambdaDiag

/-- `Λ_0` is strictly positive definite (`Λ_0 ≻ 0`). -/
theorem posDef_lambda0Matrix : G.lambda0Matrix.PosDef :=
  Matrix.PosDef.diagonal fun i ↦ G.waveSpeed_pos i

/-- `Λ` is symmetric (`Λ ∈ Sym_8(ℝ)`). -/
theorem isSymm_lambdaMatrix : G.lambdaMatrix.IsSymm :=
  Matrix.isSymm_diagonal G.lambdaDiag

/-- `Λ` has nonzero determinant (`Λ ∈ GL_8(ℝ)`). -/
theorem det_lambdaMatrix_ne_zero : G.lambdaMatrix.det ≠ 0 := by
  rw [lambdaMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  intro m _
  simp only [lambdaDiag]
  split_ifs with h
  · exact (G.waveSpeed_pos ⟨m.1, h⟩).ne'
  · exact neg_ne_zero.mpr (G.waveSpeed_pos ⟨m.1 - 4, by omega⟩).ne'

/-! ### 2. Subsystem and assembled `8 × 8` Riemann transformation matrices -/

/-- `2 × 2` hydraulic Riemann matrix `R_k(z) = [[A_k / Z_f, 1], [-A_k / Z_f, 1]]`
(Eq. (27a), line 492). -/
@[expose] def RkMatrix (Ak : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => Ak / G.Zf
    | 0, 1 => 1
    | 1, 0 => -(Ak / G.Zf)
    | 1, 1 => 1

/-- Inverse `2 × 2` hydraulic Riemann matrix `L_k(z) = (1/2) [[Z_f / A_k, -Z_f / A_k], [1, 1]]`
(Eq. (28a), line 499). -/
@[expose] def LkMatrix (Ak : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => G.Zf / (2 * Ak)
    | 0, 1 => -(G.Zf / (2 * Ak))
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 2

/-- `2 × 2` structural Riemann matrix `R_s = [[-1 / Z_s, 1], [1 / Z_s, 1]]`.
-/
@[expose] def RsMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => -(1 / G.Zs)
    | 0, 1 => 1
    | 1, 0 => 1 / G.Zs
    | 1, 1 => 1

/-- Inverse `2 × 2` structural Riemann matrix `L_s = (1/2) [[-Z_s, Z_s], [1, 1]]`. -/
@[expose] def LsMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => -(G.Zs / 2)
    | 0, 1 => G.Zs / 2
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 2

/-- Right-inverse identity `R_k(A_k) L_k(A_k) = I_2` for `A_k ≠ 0`. -/
theorem RkMatrix_mul_LkMatrix {Ak : ℝ} (hA : Ak ≠ 0) :
    G.RkMatrix Ak * G.LkMatrix Ak = 1 := by
  have hZf : G.Zf ≠ 0 := G.hZf_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RkMatrix, LkMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hA, hZf] <;> ring

/-- Left-inverse identity `L_k(A_k) R_k(A_k) = I_2` for `A_k ≠ 0`. -/
theorem LkMatrix_mul_RkMatrix {Ak : ℝ} (hA : Ak ≠ 0) :
    G.LkMatrix Ak * G.RkMatrix Ak = 1 := by
  have hZf : G.Zf ≠ 0 := G.hZf_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RkMatrix, LkMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hA, hZf] <;> ring

/-- Right-inverse identity `R_s L_s = I_2`. -/
@[simp]
theorem RsMatrix_mul_LsMatrix : G.RsMatrix * G.LsMatrix = 1 := by
  have hZs : G.Zs ≠ 0 := G.hZs_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RsMatrix, LsMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hZs] <;> ring

/-- Left-inverse identity `L_s R_s = I_2`. -/
@[simp]
theorem LsMatrix_mul_RsMatrix : G.LsMatrix * G.RsMatrix = 1 := by
  have hZs : G.Zs ≠ 0 := G.hZs_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RsMatrix, LsMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hZs] <;> ring

/-- Assembled `8 × 8` forward Riemann matrix `R(z)` mapping
`u = [p_p, q_p, p_a, q_a, p_b, q_b, σ, v]^T` to
`w = [w_p^+, w_a^+, w_b^+, w_s^+, w_p^-, w_a^-, w_b^-, w_s^-]^T` (Eq. (29a), line 509). -/
@[expose] def RMatrix (z : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => G.Ap z / G.Zf     | 0, 1 => 1
    | 1, 2 => G.Aa z / G.Zf     | 1, 3 => 1
    | 2, 4 => G.Ab z / G.Zf     | 2, 5 => 1
    | 3, 6 => -(1 / G.Zs)       | 3, 7 => 1
    | 4, 0 => -(G.Ap z / G.Zf)  | 4, 1 => 1
    | 5, 2 => -(G.Aa z / G.Zf)  | 5, 3 => 1
    | 6, 4 => -(G.Ab z / G.Zf)  | 6, 5 => 1
    | 7, 6 => 1 / G.Zs          | 7, 7 => 1
    | _, _ => 0

/-- Assembled `8 × 8` inverse Riemann matrix `L(z) = R(z)^{-1}` mapping `w` back to physical
variables `u = L(z) w` (Eq. (29b), line 514). -/
@[expose] def LMatrix (z : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => G.Zf / (2 * G.Ap z) | 0, 4 => -(G.Zf / (2 * G.Ap z))
    | 1, 0 => 1 / 2               | 1, 4 => 1 / 2
    | 2, 1 => G.Zf / (2 * G.Aa z) | 2, 5 => -(G.Zf / (2 * G.Aa z))
    | 3, 1 => 1 / 2               | 3, 5 => 1 / 2
    | 4, 2 => G.Zf / (2 * G.Ab z) | 4, 6 => -(G.Zf / (2 * G.Ab z))
    | 5, 2 => 1 / 2               | 5, 6 => 1 / 2
    | 6, 3 => -(G.Zs / 2)         | 6, 7 => G.Zs / 2
    | 7, 3 => 1 / 2               | 7, 7 => 1 / 2
    | _, _ => 0

/-- Component formulas for `R(z) u`. -/
theorem RMatrix_mulVec_apply (z : ℝ) (u : Fin 8 → ℝ) :
    (G.RMatrix z *ᵥ u) 0 = G.Ap z / G.Zf * u 0 + u 1 ∧
    (G.RMatrix z *ᵥ u) 1 = G.Aa z / G.Zf * u 2 + u 3 ∧
    (G.RMatrix z *ᵥ u) 2 = G.Ab z / G.Zf * u 4 + u 5 ∧
    (G.RMatrix z *ᵥ u) 3 = -(1 / G.Zs) * u 6 + u 7 ∧
    (G.RMatrix z *ᵥ u) 4 = -(G.Ap z / G.Zf) * u 0 + u 1 ∧
    (G.RMatrix z *ᵥ u) 5 = -(G.Aa z / G.Zf) * u 2 + u 3 ∧
    (G.RMatrix z *ᵥ u) 6 = -(G.Ab z / G.Zf) * u 4 + u 5 ∧
    (G.RMatrix z *ᵥ u) 7 = 1 / G.Zs * u 6 + u 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [RMatrix, mulVec, dotProduct, Fin.sum_univ_eight]

/-- Component formulas for `L(z) w`. -/
theorem LMatrix_mulVec_apply (z : ℝ) (w : Fin 8 → ℝ) :
    (G.LMatrix z *ᵥ w) 0 = G.Zf / (2 * G.Ap z) * (w 0 - w 4) ∧
    (G.LMatrix z *ᵥ w) 1 = (w 0 + w 4) / 2 ∧
    (G.LMatrix z *ᵥ w) 2 = G.Zf / (2 * G.Aa z) * (w 1 - w 5) ∧
    (G.LMatrix z *ᵥ w) 3 = (w 1 + w 5) / 2 ∧
    (G.LMatrix z *ᵥ w) 4 = G.Zf / (2 * G.Ab z) * (w 2 - w 6) ∧
    (G.LMatrix z *ᵥ w) 5 = (w 2 + w 6) / 2 ∧
    (G.LMatrix z *ᵥ w) 6 = G.Zs / 2 * (w 7 - w 3) ∧
    (G.LMatrix z *ᵥ w) 7 = (w 3 + w 7) / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [LMatrix, mulVec, dotProduct, Fin.sum_univ_eight]
      ring

/-- Pointwise right-inverse identity `R(z) (L(z) w) = w` on `[0, 1]`. -/
theorem RMatrix_mulVec_LMatrix {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (w : Fin 8 → ℝ) :
    G.RMatrix z *ᵥ (G.LMatrix z *ᵥ w) = w := by
  have hAp : G.Ap z ≠ 0 := (G.hAp_pos hz).ne'
  have hAa : G.Aa z ≠ 0 := (G.hAa_pos z hz).ne'
  have hAb : G.Ab z ≠ 0 := (G.hAb_pos z hz).ne'
  have hZf : G.Zf ≠ 0 := G.hZf_pos.ne'
  have hZs : G.Zs ≠ 0 := G.hZs_pos.ne'
  obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩ := G.RMatrix_mulVec_apply z (G.LMatrix z *ᵥ w)
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩ := G.LMatrix_mulVec_apply z w
  ext m
  fin_cases m
  · simp only [Fin.zero_eta]; rw [hR0, hL0, hL1]; field_simp [hAp, hZf]; ring
  · simp only [Fin.mk_one]; rw [hR1, hL2, hL3]; field_simp [hAa, hZf]; ring
  · change (G.RMatrix z *ᵥ (G.LMatrix z *ᵥ w)) 2 = w 2
    rw [hR2, hL4, hL5]; field_simp [hAb, hZf]; ring
  · change (G.RMatrix z *ᵥ (G.LMatrix z *ᵥ w)) 3 = w 3
    rw [hR3, hL6, hL7]; field_simp [hZs]; ring
  · change (G.RMatrix z *ᵥ (G.LMatrix z *ᵥ w)) 4 = w 4
    rw [hR4, hL0, hL1]; field_simp [hAp, hZf]; ring
  · change (G.RMatrix z *ᵥ (G.LMatrix z *ᵥ w)) 5 = w 5
    rw [hR5, hL2, hL3]; field_simp [hAa, hZf]; ring
  · change (G.RMatrix z *ᵥ (G.LMatrix z *ᵥ w)) 6 = w 6
    rw [hR6, hL4, hL5]; field_simp [hAb, hZf]; ring
  · change (G.RMatrix z *ᵥ (G.LMatrix z *ᵥ w)) 7 = w 7
    rw [hR7, hL6, hL7]; field_simp [hZs]; ring

/-- Pointwise left-inverse identity `L(z) (R(z) u) = u` on `[0, 1]`. -/
theorem LMatrix_mulVec_RMatrix {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (u : Fin 8 → ℝ) :
    G.LMatrix z *ᵥ (G.RMatrix z *ᵥ u) = u := by
  have hAp : G.Ap z ≠ 0 := (G.hAp_pos hz).ne'
  have hAa : G.Aa z ≠ 0 := (G.hAa_pos z hz).ne'
  have hAb : G.Ab z ≠ 0 := (G.hAb_pos z hz).ne'
  have hZf : G.Zf ≠ 0 := G.hZf_pos.ne'
  have hZs : G.Zs ≠ 0 := G.hZs_pos.ne'
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩ := G.LMatrix_mulVec_apply z (G.RMatrix z *ᵥ u)
  obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩ := G.RMatrix_mulVec_apply z u
  ext m
  fin_cases m
  · simp only [Fin.zero_eta]; rw [hL0, hR0, hR4]; field_simp [hAp, hZf]; ring
  · simp only [Fin.mk_one]; rw [hL1, hR0, hR4]; ring
  · change (G.LMatrix z *ᵥ (G.RMatrix z *ᵥ u)) 2 = u 2
    rw [hL2, hR1, hR5]; field_simp [hAa, hZf]; ring
  · change (G.LMatrix z *ᵥ (G.RMatrix z *ᵥ u)) 3 = u 3
    rw [hL3, hR1, hR5]; ring
  · change (G.LMatrix z *ᵥ (G.RMatrix z *ᵥ u)) 4 = u 4
    rw [hL4, hR2, hR6]; field_simp [hAb, hZf]; ring
  · change (G.LMatrix z *ᵥ (G.RMatrix z *ᵥ u)) 5 = u 5
    rw [hL5, hR2, hR6]; ring
  · change (G.LMatrix z *ᵥ (G.RMatrix z *ᵥ u)) 6 = u 6
    rw [hL6, hR3, hR7]; field_simp [hZs]; ring
  · change (G.LMatrix z *ᵥ (G.RMatrix z *ᵥ u)) 7 = u 7
    rw [hL7, hR3, hR7]; ring

/-- Right-inverse matrix identity `R(z) L(z) = I_8` on `[0, 1]`. -/
theorem RMatrix_mul_LMatrix {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    G.RMatrix z * G.LMatrix z = 1 := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← mulVec_mulVec, G.RMatrix_mulVec_LMatrix hz, one_mulVec]

/-- Left-inverse matrix identity `L(z) R(z) = I_8` on `[0, 1]`. -/
theorem LMatrix_mul_RMatrix {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    G.LMatrix z * G.RMatrix z = 1 := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← mulVec_mulVec, G.LMatrix_mulVec_RMatrix hz, one_mulVec]

/-- Bundled linear equivalence `u ↦ R(z) u` with inverse `w ↦ L(z) w` for `z ∈ [0, 1]`. -/
@[expose] def riemannEquiv (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun := (G.RMatrix z).mulVecLin
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := (G.LMatrix z).mulVecLin
  left_inv := G.LMatrix_mulVec_RMatrix hz
  right_inv := G.RMatrix_mulVec_LMatrix hz

end WellboreGeometry

/-! ### 3. Characteristic projections, Euclidean pairs, and velocity gain `C_v = 1 / √2` -/

/-- Positive-speed characteristic vector `w^+ = [w_1^+, w_2^+, w_3^+, w_4^+]^T`. -/
@[expose] def wPos (w : Fin 8 → ℝ) : Fin 4 → ℝ := fun i ↦ w ⟨i.1, by omega⟩

/-- Negative-speed characteristic vector `w^- = [w_1^-, w_2^-, w_3^-, w_4^-]^T`. -/
@[expose] def wNeg (w : Fin 8 → ℝ) : Fin 4 → ℝ := fun i ↦ w ⟨i.1 + 4, by omega⟩

/-- `2`-vector `w_i = [w_i^+, w_i^-]^T ∈ ℓ^2(ℝ^2)` of the `i`-th hyperbolic subsystem. -/
@[expose] def riemannPair (w : Fin 8 → ℝ) (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![wPos w i, wNeg w i]

@[simp]
theorem riemannPair_zero (w : Fin 8 → ℝ) (i : Fin 4) :
    riemannPair w i 0 = wPos w i := rfl

@[simp]
theorem riemannPair_one (w : Fin 8 → ℝ) (i : Fin 4) :
    riemannPair w i 1 = wNeg w i := rfl

/-- Squared `ℓ^2(ℝ^2)` norm of `riemannPair w i` equals `(w_i^+)^2 + (w_i^-)^2`. -/
theorem norm_riemannPair_sq (w : Fin 8 → ℝ) (i : Fin 4) :
    ‖riemannPair w i‖ ^ 2 = wPos w i ^ 2 + wNeg w i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Structural velocity-to-Riemann gain constant `C_v = 1 / √2` (Section 3.2.2, line 665). -/
@[expose] def riemannVelCoeff : ℝ := 1 / Real.sqrt 2

/-- Pointwise bound `|v| = |(w_4^+ + w_4^-) / 2| ≤ C_v ‖w_4‖_{ℓ^2(ℝ^2)}` with `C_v = 1 / √2`
used in Eq. (45) (, line 659). -/
theorem abs_vel_le_riemannVelCoeff_mul_norm (G : WellboreGeometry) (z : ℝ) (w : Fin 8 → ℝ) :
    |(G.LMatrix z *ᵥ w) 7| ≤ riemannVelCoeff * ‖riemannPair w 3‖ := by
  rw [(G.LMatrix_mulVec_apply z w).2.2.2.2.2.2.2, riemannVelCoeff]
  have hnonneg : 0 ≤ 1 / Real.sqrt 2 * ‖riemannPair w 3‖ := by positivity
  rw [← sq_le_sq₀ (abs_nonneg _) hnonneg, sq_abs, mul_pow, norm_riemannPair_sq]
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq2]
  dsimp [wPos, wNeg]
  have : 0 ≤ (w 3 - w 7) ^ 2 := sq_nonneg _
  linarith

/-! ### 4. ODE and PDE source functions in Riemann variables -/

/-- Distributed FrBD ODE source `F(X, w, z)` in Riemann coordinates
(Eqs. (33a)–(33c), lines 542–548), obtained by substituting `v = (w_4^+ + w_4^-) / 2` into
`KelvinVoigtRheology.odeRHS`. -/
@[expose] def frbdRiemannSource {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ) : FrBDIdx n₁ n₂ → ℝ :=
  R.odeRHS X ((w 3 + w 7) / 2) z

namespace WellboreGeometry

variable (G : WellboreGeometry)

/-- PDE source `G(X, w, z) = [G^+; G^-] ∈ ℝ^8` in Riemann coordinates
(Eqs. (34a)–(34d), lines 553–556). Note that `G_i^+ = G_i^-` for each subsystem
`i ∈ {0, 1, 2, 3}`. -/
@[expose] def pdeRiemannSource {n₁ n₂ : ℕ} (Dp Da Db : ℝ → ℝ → ℝ)
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ) : Fin 8 → ℝ :=
  let u := G.LMatrix z *ᵥ w
  let g1 := G.sourcePipe Dp u z +
    (w 0 - w 4) / (2 * G.Ap z * G.Ls) * Real.sqrt (G.β / G.ρ) * derivWithin G.Ap (Icc 0 1) z
  let g2 := G.sourceAnnulus Da u z +
    (w 1 - w 5) / (2 * G.Aa z * G.Ls) * Real.sqrt (G.β / G.ρ) * derivWithin G.Aa (Icc 0 1) z
  let g3 := G.sourceBottom Db u z +
    (w 2 - w 6) / (2 * G.Ab z * G.Lb) * Real.sqrt (G.β / G.ρ) * derivWithin G.Ab (Icc 0 1) z
  let g4 := G.sourceString Dp Da X u z
  ![g1, g2, g3, g4, g1, g2, g3, g4]

/-- Non-geometric PDE source `g_i(X, w, z) = [f_k, f_k]^T ∈ ℓ^2(ℝ^2)` of Eqs. (47a)–(47d)
(lines 672–676). -/
@[expose] def pdeBaseSource {n₁ n₂ : ℕ} (Dp Da Db : ℝ → ℝ → ℝ)
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ) (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  let u := G.LMatrix z *ᵥ w
  let fk : ℝ :=
    match i with
    | 0 => G.sourcePipe Dp u z
    | 1 => G.sourceAnnulus Da u z
    | 2 => G.sourceBottom Db u z
    | 3 => G.sourceString Dp Da X u z
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![fk, fk]

theorem pdeBaseSource_def {n₁ n₂ : ℕ} (Dp Da Db : ℝ → ℝ → ℝ)
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ) (i : Fin 4) :
    G.pdeBaseSource Dp Da Db X w z i =
      let u := G.LMatrix z *ᵥ w
      let fk : ℝ :=
        match i with
        | 0 => G.sourcePipe Dp u z
        | 1 => G.sourceAnnulus Da u z
        | 2 => G.sourceBottom Db u z
        | 3 => G.sourceString Dp Da X u z
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![fk, fk] := rfl

/-- For spatially constant pipe, annulus, and bottom-hole areas (`A_p', A_a', A_b' = 0` on
`[0, 1]`), every subsystem pair of `pdeRiemannSource` coincides identically with
`pdeBaseSource`. -/
theorem pdeRiemannSource_eq_pdeBaseSource_of_const_areas {n₁ n₂ : ℕ} (Dp Da Db : ℝ → ℝ → ℝ)
    (hAp : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Ap (Icc 0 1) z = 0)
    (hAa : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Aa (Icc 0 1) z = 0)
    (hAb : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Ab (Icc 0 1) z = 0)
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (i : Fin 4) :
    riemannPair (G.pdeRiemannSource Dp Da Db X w z) i = G.pdeBaseSource Dp Da Db X w z i := by
  ext r
  fin_cases i <;> fin_cases r <;>
    simp [riemannPair, wPos, wNeg, pdeRiemannSource, pdeBaseSource, hAp z hz, hAa z hz, hAb z hz]

/-- Classical pointwise satisfaction of the hyperbolic PDE subsystem in Riemann variables
`∂_t w + Λ ∂_z w = G(X, w, z)` on `(0, 1) × (0, T)`. -/
@[expose] def IsClassicalRiemannPDESolution {n₁ n₂ : ℕ} (Dp Da Db : ℝ → ℝ → ℝ)
    (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ) (T : ℝ) : Prop :=
  ∀ z ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
    (X z t (.inl ()) ≠ 0 → DifferentiableAt ℝ G.θp z) ∧
    ∀ m : Fin 8,
      DifferentiableAt ℝ (fun ζ ↦ w ζ t m) z ∧
      HasDerivAt (fun s ↦ w z s m)
        (-G.lambdaDiag m * deriv (fun ζ ↦ w ζ t m) z +
          G.pdeRiemannSource Dp Da Db (X z t) (w z t) z m) t

private theorem hasDerivAt_riemann_hydraulic
    {Ak : ℝ → ℝ} {Lk fk : ℝ} (p q : ℝ → ℝ → ℝ) {z t : ℝ} (sgn : ℝ)
    (hLk : 0 < Lk) (hAk_pos : 0 < Ak z)
    (hAk_diff : DifferentiableAt ℝ Ak z)
    (hp_diff : DifferentiableAt ℝ (fun ζ ↦ p ζ t) z)
    (hq_diff : DifferentiableAt ℝ (fun ζ ↦ q ζ t) z)
    (hp_dt : HasDerivAt (fun s ↦ p z s) (-(G.β / (Ak z * Lk)) * deriv (fun ζ ↦ q ζ t) z) t)
    (hq_dt : HasDerivAt (fun s ↦ q z s) (-(Ak z / (G.ρ * Lk)) * deriv (fun ζ ↦ p ζ t) z + fk) t)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    HasDerivAt (fun s ↦ sgn * (Ak z / G.Zf) * p z s + q z s)
      (-(sgn * (Real.sqrt (G.β / G.ρ) / Lk)) *
          deriv (fun ζ ↦ sgn * (Ak ζ / G.Zf) * p ζ t + q ζ t) z +
        (fk + (2 * (Ak z / G.Zf) * p z t) / (2 * Ak z * Lk) *
          Real.sqrt (G.β / G.ρ) * deriv Ak z)) t := by
  have hZf_sq : Real.sqrt (G.β / G.ρ) * G.Zf = G.β := by
    rw [Zf, ← Real.sqrt_mul (div_nonneg G.hβ.le G.hρ.le)]
    have hmul : G.β / G.ρ * (G.β * G.ρ) = G.β ^ 2 := by field_simp [G.hρ.ne']
    rw [hmul, Real.sqrt_sq G.hβ.le]
  have hρ_mul : G.ρ * Real.sqrt (G.β / G.ρ) = G.Zf := by
    calc
      G.ρ * Real.sqrt (G.β / G.ρ) = Real.sqrt (G.ρ ^ 2) * Real.sqrt (G.β / G.ρ) := by
        rw [Real.sqrt_sq G.hρ.le]
      _ = Real.sqrt (G.ρ ^ 2 * (G.β / G.ρ)) := (Real.sqrt_mul (sq_nonneg G.ρ) _).symm
      _ = G.Zf := by
        rw [Zf]
        congr 1
        field_simp [G.hρ.ne']
  have hdz : deriv (fun ζ ↦ sgn * (Ak ζ / G.Zf) * p ζ t + q ζ t) z =
      sgn * (deriv Ak z / G.Zf) * p z t + sgn * (Ak z / G.Zf) * deriv (fun ζ ↦ p ζ t) z +
        deriv (fun ζ ↦ q ζ t) z := by
    have h1 := ((hAk_diff.hasDerivAt.div_const G.Zf).const_mul sgn).mul hp_diff.hasDerivAt
    change deriv (((fun ζ ↦ sgn * (Ak ζ / G.Zf)) * fun ζ ↦ p ζ t) + fun ζ ↦ q ζ t) z = _
    simpa [mul_assoc] using (h1.add hq_diff.hasDerivAt).deriv
  have hdt := (hp_dt.const_mul (sgn * (Ak z / G.Zf))).add hq_dt
  refine hdt.congr_deriv ?_
  rw [hdz]
  have hAk_ne : Ak z ≠ 0 := hAk_pos.ne'
  have hLk_ne : Lk ≠ 0 := hLk.ne'
  have hZf_ne : G.Zf ≠ 0 := G.hZf_pos.ne'
  have hρ_ne : G.ρ ≠ 0 := G.hρ.ne'
  field_simp [hAk_ne, hLk_ne, hZf_ne, hρ_ne]
  rcases hsgn with rfl | rfl
  · linear_combination
      (deriv (fun ζ ↦ q ζ t) z * G.ρ) * hZf_sq +
      (Ak z * deriv (fun ζ ↦ p ζ t) z) * hρ_mul
  · linear_combination
      -(deriv (fun ζ ↦ q ζ t) z * G.ρ) * hZf_sq +
      (Ak z * deriv (fun ζ ↦ p ζ t) z) * hρ_mul

private theorem hasDerivAt_riemann_structural
    {fs : ℝ} (sig v : ℝ → ℝ → ℝ) {z t : ℝ} (sgn : ℝ)
    (hσ_diff : DifferentiableAt ℝ (fun ζ ↦ sig ζ t) z)
    (hv_diff : DifferentiableAt ℝ (fun ζ ↦ v ζ t) z)
    (hσ_dt : HasDerivAt (fun s ↦ sig z s) (G.E / G.Ls * deriv (fun ζ ↦ v ζ t) z) t)
    (hv_dt : HasDerivAt (fun s ↦ v z s) (1 / (G.ρs * G.Ls) * deriv (fun ζ ↦ sig ζ t) z + fs) t)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    HasDerivAt (fun s ↦ -(sgn / G.Zs) * sig z s + v z s)
      (-(sgn * (Real.sqrt (G.E / G.ρs) / G.Ls)) *
          deriv (fun ζ ↦ -(sgn / G.Zs) * sig ζ t + v ζ t) z + fs) t := by
  have hZs_sq : Real.sqrt (G.E / G.ρs) * G.Zs = G.E := by
    rw [Zs, ← Real.sqrt_mul (div_nonneg G.hE.le G.hρs.le)]
    have hmul : G.E / G.ρs * (G.E * G.ρs) = G.E ^ 2 := by field_simp [G.hρs.ne']
    rw [hmul, Real.sqrt_sq G.hE.le]
  have hρs_mul : G.ρs * Real.sqrt (G.E / G.ρs) = G.Zs := by
    calc
      G.ρs * Real.sqrt (G.E / G.ρs) = Real.sqrt (G.ρs ^ 2) * Real.sqrt (G.E / G.ρs) := by
        rw [Real.sqrt_sq G.hρs.le]
      _ = Real.sqrt (G.ρs ^ 2 * (G.E / G.ρs)) := (Real.sqrt_mul (sq_nonneg G.ρs) _).symm
      _ = G.Zs := by
        rw [Zs]
        congr 1
        field_simp [G.hρs.ne']
  have hdz : deriv (fun ζ ↦ -(sgn / G.Zs) * sig ζ t + v ζ t) z =
      -(sgn / G.Zs) * deriv (fun ζ ↦ sig ζ t) z + deriv (fun ζ ↦ v ζ t) z := by
    change deriv ((fun ζ ↦ -(sgn / G.Zs) * sig ζ t) + fun ζ ↦ v ζ t) z = _
    exact ((hσ_diff.hasDerivAt.const_mul (-(sgn / G.Zs))).add hv_diff.hasDerivAt).deriv
  have hdt := (hσ_dt.const_mul (-(sgn / G.Zs))).add hv_dt
  refine hdt.congr_deriv ?_
  rw [hdz]
  have hLs_ne : G.Ls ≠ 0 := G.hLs.ne'
  have hZs_ne : G.Zs ≠ 0 := G.hZs_pos.ne'
  have hρs_ne : G.ρs ≠ 0 := G.hρs.ne'
  field_simp [hLs_ne, hZs_ne, hρs_ne]
  rcases hsgn with rfl | rfl
  · linear_combination
      (deriv (fun ζ ↦ v ζ t) z * G.ρs) * hZs_sq -
      deriv (fun ζ ↦ sig ζ t) z * hρs_mul
  · linear_combination
      -(deriv (fun ζ ↦ v ζ t) z * G.ρs) * hZs_sq -
      deriv (fun ζ ↦ sig ζ t) z * hρs_mul

/-- Transforming any classical physical solution `u` via `w = R(z) u` yields a classical
solution of `∂_t w + Λ ∂_z w = G(X, w, z)`. -/
theorem isClassicalRiemannPDESolution_of_isPhysicalPDESolution {n₁ n₂ : ℕ}
    (Dp Da Db : ℝ → ℝ → ℝ) (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (u : ℝ → ℝ → Fin 8 → ℝ) (T : ℝ)
    (hphys : G.IsPhysicalPDESolution Dp Da Db X u T) :
    G.IsClassicalRiemannPDESolution Dp Da Db X (fun z t ↦ G.RMatrix z *ᵥ u z t) T := by
  intro z hz t ht
  have hzIcc : z ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz
  have hnhds : Icc (0 : ℝ) 1 ∈ nhds z := Icc_mem_nhds hz.1 hz.2
  obtain ⟨hdiff, hθdiff, hp0, hq0, hp2, hq2, hp4, hq4, hσ, hv⟩ := hphys z hz t ht
  refine ⟨hθdiff, fun m ↦ ?_⟩
  have hL : G.LMatrix z *ᵥ (G.RMatrix z *ᵥ u z t) = u z t :=
    G.LMatrix_mulVec_RMatrix hzIcc (u z t)
  have hAp_diff : DifferentiableAt ℝ G.Ap z :=
    (G.hAp_c1.differentiableOn one_ne_zero).differentiableAt hnhds
  have hAa_diff : DifferentiableAt ℝ G.Aa z :=
    (G.hAa_c1.differentiableOn one_ne_zero).differentiableAt hnhds
  have hAb_diff : DifferentiableAt ℝ G.Ab z :=
    (G.hAb_c1.differentiableOn one_ne_zero).differentiableAt hnhds
  have hAp_dw : derivWithin G.Ap (Icc 0 1) z = deriv G.Ap z := derivWithin_of_mem_nhds hnhds
  have hAa_dw : derivWithin G.Aa (Icc 0 1) z = deriv G.Aa z := derivWithin_of_mem_nhds hnhds
  have hAb_dw : derivWithin G.Ab (Icc 0 1) z = deriv G.Ab z := derivWithin_of_mem_nhds hnhds
  have hR_t := fun s ↦ G.RMatrix_mulVec_apply z (u z s)
  have hR_z := fun ζ ↦ G.RMatrix_mulVec_apply ζ (u ζ t)
  obtain ⟨hRz0, hRz1, hRz2, _, hRz4, hRz5, hRz6, _⟩ := hR_z z
  fin_cases m
  · -- m = 0 (w_p^+)
    have hfun_t : (fun s ↦ (G.RMatrix z *ᵥ u z s) 0) =
        fun s ↦ 1 * (G.Ap z / G.Zf) * u z s 0 + u z s 1 :=
      funext fun s ↦ by rw [(hR_t s).1, one_mul]
    have hfun_z : (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 0) =
        fun ζ ↦ 1 * (G.Ap ζ / G.Zf) * u ζ t 0 + u ζ t 1 :=
      funext fun ζ ↦ by rw [(hR_z ζ).1, one_mul]
    have hmain := G.hasDerivAt_riemann_hydraulic (fun ζ s ↦ u ζ s 0) (fun ζ s ↦ u ζ s 1) 1
      G.hLs (G.hAp_pos hzIcc) hAp_diff (hdiff 0) (hdiff 1) hp0 hq0 (Or.inl rfl)
    rw [← hfun_t, ← hfun_z] at hmain
    refine ⟨?_, hmain.congr_deriv ?_⟩
    · refine (by rw [hfun_z]; exact (((hAp_diff.div_const G.Zf).const_mul 1).mul
        (hdiff 0)).add (hdiff 1) : DifferentiableAt ℝ (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 0) z)
    · simp only [lambdaDiag, show (0 : ℕ) < 4 by omega, ↓reduceDIte, waveSpeed, pdeRiemannSource,
        hL, hAp_dw, hRz0, hRz4, one_mul]
      dsimp; ring
  · -- m = 1 (w_a^+)
    have hfun_t : (fun s ↦ (G.RMatrix z *ᵥ u z s) 1) =
        fun s ↦ 1 * (G.Aa z / G.Zf) * u z s 2 + u z s 3 :=
      funext fun s ↦ by rw [(hR_t s).2.1, one_mul]
    have hfun_z : (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 1) =
        fun ζ ↦ 1 * (G.Aa ζ / G.Zf) * u ζ t 2 + u ζ t 3 :=
      funext fun ζ ↦ by rw [(hR_z ζ).2.1, one_mul]
    have hmain := G.hasDerivAt_riemann_hydraulic (fun ζ s ↦ u ζ s 2) (fun ζ s ↦ u ζ s 3) 1
      G.hLs (G.hAa_pos z hzIcc) hAa_diff (hdiff 2) (hdiff 3) hp2 hq2 (Or.inl rfl)
    rw [← hfun_t, ← hfun_z] at hmain
    refine ⟨?_, hmain.congr_deriv ?_⟩
    · refine (by rw [hfun_z]; exact (((hAa_diff.div_const G.Zf).const_mul 1).mul
        (hdiff 2)).add (hdiff 3) : DifferentiableAt ℝ (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 1) z)
    · simp only [lambdaDiag, show (1 : ℕ) < 4 by omega, ↓reduceDIte, waveSpeed, pdeRiemannSource,
        hL, hAa_dw, hRz1, hRz5, one_mul]
      dsimp; ring
  · -- m = 2 (w_b^+)
    have hfun_t : (fun s ↦ (G.RMatrix z *ᵥ u z s) 2) =
        fun s ↦ 1 * (G.Ab z / G.Zf) * u z s 4 + u z s 5 :=
      funext fun s ↦ by rw [(hR_t s).2.2.1, one_mul]
    have hfun_z : (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 2) =
        fun ζ ↦ 1 * (G.Ab ζ / G.Zf) * u ζ t 4 + u ζ t 5 :=
      funext fun ζ ↦ by rw [(hR_z ζ).2.2.1, one_mul]
    have hmain := G.hasDerivAt_riemann_hydraulic (fun ζ s ↦ u ζ s 4) (fun ζ s ↦ u ζ s 5) 1
      G.hLb (G.hAb_pos z hzIcc) hAb_diff (hdiff 4) (hdiff 5) hp4 hq4 (Or.inl rfl)
    rw [← hfun_t, ← hfun_z] at hmain
    refine ⟨?_, hmain.congr_deriv ?_⟩
    · refine (by rw [hfun_z]; exact (((hAb_diff.div_const G.Zf).const_mul 1).mul
        (hdiff 4)).add (hdiff 5) : DifferentiableAt ℝ (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 2) z)
    · simp only [lambdaDiag, show (2 : ℕ) < 4 by omega, ↓reduceDIte, waveSpeed, pdeRiemannSource,
        hL, hAb_dw, hRz2, hRz6, one_mul]
      dsimp; ring
  · -- m = 3 (w_s^+)
    have hfun_t : (fun s ↦ (G.RMatrix z *ᵥ u z s) 3) =
        fun s ↦ -(1 / G.Zs) * u z s 6 + u z s 7 :=
      funext fun s ↦ (hR_t s).2.2.2.1
    have hfun_z : (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 3) =
        fun ζ ↦ -(1 / G.Zs) * u ζ t 6 + u ζ t 7 :=
      funext fun ζ ↦ (hR_z ζ).2.2.2.1
    have hmain := G.hasDerivAt_riemann_structural (fun ζ s ↦ u ζ s 6) (fun ζ s ↦ u ζ s 7) 1
      (hdiff 6) (hdiff 7) hσ hv (Or.inl rfl)
    rw [← hfun_t, ← hfun_z] at hmain
    refine ⟨?_, hmain.congr_deriv ?_⟩
    · refine (by rw [hfun_z]; exact ((hdiff 6).const_mul (-(1 / G.Zs))).add (hdiff 7) :
        DifferentiableAt ℝ (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 3) z)
    · simp only [lambdaDiag, show (3 : ℕ) < 4 by omega, ↓reduceDIte, waveSpeed, pdeRiemannSource,
        hL, one_mul]
      dsimp
  · -- m = 4 (w_p^-)
    have hfun_t : (fun s ↦ (G.RMatrix z *ᵥ u z s) 4) =
        fun s ↦ (-1) * (G.Ap z / G.Zf) * u z s 0 + u z s 1 :=
      funext fun s ↦ by rw [(hR_t s).2.2.2.2.1]; ring
    have hfun_z : (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 4) =
        fun ζ ↦ (-1) * (G.Ap ζ / G.Zf) * u ζ t 0 + u ζ t 1 :=
      funext fun ζ ↦ by rw [(hR_z ζ).2.2.2.2.1]; ring
    have hmain := G.hasDerivAt_riemann_hydraulic (fun ζ s ↦ u ζ s 0) (fun ζ s ↦ u ζ s 1) (-1)
      G.hLs (G.hAp_pos hzIcc) hAp_diff (hdiff 0) (hdiff 1) hp0 hq0 (Or.inr rfl)
    rw [← hfun_t, ← hfun_z] at hmain
    refine ⟨?_, hmain.congr_deriv ?_⟩
    · refine (by rw [hfun_z]; exact (((hAp_diff.div_const G.Zf).const_mul (-1)).mul
        (hdiff 0)).add (hdiff 1) : DifferentiableAt ℝ (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 4) z)
    · simp only [lambdaDiag, show ¬((4 : ℕ) < 4) by omega, ↓reduceDIte, waveSpeed, pdeRiemannSource,
        hL, hAp_dw, hRz0, hRz4]
      dsimp; ring
  · -- m = 5 (w_a^-)
    have hfun_t : (fun s ↦ (G.RMatrix z *ᵥ u z s) 5) =
        fun s ↦ (-1) * (G.Aa z / G.Zf) * u z s 2 + u z s 3 :=
      funext fun s ↦ by rw [(hR_t s).2.2.2.2.2.1]; ring
    have hfun_z : (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 5) =
        fun ζ ↦ (-1) * (G.Aa ζ / G.Zf) * u ζ t 2 + u ζ t 3 :=
      funext fun ζ ↦ by rw [(hR_z ζ).2.2.2.2.2.1]; ring
    have hmain := G.hasDerivAt_riemann_hydraulic (fun ζ s ↦ u ζ s 2) (fun ζ s ↦ u ζ s 3) (-1)
      G.hLs (G.hAa_pos z hzIcc) hAa_diff (hdiff 2) (hdiff 3) hp2 hq2 (Or.inr rfl)
    rw [← hfun_t, ← hfun_z] at hmain
    refine ⟨?_, hmain.congr_deriv ?_⟩
    · refine (by rw [hfun_z]; exact (((hAa_diff.div_const G.Zf).const_mul (-1)).mul
        (hdiff 2)).add (hdiff 3) : DifferentiableAt ℝ (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 5) z)
    · simp only [lambdaDiag, show ¬((5 : ℕ) < 4) by omega, ↓reduceDIte, waveSpeed, pdeRiemannSource,
        hL, hAa_dw, hRz1, hRz5]
      dsimp; ring
  · -- m = 6 (w_b^-)
    have hfun_t : (fun s ↦ (G.RMatrix z *ᵥ u z s) 6) =
        fun s ↦ (-1) * (G.Ab z / G.Zf) * u z s 4 + u z s 5 :=
      funext fun s ↦ by rw [(hR_t s).2.2.2.2.2.2.1]; ring
    have hfun_z : (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 6) =
        fun ζ ↦ (-1) * (G.Ab ζ / G.Zf) * u ζ t 4 + u ζ t 5 :=
      funext fun ζ ↦ by rw [(hR_z ζ).2.2.2.2.2.2.1]; ring
    have hmain := G.hasDerivAt_riemann_hydraulic (fun ζ s ↦ u ζ s 4) (fun ζ s ↦ u ζ s 5) (-1)
      G.hLb (G.hAb_pos z hzIcc) hAb_diff (hdiff 4) (hdiff 5) hp4 hq4 (Or.inr rfl)
    rw [← hfun_t, ← hfun_z] at hmain
    refine ⟨?_, hmain.congr_deriv ?_⟩
    · refine (by rw [hfun_z]; exact (((hAb_diff.div_const G.Zf).const_mul (-1)).mul
        (hdiff 4)).add (hdiff 5) : DifferentiableAt ℝ (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 6) z)
    · simp only [lambdaDiag, show ¬((6 : ℕ) < 4) by omega, ↓reduceDIte, waveSpeed, pdeRiemannSource,
        hL, hAb_dw, hRz2, hRz6]
      dsimp; ring
  · -- m = 7 (w_s^-)
    have hfun_t : (fun s ↦ (G.RMatrix z *ᵥ u z s) 7) =
        fun s ↦ -((-1) / G.Zs) * u z s 6 + u z s 7 :=
      funext fun s ↦ by rw [(hR_t s).2.2.2.2.2.2.2]; ring
    have hfun_z : (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 7) =
        fun ζ ↦ -((-1) / G.Zs) * u ζ t 6 + u ζ t 7 :=
      funext fun ζ ↦ by rw [(hR_z ζ).2.2.2.2.2.2.2]; ring
    have hmain := G.hasDerivAt_riemann_structural (fun ζ s ↦ u ζ s 6) (fun ζ s ↦ u ζ s 7) (-1)
      (hdiff 6) (hdiff 7) hσ hv (Or.inr rfl)
    rw [← hfun_t, ← hfun_z] at hmain
    refine ⟨?_, hmain.congr_deriv ?_⟩
    · refine (by rw [hfun_z]; exact ((hdiff 6).const_mul (-((-1) / G.Zs))).add (hdiff 7) :
        DifferentiableAt ℝ (fun ζ ↦ (G.RMatrix ζ *ᵥ u ζ t) 7) z)
    · simp only [lambdaDiag, show ¬((7 : ℕ) < 4) by omega, ↓reduceDIte, waveSpeed, pdeRiemannSource,
        hL]
      dsimp; ring

end WellboreGeometry

end Papers.arxiv_2610_22189
