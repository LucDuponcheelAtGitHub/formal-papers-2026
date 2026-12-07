module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarStability
public import Papers.arxiv_2603_17888.HarmonicStates

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linearization and Spectral Stability of Harmonic States

Formalization of Section 6 of A. I. Komech and E. A. Kopylova, *On
single-frequency asymptotics for the Maxwell--Bloch equations: pure states* (`arXiv:2603.17888v5`,
2026-03-30):

1. **Fréchet derivative, Jacobian, and `U(1)` coordinate rotation**:
   real linear identification `prodComplexEquivFin4 : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ)`, exact Fréchet
   derivative `hasFDerivAt_avgResField`, raw and equilibrium Jacobian matrices `avgResRawMatrix` and
   `avgResEqMatrix`, unit-rotation equivariance `avgResFDeriv_rot_unit`, and the aligned Jacobian
   `avgResRotatedMatrix`, together with `mafo_sign_erratum_counterexample` witnessing the swapped
   `±b₁ w` off-diagonal signs in `\label{mafo}` (lines 1608, 1612 of `arXiv:2603.17888v5`).
2. **Zero-inversion harmonic states (`\label{mafo2}`, Lemma `\label{c0}`)**:
   exact matrix reduction `harmonicZeroMatrix`, characteristic polynomial
   `(X + C (p * γ₁ / 2)) ^ 2 * (X ^ 2 + C ((p * b₁ * w_±) ^ 2))`, pure-imaginary roots
   `± i p b₁ w_±`, failure of Hurwitz stability, and non-asymptotic-stability of the linearized
   system for every `p : ℝ`.
3. **Nonzero-inversion harmonic states (`\label{mafo3}`,
   Lemma `\label{cex}`)**:
   block-diagonalization via `block2Reindex : Fin 4 ≃ Fin 2 ⊕ Fin 2` into `2 × 2` blocks
   `nonzeroBlock1` and `nonzeroBlock2` sharing trace `-γ₁ / 2` and determinant
   `-(b₁ * vka₁ / 4) * I(Q)`, Routh--Hurwitz linear stability and nonlinear local exponential decay
   at `(M_+, Q_+)` for `0 < p` and `‖Ae‖ < P.c * P.r`, strict positive real eigenvalue and
   uniform instability at `(M_-, Q_-)`, and `lam1_factor_two_erratum_counterexample` witnessing the
   factor-of-`2` eigenvalue typo from `det (2 J - λ) = 0` in `\label{lam1}` (lines 1721, 1729).

## Main declarations

- **Jacobian & rotation**: `prodComplexEquivFin4`, `rotPairUnitCLE`, `avgResRawMatrix`,
  `avgResEqMatrix`, `avgResRotatedMatrix`, `avgResFDeriv`, `hasFDerivAt_avgResField`,
  `avgResRawMatrix_eq_avgResEqMatrix`, `avgResFDeriv_rot_unit`,
  `charpoly_smul_avgResFDeriv_eq_rotated`, `isHurwitzStable_smul_avgResFDeriv_iff_rotated`,
  `mafo_sign_erratum_counterexample`.
- **Zero-inversion instability**: `harmonicZeroMatrix`,
  `charpoly_smul_harmonicZeroMatrix`, `eigenvalues_smul_harmonicZeroMatrix`,
  `not_isHurwitzStable_smul_harmonicZero`,
  `not_isUniformlyAsymptoticallyStable_smul_harmonicZero`.
- **Nonzero-inversion stability & instability**: `nonzeroBlock1`,
  `nonzeroBlock2`, `block2Reindex`, `charpoly_smul_avgResFDeriv_nonzero`,
  `isHurwitzStable_avgResFDeriv_nonzeroPlus`, `isHurwitzStable_smul_avgResFDeriv_nonzeroPlus`,
  `isUniformlyAsymptoticallyStable_smul_avgResFDeriv_nonzeroPlus`,
  `exists_ball_localExpDecay_avgResField_nonzeroPlus`,
  `exists_pos_eigenvalue_smul_avgResFDeriv_nonzeroMinus`,
  `not_isHurwitzStable_smul_avgResFDeriv_nonzeroMinus`,
  `not_isUniformlyStable_smul_avgResFDeriv_nonzeroMinus`, `lam1_factor_two_erratum_counterexample`.

## Source correspondence

- `\label{diff2}`, `\label{mafo}`: `avgResRawMatrix`, `avgResEqMatrix`, `avgResRotatedMatrix`,
  `avgResFDeriv`, `hasFDerivAt_avgResField`, `avgResRawMatrix_eq_avgResEqMatrix`,
  `charpoly_smul_avgResFDeriv_eq_rotated`.
- `\label{mafo2}`, `\label{c0}`: `harmonicZeroMatrix`,
  `charpoly_smul_harmonicZeroMatrix`, `eigenvalues_smul_harmonicZeroMatrix`,
  `not_isHurwitzStable_smul_harmonicZero`,
  `not_isUniformlyAsymptoticallyStable_smul_harmonicZero`.
- `\label{mafo3}`, `\label{cex}`: `nonzeroBlock1`,
  `nonzeroBlock2`, `charpoly_smul_avgResFDeriv_nonzero`,
  `isHurwitzStable_avgResFDeriv_nonzeroPlus`, `isHurwitzStable_smul_avgResFDeriv_nonzeroPlus`,
  `isUniformlyAsymptoticallyStable_smul_avgResFDeriv_nonzeroPlus`,
  `exists_ball_localExpDecay_avgResField_nonzeroPlus`,
  `exists_pos_eigenvalue_smul_avgResFDeriv_nonzeroMinus`,
  `not_isHurwitzStable_smul_avgResFDeriv_nonzeroMinus`,
  `not_isUniformlyStable_smul_avgResFDeriv_nonzeroMinus`.

## Formalization Notes

- In `\label{mafo}` of `arXiv:2603.17888v5` (lines 1608, 1612), the `(2, 3)` and `(3, 2)` entries of
  the rotated Jacobian are printed as `-b₁ w` and `+b₁ w`, contradicting `\label{diff2}` and
  `\label{mafo2}`; the true signs are `+b₁ w` at `(2, 3)` and `-b₁ w` at `(3, 2)`, witnessed by
  `mafo_sign_erratum_counterexample`.
- In `\label{lam1}` of `arXiv:2603.17888v5` (lines 1690, 1721, 1729), solving `det (2 J - λ) = 0`
  yields eigenvalues of `2 J` rather than `J`, inflating `λ_{1,2}` and `p λ_{1,2}` by a factor
  of `2` (true formula `(1 / 4) * (-γ₁ ± √(γ₁ ^ 2 + 4 * b₁ * vka₁ * I(Q)))`), witnessed by
  `lam1_factor_two_erratum_counterexample`.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

/-! ### 1. Real Coordinate Identification, Fréchet Derivative, and `U(1)` Rotation -/

section Jacobian

/-- Real linear equivalence identifying `ℂ × ℂ` with `Fin 4 → ℝ` via
`(M, Q) ↦ ![M.re, M.im, Q.re, Q.im]`. -/
noncomputable def prodComplexEquivFin4 : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) :=
  let toFun : (ℂ × ℂ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun Y ↦ ![Y.1.re, Y.1.im, Y.2.re, Y.2.im]
      map_add' := fun X Y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r X ↦ by ext i; fin_cases i <;> simp }
  let invFun : (Fin 4 → ℝ) → (ℂ × ℂ) := fun v ↦ (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toFun
      invFun := invFun
      left_inv := fun ⟨M, Q⟩ ↦ Prod.ext (Complex.ext rfl rfl) (Complex.ext rfl rfl)
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }

@[simp, grind =] lemma prodComplexEquivFin4_apply (Y : ℂ × ℂ) :
    prodComplexEquivFin4 Y = ![Y.1.re, Y.1.im, Y.2.re, Y.2.im] := rfl

@[simp, grind =] lemma prodComplexEquivFin4_symm_apply (v : Fin 4 → ℝ) :
    prodComplexEquivFin4.symm v = (⟨v 0, v 1⟩, ⟨v 2, v 3⟩) := rfl

/-- Unit complex rotation `(M, Q) ↦ (u * M, u * Q)` as a continuous real-linear equivalence
when `‖u‖ = 1`. -/
noncomputable def rotPairUnitCLE (u : ℂ) (hu : ‖u‖ = 1) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  have hinv : starRingEnd ℂ u * u = 1 := by
    rw [Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
  have hinv' : u * starRingEnd ℂ u = 1 := mul_comm _ u ▸ hinv
  let toFun : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) :=
    { toFun := fun Y ↦ (u * Y.1, u * Y.2)
      map_add' := fun X Y ↦ Prod.ext (mul_add u X.1 Y.1) (mul_add u X.2 Y.2)
      map_smul' := fun (r : ℝ) Y ↦ by
        refine Prod.ext ?_ ?_ <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, RingHom.id_apply] <;> ring }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toFun
      invFun := fun Y ↦ (starRingEnd ℂ u * Y.1, starRingEnd ℂ u * Y.2)
      left_inv := fun Y ↦ by dsimp [toFun]; ext <;> simp [← mul_assoc, hinv]
      right_inv := fun Y ↦ by dsimp [toFun]; ext <;> simp [← mul_assoc, hinv'] }

@[simp, grind =] lemma rotPairUnitCLE_apply (u : ℂ) (hu : ‖u‖ = 1) (Y : ℂ × ℂ) :
    rotPairUnitCLE u hu Y = (u * Y.1, u * Y.2) := rfl

@[simp, grind =] lemma rotPairUnitCLE_symm_apply (u : ℂ) (hu : ‖u‖ = 1) (Y : ℂ × ℂ) :
    (rotPairUnitCLE u hu).symm Y = (starRingEnd ℂ u * Y.1, starRingEnd ℂ u * Y.2) := rfl

/-- Unitary `U(1)` equivariance of `avgResField` for any `u : ℂ` with `‖u‖ = 1`. -/
theorem avgResField_rot_unit (P : MBEParams) (Ae : ℂ) {u : ℂ} (hu : ‖u‖ = 1) (Y : ℂ × ℂ) :
    avgResField P (u * Ae) (u * Y.1, u * Y.2) =
      (u * (avgResField P Ae Y).1, u * (avgResField P Ae Y).2) := by
  have hconj : starRingEnd ℂ u * u = 1 := by
    rw [Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
  have hdot : (u * Y.1 + u * Ae).re * (u * Y.2).re + (u * Y.1 + u * Ae).im * (u * Y.2).im =
      (Y.1.re + Ae.re) * Y.2.re + (Y.1.im + Ae.im) * Y.2.im := by
    have hre : ((starRingEnd ℂ (u * (Y.1 + Ae)) * (u * Y.2)).re) =
        (starRingEnd ℂ (Y.1 + Ae) * Y.2).re := by
      rw [map_mul, show starRingEnd ℂ u * starRingEnd ℂ (Y.1 + Ae) * (u * Y.2) =
        (starRingEnd ℂ u * u) * (starRingEnd ℂ (Y.1 + Ae) * Y.2) by ring, hconj, one_mul]
    rw [← mul_add]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im] at hre ⊢
    linarith
  have hdot' :
      ((u * Y.1).re + (u * Ae).re) * (u * Y.2).re + ((u * Y.1).im + (u * Ae).im) * (u * Y.2).im =
      (Y.1.re + Ae.re) * Y.2.re + (Y.1.im + Ae.im) * Y.2.im := by
    simpa only [Complex.add_re, Complex.add_im] using hdot
  refine Prod.ext ?_ ?_
  · rw [avgResField_fst, avgResField_fst, avgResF_def, avgResF_def]
    dsimp only; rw [norm_mul, hu, one_mul]; ring
  · rw [avgResField_snd, avgResField_snd, avgResG_def, avgResG_def]
    dsimp only; rw [norm_mul, hu, one_mul, hdot]; simp only [Complex.add_re, Complex.add_im]; ring

/-- Explicit `4 × 4` Jacobian matrix of `avgResField P Ae` at arbitrary `(M, Q) : ℂ × ℂ` in real
coordinates `(M.re, M.im, Q.re, Q.im)`. -/
noncomputable def avgResRawMatrix (P : MBEParams) (Ae M Q : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := ‖Q‖ ^ 2 + 1
  let d2 := d ^ 2
  let W := M + Ae
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.γ₁ / 2)
    | 0, 1 => 0
    | 0, 2 => (P.vka₁ / 2) * (1 / d - 2 * Q.re ^ 2 / d2)
    | 0, 3 => (P.vka₁ / 2) * (-2 * Q.re * Q.im / d2)
    | 1, 0 => 0
    | 1, 1 => -(P.γ₁ / 2)
    | 1, 2 => (P.vka₁ / 2) * (-2 * Q.im * Q.re / d2)
    | 1, 3 => (P.vka₁ / 2) * (1 / d - 2 * Q.im ^ 2 / d2)
    | 2, 0 => (P.b₁ / 2) * (‖Q‖ ^ 2 - 1) - P.b₁ * Q.re ^ 2
    | 2, 1 => -P.b₁ * Q.re * Q.im
    | 2, 2 => -P.b₁ * vecDot W Q
    | 2, 3 => P.b₁ * vecCross W Q
    | 3, 0 => -P.b₁ * Q.im * Q.re
    | 3, 1 => (P.b₁ / 2) * (‖Q‖ ^ 2 - 1) - P.b₁ * Q.im ^ 2
    | 3, 2 => -P.b₁ * vecCross W Q
    | 3, 3 => -P.b₁ * vecDot W Q

/-- Equilibrium Jacobian matrix `\label{diff2}` (lines 1586--1597) obtained by substituting
`M = α Q` (`M ∧ Q = 0`) into the bottom-right `2 × 2` block. -/
noncomputable def avgResEqMatrix (P : MBEParams) (Ae M Q : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := ‖Q‖ ^ 2 + 1
  let d2 := d ^ 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.γ₁ / 2)
    | 0, 1 => 0
    | 0, 2 => (P.vka₁ / 2) * (1 / d - 2 * Q.re ^ 2 / d2)
    | 0, 3 => (P.vka₁ / 2) * (-2 * Q.re * Q.im / d2)
    | 1, 0 => 0
    | 1, 1 => -(P.γ₁ / 2)
    | 1, 2 => (P.vka₁ / 2) * (-2 * Q.im * Q.re / d2)
    | 1, 3 => (P.vka₁ / 2) * (1 / d - 2 * Q.im ^ 2 / d2)
    | 2, 0 => (P.b₁ / 2) * (‖Q‖ ^ 2 - 1) - P.b₁ * Q.re ^ 2
    | 2, 1 => -P.b₁ * Q.re * Q.im
    | 2, 2 => -P.b₁ * (vecDot M Q + vecDot Ae Q)
    | 2, 3 => P.b₁ * vecCross Ae Q
    | 3, 0 => -P.b₁ * Q.im * Q.re
    | 3, 1 => (P.b₁ / 2) * (‖Q‖ ^ 2 - 1) - P.b₁ * Q.im ^ 2
    | 3, 2 => -P.b₁ * vecCross Ae Q
    | 3, 3 => -P.b₁ * (vecDot M Q + vecDot Ae Q)

/-- Rotated Jacobian matrix in coordinates where `Q = (qNorm, 0)` (corrected `\label{mafo}` with
`+b₁ * w` at `(2, 3)` and `-b₁ * w` at `(3, 2)`). -/
noncomputable def avgResRotatedMatrix (P : MBEParams) (s w qNorm : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := qNorm ^ 2 + 1
  let diagG := -P.b₁ * (s + (P.vka₁ / P.γ₁) * (qNorm ^ 2 / d))
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.γ₁ / 2)
    | 0, 1 => 0
    | 0, 2 => (P.vka₁ / 2) * (1 - qNorm ^ 2) / d ^ 2
    | 0, 3 => 0
    | 1, 0 => 0
    | 1, 1 => -(P.γ₁ / 2)
    | 1, 2 => 0
    | 1, 3 => (P.vka₁ / 2) / d
    | 2, 0 => -(P.b₁ / 2) * d
    | 2, 1 => 0
    | 2, 2 => diagG
    | 2, 3 => P.b₁ * w
    | 3, 0 => 0
    | 3, 1 => (P.b₁ / 2) * (qNorm ^ 2 - 1)
    | 3, 2 => -P.b₁ * w
    | 3, 3 => diagG

/-- Fréchet derivative of `avgResField P Ae` at `(M, Q)` as a continuous real-linear map on
`ℂ × ℂ`. -/
noncomputable def avgResFDeriv (P : MBEParams) (Ae M Q : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (prodComplexEquivFin4.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)).comp
    ((LinearMap.toContinuousLinearMap (avgResRawMatrix P Ae M Q).mulVecLin).comp
      (prodComplexEquivFin4 : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)))

lemma avgResFDeriv_def (P : MBEParams) (Ae M Q : ℂ) :
    avgResFDeriv P Ae M Q =
      (prodComplexEquivFin4.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)).comp
        ((LinearMap.toContinuousLinearMap (avgResRawMatrix P Ae M Q).mulVecLin).comp
          (prodComplexEquivFin4 : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ))) := rfl

/-- Exact equality `avgResRawMatrix = avgResEqMatrix` whenever `avgResF P M Q = 0`. -/
theorem avgResRawMatrix_eq_avgResEqMatrix {P : MBEParams} (hres : P.Ω = P.ω) (hp : P.p ≠ 0)
    (Ae : ℂ) {M Q : ℂ} (hF : avgResF P M Q = 0) :
    avgResRawMatrix P Ae M Q = avgResEqMatrix P Ae M Q := by
  have hM := (avgResF_eq_zero_iff_of_res hres hp M Q).1 hF
  have hcrossM : vecCross M Q = 0 := by
    rw [hM, vecCross_ofReal_mul_left, vecCross_self, mul_zero]
  have hdot : vecDot (M + Ae) Q = vecDot M Q + vecDot Ae Q := vecDot_add_left M Ae Q
  have hcross : vecCross (M + Ae) Q = vecCross Ae Q := by
    rw [vecCross_def, map_add, add_mul, Complex.add_im]
    change vecCross M Q + vecCross Ae Q = vecCross Ae Q
    rw [hcrossM, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [avgResRawMatrix, avgResEqMatrix, Matrix.of_apply, hdot, hcross]

private lemma prod_real_avgResField (P : MBEParams) (Ae : ℂ) (v : Fin 4 → ℝ) :
    let d := v 2 ^ 2 + v 3 ^ 2 + 1
    prodComplexEquivFin4 (avgResField P Ae (prodComplexEquivFin4.symm v)) =
      ![-(P.γ₁ / 2) * v 0 + (P.vka₁ / 2) * (v 2 / d),
        -(P.γ₁ / 2) * v 1 + (P.vka₁ / 2) * (v 3 / d),
        -(P.b₁ / 2) * ((v 0 + Ae.re) * (1 + v 2 ^ 2 - v 3 ^ 2) + 2 * (v 1 + Ae.im) * v 2 * v 3),
        -(P.b₁ / 2) * ((v 1 + Ae.im) * (1 - v 2 ^ 2 + v 3 ^ 2) +
          2 * (v 0 + Ae.re) * v 2 * v 3)] := by
  intro d
  set Y := prodComplexEquivFin4.symm v
  have hY1re : Y.1.re = v 0 := rfl
  have hY1im : Y.1.im = v 1 := rfl
  have hY2re : Y.2.re = v 2 := rfl
  have hY2im : Y.2.im = v 3 := rfl
  have hQsq : ‖Y.2‖ ^ 2 = v 2 ^ 2 + v 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq, hY2re, hY2im]
  have h1 : (avgResField P Ae Y).1.re = -(P.γ₁ / 2) * v 0 + (P.vka₁ / 2) * (v 2 / d) := by
    rw [avgResField_fst, avgResF_def, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re]
    rw [hY1re, hY2re, hQsq]; dsimp [d]; ring
  have h2 : (avgResField P Ae Y).1.im = -(P.γ₁ / 2) * v 1 + (P.vka₁ / 2) * (v 3 / d) := by
    rw [avgResField_fst, avgResF_def, Complex.add_im, Complex.mul_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_im]
    rw [hY1im, hY2im, hQsq]; dsimp [d]; ring
  have h3 : (avgResField P Ae Y).2.re =
      -(P.b₁ / 2) * ((v 0 + Ae.re) * (1 + v 2 ^ 2 - v 3 ^ 2) +
        2 * (v 1 + Ae.im) * v 2 * v 3) := by
    rw [avgResField_snd, avgResG_eq_neg_conj_sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, sq]
    rw [hY1re, hY1im, hY2re, hY2im]; ring
  have h4 : (avgResField P Ae Y).2.im =
      -(P.b₁ / 2) * ((v 1 + Ae.im) * (1 - v 2 ^ 2 + v 3 ^ 2) +
        2 * (v 0 + Ae.re) * v 2 * v 3) := by
    rw [avgResField_snd, avgResG_eq_neg_conj_sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, sq]
    rw [hY1re, hY1im, hY2re, hY2im]; ring
  ext i; fin_cases i <;> [exact h1; exact h2; exact h3; exact h4]

private lemma hasFDerivAt_proj_fin4 (j : Fin 4) (v : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ x j)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) j) v :=
  ContinuousLinearMap.hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) j)

/-- Exact Fréchet differentiability of `avgResField P Ae` at every `(M, Q) : ℂ × ℂ`. -/
theorem hasFDerivAt_avgResField (P : MBEParams) (Ae M Q : ℂ) :
    HasFDerivAt (avgResField P Ae) (avgResFDeriv P Ae M Q) (M, Q) := by
  let v₀ : Fin 4 → ℝ := prodComplexEquivFin4 (M, Q)
  let p := fun j : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) j
  have hp (j : Fin 4) := hasFDerivAt_proj_fin4 j v₀
  have hv0 : v₀ 0 = M.re := rfl
  have hv1 : v₀ 1 = M.im := rfl
  have hv2 : v₀ 2 = Q.re := rfl
  have hv3 : v₀ 3 = Q.im := rfl
  have hQsq : v₀ 2 ^ 2 + v₀ 3 ^ 2 = ‖Q‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq, hv2, hv3]
  set d := ‖Q‖ ^ 2 + 1
  have hd_pos : 0 < d := by positivity
  have hd : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2 ^ 2 + x 3 ^ 2 + 1)
      ((2 * v₀ 2) • p 2 + (2 * v₀ 3) • p 3) v₀ := by
    have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2 ^ 2) ((2 * v₀ 2) • p 2) v₀ := by
      simpa [pow_one, mul_comm] using (hp 2).pow 2
    have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3 ^ 2) ((2 * v₀ 3) • p 3) v₀ := by
      simpa [pow_one, mul_comm] using (hp 3).pow 2
    exact (h2.add h3).add_const 1
  have hdv : v₀ 2 ^ 2 + v₀ 3 ^ 2 + 1 = d := by rw [hQsq]
  have hdv_ne : v₀ 2 ^ 2 + v₀ 3 ^ 2 + 1 ≠ 0 := by rw [hdv]; exact hd_pos.ne'
  have hdinv : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x 2 ^ 2 + x 3 ^ 2 + 1)⁻¹)
      (-(d ^ 2)⁻¹ • ((2 * v₀ 2) • p 2 + (2 * v₀ 3) • p 3)) v₀ := by
    refine ((hasFDerivAt_inv hdv_ne).comp v₀ hd).congr_fderiv ?_
    ext u
    simp [hdv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hq2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2 / (x 2 ^ 2 + x 3 ^ 2 + 1))
      ((d ^ 2)⁻¹ • (d • p 2 - v₀ 2 • ((2 * v₀ 2) • p 2 + (2 * v₀ 3) • p 3))) v₀ := by
    refine (((hp 2).mul hdinv).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)).congr_fderiv ?_
    ext u
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, hdv]
    field_simp [hd_pos.ne']
    ring
  have hq3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3 / (x 2 ^ 2 + x 3 ^ 2 + 1))
      ((d ^ 2)⁻¹ • (d • p 3 - v₀ 3 • ((2 * v₀ 2) • p 2 + (2 * v₀ 3) • p 3))) v₀ := by
    refine (((hp 3).mul hdinv).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)).congr_fderiv ?_
    ext u
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, hdv]
    field_simp [hd_pos.ne']
    ring
  have hf0 := ((hp 0).const_mul (-(P.γ₁ / 2))).add (hq2.const_mul (P.vka₁ / 2))
  have hf1 := ((hp 1).const_mul (-(P.γ₁ / 2))).add (hq3.const_mul (P.vka₁ / 2))
  have hW0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0 + Ae.re) (p 0) v₀ := (hp 0).add_const _
  have hW1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1 + Ae.im) (p 1) v₀ := (hp 1).add_const _
  have hA : HasFDerivAt (fun x : Fin 4 → ℝ ↦ 1 + x 2 ^ 2 - x 3 ^ 2)
      ((2 * v₀ 2) • p 2 - (2 * v₀ 3) • p 3) v₀ := by
    have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2 ^ 2) ((2 * v₀ 2) • p 2) v₀ := by
      simpa [pow_one, mul_comm] using (hp 2).pow 2
    have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3 ^ 2) ((2 * v₀ 3) • p 3) v₀ := by
      simpa [pow_one, mul_comm] using (hp 3).pow 2
    exact ((hasFDerivAt_const _ v₀).add h2).sub h3 |>.congr_fderiv (by ext u; simp)
  have hB : HasFDerivAt (fun x : Fin 4 → ℝ ↦ 1 - x 2 ^ 2 + x 3 ^ 2)
      (-((2 * v₀ 2) • p 2) + (2 * v₀ 3) • p 3) v₀ := by
    have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2 ^ 2) ((2 * v₀ 2) • p 2) v₀ := by
      simpa [pow_one, mul_comm] using (hp 2).pow 2
    have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3 ^ 2) ((2 * v₀ 3) • p 3) v₀ := by
      simpa [pow_one, mul_comm] using (hp 3).pow 2
    exact (((hasFDerivAt_const _ v₀).sub h2).add h3).congr_fderiv (by ext u; simp [sub_eq_add_neg])
  have hg0 : HasFDerivAt
      (fun x : Fin 4 → ℝ ↦ -(P.b₁ / 2) * ((x 0 + Ae.re) * (1 + x 2 ^ 2 - x 3 ^ 2) +
        2 * (x 1 + Ae.im) * x 2 * x 3)) _ v₀ :=
    ((hW0.mul hA).add (((hW1.const_mul 2).mul (hp 2)).mul (hp 3))).const_mul (-(P.b₁ / 2))
  have hg1 : HasFDerivAt
      (fun x : Fin 4 → ℝ ↦ -(P.b₁ / 2) * ((x 1 + Ae.im) * (1 - x 2 ^ 2 + x 3 ^ 2) +
        2 * (x 0 + Ae.re) * x 2 * x 3)) _ v₀ :=
    ((hW1.mul hB).add (((hW0.const_mul 2).mul (hp 2)).mul (hp 3))).const_mul (-(P.b₁ / 2))
  have hpi : HasFDerivAt
      (fun x : Fin 4 → ℝ ↦ prodComplexEquivFin4 (avgResField P Ae (prodComplexEquivFin4.symm x)))
      (LinearMap.toContinuousLinearMap (avgResRawMatrix P Ae M Q).mulVecLin) v₀ := by
    rw [show (fun x : Fin 4 → ℝ ↦
        prodComplexEquivFin4 (avgResField P Ae (prodComplexEquivFin4.symm x))) =
        fun x : Fin 4 → ℝ ↦ ![-(P.γ₁ / 2) * x 0 + (P.vka₁ / 2) * (x 2 / (x 2 ^ 2 + x 3 ^ 2 + 1)),
          -(P.γ₁ / 2) * x 1 + (P.vka₁ / 2) * (x 3 / (x 2 ^ 2 + x 3 ^ 2 + 1)),
          -(P.b₁ / 2) * ((x 0 + Ae.re) * (1 + x 2 ^ 2 - x 3 ^ 2) + 2 * (x 1 + Ae.im) * x 2 * x 3),
          -(P.b₁ / 2) * ((x 1 + Ae.im) * (1 - x 2 ^ 2 + x 3 ^ 2) +
            2 * (x 0 + Ae.re) * x 2 * x 3)] from funext fun x ↦ prod_real_avgResField P Ae x]
    let row (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ∑ j : Fin 4, (avgResRawMatrix P Ae M Q i j) • p j
    have hrow (i : Fin 4) : HasFDerivAt (fun x : Fin 4 → ℝ ↦
        ![-(P.γ₁ / 2) * x 0 + (P.vka₁ / 2) * (x 2 / (x 2 ^ 2 + x 3 ^ 2 + 1)),
          -(P.γ₁ / 2) * x 1 + (P.vka₁ / 2) * (x 3 / (x 2 ^ 2 + x 3 ^ 2 + 1)),
          -(P.b₁ / 2) * ((x 0 + Ae.re) * (1 + x 2 ^ 2 - x 3 ^ 2) + 2 * (x 1 + Ae.im) * x 2 * x 3),
          -(P.b₁ / 2) * ((x 1 + Ae.im) * (1 - x 2 ^ 2 + x 3 ^ 2) +
            2 * (x 0 + Ae.re) * x 2 * x 3)] i) (row i) v₀ := by
      fin_cases i
      · refine hf0.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
        simp [row, p, avgResRawMatrix, Fin.sum_univ_four, hv2, hv3, ← hQsq, d]
        field_simp [hd_pos.ne']; ring
      · refine hf1.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
        simp [row, p, avgResRawMatrix, Fin.sum_univ_four, hv2, hv3, ← hQsq, d]
        field_simp [hd_pos.ne']; ring
      · refine hg0.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
        simp [row, p, avgResRawMatrix, Fin.sum_univ_four, vecDot_apply, vecCross_apply,
          Complex.add_re, Complex.add_im, hv0, hv1, hv2, hv3, ← hQsq]
        ring
      · refine hg1.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
        simp [row, p, avgResRawMatrix, Fin.sum_univ_four, vecDot_apply, vecCross_apply,
          Complex.add_re, Complex.add_im, hv0, hv1, hv2, hv3, ← hQsq]
        ring
    refine (hasFDerivAt_pi.2 hrow).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    ext i
    simp [row, p, Matrix.mulVec, dotProduct, mul_comm]
  have hback := (prodComplexEquivFin4.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)).hasFDerivAt.comp v₀ hpi
  have hcomp := hback.comp (M, Q) (prodComplexEquivFin4 : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)).hasFDerivAt
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun Y ↦ by simp; rfl)

/-- `U(1)` rotation conjugation law for `avgResFDeriv` (`‖u‖ = 1`). -/
theorem avgResFDeriv_rot_unit (P : MBEParams) (Ae M Q : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    avgResFDeriv P (u * Ae) (u * M) (u * Q) =
      (rotPairUnitCLE u hu : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)).comp
        ((avgResFDeriv P Ae M Q).comp ((rotPairUnitCLE u hu).symm : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))) := by
  have h1 := hasFDerivAt_avgResField P (u * Ae) (u * M) (u * Q)
  have hsymm : (rotPairUnitCLE u hu).symm (u * M, u * Q) = (M, Q) :=
    (rotPairUnitCLE u hu).left_inv (M, Q)
  have hmid : HasFDerivAt (avgResField P Ae) (avgResFDeriv P Ae M Q)
      ((rotPairUnitCLE u hu).symm (u * M, u * Q)) := by
    rw [hsymm]; exact hasFDerivAt_avgResField P Ae M Q
  have h2 := (rotPairUnitCLE u hu : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)).hasFDerivAt.comp (u * M, u * Q)
    (hmid.comp (u * M, u * Q)
      ((rotPairUnitCLE u hu).symm : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)).hasFDerivAt)
  have heq : (fun Y : ℂ × ℂ ↦ rotPairUnitCLE u hu
      (avgResField P Ae ((rotPairUnitCLE u hu).symm Y))) =ᶠ[𝓝 (u * M, u * Q)]
      avgResField P (u * Ae) := Eventually.of_forall fun Y ↦ by
    have hinv : u * (starRingEnd ℂ u * Y.1) = Y.1 ∧ u * (starRingEnd ℂ u * Y.2) = Y.2 := by
      have hc : u * starRingEnd ℂ u = 1 := by
        rw [mul_comm, Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
      exact ⟨by rw [← mul_assoc, hc, one_mul], by rw [← mul_assoc, hc, one_mul]⟩
    have hr := avgResField_rot_unit P Ae hu (starRingEnd ℂ u * Y.1, starRingEnd ℂ u * Y.2)
    rw [hinv.1, hinv.2] at hr
    exact hr.symm
  exact h1.unique (h2.congr_of_eventuallyEq heq.symm)

private lemma avgResRawMatrix_eq_rotated {P : MBEParams} (hres : P.Ω = P.ω) (hp : P.p ≠ 0)
    (Ae : ℂ) {M Q : ℂ} (hF : avgResF P M Q = 0) (hQim : Q.im = 0) (hQre : 0 ≤ Q.re) :
    avgResRawMatrix P Ae M Q = avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖ := by
  have hM := (avgResF_eq_zero_iff_of_res hres hp M Q).1 hF
  have hQre' : Q.re = ‖Q‖ := by
    have h1 : ‖Q‖ ^ 2 = Q.re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hQim, mul_zero, add_zero, sq]
    nlinarith [norm_nonneg Q]
  have hratio : 2 * P.c * P.r = P.vka₁ / P.γ₁ := by
    rw [MBEParams.vka₁_def, MBEParams.γ₁_def, MBEParams.r_def, ← hres]
    field_simp [P.hγ.ne', hp, P.hΩ.ne']
  have hdotM : vecDot M Q = (P.vka₁ / P.γ₁) * (‖Q‖ ^ 2 / (‖Q‖ ^ 2 + 1)) := by
    rw [hM, vecDot_ofReal_mul_left, vecDot_self, hratio]; ring
  have hcrossM : vecCross M Q = 0 := by
    rw [hM, vecCross_ofReal_mul_left, vecCross_self, mul_zero]
  have hdot : vecDot (M + Ae) Q = vecDot Ae Q + (P.vka₁ / P.γ₁) * (‖Q‖ ^ 2 / (‖Q‖ ^ 2 + 1)) := by
    rw [vecDot_add_left, hdotM]; ring
  have hcross : vecCross (M + Ae) Q = vecCross Ae Q := by
    rw [vecCross_def, map_add, add_mul, Complex.add_im]
    change vecCross M Q + vecCross Ae Q = vecCross Ae Q; rw [hcrossM, zero_add]
  have hd : ‖Q‖ ^ 2 + 1 ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [avgResRawMatrix, avgResRotatedMatrix, Matrix.of_apply,
      hQim, hQre', hdot, hcross] <;> field_simp [hd] <;> ring

private lemma smul_avgResFDeriv_conj_rotated {P : MBEParams} (hres : P.Ω = P.ω) (hp : P.p ≠ 0)
    (Ae : ℂ) {M Q : ℂ} (hF : avgResF P M Q = 0) (hQ : Q ≠ 0) (p : ℝ) :
    let u := starRingEnd ℂ (Q / (‖Q‖ : ℂ))
    have hu : ‖u‖ = 1 := by
      rw [Complex.norm_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hQ)]
    let e : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) := (rotPairUnitCLE u hu).trans prodComplexEquivFin4
    ((e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)).comp ((p • avgResFDeriv P Ae M Q).comp
      (e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)))) =
      LinearMap.toContinuousLinearMap
        (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖).mulVecLin := by
  intro u hu e
  have huQ : u * Q = (‖Q‖ : ℂ) := by
    dsimp [u]
    have hnorm : (‖Q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hQ)
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', pow_two,
      mul_div_cancel_right₀ _ hnorm]
  have huF : avgResF P (u * M) (u * Q) = 0 := by
    have hrot := avgResField_rot_unit P Ae hu (M, Q)
    have hf1 := congrArg Prod.fst hrot
    rw [avgResField_fst, avgResField_fst] at hf1
    rw [hf1, hF, mul_zero]
  have hdot : vecDot (u * Ae) (u * Q) = vecDot Ae Q := by
    rw [vecDot_def, map_mul, show starRingEnd ℂ u * starRingEnd ℂ Ae * (u * Q) =
      (starRingEnd ℂ u * u) * (starRingEnd ℂ Ae * Q) by ring, Complex.conj_mul', hu,
      Complex.ofReal_one, one_pow, one_mul]; rfl
  have hcross : vecCross (u * Ae) (u * Q) = vecCross Ae Q := by
    rw [vecCross_def, map_mul, show starRingEnd ℂ u * starRingEnd ℂ Ae * (u * Q) =
      (starRingEnd ℂ u * u) * (starRingEnd ℂ Ae * Q) by ring, Complex.conj_mul', hu,
      Complex.ofReal_one, one_pow, one_mul]; rfl
  have hnormQ : ‖u * Q‖ = ‖Q‖ := by rw [norm_mul, hu, one_mul]
  have hmat : avgResRawMatrix P (u * Ae) (u * M) (u * Q) =
      avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖ := by
    rw [avgResRawMatrix_eq_rotated hres hp (u * Ae) huF (by rw [huQ]; simp)
      (by rw [huQ, Complex.ofReal_re]; exact norm_nonneg _), hdot, hcross, hnormQ]
  have hfderiv : avgResFDeriv P (u * Ae) (u * M) (u * Q) =
      (rotPairUnitCLE u hu : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)).comp ((avgResFDeriv P Ae M Q).comp
        ((rotPairUnitCLE u hu).symm : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))) :=
    avgResFDeriv_rot_unit P Ae M Q hu
  have hclm : (prodComplexEquivFin4 : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)).comp
      ((p • avgResFDeriv P (u * Ae) (u * M) (u * Q)).comp
        (prodComplexEquivFin4.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ))) =
      LinearMap.toContinuousLinearMap
        (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖).mulVecLin := by
    ext v i
    have h1 : prodComplexEquivFin4 ((p • avgResFDeriv P (u * Ae) (u * M) (u * Q))
        (prodComplexEquivFin4.symm v)) =
        (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) *ᵥ v := by
      simp only [avgResFDeriv_def, smul_apply, map_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, prodComplexEquivFin4.apply_symm_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hmat, Matrix.smul_mulVec]
    exact congrFun h1 i
  refine Eq.trans ?_ hclm
  ext v i
  have hrot : e ((p • avgResFDeriv P Ae M Q) (e.symm v)) =
      prodComplexEquivFin4 ((p • avgResFDeriv P (u * Ae) (u * M) (u * Q))
        (prodComplexEquivFin4.symm v)) := by
    change prodComplexEquivFin4 ((rotPairUnitCLE u hu) ((p • avgResFDeriv P Ae M Q)
      ((rotPairUnitCLE u hu).symm (prodComplexEquivFin4.symm v)))) = _
    simp only [hfderiv, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_smul]
  exact congrFun hrot i

/-- Characteristic polynomial equality between `p • avgResFDeriv P Ae M Q` and
`p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖`. -/
theorem charpoly_smul_avgResFDeriv_eq_rotated {P : MBEParams} (hres : P.Ω = P.ω) (hp : P.p ≠ 0)
    (Ae : ℂ) {M Q : ℂ} (hF : avgResF P M Q = 0) (hQ : Q ≠ 0) (p : ℝ) :
    ((p • avgResFDeriv P Ae M Q : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :
      (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)).charpoly =
      (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖).charpoly := by
  let u := starRingEnd ℂ (Q / (‖Q‖ : ℂ))
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 hQ)]
  let e : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) := (rotPairUnitCLE u hu).trans prodComplexEquivFin4
  rw [← ContinuousLinearMap.charpoly_conj e (p • avgResFDeriv P Ae M Q),
    smul_avgResFDeriv_conj_rotated hres hp Ae hF hQ p,
    Matrix.charpoly_toContinuousLinearMap_mulVecLin]

/-- Hurwitz stability equivalence between `p • avgResFDeriv P Ae M Q` and
`p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖`. -/
theorem isHurwitzStable_smul_avgResFDeriv_iff_rotated {P : MBEParams} (hres : P.Ω = P.ω)
    (hp : P.p ≠ 0) (Ae : ℂ) {M Q : ℂ} (hF : avgResF P M Q = 0) (hQ : Q ≠ 0) (p : ℝ) :
    (p • avgResFDeriv P Ae M Q).IsHurwitzStable ↔
      (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖).IsHurwitzStable := by
  simp only [ContinuousLinearMap.isHurwitzStable_iff, Matrix.isHurwitzStable_iff,
    charpoly_smul_avgResFDeriv_eq_rotated hres hp Ae hF hQ p]

/-- Printed `\label{mafo}` Jacobian matrix (lines 1604--1613 of `arXiv:2603.17888v5`) having
`-b₁ * w` at `(2, 3)` and `+b₁ * w` at `(3, 2)`. -/
noncomputable def printedMafoMatrix (P : MBEParams) (s w qNorm : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := qNorm ^ 2 + 1
  let diagG := -P.b₁ * (s + (P.vka₁ / P.γ₁) * (qNorm ^ 2 / d))
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.γ₁ / 2)
    | 0, 1 => 0
    | 0, 2 => (P.vka₁ / 2) * (1 - qNorm ^ 2) / d ^ 2
    | 0, 3 => 0
    | 1, 0 => 0
    | 1, 1 => -(P.γ₁ / 2)
    | 1, 2 => 0
    | 1, 3 => (P.vka₁ / 2) / d
    | 2, 0 => -(P.b₁ / 2) * d
    | 2, 1 => 0
    | 2, 2 => diagG
    | 2, 3 => -P.b₁ * w
    | 3, 0 => 0
    | 3, 1 => (P.b₁ / 2) * (qNorm ^ 2 - 1)
    | 3, 2 => P.b₁ * w
    | 3, 3 => diagG

/-- Counterexample witnessing the sign discrepancy in `\label{mafo}` (lines 1608, 1612 of
`arXiv:2603.17888v5`): for `P = unitResonantParams`, `Ae = 2`, and the rotated zero-inversion
equilibrium `(M', Q') = (u * M_+, (1, 0))` (`w = √3 > 0`), the true Jacobian matrix
`avgResRawMatrix` has `(2, 3)` entry `√3 > 0` and `(3, 2)` entry `-√3 < 0`, whereas
`printedMafoMatrix` has `-√3` and `+√3`. -/
theorem mafo_sign_erratum_counterexample :
    ∃ (P : MBEParams) (Ae M Q : ℂ),
      P.Ω = P.ω ∧ 0 < P.p ∧ Ae ≠ 0 ∧ P.c * P.r < ‖Ae‖ ∧
      avgResField P Ae (M, Q) = 0 ∧ Q.im = 0 ∧ 0 ≤ Q.re ∧
      avgResRawMatrix P Ae M Q 2 3 ≠ printedMafoMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖ 2 3 ∧
      avgResRawMatrix P Ae M Q 3 2 ≠
        printedMafoMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖ 3 2 := by
  let P := unitResonantParams
  have hres : P.Ω = P.ω := by change (1 : ℝ) = 1 - 0; norm_num
  have hp : 0 < P.p := one_pos
  let Ae₀ : ℂ := 2
  have hAe₀ : Ae₀ ≠ 0 := by norm_num [Ae₀]
  have hlt₀ : P.c * P.r < ‖Ae₀‖ := by
    simp [P, Ae₀, MBEParams.r_def, unitResonantParams_def]
  let Q₀ := harmonicZeroQPlus P Ae₀
  let M₀ := harmonicZeroMPlus P Ae₀
  have hQ₀_norm : ‖Q₀‖ = 1 := norm_harmonicZeroQPlus P hAe₀
  have hzero₀ : avgResField P Ae₀ (M₀, Q₀) = 0 :=
    (harmonicZero_iff hres hp hAe₀ hQ₀_norm).2 ⟨hlt₀.le, Or.inl ⟨rfl, rfl⟩⟩
  let u := starRingEnd ℂ Q₀
  have hu : ‖u‖ = 1 := by simp [u, hQ₀_norm]
  let Ae := u * Ae₀; let M := u * M₀; let Q := u * Q₀
  have hAe : Ae ≠ 0 := mul_ne_zero (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)) hAe₀
  have hlt : P.c * P.r < ‖Ae‖ := by rw [norm_mul, hu, one_mul]; exact hlt₀
  have hzero : avgResField P Ae (M, Q) = 0 := by
    rw [avgResField_rot_unit P Ae₀ hu (M₀, Q₀), hzero₀]; simp
  have hQeq : Q = 1 := by
    dsimp [Q, u]; rw [Complex.conj_mul', hQ₀_norm]; simp
  have hQim : Q.im = 0 := by rw [hQeq, Complex.one_im]
  have hQre : 0 ≤ Q.re := by rw [hQeq, Complex.one_re]; exact zero_le_one
  have hw0 : vecCross Ae Q = Real.sqrt 3 := by
    have hsame : vecCross Ae Q = vecCross Ae₀ Q₀ := by
      dsimp [Ae, Q, u]
      rw [vecCross_def, vecCross_def, map_mul, Complex.conj_conj,
        show Q₀ * starRingEnd ℂ Ae₀ * (starRingEnd ℂ Q₀ * Q₀) =
          (Q₀ * starRingEnd ℂ Q₀) * (starRingEnd ℂ Ae₀ * Q₀) by ring,
        Complex.mul_conj', hQ₀_norm]
      simp
    have hcr := vecCross_harmonicZeroQPlus hp.le hAe₀ hlt₀.le
    rw [hsame, hcr]; norm_num [P, Ae₀, MBEParams.r_def, unitResonantParams_def]
  have hb₁ : P.b₁ = 1 := by simp [P, MBEParams.b₁_def, MBEParams.ω_def, unitResonantParams_def]
  have hF : avgResF P M Q = 0 := by simpa [avgResField_fst] using congrArg Prod.fst hzero
  have hraw := avgResRawMatrix_eq_rotated hres hp.ne' Ae hF hQim hQre
  refine ⟨P, Ae, M, Q, hres, hp, hAe, hlt, hzero, hQim, hQre, ?_, ?_⟩ <;>
    rw [hraw, hw0] <;>
    simp only [avgResRotatedMatrix, printedMafoMatrix, Matrix.of_apply, hb₁, one_mul]
  · intro heq; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  · intro heq; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]

end Jacobian

/-! ### 2. Zero-Inversion Harmonic State Stability Analysis -/

section ZeroInversionStability

/-- Rotated Jacobian matrix `\label{mafo2}` (lines 1629--1636) at a zero-inversion harmonic state
`‖Q‖ = 1` with `w = vecCross Ae Q`. -/
noncomputable def harmonicZeroMatrix (P : MBEParams) (w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.γ₁ / 2)
    | 0, 1 => 0
    | 0, 2 => 0
    | 0, 3 => 0
    | 1, 0 => 0
    | 1, 1 => -(P.γ₁ / 2)
    | 1, 2 => 0
    | 1, 3 => P.vka₁ / 4
    | 2, 0 => -P.b₁
    | 2, 1 => 0
    | 2, 2 => 0
    | 2, 3 => P.b₁ * w
    | 3, 0 => 0
    | 3, 1 => 0
    | 3, 2 => -P.b₁ * w
    | 3, 3 => 0

private lemma avgResRotatedMatrix_eq_harmonicZeroMatrix {P : MBEParams} (hres : P.Ω = P.ω)
    (hp : 0 < P.p) {Ae M Q : ℂ} (hQ : ‖Q‖ = 1) (hzero : avgResField P Ae (M, Q) = 0) :
    avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖ =
      harmonicZeroMatrix P (vecCross Ae Q) := by
  obtain ⟨_, hsec, _⟩ := secular_eq_of_avgResField_eq_zero hres hp.ne' hzero
  have hQ_sq : ‖Q‖ ^ 2 = 1 := by rw [hQ, one_pow]
  have hdot : vecDot Ae Q = -(P.c * P.r) := by
    rw [hQ_sq, sub_self, Complex.ofReal_zero, mul_zero, zero_sub] at hsec
    have hsec' : -((2 * (P.c * P.r + vecDot Ae Q) : ℝ) : ℂ) * Q = 0 := by
      convert hsec using 1; push_cast; ring
    have hc0 := (mul_eq_zero.1 hsec').resolve_right
      (norm_ne_zero_iff.1 (by rw [hQ]; exact one_ne_zero))
    rw [neg_eq_zero, Complex.ofReal_eq_zero] at hc0
    linarith
  have hratio : P.vka₁ / P.γ₁ * (1 / 2) = P.c * P.r := by
    rw [MBEParams.vka₁_def, MBEParams.γ₁_def, MBEParams.r_def, ← hres]
    field_simp [P.hγ.ne', hp.ne', P.hΩ.ne']
  have hdiag' : vecDot Ae Q + P.vka₁ / P.γ₁ * (1 ^ 2 / (1 ^ 2 + 1)) = 0 := by
    rw [hdot, show (1 : ℝ) ^ 2 / (1 ^ 2 + 1) = 1 / 2 by norm_num, hratio, neg_add_cancel]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [avgResRotatedMatrix, harmonicZeroMatrix, Matrix.of_apply, hQ, hdiag'] <;> ring

/-- Exact characteristic polynomial `\label{laze}` of `p • harmonicZeroMatrix P w`. -/
theorem charpoly_smul_harmonicZeroMatrix (P : MBEParams) (p w : ℝ) :
    (p • harmonicZeroMatrix P w).charpoly =
      (X + C (p * P.γ₁ / 2)) ^ 2 * (X ^ 2 + C ((p * P.b₁ * w) ^ 2)) := by
  have hM_eq : (p • harmonicZeroMatrix P w).charmatrix =
      Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | 0, 0 => X + C (p * P.γ₁ / 2)
        | 1, 1 => X + C (p * P.γ₁ / 2)
        | 1, 3 => -C (p * P.vka₁ / 4)
        | 2, 0 => C (p * P.b₁)
        | 2, 2 => X
        | 2, 3 => -C (p * P.b₁ * w)
        | 3, 2 => C (p * P.b₁ * w)
        | 3, 3 => X
        | _, _ => 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      (first
        | (rw [Matrix.charmatrix_apply_eq];
            simp [harmonicZeroMatrix, mul_div_assoc, mul_assoc])
        | (rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)];
            simp [harmonicZeroMatrix, mul_div_assoc, mul_assoc]))
  rw [Matrix.charpoly, hM_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, mul_zero, zero_mul, add_zero]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = (3 : Fin 4) by rfl, Matrix.of_apply]
  rw [show C ((p * P.b₁ * w) ^ 2) = C (p * P.b₁ * w) ^ 2 by rw [map_pow]]
  ring

/-- Exact spectrum characterization `\label{laze}` of `p • harmonicZeroMatrix P w`. -/
theorem eigenvalues_smul_harmonicZeroMatrix (P : MBEParams) (p w : ℝ) (z : ℂ) :
    aeval z (p • harmonicZeroMatrix P w).charpoly = 0 ↔
      z = -((p * P.γ₁ / 2 : ℝ) : ℂ) ∨
        z = Complex.I * ((p * P.b₁ * w : ℝ) : ℂ) ∨
        z = -Complex.I * ((p * P.b₁ * w : ℝ) : ℂ) := by
  rw [charpoly_smul_harmonicZeroMatrix, map_mul, map_pow, map_add, map_add, map_pow,
    aeval_X, aeval_C, aeval_C, mul_eq_zero, pow_eq_zero_iff two_ne_zero]
  change z + ((p * P.γ₁ / 2 : ℝ) : ℂ) = 0 ∨ z ^ 2 + (((p * P.b₁ * w) ^ 2 : ℝ) : ℂ) = 0 ↔ _
  have hfac : z ^ 2 + (((p * P.b₁ * w) ^ 2 : ℝ) : ℂ) =
      (z - Complex.I * ((p * P.b₁ * w : ℝ) : ℂ)) *
        (z + Complex.I * ((p * P.b₁ * w : ℝ) : ℂ)) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hfac, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, add_eq_zero_iff_eq_neg,
    show -((Complex.I * ((p * P.b₁ * w : ℝ) : ℂ))) = -Complex.I * ((p * P.b₁ * w : ℝ) : ℂ) by ring]

/-- Failure of Hurwitz stability at any zero-inversion harmonic state for all `p : ℝ`
(Lemma `\label{c0}`). -/
theorem not_isHurwitzStable_smul_harmonicZero {P : MBEParams} (hres : P.Ω = P.ω) (hp : 0 < P.p)
    {Ae M Q : ℂ} (hQ : ‖Q‖ = 1) (hzero : avgResField P Ae (M, Q) = 0) (p : ℝ) :
    ¬ (p • avgResFDeriv P Ae M Q).IsHurwitzStable := by
  rw [isHurwitzStable_smul_avgResFDeriv_iff_rotated hres hp.ne' Ae
    (by simpa [avgResField_fst] using congrArg Prod.fst hzero)
    (norm_ne_zero_iff.1 (by rw [hQ]; exact one_ne_zero)) p,
    avgResRotatedMatrix_eq_harmonicZeroMatrix hres hp hQ hzero, Matrix.isHurwitzStable_iff]
  intro h
  have hrt := h (Complex.I * ((p * P.b₁ * vecCross Ae Q : ℝ) : ℂ))
    ((eigenvalues_smul_harmonicZeroMatrix P p (vecCross Ae Q) _).2 (Or.inr (Or.inl rfl)))
  simp [Complex.mul_re] at hrt

private lemma not_isUAS_harmonicZeroMatrix (P : MBEParams) (p w : ℝ) :
    ¬ ODE.IsUniformlyAsymptoticallyStable
      (LinearMap.toContinuousLinearMap (p • harmonicZeroMatrix P w).mulVecLin) 0 0 := by
  let A := LinearMap.toContinuousLinearMap (p • harmonicZeroMatrix P w).mulVecLin
  intro hstab
  rw [ODE.isUniformlyAsymptoticallyStable_iff] at hstab
  obtain ⟨δ₀, hδ₀, hconv⟩ := hstab.2
  let c : ℝ := δ₀ / 2
  have hc : 0 < c := half_pos hδ₀
  have hc_lt : c < δ₀ := half_lt_self hδ₀
  let b : ℝ := p * P.b₁ * w
  let g : ℝ := p * P.γ₁ / 2
  let k : ℝ := p * P.vka₁ / 4
  by_cases hb : b = 0
  · let x : ℝ → Fin 4 → ℝ := fun _ i ↦ match i with | 2 => c | _ => 0
    have hx_sol : ODE.IsLinearSol A 0 x := by
      rw [ODE.isLinearSol_iff]
      intro t
      have hpbw : p * (P.b₁ * w) = 0 := by rw [← mul_assoc]; exact hb
      have hx0 : A (x t) + (0 : ℝ → Fin 4 → ℝ) t = 0 := by
        ext i; fin_cases i <;>
          simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four, harmonicZeroMatrix, hpbw]
      rw [hx0]; exact hasDerivAt_const t (x 0)
    have hnorm0 : ‖x 0 - 0‖ < δ₀ := by
      rw [sub_zero, pi_norm_lt_iff hδ₀]
      intro i; fin_cases i <;> simp [x, Real.norm_eq_abs, abs_of_pos hc, hδ₀, hc_lt]
    obtain ⟨T, _, hTbound⟩ := hconv c hc
    have hbt := hTbound 0 x hx_sol hnorm0 (max T 0) (by simp)
    have hc_le : c ≤ ‖x (max T 0) - 0‖ := by
      rw [sub_zero]
      exact (Real.norm_of_nonneg hc.le).symm.trans_le
        (by simpa [x] using norm_le_pi_norm (x (max T 0)) 2)
    simp only [Pi.zero_apply, sub_zero] at hbt hc_le
    linarith
  · have hden_pos : 0 < g ^ 2 + b ^ 2 := by positivity
    let v1r : ℝ := (k * b) / (g ^ 2 + b ^ 2)
    let v1i : ℝ := (k * g) / (g ^ 2 + b ^ 2)
    let s₀ : ℝ := max (|v1r| + |v1i|) 1
    let α : ℝ := c / s₀
    have hα_pos : 0 < α := div_pos hc (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    let x : ℝ → Fin 4 → ℝ := fun t i ↦ α *
      match i with
      | 0 => 0
      | 1 => Real.cos (b * t) * v1r - Real.sin (b * t) * v1i
      | 2 => Real.cos (b * t)
      | 3 => -Real.sin (b * t)
    have hx_sol : ODE.IsLinearSol A 0 x := by
      rw [ODE.isLinearSol_iff]
      intro t
      have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (b * τ)) (-b * Real.sin (b * t)) t :=
        ((Real.hasDerivAt_cos (b * t)).comp t
          ((hasDerivAt_id t).const_mul b)).congr_deriv (by simp; ring)
      have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (b * τ)) (b * Real.cos (b * t)) t :=
        ((Real.hasDerivAt_sin (b * t)).comp t
          ((hasDerivAt_id t).const_mul b)).congr_deriv (by simp; ring)
      have hpi : HasDerivAt x (fun i : Fin 4 ↦ α *
          match i with
          | 0 => 0
          | 1 => -b * Real.sin (b * t) * v1r - b * Real.cos (b * t) * v1i
          | 2 => -b * Real.sin (b * t)
          | 3 => -b * Real.cos (b * t)) t := by
        refine hasDerivAt_pi.2 fun i ↦ ?_
        fin_cases i <;> dsimp [x]
        · simpa using hasDerivAt_const t (0 : ℝ)
        · exact (((hcos.mul_const v1r).sub (hsin.mul_const v1i)).const_mul α).congr_deriv
            (by ring)
        · exact (hcos.const_mul α).congr_deriv (by ring)
        · exact (hsin.neg.const_mul α).congr_deriv (by ring)
      refine hpi.congr_deriv ?_
      have h1 : -g * v1r + b * v1i = 0 := by
        dsimp [v1r, v1i]; field_simp [hden_pos.ne']; ring
      have h2 : g * v1i + b * v1r = k := by
        dsimp [v1r, v1i]; field_simp [hden_pos.ne']
      have h1' : -g * v1r = -(b * v1i) := by linarith [h1]
      have h2' : g * v1i - k = -(b * v1r) := by linarith [h2]
      ext i; fin_cases i <;>
        simp only [A, x, Pi.zero_apply, add_zero, LinearMap.coe_toContinuousLinearMap',
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.smul_apply,
          smul_eq_mul, harmonicZeroMatrix, Matrix.of_apply]
      · ring
      · have hcalc : p * 0 * (α * 0) +
            p * -(P.γ₁ / 2) * (α * (Real.cos (b * t) * v1r - Real.sin (b * t) * v1i)) +
            p * 0 * (α * Real.cos (b * t)) + p * (P.vka₁ / 4) * (α * -Real.sin (b * t)) =
            α * (Real.cos (b * t) * (-g * v1r) + Real.sin (b * t) * (g * v1i - k)) := by
          dsimp [g, k]; ring
        rw [hcalc, h1', h2']
        dsimp [b]; ring
      · dsimp [b]; ring
      · dsimp [b]; ring
    have hnorm0 : ‖x 0 - 0‖ < δ₀ := by
      rw [sub_zero, pi_norm_lt_iff hδ₀]
      have hs1 : 1 ≤ s₀ := le_max_right _ _
      have hs2 : |v1r| ≤ s₀ := (le_add_of_nonneg_right (abs_nonneg v1i)).trans (le_max_left _ _)
      have hα1 : α ≤ c := div_le_self hc.le hs1
      have hαv : α * |v1r| ≤ c := by
        rw [show α * |v1r| = c * (|v1r| / s₀) by dsimp [α]; ring]
        exact mul_le_of_le_one_right hc.le ((div_le_one (lt_of_lt_of_le zero_lt_one hs1)).2 hs2)
      intro i; fin_cases i <;>
        simp [x, Real.norm_eq_abs, abs_of_pos hα_pos] <;> linarith [hδ₀, hαv, hα1, hc_lt]
    obtain ⟨T, _, hTbound⟩ := hconv α hα_pos
    let n : ℕ := Nat.ceil (max T 0 * |b| / (2 * Real.pi)) + 1
    let t₀ : ℝ := (n : ℝ) * (2 * Real.pi) / |b|
    have ht₀_ge : T ≤ t₀ := by
      have hn : max T 0 * |b| / (2 * Real.pi) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by norm_cast; omega)
      have hb_pos : 0 < |b| := abs_pos.2 hb
      have h1 : max T 0 ≤ t₀ := by
        dsimp [t₀]; rw [le_div_iff₀ hb_pos]
        exact (div_le_iff₀ (by positivity)).1 hn |>.trans_eq (by ring)
      exact (le_max_left T 0).trans h1
    have hcos_t₀ : Real.cos (b * t₀) = 1 := by
      rcases le_or_gt 0 b with hb_nn | hb_neg
      · rw [show b * t₀ = (n : ℝ) * (2 * Real.pi) by
          dsimp [t₀]; rw [abs_of_nonneg hb_nn]; field_simp [hb]]
        simpa [mul_comm] using Real.cos_nat_mul_two_pi n
      · rw [show b * t₀ = -((n : ℝ) * (2 * Real.pi)) by
          dsimp [t₀]; rw [abs_of_neg hb_neg]; field_simp [hb], Real.cos_neg]
        simpa [mul_comm] using Real.cos_nat_mul_two_pi n
    have hα_le : α ≤ ‖x t₀ - 0‖ := by
      rw [sub_zero]
      exact (Real.norm_of_nonneg hα_pos.le).symm.trans_le
        (by simpa [x, hcos_t₀] using norm_le_pi_norm (x t₀) 2)
    have hbt := hTbound 0 x hx_sol hnorm0 t₀ (by linarith)
    simp only [Pi.zero_apply, sub_zero] at hbt hα_le
    linarith

/-- **Lemma `\label{c0}`**: for `P.Ω = P.ω`, `0 < P.p`, and any zero-inversion harmonic state
`(M, Q)` (`‖Q‖ = 1`), the linearized averaged system `(p • avgResFDeriv P Ae M Q)` fails uniform
asymptotic stability for every `p : ℝ`. -/
theorem not_isUniformlyAsymptoticallyStable_smul_harmonicZero {P : MBEParams} (hres : P.Ω = P.ω)
    (hp : 0 < P.p) (Ae : ℂ) {M Q : ℂ} (hQ : ‖Q‖ = 1) (hzero : avgResField P Ae (M, Q) = 0)
    (p : ℝ) : ¬ ODE.IsUniformlyAsymptoticallyStable (p • avgResFDeriv P Ae M Q) 0 0 := by
  let u := starRingEnd ℂ (Q / (‖Q‖ : ℂ))
  have hQne_norm : ‖Q‖ ≠ 0 := by rw [hQ]; exact (one_ne_zero : (1 : ℝ) ≠ 0)
  have hQne : Q ≠ 0 := norm_ne_zero_iff.1 hQne_norm
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self hQne_norm]
  let e : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) := (rotPairUnitCLE u hu).trans prodComplexEquivFin4
  have hconj := smul_avgResFDeriv_conj_rotated hres hp.ne' Ae
    (by simpa [avgResField_fst] using congrArg Prod.fst hzero) hQne p
  have hmat := avgResRotatedMatrix_eq_harmonicZeroMatrix hres hp hQ hzero
  rw [hmat] at hconj
  intro hstab
  apply not_isUAS_harmonicZeroMatrix P p (vecCross Ae Q)
  rw [← hconj]
  rw [ODE.isUniformlyAsymptoticallyStable_iff, ODE.isUniformlyStable_iff] at hstab ⊢
  obtain ⟨⟨hlin, hlyap⟩, δ₀, hδ₀, hconv⟩ := hstab
  have hC_pos : 0 < ‖(e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ))‖ := norm_pos_iff.2 fun h0 ↦ by
    have hv := DFunLike.congr_fun h0 (e (1, 0))
    simp only [zero_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at hv
    exact one_ne_zero (congrArg Prod.fst hv)
  let C := ‖(e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ))‖
  have hC1_pos : 0 < ‖(e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ))‖ := norm_pos_iff.2 fun h0 ↦ by
    have hv : e (1, 0) = 0 := by simpa using DFunLike.congr_fun h0 (1, 0)
    have h1 := congrArg e.symm hv
    rw [e.symm_apply_apply, map_zero] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  let C₁ := ‖(e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ))‖
  have hlin' : ODE.IsLinearSol
      ((e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)).comp ((p • avgResFDeriv P Ae M Q).comp
        (e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)))) 0 0 := ODE.isLinearSol_zero_zero _
  have hlyap' : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t₀ : ℝ, ∀ y : ℝ → Fin 4 → ℝ,
      ODE.IsLinearSol
        ((e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)).comp ((p • avgResFDeriv P Ae M Q).comp
          (e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)))) 0 y →
      ‖y t₀ - 0‖ < δ → ∀ t ≥ t₀, ‖y t - 0‖ < ε := fun ε hε ↦ by
    obtain ⟨δ, hδ, hδbd⟩ := hlyap (ε / C₁) (div_pos hε hC1_pos)
    refine ⟨δ / C, div_pos hδ hC_pos, fun t₀ y hy hy0 t ht ↦ ?_⟩
    let x : ℝ → ℂ × ℂ := fun τ ↦ e.symm (y τ)
    have hx_sol : ODE.IsLinearSol (p • avgResFDeriv P Ae M Q) 0 x := by
      have hy' : ODE.IsLinearSol
          ((e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)).comp ((p • avgResFDeriv P Ae M Q).comp
            (e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)))) (e ∘ (0 : ℝ → ℂ × ℂ)) (e ∘ x) := by
        rwa [show e ∘ (0 : ℝ → ℂ × ℂ) = 0 from funext fun _ ↦ map_zero _,
          show e ∘ x = y from funext fun τ ↦ e.apply_symm_apply (y τ)]
      exact (ODE.IsLinearSol.comp_continuousLinearEquiv e).2 hy'
    have hx0 : ‖x t₀ - 0‖ < δ := by
      rw [sub_zero]
      calc ‖(e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)) (y t₀)‖
          ≤ C * ‖y t₀‖ := ContinuousLinearMap.le_opNorm (e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)) (y t₀)
        _ < C * (δ / C) := mul_lt_mul_of_pos_left (by simpa [sub_zero] using hy0) hC_pos
        _ = δ := mul_div_cancel₀ δ hC_pos.ne'
    have hxt := hδbd t₀ x hx_sol (by simpa only [Pi.zero_apply] using hx0) t ht
    simp only [Pi.zero_apply, sub_zero] at hxt ⊢
    calc ‖y t‖ = ‖(e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)) (x t)‖ := by simp [x]
      _ ≤ C₁ * ‖x t‖ := ContinuousLinearMap.le_opNorm (e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)) (x t)
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hxt hC1_pos
      _ = ε := mul_div_cancel₀ ε hC1_pos.ne'
  refine ⟨⟨hlin', hlyap'⟩, δ₀ / C, div_pos hδ₀ hC_pos, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT, hTbd⟩ := hconv (ε / C₁) (div_pos hε hC1_pos)
  refine ⟨T, hT, fun t₀ y hy hy0 t ht ↦ ?_⟩
  let x : ℝ → ℂ × ℂ := fun τ ↦ e.symm (y τ)
  have hx_sol : ODE.IsLinearSol (p • avgResFDeriv P Ae M Q) 0 x := by
    have hy' : ODE.IsLinearSol
        ((e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)).comp ((p • avgResFDeriv P Ae M Q).comp
          (e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)))) (e ∘ (0 : ℝ → ℂ × ℂ)) (e ∘ x) := by
      rwa [show e ∘ (0 : ℝ → ℂ × ℂ) = 0 from funext fun _ ↦ map_zero _,
        show e ∘ x = y from funext fun τ ↦ e.apply_symm_apply (y τ)]
    exact (ODE.IsLinearSol.comp_continuousLinearEquiv e).2 hy'
  have hx0 : ‖x t₀ - 0‖ < δ₀ := by
    rw [sub_zero]
    calc ‖(e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)) (y t₀)‖
        ≤ C * ‖y t₀‖ := ContinuousLinearMap.le_opNorm (e.symm : (Fin 4 → ℝ) →L[ℝ] (ℂ × ℂ)) (y t₀)
      _ < C * (δ₀ / C) := mul_lt_mul_of_pos_left (by simpa [sub_zero] using hy0) hC_pos
      _ = δ₀ := mul_div_cancel₀ δ₀ hC_pos.ne'
  have hxt := hTbd t₀ x hx_sol (by simpa only [Pi.zero_apply] using hx0) t ht
  simp only [Pi.zero_apply, sub_zero] at hxt ⊢
  calc ‖y t‖ = ‖(e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)) (x t)‖ := by simp [x]
    _ ≤ C₁ * ‖x t‖ := ContinuousLinearMap.le_opNorm (e : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)) (x t)
    _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hxt hC1_pos
    _ = ε := mul_div_cancel₀ ε hC1_pos.ne'

end ZeroInversionStability

/-! ### 3. Nonzero-Inversion Harmonic States: Block Diagonalization & `\label{cex}` -/

section NonzeroInversionStability

/-- Upper `(0, 2)` `2 × 2` block of `\label{mafo3}` for nonzero-inversion harmonic states. -/
noncomputable def nonzeroBlock1 (P : MBEParams) (qNorm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.γ₁ / 2)
    | 0, 1 => (P.vka₁ / 2) * (1 - qNorm ^ 2) / (qNorm ^ 2 + 1) ^ 2
    | 1, 0 => -(P.b₁ / 2) * (qNorm ^ 2 + 1)
    | 1, 1 => 0

/-- Lower `(1, 3)` `2 × 2` block of `\label{mafo3}` for nonzero-inversion harmonic states. -/
noncomputable def nonzeroBlock2 (P : MBEParams) (qNorm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(P.γ₁ / 2)
    | 0, 1 => (P.vka₁ / 2) / (qNorm ^ 2 + 1)
    | 1, 0 => (P.b₁ / 2) * (qNorm ^ 2 - 1)
    | 1, 1 => 0

/-- Permutation equivalence `Fin 4 ≃ Fin 2 ⊕ Fin 2` grouping coordinates `(0, 2)` and `(1, 3)`. -/
def block2Reindex : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
  invFun := Sum.elim ![0, 2] ![1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

lemma nonzeroBlock1_trace (P : MBEParams) (qNorm : ℝ) :
    (nonzeroBlock1 P qNorm).trace = -(P.γ₁ / 2) := by
  rw [Matrix.trace_fin_two]; simp [nonzeroBlock1]

lemma nonzeroBlock2_trace (P : MBEParams) (qNorm : ℝ) :
    (nonzeroBlock2 P qNorm).trace = -(P.γ₁ / 2) := by
  rw [Matrix.trace_fin_two]; simp [nonzeroBlock2]

lemma nonzeroBlock1_det (P : MBEParams) (qNorm : ℝ) :
    (nonzeroBlock1 P qNorm).det =
      -(P.b₁ * P.vka₁ / 4) * ((qNorm ^ 2 - 1) / (qNorm ^ 2 + 1)) := by
  have hd : qNorm ^ 2 + 1 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]; simp only [nonzeroBlock1, Matrix.of_apply]
  field_simp [hd]; ring

lemma nonzeroBlock2_det (P : MBEParams) (qNorm : ℝ) :
    (nonzeroBlock2 P qNorm).det =
      -(P.b₁ * P.vka₁ / 4) * ((qNorm ^ 2 - 1) / (qNorm ^ 2 + 1)) := by
  have hd : qNorm ^ 2 + 1 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]; simp only [nonzeroBlock2, Matrix.of_apply]
  field_simp [hd]; ring

private lemma reindex_nonzeroMatrix_eq_fromBlocks {P : MBEParams} (hres : P.Ω = P.ω) (hp : 0 < P.p)
    {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r) {M Q : ℂ}
    (hQ : Q = harmonicNonzeroQPlus P Ae ∨ Q = harmonicNonzeroQMinus P Ae)
    (hzero : avgResField P Ae (M, Q) = 0) :
    Matrix.reindex block2Reindex block2Reindex
        (avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) =
      Matrix.fromBlocks (nonzeroBlock1 P ‖Q‖) 0 0 (nonzeroBlock2 P ‖Q‖) := by
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P) hAe hlt
  have hQne : Q ≠ 0 := norm_ne_zero_iff.1 <| by
    rcases hQ with rfl | rfl
    · have hpos : 0 < ‖harmonicNonzeroQPlus P Ae‖ := by nlinarith [hbounds.2.2.1]
      exact hpos.ne'
    · exact (zero_lt_one.trans hbounds.2.1).ne'
  have hQnorm_ne1 : ‖Q‖ ≠ 1 := by
    rcases hQ with rfl | rfl
    · exact hbounds.1.ne
    · exact hbounds.2.1.ne'
  have ht : ∃ t : ℝ, Q = (t : ℂ) * Ae := by
    rcases hQ with rfl | rfl
    · exact ⟨_, harmonicNonzeroQPlus_def P Ae⟩
    · exact ⟨_, harmonicNonzeroQMinus_def P Ae⟩
  obtain ⟨t, htQ⟩ := ht
  have hw : vecCross Ae Q = 0 := by rw [htQ, vecCross_ofReal_mul_right, vecCross_self, mul_zero]
  have hMneg : M = -Ae := by
    rcases (harmonicNonzero_iff hres hp hAe hQnorm_ne1).1 hzero with
      ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact harmonicNonzeroMPlus_eq_neg hAe hlt.le
    · exact harmonicNonzeroMMinus_eq_neg hAe hlt.le
  have hM := (avgResF_eq_zero_iff_of_res hres hp.ne' M Q).1
    (by simpa [avgResField_fst] using congrArg Prod.fst hzero)
  have hratio : P.vka₁ / P.γ₁ = 2 * P.c * P.r := by
    rw [MBEParams.vka₁_def, MBEParams.γ₁_def, MBEParams.r_def, ← hres]
    field_simp [P.hγ.ne', hp.ne', P.hΩ.ne']
  have hdotM : vecDot M Q = (P.vka₁ / P.γ₁) * (‖Q‖ ^ 2 / (‖Q‖ ^ 2 + 1)) := by
    conv_lhs => rw [hM]
    rw [vecDot_ofReal_mul_left, vecDot_self, hratio]; ring
  have hdot0 : vecDot (M + Ae) Q = 0 := by rw [hMneg, neg_add_cancel, vecDot_zero_left]
  have hdot : vecDot Ae Q + (P.vka₁ / P.γ₁) * (‖Q‖ ^ 2 / (‖Q‖ ^ 2 + 1)) = 0 := by
    rw [← hdotM, add_comm, ← vecDot_add_left, hdot0]
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    (dsimp only [avgResRotatedMatrix, nonzeroBlock1, nonzeroBlock2]; rw [hw, hdot];
      simp [block2Reindex])

/-- Exact characteristic polynomial `\label{lam1}` of `p • avgResFDeriv P Ae M Q` at a
nonzero-inversion harmonic state. -/
theorem charpoly_smul_avgResFDeriv_nonzero {P : MBEParams} (hres : P.Ω = P.ω) (hp : 0 < P.p)
    {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r) {M Q : ℂ}
    (hQ : Q = harmonicNonzeroQPlus P Ae ∨ Q = harmonicNonzeroQMinus P Ae)
    (hzero : avgResField P Ae (M, Q) = 0) (p : ℝ) :
    ((p • avgResFDeriv P Ae M Q : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :
      (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)).charpoly =
      (X ^ 2 + C (p * P.γ₁ / 2) * X -
        C (p ^ 2 * P.b₁ * P.vka₁ * popInversionStereo Q / 4)) ^ 2 := by
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P) hAe hlt
  have hQne : Q ≠ 0 := norm_ne_zero_iff.1 <| by
    rcases hQ with rfl | rfl
    · have hpos : 0 < ‖harmonicNonzeroQPlus P Ae‖ := by nlinarith [hbounds.2.2.1]
      exact hpos.ne'
    · exact (zero_lt_one.trans hbounds.2.1).ne'
  have hF : avgResF P M Q = 0 := by simpa [avgResField_fst] using congrArg Prod.fst hzero
  rw [charpoly_smul_avgResFDeriv_eq_rotated hres hp.ne' Ae hF hQne p,
    ← Matrix.charpoly_reindex block2Reindex,
    show Matrix.reindex block2Reindex block2Reindex
        (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) =
      p • Matrix.reindex block2Reindex block2Reindex
        (avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) from rfl,
    reindex_nonzeroMatrix_eq_fromBlocks hres hp hAe hlt hQ hzero,
    show p • Matrix.fromBlocks (nonzeroBlock1 P ‖Q‖) 0 0 (nonzeroBlock2 P ‖Q‖) =
      Matrix.fromBlocks (p • nonzeroBlock1 P ‖Q‖) 0 0 (p • nonzeroBlock2 P ‖Q‖) by
        ext x y; rcases x with i | i <;> rcases y with j | j <;> simp,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
  rw [Matrix.trace_smul, Matrix.trace_smul, nonzeroBlock1_trace, nonzeroBlock2_trace,
    Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, nonzeroBlock1_det, nonzeroBlock2_det,
    popInversionStereo_def,
    show p * P.γ₁ / 2 = -(p * -(P.γ₁ / 2)) by ring,
    show p ^ 2 * P.b₁ * P.vka₁ * ((‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)) / 4 =
      -(p ^ 2 * (-(P.b₁ * P.vka₁ / 4) * ((‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)))) by ring]
  simp only [smul_eq_mul, map_neg]
  ring

private lemma isHurwitzStable_smul_nonzeroBlocks {P : MBEParams} (hpP : 0 < P.p) {qNorm p : ℝ}
    (hp : 0 < p) (hq : qNorm < 1) (hq_nn : 0 ≤ qNorm) :
    (p • nonzeroBlock1 P qNorm).IsHurwitzStable ∧ (p • nonzeroBlock2 P qNorm).IsHurwitzStable := by
  have hγ₁ : 0 < P.γ₁ := by rw [MBEParams.γ₁_def]; exact div_pos P.hγ hpP
  have htr1 : (p • nonzeroBlock1 P qNorm).trace < 0 := by
    rw [Matrix.trace_smul, nonzeroBlock1_trace, smul_eq_mul]; nlinarith
  have htr2 : (p • nonzeroBlock2 P qNorm).trace < 0 := by
    rw [Matrix.trace_smul, nonzeroBlock2_trace, smul_eq_mul]; nlinarith
  have hnum : qNorm ^ 2 - 1 < 0 := by nlinarith
  have hden : 0 < qNorm ^ 2 + 1 := by positivity
  have hdet1 : 0 < (p • nonzeroBlock1 P qNorm).det := by
    rw [Matrix.det_smul, Fintype.card_fin, nonzeroBlock1_det]
    have hneg : -(P.b₁ * P.vka₁ / 4) * ((qNorm ^ 2 - 1) / (qNorm ^ 2 + 1)) > 0 :=
      mul_pos_of_neg_of_neg (neg_lt_zero.2 (by have := P.b₁_pos; have := P.vka₁_pos; positivity))
        (div_neg_of_neg_of_pos hnum hden)
    exact mul_pos (sq_pos_of_pos hp) hneg
  have hdet2 : 0 < (p • nonzeroBlock2 P qNorm).det := by
    rw [Matrix.det_smul, Fintype.card_fin, nonzeroBlock2_det]
    have hneg : -(P.b₁ * P.vka₁ / 4) * ((qNorm ^ 2 - 1) / (qNorm ^ 2 + 1)) > 0 :=
      mul_pos_of_neg_of_neg (neg_lt_zero.2 (by have := P.b₁_pos; have := P.vka₁_pos; positivity))
        (div_neg_of_neg_of_pos hnum hden)
    exact mul_pos (sq_pos_of_pos hp) hneg
  have hstab2 (M : Matrix (Fin 2) (Fin 2) ℝ) (htr : M.trace < 0) (hdet : 0 < M.det) :
      M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro μ hμ
    rw [Matrix.charpoly_fin_two] at hμ
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Complex.coe_algebraMap] at hμ
    have hq : μ ^ 2 + ((-M.trace : ℝ) : ℂ) * μ + (M.det : ℂ) = 0 := by
      push_cast; linear_combination hμ
    exact (ODE.forall_re_neg_of_quadratic_iff (-M.trace) M.det).2 ⟨neg_pos.2 htr, hdet⟩ μ hq
  exact ⟨hstab2 _ htr1 hdet1, hstab2 _ htr2 hdet2⟩

/-- **Linear stability (`\label{lam12}`, Lemma `\label{cex}`)**: for `P.Ω = P.ω`, `0 < P.p`,
`Ae ≠ 0`, `‖Ae‖ < P.c * P.r`, and any `p > 0`, the scaled linearized averaged operator
`p • avgResFDeriv P Ae (harmonicNonzeroMPlus P Ae) (harmonicNonzeroQPlus P Ae)` is Hurwitz
stable. -/
theorem isHurwitzStable_smul_avgResFDeriv_nonzeroPlus {P : MBEParams} (hres : P.Ω = P.ω)
    (hpP : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r) {p : ℝ} (hp : 0 < p) :
    (p • avgResFDeriv P Ae (harmonicNonzeroMPlus P Ae)
      (harmonicNonzeroQPlus P Ae)).IsHurwitzStable := by
  let Q := harmonicNonzeroQPlus P Ae
  let M := harmonicNonzeroMPlus P Ae
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P) hAe hlt
  have hQne : Q ≠ 0 := norm_ne_zero_iff.1 (by nlinarith [hbounds.2.2.1, norm_nonneg Q])
  have hzero : avgResField P Ae (M, Q) = 0 :=
    (harmonicNonzero_iff hres hpP hAe hbounds.1.ne).2 ⟨hlt, Or.inl ⟨rfl, rfl⟩⟩
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_smul_avgResFDeriv_nonzero hres hpP hAe hlt (Or.inl rfl) hzero p] at hz
  obtain ⟨hb1, _⟩ := isHurwitzStable_smul_nonzeroBlocks hpP hp hbounds.1 (norm_nonneg Q)
  have hsub : aeval z (p • nonzeroBlock1 P ‖Q‖).charpoly = 0 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_smul, nonzeroBlock1_trace, Matrix.det_smul,
      Fintype.card_fin, nonzeroBlock1_det]
    simp only [smul_eq_mul, map_sub, map_add, map_mul, map_neg, map_div₀, map_ofNat, map_pow,
      aeval_X, aeval_C, Complex.coe_algebraMap]
    rw [map_pow, pow_eq_zero_iff two_ne_zero] at hz
    simp only [map_sub, map_add, map_mul, map_div₀, map_ofNat, map_pow, aeval_X, aeval_C,
      Complex.coe_algebraMap, popInversionStereo_def] at hz
    convert hz using 1; push_cast; ring
  exact Matrix.isHurwitzStable_iff.1 hb1 z hsub

/-- Hurwitz stability of `avgResFDeriv P Ae (M_+, Q_+)` (`p = 1`, Lemma `\label{cex}`). -/
theorem isHurwitzStable_avgResFDeriv_nonzeroPlus {P : MBEParams} (hres : P.Ω = P.ω)
    (hpP : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r) :
    (avgResFDeriv P Ae (harmonicNonzeroMPlus P Ae)
      (harmonicNonzeroQPlus P Ae)).IsHurwitzStable := by
  simpa using isHurwitzStable_smul_avgResFDeriv_nonzeroPlus hres hpP hAe hlt one_pos

/-- **Linearized uniform asymptotic stability**: at `(M_+, Q_+)`, the linearized
averaged system `y' = (p • avgResFDeriv P Ae M_+ Q_+) y` is uniformly asymptotically stable for
every `0 < p`. -/
theorem isUniformlyAsymptoticallyStable_smul_avgResFDeriv_nonzeroPlus {P : MBEParams}
    (hres : P.Ω = P.ω) (hpP : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r)
    {p : ℝ} (hp : 0 < p) :
    ODE.IsUniformlyAsymptoticallyStable
      (p • avgResFDeriv P Ae (harmonicNonzeroMPlus P Ae) (harmonicNonzeroQPlus P Ae)) 0 0 :=
  ODE.isUniformlyAsymptoticallyStable_of_isHurwitzStable
    (isHurwitzStable_smul_avgResFDeriv_nonzeroPlus hres hpP hAe hlt hp)
    (ODE.isLinearSol_zero_zero _)

/-- **Nonlinear local exponential asymptotic stability**: for `P.Ω = P.ω`,
`0 < P.p`, `Ae ≠ 0`, `‖Ae‖ < P.c * P.r`, `0 < p`, and any radius `r₀ > 0`, solutions of the
averaged ODE `y' = p • avgResField P Ae y` starting sufficiently close to `(M_+, Q_+)` stay inside
the `r₀`-ball and converge exponentially to `(M_+, Q_+)`. -/
theorem exists_ball_localExpDecay_avgResField_nonzeroPlus {P : MBEParams} (hres : P.Ω = P.ω)
    (hpP : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r) {p r₀ : ℝ} (hp : 0 < p)
    (hr₀ : 0 < r₀) :
    let YPlus := (harmonicNonzeroMPlus P Ae, harmonicNonzeroQPlus P Ae)
    ∃ δ ∈ Ioo (0 : ℝ) r₀, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → ℂ × ℂ, ContinuousOn y (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (p • avgResField P Ae (y t)) (Ici 0) t) →
        ‖y 0 - YPlus‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - YPlus‖ < r₀ ∧ ‖y t - YPlus‖ ≤ K * Real.exp (-α * t) * ‖y 0 - YPlus‖ :=
  let YPlus := (harmonicNonzeroMPlus P Ae, harmonicNonzeroQPlus P Ae)
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P) hAe hlt
  have hzero : avgResField P Ae YPlus = 0 :=
    (harmonicNonzero_iff hres hpP hAe hbounds.1.ne).2 ⟨hlt, Or.inl ⟨rfl, rfl⟩⟩
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr₀
    (by simp [YPlus, hzero])
    ((hasFDerivAt_avgResField P Ae YPlus.1 YPlus.2).const_smul p)
    (isHurwitzStable_smul_avgResFDeriv_nonzeroPlus hres hpP hAe hlt hp)

/-- **Instability of `(M_-, Q_-)`**: for `P.Ω = P.ω`, `0 < P.p`, `Ae ≠ 0`,
`‖Ae‖ < P.c * P.r`, and any `p ≠ 0`, `p • avgResFDeriv P Ae (M_-, Q_-)` possesses a strictly
positive real eigenvalue `lam > 0` with nonzero eigenvector. -/
theorem exists_pos_eigenvalue_smul_avgResFDeriv_nonzeroMinus {P : MBEParams} (hres : P.Ω = P.ω)
    (hpP : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r) {p : ℝ} (hp : p ≠ 0) :
    ∃ (lam : ℝ) (v : ℂ × ℂ), 0 < lam ∧ v ≠ 0 ∧
      (p • avgResFDeriv P Ae (harmonicNonzeroMMinus P Ae) (harmonicNonzeroQMinus P Ae)) v =
        lam • v := by
  let Q := harmonicNonzeroQMinus P Ae
  let M := harmonicNonzeroMMinus P Ae
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P) hAe hlt
  have hQne : Q ≠ 0 := norm_ne_zero_iff.1 (zero_lt_one.trans hbounds.2.1).ne'
  have hzero : avgResField P Ae (M, Q) = 0 :=
    (harmonicNonzero_iff hres hpP hAe hbounds.2.1.ne').2 ⟨hlt, Or.inr ⟨rfl, rfl⟩⟩
  let B := p • nonzeroBlock1 P ‖Q‖
  have hBdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 < 0 := by
    rw [← Matrix.det_fin_two]
    dsimp [B]
    rw [Matrix.det_smul, Fintype.card_fin, nonzeroBlock1_det]
    have hnum : 0 < ‖Q‖ ^ 2 - 1 := by nlinarith [hbounds.2.1]
    have hden : 0 < ‖Q‖ ^ 2 + 1 := by positivity
    have hneg : -(P.b₁ * P.vka₁ / 4) * ((‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1)) < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.2 (by have := P.b₁_pos; have := P.vka₁_pos; positivity))
        (div_pos hnum hden)
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hp) hneg
  obtain ⟨lam, hlam, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hBdet
  have hdet0 : (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero]
    rw [ODE.isPlanarCharRoot_iff] at hroot
    have hre := congrArg Complex.re hroot
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, mul_zero, sub_zero] at hre
    linarith
  obtain ⟨w, hw0, hBw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hBw_eq : B *ᵥ w = lam • w := by
    ext i
    have hi : lam * w i - (B *ᵥ w) i = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using congrFun hBw i
    exact (sub_eq_zero.1 hi).symm
  let v4 : Fin 4 → ℝ := (Sum.elim w 0) ∘ block2Reindex
  have hv4_ne : v4 ≠ 0 := fun h0 ↦ hw0 <| by
    ext j; fin_cases j
    · simpa [v4, block2Reindex] using congrFun h0 0
    · simpa [v4, block2Reindex] using congrFun h0 2
  have hv4_eig : (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) *ᵥ v4 =
      lam • v4 := by
    have hblk := reindex_nonzeroMatrix_eq_fromBlocks hres hpP hAe hlt (Or.inr rfl) hzero
    have hfrom : (p • Matrix.fromBlocks (nonzeroBlock1 P ‖Q‖) 0 0 (nonzeroBlock2 P ‖Q‖)) *ᵥ
        Sum.elim w 0 = lam • Sum.elim w 0 := by
      rw [show p • Matrix.fromBlocks (nonzeroBlock1 P ‖Q‖) 0 0 (nonzeroBlock2 P ‖Q‖) =
          Matrix.fromBlocks B 0 0 (p • nonzeroBlock2 P ‖Q‖) by
        ext x y; rcases x with i | i <;> rcases y with j | j <;> simp [B],
        Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, add_zero, Matrix.mulVec_zero, hBw_eq]
      ext x; rcases x with i | i <;> simp
    ext i
    have hri := congrFun hfrom (block2Reindex i)
    have hmat_i : (Matrix.reindex block2Reindex block2Reindex
        (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) *ᵥ Sum.elim w 0)
        (block2Reindex i) =
        ((p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) *ᵥ v4) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        block2Reindex.symm_apply_apply, v4, Function.comp_apply]
      rw [← Equiv.sum_comp block2Reindex]
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp [block2Reindex.symm_apply_apply]
    rw [show Matrix.reindex block2Reindex block2Reindex
        (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) =
        p • Matrix.reindex block2Reindex block2Reindex
          (avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) from rfl, hblk] at hmat_i
    simpa [v4] using hmat_i.symm.trans hri
  let u := starRingEnd ℂ (Q / (‖Q‖ : ℂ))
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 hQne)]
  let e : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) := (rotPairUnitCLE u hu).trans prodComplexEquivFin4
  have hconj := smul_avgResFDeriv_conj_rotated hres hpP.ne' Ae
    (by simpa [avgResField_fst] using congrArg Prod.fst hzero) hQne p
  refine ⟨lam, e.symm v4, hlam,
    fun h0 ↦ hv4_ne (e.symm.injective (h0.trans (map_zero e.symm).symm)), ?_⟩
  apply e.injective
  have hcomp : e ((p • avgResFDeriv P Ae M Q) (e.symm v4)) =
      (p • avgResRotatedMatrix P (vecDot Ae Q) (vecCross Ae Q) ‖Q‖) *ᵥ v4 := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
      DFunLike.congr_fun hconj v4
  rw [hcomp, hv4_eig, map_smul, e.apply_symm_apply]

/-- Failure of Hurwitz stability at `(M_-, Q_-)` for all `p ≠ 0`. -/
theorem not_isHurwitzStable_smul_avgResFDeriv_nonzeroMinus {P : MBEParams} (hres : P.Ω = P.ω)
    (hpP : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r) {p : ℝ} (hp : p ≠ 0) :
    ¬ (p • avgResFDeriv P Ae (harmonicNonzeroMMinus P Ae)
      (harmonicNonzeroQMinus P Ae)).IsHurwitzStable := by
  obtain ⟨lam, v, hlam, hv, hAv⟩ :=
    exists_pos_eigenvalue_smul_avgResFDeriv_nonzeroMinus hres hpP hAe hlt hp
  intro hstab
  have hnot := ODE.not_isUniformlyStable_of_exists_pos_eigenvalue ⟨lam, v, hlam, hv, hAv⟩ 0 0
  exact hnot (ODE.isUniformlyStable_of_isHurwitzStable hstab (ODE.isLinearSol_zero_zero _))

/-- **Lemma `\label{cex}` (unstable branch)**: at `(M_-, Q_-)`, the linearized averaged system is
not uniformly stable for any `p ≠ 0`. -/
theorem not_isUniformlyStable_smul_avgResFDeriv_nonzeroMinus {P : MBEParams} (hres : P.Ω = P.ω)
    (hpP : 0 < P.p) {Ae : ℂ} (hAe : Ae ≠ 0) (hlt : ‖Ae‖ < P.c * P.r) {p : ℝ} (hp : p ≠ 0) :
    ¬ ODE.IsUniformlyStable
      (p • avgResFDeriv P Ae (harmonicNonzeroMMinus P Ae) (harmonicNonzeroQMinus P Ae)) 0 0 :=
  ODE.not_isUniformlyStable_of_exists_pos_eigenvalue
    (exists_pos_eigenvalue_smul_avgResFDeriv_nonzeroMinus hres hpP hAe hlt hp) 0 0

/-- Counterexample witnessing the factor-of-`2` discrepancy in `\label{lam1}` (lines 1690, 1721,
1729 of `arXiv:2603.17888v5`): for `P` with `Ω = ω = 1, c = γ = p = 1, hbar = 16` and `Ae = 1/2`,
`(M_+, Q_+)` is a genuine nonzero-inversion harmonic state (`‖Ae‖ < P.c * P.r`) with positive
discriminant `disc = γ₁ ^ 2 + 4 * b₁ * vka₁ * I(Q_+) > 0`; both true roots `(-γ₁ ± √disc) / 4`
vanish on the characteristic polynomial whereas both printed expressions `(-γ₁ ± √disc) / 2`
do not. -/
theorem lam1_factor_two_erratum_counterexample :
    ∃ (P : MBEParams) (Ae : ℂ),
      P.Ω = P.ω ∧ 0 < P.p ∧ Ae ≠ 0 ∧ ‖Ae‖ < P.c * P.r ∧
      let Q := harmonicNonzeroQPlus P Ae
      let M := harmonicNonzeroMPlus P Ae
      let disc := P.γ₁ ^ 2 + 4 * P.b₁ * P.vka₁ * popInversionStereo Q
      let charp := ((avgResFDeriv P Ae M Q : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :
        (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)).charpoly
      avgResField P Ae (M, Q) = 0 ∧ 0 < disc ∧
      aeval (((-P.γ₁ + Real.sqrt disc) / 4 : ℝ) : ℂ) charp = 0 ∧
      aeval (((-P.γ₁ - Real.sqrt disc) / 4 : ℝ) : ℂ) charp = 0 ∧
      aeval (((-P.γ₁ + Real.sqrt disc) / 2 : ℝ) : ℂ) charp ≠ 0 ∧
      aeval (((-P.γ₁ - Real.sqrt disc) / 2 : ℝ) : ℂ) charp ≠ 0 := by
  let P : MBEParams :=
    { Ω := 1, ω₁ := 0, ω₂ := 1, γ := 1, c := 1, hbar := 16, p := 1,
      hΩ := one_pos, hω := zero_lt_one, hγ := one_pos, hc := one_pos, hhbar := by norm_num }
  have hres : P.Ω = P.ω := by change (1 : ℝ) = 1 - 0; norm_num
  have hp : 0 < P.p := one_pos
  let Ae : ℂ := 1 / 2
  have hAe : Ae ≠ 0 := by norm_num [Ae]
  have hlt : ‖Ae‖ < P.c * P.r := by simp [P, Ae, MBEParams.r_def]; norm_num
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P) hAe hlt
  have hzero : avgResField P Ae (harmonicNonzeroMPlus P Ae, harmonicNonzeroQPlus P Ae) = 0 :=
    (harmonicNonzero_iff hres hp hAe hbounds.1.ne).2 ⟨hlt, Or.inl ⟨rfl, rfl⟩⟩
  have hγ₁ : P.γ₁ = 1 := by simp [P, MBEParams.γ₁_def]
  have hvka₁ : P.vka₁ = 2 := by simp [P, MBEParams.vka₁_def, MBEParams.ω_def]
  have hb₁ : P.b₁ = 1 / 16 := by simp [P, MBEParams.b₁_def, MBEParams.ω_def]
  have hI_neg : popInversionStereo (harmonicNonzeroQPlus P Ae) < 0 := hbounds.2.2.2.1
  have hI_gt : -1 < popInversionStereo (harmonicNonzeroQPlus P Ae) := by
    have hQne : harmonicNonzeroQPlus P Ae ≠ 0 := norm_ne_zero_iff.1
      (by nlinarith [hbounds.2.2.1, norm_nonneg (harmonicNonzeroQPlus P Ae)])
    exact (abs_lt.1 (abs_popInversionStereo_lt_one hQne)).1
  let disc := P.γ₁ ^ 2 + 4 * P.b₁ * P.vka₁ * popInversionStereo (harmonicNonzeroQPlus P Ae)
  have hdisc_lb : 1 / 2 < disc := by dsimp [disc]; rw [hγ₁, hvka₁, hb₁]; linarith
  have hdisc_ub : disc < 1 := by dsimp [disc]; rw [hγ₁, hvka₁, hb₁]; linarith
  have hdisc_pos : 0 < disc := by linarith
  have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hsqrt_gt : 1 / 3 < Real.sqrt disc := by
    have : (1 / 3 : ℝ) ^ 2 < Real.sqrt disc ^ 2 := by rw [hsq]; linarith
    nlinarith [Real.sqrt_nonneg disc]
  have hsqrt_lt : Real.sqrt disc < 1 := by
    have : Real.sqrt disc ^ 2 < 1 ^ 2 := by rw [hsq]; linarith
    nlinarith [Real.sqrt_nonneg disc]
  have hchar := charpoly_smul_avgResFDeriv_nonzero hres hp hAe hlt (Or.inl rfl) hzero 1
  rw [one_smul] at hchar
  have hprod_eq :
      P.b₁ * P.vka₁ * popInversionStereo (harmonicNonzeroQPlus P Ae) = (disc - 1) / 4 := by
    dsimp [disc]; rw [hγ₁]; ring
  have hquad_eval (x : ℝ) :
      aeval (x : ℂ) ((avgResFDeriv P Ae (harmonicNonzeroMPlus P Ae)
        (harmonicNonzeroQPlus P Ae) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :
        (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)).charpoly = 0 ↔
      (x + 1 / 4) ^ 2 = disc / 16 := by
    rw [hchar, map_pow, pow_eq_zero_iff two_ne_zero]
    simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat, map_pow, aeval_X, aeval_C,
      Complex.coe_algebraMap, one_mul, one_pow, hγ₁, hprod_eq]
    rw [show (x : ℂ) ^ 2 + (1 / 2 : ℂ) * (x : ℂ) - ((disc - 1) / 4 / 4 : ℂ) =
        (((x + 1 / 4) ^ 2 - disc / 16 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_eq_zero, sub_eq_zero]
  have h1p : (-P.γ₁ + Real.sqrt disc) / 4 = (-1 + Real.sqrt disc) / 4 := by rw [hγ₁]
  have h1m : (-P.γ₁ - Real.sqrt disc) / 4 = (-1 - Real.sqrt disc) / 4 := by rw [hγ₁]
  have h2p : (-P.γ₁ + Real.sqrt disc) / 2 = (-1 + Real.sqrt disc) / 2 := by rw [hγ₁]
  have h2m : (-P.γ₁ - Real.sqrt disc) / 2 = (-1 - Real.sqrt disc) / 2 := by rw [hγ₁]
  refine ⟨P, Ae, hres, hp, hAe, hlt, hzero, hdisc_pos, ?_, ?_, ?_, ?_⟩
  · rw [hquad_eval, h1p]
    linear_combination (1 / 16 : ℝ) * hsq
  · rw [hquad_eval, h1m]
    linear_combination (1 / 16 : ℝ) * hsq
  · intro heq
    rw [hquad_eval, h2p] at heq
    have hfac : (3 * Real.sqrt disc - 1) * (Real.sqrt disc - 1) = 0 := by
      linear_combination 16 * heq - hsq
    rcases mul_eq_zero.1 hfac with h1 | h2 <;> linarith
  · intro heq
    rw [hquad_eval, h2m] at heq
    have hzero1 : 3 * Real.sqrt disc ^ 2 + 4 * Real.sqrt disc + 1 = 0 := by
      linear_combination 16 * heq - hsq
    have hpos : 0 < 3 * Real.sqrt disc ^ 2 + 4 * Real.sqrt disc + 1 := by positivity
    linarith

end NonzeroInversionStability

end Papers.arxiv_2603_17888
