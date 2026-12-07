module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.EntropyAndSymmetrization
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive-Conservative Jacobians and Symmetrization Metric

Formalization of the primitive-to-conservative change-of-variables Jacobian `dU/dw`, its
inverse `dW/dU`, determinant `det(dU/dw) = ρ^3`, entropy-variable Jacobian `dV/dw`, symmetric
positive-definite primitive symmetrization metric `primSymmMetric` (`M`), primitive directional
Jacobians `primJacX` and `primJacY` (`A_x^w, A_y^w`), symmetry of `A_d^w M`, and the Fréchet
derivative of `entropyVar` (`cas-sc-main.tex:557, 1580-1612`) under standard Lean axioms.

## Main declarations

* `dUdW`, `dWdU`, `dUdW_mul_dWdU`, `dWdU_mul_dUdW`, `dUdW_det`.
* `dVdW`, `primSymmMetric`, `primSymmMetric_isSymm`, `primSymmMetric_posDef`,
  `dVdW_mul_primSymmMetric_mul_dUdW_transpose`, `primSymmMetric_mul_dUdW_transpose_mul_dVdW`.
* `primJacX`, `primJacY`, `primJacX_mul_primSymmMetric_isSymm`,
  `primJacY_mul_primSymmMetric_isSymm`.
* `hasFDerivAt_entropyVar` and `fderiv_entropyVar_matrix`.

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 3.3 (`\eqref{eq:glm_cgl_mhd}`) and Appendix C (`\label{App:Barth_process}`).
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix Topology

section JacobiansAndMetric

private lemma matrix_eq_of_mulVec {A B : Matrix (Fin 10) (Fin 10) ℝ}
    (h : ∀ v : Fin 10 → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have hij := congrArg (fun f ↦ f i) (h (Pi.single j 1))
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

private lemma isSymm_of_dotProduct_mulVec {A : Matrix (Fin 10) (Fin 10) ℝ}
    (h : ∀ u v : Fin 10 → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u)) : A.IsSymm := by
  ext i j
  have hij := h (Pi.single j 1) (Pi.single i 1)
  simpa [Matrix.transpose_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hij

private lemma fin10_val_3 : ((3 : Fin 10) : ℕ) = 3 := rfl
private lemma fin10_val_4 : ((4 : Fin 10) : ℕ) = 4 := rfl
private lemma fin10_val_5 : ((5 : Fin 10) : ℕ) = 5 := rfl
private lemma fin10_val_6 : ((6 : Fin 10) : ℕ) = 6 := rfl
private lemma fin10_val_7 : ((7 : Fin 10) : ℕ) = 7 := rfl
private lemma fin10_val_8 : ((8 : Fin 10) : ℕ) = 8 := rfl
private lemma fin10_val_9 : ((9 : Fin 10) : ℕ) = 9 := rfl

/-- Change-of-variables Jacobian `\partial \mathbf{U} / \partial \mathbf{w}`
(`cas-sc-main.tex:1583-1595`). -/
noncomputable def dUdW (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 1
  | 1, 0 => vx U | 1, 1 => U 0
  | 2, 0 => vy U | 2, 2 => U 0
  | 3, 0 => vz U | 3, 3 => U 0
  | 4, 4 => 1
  | 5, 0 => velSq U / 2 | 5, 1 => U 0 * vx U | 5, 2 => U 0 * vy U | 5, 3 => U 0 * vz U
  | 5, 4 => 1 / 2 | 5, 5 => 1 | 5, 6 => U 6 | 5, 7 => U 7 | 5, 8 => U 8 | 5, 9 => U 9
  | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1 | 9, 9 => 1
  | _, _ => 0

theorem dUdW_def (U : Fin 10 → ℝ) :
    dUdW U = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1
      | 1, 0 => vx U | 1, 1 => U 0
      | 2, 0 => vy U | 2, 2 => U 0
      | 3, 0 => vz U | 3, 3 => U 0
      | 4, 4 => 1
      | 5, 0 => velSq U / 2 | 5, 1 => U 0 * vx U | 5, 2 => U 0 * vy U | 5, 3 => U 0 * vz U
      | 5, 4 => 1 / 2 | 5, 5 => 1 | 5, 6 => U 6 | 5, 7 => U 7 | 5, 8 => U 8 | 5, 9 => U 9
      | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1 | 9, 9 => 1
      | _, _ => 0 := by rfl

@[simp] theorem dUdW_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    dUdW U i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 1, 0 => vx U | 1, 1 => U 0
      | 2, 0 => vy U | 2, 2 => U 0
      | 3, 0 => vz U | 3, 3 => U 0
      | 4, 4 => 1
      | 5, 0 => velSq U / 2 | 5, 1 => U 0 * vx U | 5, 2 => U 0 * vy U | 5, 3 => U 0 * vz U
      | 5, 4 => 1 / 2 | 5, 5 => 1 | 5, 6 => U 6 | 5, 7 => U 7 | 5, 8 => U 8 | 5, 9 => U 9
      | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1 | 9, 9 => 1
      | _, _ => 0 := by rfl

/-- Inverse change-of-variables Jacobian `\partial \mathbf{w} / \partial \mathbf{U}`. -/
noncomputable def dWdU (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
  match i.1, j.1 with
  | 0, 0 => 1
  | 1, 0 => -(vx U / U 0) | 1, 1 => 1 / U 0
  | 2, 0 => -(vy U / U 0) | 2, 2 => 1 / U 0
  | 3, 0 => -(vz U / U 0) | 3, 3 => 1 / U 0
  | 4, 4 => 1
  | 5, 0 => velSq U / 2 | 5, 1 => -vx U | 5, 2 => -vy U | 5, 3 => -vz U
  | 5, 4 => -(1 / 2) | 5, 5 => 1 | 5, 6 => -U 6 | 5, 7 => -U 7 | 5, 8 => -U 8 | 5, 9 => -U 9
  | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1 | 9, 9 => 1
  | _, _ => 0

theorem dWdU_def (U : Fin 10 → ℝ) :
    dWdU U = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1
      | 1, 0 => -(vx U / U 0) | 1, 1 => 1 / U 0
      | 2, 0 => -(vy U / U 0) | 2, 2 => 1 / U 0
      | 3, 0 => -(vz U / U 0) | 3, 3 => 1 / U 0
      | 4, 4 => 1
      | 5, 0 => velSq U / 2 | 5, 1 => -vx U | 5, 2 => -vy U | 5, 3 => -vz U
      | 5, 4 => -(1 / 2) | 5, 5 => 1 | 5, 6 => -U 6 | 5, 7 => -U 7 | 5, 8 => -U 8 | 5, 9 => -U 9
      | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1 | 9, 9 => 1
      | _, _ => 0 := by rfl

@[simp] theorem dWdU_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    dWdU U i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 1, 0 => -(vx U / U 0) | 1, 1 => 1 / U 0
      | 2, 0 => -(vy U / U 0) | 2, 2 => 1 / U 0
      | 3, 0 => -(vz U / U 0) | 3, 3 => 1 / U 0
      | 4, 4 => 1
      | 5, 0 => velSq U / 2 | 5, 1 => -vx U | 5, 2 => -vy U | 5, 3 => -vz U
      | 5, 4 => -(1 / 2) | 5, 5 => 1 | 5, 6 => -U 6 | 5, 7 => -U 7 | 5, 8 => -U 8 | 5, 9 => -U 9
      | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1 | 9, 9 => 1
      | _, _ => 0 := by rfl

/-- Matrix-vector product `dUdW U *ᵥ v`. -/
theorem dUdW_mulVec (U v : Fin 10 → ℝ) :
    dUdW U *ᵥ v = fun i ↦
      match i.1 with
      | 0 => v 0
      | 1 => vx U * v 0 + U 0 * v 1
      | 2 => vy U * v 0 + U 0 * v 2
      | 3 => vz U * v 0 + U 0 * v 3
      | 4 => v 4
      | 5 => (velSq U / 2) * v 0 + U 0 * vx U * v 1 + U 0 * vy U * v 2 +
          U 0 * vz U * v 3 + v 4 / 2 + v 5 + U 6 * v 6 + U 7 * v 7 + U 8 * v 8 + U 9 * v 9
      | 6 => v 6 | 7 => v 7 | 8 => v 8 | _ => v 9 := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, dUdW_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num; ring

/-- Matrix-vector product `(dUdW U)ᵀ *ᵥ v`. -/
theorem dUdW_transpose_mulVec (U v : Fin 10 → ℝ) :
    (dUdW U)ᵀ *ᵥ v = fun i ↦
      match i.1 with
      | 0 => v 0 + vx U * v 1 + vy U * v 2 + vz U * v 3 + (velSq U / 2) * v 5
      | 1 => U 0 * v 1 + U 0 * vx U * v 5
      | 2 => U 0 * v 2 + U 0 * vy U * v 5
      | 3 => U 0 * v 3 + U 0 * vz U * v 5
      | 4 => v 4 + v 5 / 2
      | 5 => v 5
      | 6 => U 6 * v 5 + v 6
      | 7 => U 7 * v 5 + v 7
      | 8 => U 8 * v 5 + v 8
      | _ => U 9 * v 5 + v 9 := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_fin10,
      dUdW_apply, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num; ring

/-- Matrix-vector product `dWdU U *ᵥ v`. -/
theorem dWdU_mulVec (U v : Fin 10 → ℝ) :
    dWdU U *ᵥ v = fun i ↦
      match i.1 with
      | 0 => v 0
      | 1 => -(vx U / U 0) * v 0 + (1 / U 0) * v 1
      | 2 => -(vy U / U 0) * v 0 + (1 / U 0) * v 2
      | 3 => -(vz U / U 0) * v 0 + (1 / U 0) * v 3
      | 4 => v 4
      | 5 => (velSq U / 2) * v 0 - vx U * v 1 - vy U * v 2 - vz U * v 3 -
          v 4 / 2 + v 5 - U 6 * v 6 - U 7 * v 7 - U 8 * v 8 - U 9 * v 9
      | 6 => v 6 | 7 => v 7 | 8 => v 8 | _ => v 9 := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, dWdU_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num; ring

/-- Matrix-vector product `(dWdU U)ᵀ *ᵥ v`. -/
theorem dWdU_transpose_mulVec (U v : Fin 10 → ℝ) :
    (dWdU U)ᵀ *ᵥ v = fun i ↦
      match i.1 with
      | 0 => v 0 - (vx U / U 0) * v 1 - (vy U / U 0) * v 2 - (vz U / U 0) * v 3 +
          (velSq U / 2) * v 5
      | 1 => (1 / U 0) * v 1 - vx U * v 5
      | 2 => (1 / U 0) * v 2 - vy U * v 5
      | 3 => (1 / U 0) * v 3 - vz U * v 5
      | 4 => v 4 - v 5 / 2
      | 5 => v 5
      | 6 => -(U 6 * v 5) + v 6
      | 7 => -(U 7 * v 5) + v 7
      | 8 => -(U 8 * v 5) + v 8
      | _ => -(U 9 * v 5) + v 9 := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_fin10,
      dWdU_apply, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> ring

theorem dUdW_mul_dWdU {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) : dUdW U * dWdU U = 1 := by
  refine matrix_eq_of_mulVec fun v ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, dWdU_mulVec, dUdW_mulVec]
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      velSq_apply, vx_apply, vy_apply, vz_apply] <;>
    norm_num <;> field_simp [hρ] <;> ring

theorem dWdU_mul_dUdW {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) : dWdU U * dUdW U = 1 := by
  refine matrix_eq_of_mulVec fun v ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, dUdW_mulVec, dWdU_mulVec]
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      velSq_apply, vx_apply, vy_apply, vz_apply] <;>
    norm_num <;> field_simp [hρ] <;> ring

theorem dUdW_det (U : Fin 10 → ℝ) : (dUdW U).det = U 0 ^ 3 := by
  let L : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => vx U | 1, 1 => U 0
    | 2, 0 => vy U | 2, 2 => U 0
    | 3, 0 => vz U | 3, 3 => U 0
    | 4, 4 => 1
    | 5, 0 => velSq U / 2 | 5, 1 => U 0 * vx U | 5, 2 => U 0 * vy U | 5, 3 => U 0 * vz U
    | 5, 4 => 1 / 2 | 5, 5 => 1
    | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1 | 9, 9 => 1
    | _, _ => 0
  let R : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 5, 6 => U 6 | 5, 7 => U 7 | 5, 8 => U 8 | 5, 9 => U 9
    | a, b => if a = b then 1 else 0
  have hfac : dUdW U = L * R := by
    refine matrix_eq_of_mulVec fun v ↦ ?_
    have hRv : R *ᵥ v = fun i ↦
        match i.1 with
        | 5 => v 5 + U 6 * v 6 + U 7 * v 7 + U 8 * v 8 + U 9 * v 9
        | _ => v i := by
      ext i
      fin_cases i <;>
        simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, Matrix.of_apply,
          Fin.val_zero, Fin.val_one, Fin.val_two, R] <;>
        norm_num
    rw [← Matrix.mulVec_mulVec, hRv, dUdW_mulVec]
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, Matrix.of_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two, L]
    all_goals norm_num
    ring
  have hL : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    obtain ⟨d, hd⟩ : ∃ d, j.1 = d + (i.1 + 1) := ⟨j.1 - (i.1 + 1), by omega⟩
    dsimp only [L, Matrix.of_apply]
    rw [hd]
    fin_cases i <;> rfl
  have hR : R.IsUpperTriangular := by
    intro i j hij
    have hij' : j.1 < i.1 := hij
    dsimp only [R, Matrix.of_apply]
    fin_cases i
    · exact ite_eq_right fun h ↦ absurd h (by omega)
    · exact ite_eq_right fun h ↦ absurd h (by omega)
    · exact ite_eq_right fun h ↦ absurd h (by omega)
    · exact ite_eq_right fun h ↦ absurd h (by omega)
    · exact ite_eq_right fun h ↦ absurd h (by omega)
    · fin_cases j <;> first | exact absurd hij' (by decide) | rfl
    · exact ite_eq_right fun h ↦ absurd h (by omega)
    · exact ite_eq_right fun h ↦ absurd h (by omega)
    · exact ite_eq_right fun h ↦ absurd h (by omega)
    · exact ite_eq_right fun h ↦ absurd h (by omega)
  rw [hfac, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL,
    Matrix.det_of_isUpperTriangular hR]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.isValue, L, R, Matrix.of_apply]
  norm_num
  ring

/-- Jacobian `\partial \mathbf{V} / \partial \mathbf{w}` of `entropyVar ∘ primToCons`. -/
noncomputable def dVdW (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
  let rho_ := U 0; let vx_ := vx U; let vy_ := vy U; let vz_ := vz U
  let pp := pPerp U; let pq := U 4; let vs := velSq U
  match i.1, j.1 with
  | 0, 0 => 5 / rho_ - vs / pp
  | 0, 1 => -(2 * rho_ * vx_ / pp) | 0, 2 => -(2 * rho_ * vy_ / pp)
  | 0, 3 => -(2 * rho_ * vz_ / pp) | 0, 4 => -(1 / pq)
  | 0, 5 => -(2 / pp) + rho_ * vs / pp ^ 2
  | 1, 0 => 2 * vx_ / pp | 1, 1 => 2 * rho_ / pp | 1, 5 => -(2 * rho_ * vx_ / pp ^ 2)
  | 2, 0 => 2 * vy_ / pp | 2, 2 => 2 * rho_ / pp | 2, 5 => -(2 * rho_ * vy_ / pp ^ 2)
  | 3, 0 => 2 * vz_ / pp | 3, 3 => 2 * rho_ / pp | 3, 5 => -(2 * rho_ * vz_ / pp ^ 2)
  | 4, 0 => 1 / pp - 1 / pq | 4, 4 => rho_ / pq ^ 2 | 4, 5 => -(rho_ / pp ^ 2)
  | 5, 0 => -(2 / pp) | 5, 5 => 2 * rho_ / pp ^ 2
  | 6, 0 => 2 * U 6 / pp | 6, 5 => -(2 * rho_ * U 6 / pp ^ 2) | 6, 6 => 2 * rho_ / pp
  | 7, 0 => 2 * U 7 / pp | 7, 5 => -(2 * rho_ * U 7 / pp ^ 2) | 7, 7 => 2 * rho_ / pp
  | 8, 0 => 2 * U 8 / pp | 8, 5 => -(2 * rho_ * U 8 / pp ^ 2) | 8, 8 => 2 * rho_ / pp
  | 9, 0 => 2 * U 9 / pp | 9, 5 => -(2 * rho_ * U 9 / pp ^ 2) | 9, 9 => 2 * rho_ / pp
  | _, _ => 0

theorem dVdW_def (U : Fin 10 → ℝ) :
    dVdW U = Matrix.of fun i j ↦
      let rho_ := U 0; let vx_ := vx U; let vy_ := vy U; let vz_ := vz U
      let pp := pPerp U; let pq := U 4; let vs := velSq U
      match i.1, j.1 with
      | 0, 0 => 5 / rho_ - vs / pp
      | 0, 1 => -(2 * rho_ * vx_ / pp) | 0, 2 => -(2 * rho_ * vy_ / pp)
      | 0, 3 => -(2 * rho_ * vz_ / pp) | 0, 4 => -(1 / pq)
      | 0, 5 => -(2 / pp) + rho_ * vs / pp ^ 2
      | 1, 0 => 2 * vx_ / pp | 1, 1 => 2 * rho_ / pp | 1, 5 => -(2 * rho_ * vx_ / pp ^ 2)
      | 2, 0 => 2 * vy_ / pp | 2, 2 => 2 * rho_ / pp | 2, 5 => -(2 * rho_ * vy_ / pp ^ 2)
      | 3, 0 => 2 * vz_ / pp | 3, 3 => 2 * rho_ / pp | 3, 5 => -(2 * rho_ * vz_ / pp ^ 2)
      | 4, 0 => 1 / pp - 1 / pq | 4, 4 => rho_ / pq ^ 2 | 4, 5 => -(rho_ / pp ^ 2)
      | 5, 0 => -(2 / pp) | 5, 5 => 2 * rho_ / pp ^ 2
      | 6, 0 => 2 * U 6 / pp | 6, 5 => -(2 * rho_ * U 6 / pp ^ 2) | 6, 6 => 2 * rho_ / pp
      | 7, 0 => 2 * U 7 / pp | 7, 5 => -(2 * rho_ * U 7 / pp ^ 2) | 7, 7 => 2 * rho_ / pp
      | 8, 0 => 2 * U 8 / pp | 8, 5 => -(2 * rho_ * U 8 / pp ^ 2) | 8, 8 => 2 * rho_ / pp
      | 9, 0 => 2 * U 9 / pp | 9, 5 => -(2 * rho_ * U 9 / pp ^ 2) | 9, 9 => 2 * rho_ / pp
      | _, _ => 0 := by rfl

@[simp] theorem dVdW_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    dVdW U i j =
      let rho_ := U 0; let vx_ := vx U; let vy_ := vy U; let vz_ := vz U
      let pp := pPerp U; let pq := U 4; let vs := velSq U
      match i.1, j.1 with
      | 0, 0 => 5 / rho_ - vs / pp
      | 0, 1 => -(2 * rho_ * vx_ / pp) | 0, 2 => -(2 * rho_ * vy_ / pp)
      | 0, 3 => -(2 * rho_ * vz_ / pp) | 0, 4 => -(1 / pq)
      | 0, 5 => -(2 / pp) + rho_ * vs / pp ^ 2
      | 1, 0 => 2 * vx_ / pp | 1, 1 => 2 * rho_ / pp | 1, 5 => -(2 * rho_ * vx_ / pp ^ 2)
      | 2, 0 => 2 * vy_ / pp | 2, 2 => 2 * rho_ / pp | 2, 5 => -(2 * rho_ * vy_ / pp ^ 2)
      | 3, 0 => 2 * vz_ / pp | 3, 3 => 2 * rho_ / pp | 3, 5 => -(2 * rho_ * vz_ / pp ^ 2)
      | 4, 0 => 1 / pp - 1 / pq | 4, 4 => rho_ / pq ^ 2 | 4, 5 => -(rho_ / pp ^ 2)
      | 5, 0 => -(2 / pp) | 5, 5 => 2 * rho_ / pp ^ 2
      | 6, 0 => 2 * U 6 / pp | 6, 5 => -(2 * rho_ * U 6 / pp ^ 2) | 6, 6 => 2 * rho_ / pp
      | 7, 0 => 2 * U 7 / pp | 7, 5 => -(2 * rho_ * U 7 / pp ^ 2) | 7, 7 => 2 * rho_ / pp
      | 8, 0 => 2 * U 8 / pp | 8, 5 => -(2 * rho_ * U 8 / pp ^ 2) | 8, 8 => 2 * rho_ / pp
      | 9, 0 => 2 * U 9 / pp | 9, 5 => -(2 * rho_ * U 9 / pp ^ 2) | 9, 9 => 2 * rho_ / pp
      | _, _ => 0 := by rfl

private noncomputable def dVdW_mulVec_rhs (U v : Fin 10 → ℝ) (i : Fin 10) : ℝ :=
  let rho_ := U 0; let vx_ := vx U; let vy_ := vy U; let vz_ := vz U
  let pp := pPerp U; let pq := U 4; let vs := velSq U
  match i.1 with
  | 0 => (5 / rho_ - vs / pp) * v 0 - (2 * rho_ * vx_ / pp) * v 1 -
      (2 * rho_ * vy_ / pp) * v 2 - (2 * rho_ * vz_ / pp) * v 3 - (1 / pq) * v 4 +
      (-(2 / pp) + rho_ * vs / pp ^ 2) * v 5
  | 1 => (2 * vx_ / pp) * v 0 + (2 * rho_ / pp) * v 1 - (2 * rho_ * vx_ / pp ^ 2) * v 5
  | 2 => (2 * vy_ / pp) * v 0 + (2 * rho_ / pp) * v 2 - (2 * rho_ * vy_ / pp ^ 2) * v 5
  | 3 => (2 * vz_ / pp) * v 0 + (2 * rho_ / pp) * v 3 - (2 * rho_ * vz_ / pp ^ 2) * v 5
  | 4 => (1 / pp - 1 / pq) * v 0 + (rho_ / pq ^ 2) * v 4 - (rho_ / pp ^ 2) * v 5
  | 5 => -(2 / pp) * v 0 + (2 * rho_ / pp ^ 2) * v 5
  | 6 => (2 * U 6 / pp) * v 0 - (2 * rho_ * U 6 / pp ^ 2) * v 5 + (2 * rho_ / pp) * v 6
  | 7 => (2 * U 7 / pp) * v 0 - (2 * rho_ * U 7 / pp ^ 2) * v 5 + (2 * rho_ / pp) * v 7
  | 8 => (2 * U 8 / pp) * v 0 - (2 * rho_ * U 8 / pp ^ 2) * v 5 + (2 * rho_ / pp) * v 8
  | _ => (2 * U 9 / pp) * v 0 - (2 * rho_ * U 9 / pp ^ 2) * v 5 +
      (2 * rho_ / pp) * v 9

private lemma dVdW_mulVec_part1 (U v : Fin 10 → ℝ) {i : Fin 10} (hi : i.1 < 3) :
    (dVdW U *ᵥ v) i = dVdW_mulVec_rhs U v i := by
  fin_cases i
  all_goals first
    | exact absurd hi (by decide)
    | (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, dVdW_apply,
        dVdW_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring)

private lemma dVdW_mulVec_part2 (U v : Fin 10 → ℝ) {i : Fin 10}
    (hi1 : 3 ≤ i.1) (hi2 : i.1 < 6) :
    (dVdW U *ᵥ v) i = dVdW_mulVec_rhs U v i := by
  fin_cases i
  · exact absurd hi1 (by decide)
  · exact absurd hi1 (by decide)
  · exact absurd hi1 (by decide)
  · simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, dVdW_apply,
      dVdW_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  · simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, dVdW_apply,
      dVdW_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  · simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, dVdW_apply,
      dVdW_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
  · exact absurd hi2 (by decide)
  · exact absurd hi2 (by decide)
  · exact absurd hi2 (by decide)
  · exact absurd hi2 (by decide)

private lemma dVdW_mulVec_part3 (U v : Fin 10 → ℝ) {i : Fin 10} (hi : 6 ≤ i.1) :
    (dVdW U *ᵥ v) i = dVdW_mulVec_rhs U v i := by
  fin_cases i
  all_goals first
    | exact absurd hi (by decide)
    | (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, dVdW_apply,
        dVdW_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring)

/-- Matrix-vector product `dVdW U *ᵥ v`. -/
theorem dVdW_mulVec (U v : Fin 10 → ℝ) :
    dVdW U *ᵥ v = fun i ↦
      let rho_ := U 0; let vx_ := vx U; let vy_ := vy U; let vz_ := vz U
      let pp := pPerp U; let pq := U 4; let vs := velSq U
      match i.1 with
      | 0 => (5 / rho_ - vs / pp) * v 0 - (2 * rho_ * vx_ / pp) * v 1 -
          (2 * rho_ * vy_ / pp) * v 2 - (2 * rho_ * vz_ / pp) * v 3 - (1 / pq) * v 4 +
          (-(2 / pp) + rho_ * vs / pp ^ 2) * v 5
      | 1 => (2 * vx_ / pp) * v 0 + (2 * rho_ / pp) * v 1 - (2 * rho_ * vx_ / pp ^ 2) * v 5
      | 2 => (2 * vy_ / pp) * v 0 + (2 * rho_ / pp) * v 2 - (2 * rho_ * vy_ / pp ^ 2) * v 5
      | 3 => (2 * vz_ / pp) * v 0 + (2 * rho_ / pp) * v 3 - (2 * rho_ * vz_ / pp ^ 2) * v 5
      | 4 => (1 / pp - 1 / pq) * v 0 + (rho_ / pq ^ 2) * v 4 - (rho_ / pp ^ 2) * v 5
      | 5 => -(2 / pp) * v 0 + (2 * rho_ / pp ^ 2) * v 5
      | 6 => (2 * U 6 / pp) * v 0 - (2 * rho_ * U 6 / pp ^ 2) * v 5 + (2 * rho_ / pp) * v 6
      | 7 => (2 * U 7 / pp) * v 0 - (2 * rho_ * U 7 / pp ^ 2) * v 5 + (2 * rho_ / pp) * v 7
      | 8 => (2 * U 8 / pp) * v 0 - (2 * rho_ * U 8 / pp ^ 2) * v 5 + (2 * rho_ / pp) * v 8
      | _ => (2 * U 9 / pp) * v 0 - (2 * rho_ * U 9 / pp ^ 2) * v 5 +
          (2 * rho_ / pp) * v 9 := by
  ext i
  change (dVdW U *ᵥ v) i = dVdW_mulVec_rhs U v i
  by_cases h1 : i.1 < 3
  · exact dVdW_mulVec_part1 U v h1
  · by_cases h2 : i.1 < 6
    · exact dVdW_mulVec_part2 U v (by omega) h2
    · exact dVdW_mulVec_part3 U v (by omega)

/-- Primitive symmetrization metric
`M = (∂V / ∂w)⁻¹ (∂U / ∂w)⁻ᵀ`. -/
noncomputable def primSymmMetric (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let rho_ := U 0; let pq := U 4; let pp := pPerp U
    match i.1, j.1 with
    | 0, 0 => rho_ / 2 | 0, 4 => pq / 2 | 0, 5 => pp / 2
    | 1, 1 => pp / (2 * rho_ ^ 2) | 2, 2 => pp / (2 * rho_ ^ 2) | 3, 3 => pp / (2 * rho_ ^ 2)
    | 4, 0 => pq / 2 | 4, 4 => 3 * pq ^ 2 / (2 * rho_) | 4, 5 => pq * pp / (2 * rho_)
    | 5, 0 => pp / 2 | 5, 4 => pq * pp / (2 * rho_) | 5, 5 => pp ^ 2 / rho_
    | 6, 6 => pp / (2 * rho_) | 7, 7 => pp / (2 * rho_)
    | 8, 8 => pp / (2 * rho_) | 9, 9 => pp / (2 * rho_)
    | _, _ => 0

theorem primSymmMetric_def (U : Fin 10 → ℝ) :
    primSymmMetric U = Matrix.of fun i j ↦
      let rho_ := U 0; let pq := U 4; let pp := pPerp U
      match i.1, j.1 with
      | 0, 0 => rho_ / 2 | 0, 4 => pq / 2 | 0, 5 => pp / 2
      | 1, 1 => pp / (2 * rho_ ^ 2) | 2, 2 => pp / (2 * rho_ ^ 2) | 3, 3 => pp / (2 * rho_ ^ 2)
      | 4, 0 => pq / 2 | 4, 4 => 3 * pq ^ 2 / (2 * rho_) | 4, 5 => pq * pp / (2 * rho_)
      | 5, 0 => pp / 2 | 5, 4 => pq * pp / (2 * rho_) | 5, 5 => pp ^ 2 / rho_
      | 6, 6 => pp / (2 * rho_) | 7, 7 => pp / (2 * rho_)
      | 8, 8 => pp / (2 * rho_) | 9, 9 => pp / (2 * rho_)
      | _, _ => 0 := by rfl

@[simp] theorem primSymmMetric_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    primSymmMetric U i j =
      let rho_ := U 0; let pq := U 4; let pp := pPerp U
      match i.1, j.1 with
      | 0, 0 => rho_ / 2 | 0, 4 => pq / 2 | 0, 5 => pp / 2
      | 1, 1 => pp / (2 * rho_ ^ 2) | 2, 2 => pp / (2 * rho_ ^ 2) | 3, 3 => pp / (2 * rho_ ^ 2)
      | 4, 0 => pq / 2 | 4, 4 => 3 * pq ^ 2 / (2 * rho_) | 4, 5 => pq * pp / (2 * rho_)
      | 5, 0 => pp / 2 | 5, 4 => pq * pp / (2 * rho_) | 5, 5 => pp ^ 2 / rho_
      | 6, 6 => pp / (2 * rho_) | 7, 7 => pp / (2 * rho_)
      | 8, 8 => pp / (2 * rho_) | 9, 9 => pp / (2 * rho_)
      | _, _ => 0 := by rfl

/-- Matrix-vector product `primSymmMetric U *ᵥ v`. -/
theorem primSymmMetric_mulVec (U v : Fin 10 → ℝ) :
    primSymmMetric U *ᵥ v = fun i ↦
      match i.1 with
      | 0 => (U 0 / 2) * v 0 + (U 4 / 2) * v 4 + (pPerp U / 2) * v 5
      | 1 => (pPerp U / (2 * U 0 ^ 2)) * v 1
      | 2 => (pPerp U / (2 * U 0 ^ 2)) * v 2
      | 3 => (pPerp U / (2 * U 0 ^ 2)) * v 3
      | 4 => (U 4 / 2) * v 0 + (3 * U 4 ^ 2 / (2 * U 0)) * v 4 +
          (U 4 * pPerp U / (2 * U 0)) * v 5
      | 5 => (pPerp U / 2) * v 0 + (U 4 * pPerp U / (2 * U 0)) * v 4 +
          (pPerp U ^ 2 / U 0) * v 5
      | 6 => (pPerp U / (2 * U 0)) * v 6
      | 7 => (pPerp U / (2 * U 0)) * v 7
      | 8 => (pPerp U / (2 * U 0)) * v 8
      | _ => (pPerp U / (2 * U 0)) * v 9 := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primSymmMetric_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num

theorem primSymmMetric_isSymm (U : Fin 10 → ℝ) : (primSymmMetric U).IsSymm := by
  refine isSymm_of_dotProduct_mulVec fun u v ↦ ?_
  rw [primSymmMetric_mulVec, primSymmMetric_mulVec]
  simp only [dotProduct, sum_fin10, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

theorem primSymmMetric_posDef {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    (primSymmMetric U).PosDef := by
  rw [isPositiveState_iff] at hpos
  obtain ⟨hρ, hp4, hpp⟩ := hpos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (primSymmMetric_isSymm U) fun x hx ↦ ?_
  have hquad :
      star x ⬝ᵥ (primSymmMetric U *ᵥ x) =
        (U 0 * x 0 + U 4 * x 4 + pPerp U * x 5) ^ 2 / (2 * U 0) +
          U 4 ^ 2 / U 0 * x 4 ^ 2 + pPerp U ^ 2 / (2 * U 0) * x 5 ^ 2 +
          pPerp U / (2 * U 0 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) +
          pPerp U / (2 * U 0) * (x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2) := by
    rw [primSymmMetric_mulVec]
    simp only [star_trivial, dotProduct, sum_fin10, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    field_simp [hρ.ne']
    ring
  rw [hquad]
  have hnn0 : 0 ≤ (U 0 * x 0 + U 4 * x 4 + pPerp U * x 5) ^ 2 / (2 * U 0) := by positivity
  have hnn4 : 0 ≤ U 4 ^ 2 / U 0 * x 4 ^ 2 := by positivity
  have hnn5 : 0 ≤ pPerp U ^ 2 / (2 * U 0) * x 5 ^ 2 := by positivity
  have hnn123 : 0 ≤ pPerp U / (2 * U 0 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by positivity
  have hnn6789 : 0 ≤ pPerp U / (2 * U 0) * (x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2) := by positivity
  have hne : ∃ i : Fin 10, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hne
  fin_cases i
  all_goals dsimp only at hi
  · by_cases h45 : x 4 = 0 ∧ x 5 = 0
    · have hp0 : 0 < (U 0 * x 0 + U 4 * x 4 + pPerp U * x 5) ^ 2 / (2 * U 0) := by
        rw [h45.1, h45.2, mul_zero, mul_zero, add_zero, add_zero]
        exact div_pos (sq_pos_of_ne_zero (mul_ne_zero hρ.ne' hi)) (by linarith)
      linarith
    · rw [not_and_or] at h45
      rcases h45 with h4 | h5
      · have hp4' : 0 < U 4 ^ 2 / U 0 * x 4 ^ 2 :=
          mul_pos (div_pos (sq_pos_of_pos hp4) hρ) (sq_pos_of_ne_zero h4)
        linarith
      · have hp5' : 0 < pPerp U ^ 2 / (2 * U 0) * x 5 ^ 2 :=
          mul_pos (div_pos (sq_pos_of_pos hpp) (by linarith)) (sq_pos_of_ne_zero h5)
        linarith
  · have : 0 < pPerp U / (2 * U 0 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
      refine mul_pos (div_pos hpp (by positivity)) ?_
      change x 1 ≠ 0 at hi
      have := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    linarith
  · have : 0 < pPerp U / (2 * U 0 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
      refine mul_pos (div_pos hpp (by positivity)) ?_
      change x 2 ≠ 0 at hi
      have := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (x 1), sq_nonneg (x 3)]
    linarith
  · have : 0 < pPerp U / (2 * U 0 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
      refine mul_pos (div_pos hpp (by positivity)) ?_
      change x 3 ≠ 0 at hi
      have := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    linarith
  · have : 0 < U 4 ^ 2 / U 0 * x 4 ^ 2 :=
      mul_pos (div_pos (sq_pos_of_pos hp4) hρ) (sq_pos_of_ne_zero hi)
    linarith
  · have : 0 < pPerp U ^ 2 / (2 * U 0) * x 5 ^ 2 :=
      mul_pos (div_pos (sq_pos_of_pos hpp) (by linarith)) (sq_pos_of_ne_zero hi)
    linarith
  · have : 0 < pPerp U / (2 * U 0) * (x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2) := by
      refine mul_pos (div_pos hpp (by linarith)) ?_
      change x 6 ≠ 0 at hi
      have := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (x 7), sq_nonneg (x 8), sq_nonneg (x 9)]
    linarith
  · have : 0 < pPerp U / (2 * U 0) * (x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2) := by
      refine mul_pos (div_pos hpp (by linarith)) ?_
      change x 7 ≠ 0 at hi
      have := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (x 6), sq_nonneg (x 8), sq_nonneg (x 9)]
    linarith
  · have : 0 < pPerp U / (2 * U 0) * (x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2) := by
      refine mul_pos (div_pos hpp (by linarith)) ?_
      change x 8 ≠ 0 at hi
      have := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (x 6), sq_nonneg (x 7), sq_nonneg (x 9)]
    linarith
  · have : 0 < pPerp U / (2 * U 0) * (x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2) := by
      refine mul_pos (div_pos hpp (by linarith)) ?_
      change x 9 ≠ 0 at hi
      have := sq_pos_of_ne_zero hi
      linarith [sq_nonneg (x 6), sq_nonneg (x 7), sq_nonneg (x 8)]
    linarith

theorem dVdW_mul_primSymmMetric_mul_dUdW_transpose {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    dVdW U * primSymmMetric U * (dUdW U)ᵀ = 1 := by
  rw [isPositiveState_iff] at hpos
  have hρ : U 0 ≠ 0 := hpos.1.ne'
  have hp4 : U 4 ≠ 0 := hpos.2.1.ne'
  have hpp : pPerp U ≠ 0 := hpos.2.2.ne'
  have hmid : dVdW U * primSymmMetric U = (dWdU U)ᵀ := by
    refine matrix_eq_of_mulVec fun v ↦ ?_
    rw [← Matrix.mulVec_mulVec, primSymmMetric_mulVec, dVdW_mulVec, dWdU_transpose_mulVec]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
      fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]
    revert hpp
    generalize pPerp U = pp
    intro hpp
    generalize velSq U = vs
    generalize vx U = vx_
    generalize vy U = vy_
    generalize vz U = vz_
    ext i
    fin_cases i <;>
      (dsimp only
       field_simp [hρ, hp4, hpp]
       field)
  rw [hmid, ← Matrix.transpose_mul, dUdW_mul_dWdU hρ, Matrix.transpose_one]

theorem primSymmMetric_mul_dUdW_transpose_mul_dVdW {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    primSymmMetric U * (dUdW U)ᵀ * dVdW U = 1 := by
  have h1 := dVdW_mul_primSymmMetric_mul_dUdW_transpose hpos
  have hdet1 : (dVdW U).det * (primSymmMetric U * (dUdW U)ᵀ).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.mul_assoc, h1, Matrix.det_one]
  have hu : IsUnit (dVdW U).det := isUnit_iff_exists_inv.mpr ⟨_, hdet1⟩
  have hid : dVdW U * (primSymmMetric U * (dUdW U)ᵀ * dVdW U) = dVdW U * 1 := by
    calc
      dVdW U * (primSymmMetric U * (dUdW U)ᵀ * dVdW U)
          = (dVdW U * primSymmMetric U * (dUdW U)ᵀ) * dVdW U := by
            simp only [Matrix.mul_assoc]
      _ = 1 * dVdW U := by rw [h1]
      _ = dVdW U * 1 := by simp
  have hunit : IsUnit (dVdW U) := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  exact hunit.mul_left_cancel hid

/-- Primitive `x`-direction Jacobian of Eq. `\eqref{eq:glm_cgl_mhd}` (`cas-sc-main.tex:557`). -/
noncomputable def primJacX (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let rho_ := U 0; let vx_ := vx U; let pp := pPerp U; let pq := U 4
    match i.1, j.1 with
    | 0, 0 => vx_ | 0, 1 => rho_
    | 1, 1 => vx_ | 1, 5 => 1 / rho_ | 1, 7 => U 7 / rho_ | 1, 8 => U 8 / rho_
    | 2, 2 => vx_ | 2, 7 => -(U 6 / rho_)
    | 3, 3 => vx_ | 3, 8 => -(U 6 / rho_)
    | 4, 1 => pq | 4, 4 => vx_
    | 5, 1 => 2 * pp | 5, 5 => vx_
    | 6, 6 => vx_ | 6, 9 => ch
    | 7, 1 => U 7 | 7, 2 => -U 6 | 7, 7 => vx_
    | 8, 1 => U 8 | 8, 3 => -U 6 | 8, 8 => vx_
    | 9, 6 => ch | 9, 9 => vx_
    | _, _ => 0

theorem primJacX_def (ch : ℝ) (U : Fin 10 → ℝ) :
    primJacX ch U = Matrix.of fun i j ↦
      let rho_ := U 0; let vx_ := vx U; let pp := pPerp U; let pq := U 4
      match i.1, j.1 with
      | 0, 0 => vx_ | 0, 1 => rho_
      | 1, 1 => vx_ | 1, 5 => 1 / rho_ | 1, 7 => U 7 / rho_ | 1, 8 => U 8 / rho_
      | 2, 2 => vx_ | 2, 7 => -(U 6 / rho_)
      | 3, 3 => vx_ | 3, 8 => -(U 6 / rho_)
      | 4, 1 => pq | 4, 4 => vx_
      | 5, 1 => 2 * pp | 5, 5 => vx_
      | 6, 6 => vx_ | 6, 9 => ch
      | 7, 1 => U 7 | 7, 2 => -U 6 | 7, 7 => vx_
      | 8, 1 => U 8 | 8, 3 => -U 6 | 8, 8 => vx_
      | 9, 6 => ch | 9, 9 => vx_
      | _, _ => 0 := by rfl

@[simp] theorem primJacX_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    primJacX ch U i j =
      let rho_ := U 0; let vx_ := vx U; let pp := pPerp U; let pq := U 4
      match i.1, j.1 with
      | 0, 0 => vx_ | 0, 1 => rho_
      | 1, 1 => vx_ | 1, 5 => 1 / rho_ | 1, 7 => U 7 / rho_ | 1, 8 => U 8 / rho_
      | 2, 2 => vx_ | 2, 7 => -(U 6 / rho_)
      | 3, 3 => vx_ | 3, 8 => -(U 6 / rho_)
      | 4, 1 => pq | 4, 4 => vx_
      | 5, 1 => 2 * pp | 5, 5 => vx_
      | 6, 6 => vx_ | 6, 9 => ch
      | 7, 1 => U 7 | 7, 2 => -U 6 | 7, 7 => vx_
      | 8, 1 => U 8 | 8, 3 => -U 6 | 8, 8 => vx_
      | 9, 6 => ch | 9, 9 => vx_
      | _, _ => 0 := by rfl

/-- Primitive `y`-direction Jacobian of Eq. `\eqref{eq:glm_cgl_mhd}` (`cas-sc-main.tex:557`). -/
noncomputable def primJacY (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let rho_ := U 0; let vy_ := vy U; let pp := pPerp U; let pq := U 4
    match i.1, j.1 with
    | 0, 0 => vy_ | 0, 2 => rho_
    | 1, 1 => vy_ | 1, 6 => -(U 7 / rho_)
    | 2, 2 => vy_ | 2, 5 => 1 / rho_ | 2, 6 => U 6 / rho_ | 2, 8 => U 8 / rho_
    | 3, 3 => vy_ | 3, 8 => -(U 7 / rho_)
    | 4, 2 => pq | 4, 4 => vy_
    | 5, 2 => 2 * pp | 5, 5 => vy_
    | 6, 1 => -U 7 | 6, 2 => U 6 | 6, 6 => vy_
    | 7, 7 => vy_ | 7, 9 => ch
    | 8, 2 => U 8 | 8, 3 => -U 7 | 8, 8 => vy_
    | 9, 7 => ch | 9, 9 => vy_
    | _, _ => 0

theorem primJacY_def (ch : ℝ) (U : Fin 10 → ℝ) :
    primJacY ch U = Matrix.of fun i j ↦
      let rho_ := U 0; let vy_ := vy U; let pp := pPerp U; let pq := U 4
      match i.1, j.1 with
      | 0, 0 => vy_ | 0, 2 => rho_
      | 1, 1 => vy_ | 1, 6 => -(U 7 / rho_)
      | 2, 2 => vy_ | 2, 5 => 1 / rho_ | 2, 6 => U 6 / rho_ | 2, 8 => U 8 / rho_
      | 3, 3 => vy_ | 3, 8 => -(U 7 / rho_)
      | 4, 2 => pq | 4, 4 => vy_
      | 5, 2 => 2 * pp | 5, 5 => vy_
      | 6, 1 => -U 7 | 6, 2 => U 6 | 6, 6 => vy_
      | 7, 7 => vy_ | 7, 9 => ch
      | 8, 2 => U 8 | 8, 3 => -U 7 | 8, 8 => vy_
      | 9, 7 => ch | 9, 9 => vy_
      | _, _ => 0 := by rfl

@[simp] theorem primJacY_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    primJacY ch U i j =
      let rho_ := U 0; let vy_ := vy U; let pp := pPerp U; let pq := U 4
      match i.1, j.1 with
      | 0, 0 => vy_ | 0, 2 => rho_
      | 1, 1 => vy_ | 1, 6 => -(U 7 / rho_)
      | 2, 2 => vy_ | 2, 5 => 1 / rho_ | 2, 6 => U 6 / rho_ | 2, 8 => U 8 / rho_
      | 3, 3 => vy_ | 3, 8 => -(U 7 / rho_)
      | 4, 2 => pq | 4, 4 => vy_
      | 5, 2 => 2 * pp | 5, 5 => vy_
      | 6, 1 => -U 7 | 6, 2 => U 6 | 6, 6 => vy_
      | 7, 7 => vy_ | 7, 9 => ch
      | 8, 2 => U 8 | 8, 3 => -U 7 | 8, 8 => vy_
      | 9, 7 => ch | 9, 9 => vy_
      | _, _ => 0 := by rfl

/-- Matrix-vector product `primJacX ch U *ᵥ v`. -/
theorem primJacX_mulVec (ch : ℝ) (U v : Fin 10 → ℝ) :
    primJacX ch U *ᵥ v = fun i ↦
      match i.1 with
      | 0 => vx U * v 0 + U 0 * v 1
      | 1 => vx U * v 1 + (1 / U 0) * v 5 + (U 7 / U 0) * v 7 + (U 8 / U 0) * v 8
      | 2 => vx U * v 2 - (U 6 / U 0) * v 7
      | 3 => vx U * v 3 - (U 6 / U 0) * v 8
      | 4 => U 4 * v 1 + vx U * v 4
      | 5 => 2 * pPerp U * v 1 + vx U * v 5
      | 6 => vx U * v 6 + ch * v 9
      | 7 => U 7 * v 1 - U 6 * v 2 + vx U * v 7
      | 8 => U 8 * v 1 - U 6 * v 3 + vx U * v 8
      | _ => ch * v 6 + vx U * v 9 := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primJacX_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> ring

/-- Matrix-vector product `primJacY ch U *ᵥ v`. -/
theorem primJacY_mulVec (ch : ℝ) (U v : Fin 10 → ℝ) :
    primJacY ch U *ᵥ v = fun i ↦
      match i.1 with
      | 0 => vy U * v 0 + U 0 * v 2
      | 1 => vy U * v 1 - (U 7 / U 0) * v 6
      | 2 => vy U * v 2 + (1 / U 0) * v 5 + (U 6 / U 0) * v 6 + (U 8 / U 0) * v 8
      | 3 => vy U * v 3 - (U 7 / U 0) * v 8
      | 4 => U 4 * v 2 + vy U * v 4
      | 5 => 2 * pPerp U * v 2 + vy U * v 5
      | 6 => -U 7 * v 1 + U 6 * v 2 + vy U * v 6
      | 7 => vy U * v 7 + ch * v 9
      | 8 => U 8 * v 2 - U 7 * v 3 + vy U * v 8
      | _ => ch * v 7 + vy U * v 9 := by
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primJacY_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> ring

theorem primJacX_mul_primSymmMetric_isSymm (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    (primJacX ch U * primSymmMetric U).IsSymm := by
  refine isSymm_of_dotProduct_mulVec fun u v ↦ ?_
  simp_rw [← Matrix.mulVec_mulVec, primSymmMetric_mulVec, primJacX_mulVec]
  simp only [dotProduct, sum_fin10, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
    fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]
  generalize pPerp U = pp
  generalize vx U = vx_
  field_simp [hρ]
  ring

theorem primJacY_mul_primSymmMetric_isSymm (ch : ℝ) {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) :
    (primJacY ch U * primSymmMetric U).IsSymm := by
  refine isSymm_of_dotProduct_mulVec fun u v ↦ ?_
  simp_rw [← Matrix.mulVec_mulVec, primSymmMetric_mulVec, primJacY_mulVec]
  simp only [dotProduct, sum_fin10, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
    fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]
  generalize pPerp U = pp
  generalize vy U = vy_
  field_simp [hρ]
  ring

/-- Fréchet derivative of `entropyVar` on `IsPositiveState U`, equal to `dVdW U * dWdU U`. -/
theorem hasFDerivAt_entropyVar {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    HasFDerivAt entropyVar
      (ContinuousLinearMap.pi fun i ↦ dotProductCLM ((dVdW U * dWdU U) i)) U := by
  obtain ⟨hρ_pos, h4_pos, hp_pos⟩ := isPositiveState_iff.mp hU
  have hρ : U 0 ≠ 0 := hρ_pos.ne'
  have h4 : U 4 ≠ 0 := h4_pos.ne'
  have hp : pPerp U ≠ 0 := hp_pos.ne'
  have hpCont : ContinuousAt pPerp U := (hasFDerivAt_pPerp hρ).continuousAt
  have hPos0 : ∀ᶠ V in 𝓝 U, 0 < V 0 := (continuousAt_apply 0 U).eventually (lt_mem_nhds hρ_pos)
  have hPos4 : ∀ᶠ V in 𝓝 U, 0 < V 4 := (continuousAt_apply 4 U).eventually (lt_mem_nhds h4_pos)
  have hPosP : ∀ᶠ V in 𝓝 U, 0 < pPerp V := hpCont.eventually (lt_mem_nhds hp_pos)
  have hL0 : HasFDerivAt (fun V : Fin 10 → ℝ ↦ Real.log (V 0))
      ((U 0)⁻¹ • projCLM 0) U := (hasFDerivAt_proj 0 U).log hρ
  have hL4 : HasFDerivAt (fun V : Fin 10 → ℝ ↦ Real.log (V 4))
      ((U 4)⁻¹ • projCLM 4) U := (hasFDerivAt_proj 4 U).log h4
  have hLP : HasFDerivAt (fun V : Fin 10 → ℝ ↦ Real.log (pPerp V))
      ((pPerp U)⁻¹ • dotProductCLM (pPerpGrad U)) U := (hasFDerivAt_pPerp hρ).log hp
  have hs : HasFDerivAt specificEntropy
      ((U 4)⁻¹ • projCLM 4 + (2 : ℝ) • ((pPerp U)⁻¹ • dotProductCLM (pPerpGrad U)) -
        (5 : ℝ) • ((U 0)⁻¹ • projCLM 0)) U := by
    have heq : specificEntropy =ᶠ[𝓝 U] fun V ↦
        Real.log (V 4) + 2 * Real.log (pPerp V) - 5 * Real.log (V 0) := by
      filter_upwards [hPos0, hPos4, hPosP] with V hV0 hV4 hVP
      rw [specificEntropy_apply,
        Real.log_div (mul_pos hV4 (pow_pos hVP 2)).ne' (pow_pos hV0 5).ne',
        Real.log_mul hV4.ne' (pow_pos hVP 2).ne', Real.log_pow, Real.log_pow]
      push_cast; ring
    exact ((hL4.add (hLP.const_mul 2)).sub (hL0.const_mul 5)).congr_of_eventuallyEq heq
  have hbp : HasFDerivAt betaPerp
      ((1 / pPerp U) • projCLM 0 - (U 0 / pPerp U ^ 2) • dotProductCLM (pPerpGrad U)) U := by
    refine (hasFDerivAt_div_real (hasFDerivAt_proj 0 U)
      (hasFDerivAt_pPerp hρ) hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [betaPerp_apply]
  have hba : HasFDerivAt betaPar
      ((1 / U 4) • projCLM 0 - (U 0 / U 4 ^ 2) • projCLM 4) U := by
    refine (hasFDerivAt_div_real (hasFDerivAt_proj 0 U)
      (hasFDerivAt_proj 4 U) h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [betaPar_apply]
  have hvx := hasFDerivAt_vx hρ
  have hvy := hasFDerivAt_vy hρ
  have hvz := hasFDerivAt_vz hρ
  have hvelSq : HasFDerivAt velSq
      ((2 * vx U) • ((1 / U 0) • projCLM 1 - (vx U / U 0) • projCLM 0) +
        (2 * vy U) • ((1 / U 0) • projCLM 2 - (vy U / U 0) • projCLM 0) +
        (2 * vz U) • ((1 / U 0) • projCLM 3 - (vz U / U 0) • projCLM 0)) U := by
    refine (((hvx.pow 2).add (hvy.pow 2)).add (hvz.pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ ?_) |>.congr_fderiv ?_
    · simp [velSq_apply, vx_apply, vy_apply, vz_apply]
    · ext v; simp
  change HasFDerivAt (fun V i ↦ entropyVar V i)
    (ContinuousLinearMap.pi fun i ↦ dotProductCLM (fun j ↦ (dVdW U * dWdU U) i j)) U
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i <;> dsimp only
  · have h := ((hasFDerivAt_const 5 U).sub hs).sub (hbp.mul hvelSq)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨0, by decide⟩ = entropyVar V 0 from rfl, entropyVar_zero]; rfl
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 0
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
        zero_apply, sub_apply, add_apply, smul_apply, projCLM_apply,
        dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul, pPerpGrad_zero, pPerpGrad_one,
        pPerpGrad_two, pPerpGrad_three, pPerpGrad_four, pPerpGrad_five, pPerpGrad_six,
        pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine, betaPerp_apply, velSq_apply,
        vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := ((hbp.mul hvx).const_mul 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨1, by decide⟩ = entropyVar V 1 from rfl, entropyVar_one]
      simp only [Pi.mul_apply]; ring
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 1
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, Fin.val_one, fin10_val_5, sub_apply, add_apply, smul_apply,
        projCLM_apply, dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        betaPerp_apply, velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := ((hbp.mul hvy).const_mul 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨2, by decide⟩ = entropyVar V 2 from rfl, entropyVar_two]
      simp only [Pi.mul_apply]; ring
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 2
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, Fin.val_two, fin10_val_5, sub_apply, add_apply, smul_apply,
        projCLM_apply, dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        betaPerp_apply, velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := ((hbp.mul hvz).const_mul 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨3, by decide⟩ = entropyVar V 3 from rfl, entropyVar_three]
      simp only [Pi.mul_apply]; ring
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 3
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, fin10_val_3, fin10_val_5, sub_apply, add_apply, smul_apply,
        projCLM_apply, dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        betaPerp_apply, velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := hba.neg.add hbp
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨4, by decide⟩ = entropyVar V 4 from rfl, entropyVar_four]
      simp only [Pi.add_apply, Pi.neg_apply]
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 4
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, fin10_val_4, fin10_val_5, neg_apply, sub_apply, add_apply,
        smul_apply, projCLM_apply, dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := hbp.const_mul (-2 : ℝ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨5, by decide⟩ = entropyVar V 5 from rfl, entropyVar_five]
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 5
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, fin10_val_5, sub_apply, smul_apply, projCLM_apply,
        dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := (hbp.mul (hasFDerivAt_proj 6 U)).const_mul 2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨6, by decide⟩ = entropyVar V 6 from rfl, entropyVar_six]
      simp only [Pi.mul_apply]; ring
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 6
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, fin10_val_5, fin10_val_6, sub_apply, add_apply, smul_apply,
        projCLM_apply, dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        betaPerp_apply, velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := (hbp.mul (hasFDerivAt_proj 7 U)).const_mul 2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨7, by decide⟩ = entropyVar V 7 from rfl, entropyVar_seven]
      simp only [Pi.mul_apply]; ring
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 7
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, fin10_val_5, fin10_val_7, sub_apply, add_apply, smul_apply,
        projCLM_apply, dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        betaPerp_apply, velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := (hbp.mul (hasFDerivAt_proj 8 U)).const_mul 2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨8, by decide⟩ = entropyVar V 8 from rfl, entropyVar_eight]
      simp only [Pi.mul_apply]; ring
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 8
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, fin10_val_5, fin10_val_8, sub_apply, add_apply, smul_apply,
        projCLM_apply, dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        betaPerp_apply, velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring
  · have h := (hbp.mul (hasFDerivAt_proj 9 U)).const_mul 2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [show entropyVar V ⟨9, by decide⟩ = entropyVar V 9 from rfl, entropyVar_nine]
      simp only [Pi.mul_apply]; ring
    · ext v
      rw [dotProductCLM_apply]
      change _ = ((dVdW U * dWdU U) *ᵥ v) 9
      rw [← Matrix.mulVec_mulVec, dWdU_mulVec, dVdW_mulVec]
      dsimp only
      simp only [Fin.val_zero, fin10_val_5, fin10_val_9, sub_apply, add_apply, smul_apply,
        projCLM_apply, dotProductCLM_apply, dotProduct, sum_fin10, smul_eq_mul,
        pPerpGrad_zero, pPerpGrad_one, pPerpGrad_two, pPerpGrad_three, pPerpGrad_four,
        pPerpGrad_five, pPerpGrad_six, pPerpGrad_seven, pPerpGrad_eight, pPerpGrad_nine,
        betaPerp_apply, velSq_apply, vx_apply, vy_apply, vz_apply]
      revert hp
      generalize pPerp U = pp
      intro hp
      field_simp [hρ, h4, hp]
      ring

/-- Matrix representation of `fderiv ℝ entropyVar U` as `dVdW U * dWdU U`. -/
theorem fderiv_entropyVar_matrix {U : Fin 10 → ℝ} (hU : IsPositiveState U)
    (v : Fin 10 → ℝ) :
    (fderiv ℝ entropyVar U) v = (dVdW U * dWdU U) *ᵥ v := by
  rw [(hasFDerivAt_entropyVar hU).fderiv]
  ext i
  simp [Matrix.mulVec, dotProductCLM_apply]

end JacobiansAndMetric

end Papers.arxiv_2602_20757
