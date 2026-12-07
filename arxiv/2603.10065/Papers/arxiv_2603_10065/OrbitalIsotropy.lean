module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Moriba Kemessia Jah, "The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets
Popperian Falsification — A Possibilistic Minimax-Entropy Optimality Proof",
arXiv:2603.10065 (v1, 2026), https://arxiv.org/abs/2603.10065v2.
Original paper copyright (c) 2026 Moriba Kemessia Jah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2603_10065.EllipsoidMVEE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbital Mechanics Isotropy Analysis (Proposition 3.10)

This module formalizes Proposition 3.10 of Moriba Kemessia Jah,
*The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets Popperian Falsification*
(`arXiv:2603.10065v2`), under standard Lean axioms:

1. **Frobenius-trace inequality**: `matrixFrobeniusNormSq`,
   `matrixFrobeniusNormSq_eq_norm_sq` (agreement with Mathlib's canonical Frobenius norm),
   `matrixFrobeniusNormSq_eq_trace_mul_transpose`, and
   `trace_mul_core_mul_transpose_le_frobenius_mul_lambdaMax`
   ($\mathrm{tr}(A \Pi_{\mathrm{core}} A^\top) \le \|A\|_F^2 \cdot \Lambda$).
2. **7D orbital measurement model and genuine Fréchet derivative**: `orbitalPosition`,
   `orbitalVelocity`, `orbitalDragCoeff`, `orbitalRange`, `orbitalLOS`, `orbitalRangeRate`,
   `orbitalMeasurement`, `orbitalGradPosRangeRate`, `orbitalMeasurementJacobian`,
   `orbitalWhiteningInv`, and `hasFDerivAt_orbitalRange`, `hasFDerivAt_orbitalRangeRate`,
   `hasFDerivAt_orbitalMeasurement`.
3. **Rank, orthogonality, and radial vs. tangential geometry**:
   `orbitalMeasurementJacobian_row_linearIndependent`, `orbitalMeasurementJacobian_rank`
   (full rank $2$ whenever $\rho > 0$), `orbitalLOS_dot_gradPosRangeRate_eq_zero`,
   `orbitalGradPosRangeRate_eq_zero_iff_parallel`, `orbitalGradPosRangeRate_ne_zero_of_orthogonal`,
   and `orbitalGradPosRangeRate_normSq_eq`.
4. **Whitened Frobenius norm and disproofs of two claims in Proposition 3.10**:
   - `matrixFrobeniusNormSq_whitened_orbitalJacobian` and
     `matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_grad_ne_zero` prove
     $\|L_e^{-1} H\|_F^2 = \sigma_R^{-2} + \sigma_{\dot{R}}^{-2}(1 + \|\nabla_r \dot{\rho}\|_2^2)$
     and refute the claimed upper bound $\sigma_R^{-2} + \sigma_{\dot{R}}^{-2}$.
   - `refute_prop_3_10_diagonal_whitening_isotropy` constructs an explicit 16-point non-tangential
     7D LEO cloud refuting literal eq. (10) under diagonal sensor whitening
     $L_e^{-1} = \mathrm{diag}(\sigma_R^{-1}, \sigma_{\dot{R}}^{-1})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10065

open Matrix

/-! ### 1. Frobenius norm and Rayleigh-quotient trace bound -/

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i, j} A_{i,j}^2$ of a real $m \times n$ matrix. -/
def matrixFrobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

/-- Definitional unfolding of `matrixFrobeniusNormSq`. -/
theorem matrixFrobeniusNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by rfl

/-- Nonnegativity of `matrixFrobeniusNormSq`. -/
theorem matrixFrobeniusNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixFrobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Frobenius norm equals $\mathrm{tr}(A A^\top)$. -/
theorem matrixFrobeniusNormSq_eq_trace_mul_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNormSq A = (A * Aᵀ).trace := by
  rw [matrixFrobeniusNormSq_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- `matrixFrobeniusNormSq` agrees with the square of Mathlib's canonical Frobenius norm
from `Matrix.Norms.Frobenius`. -/
theorem matrixFrobeniusNormSq_eq_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNormSq A = ‖A‖ ^ 2 := by
  rw [matrixFrobeniusNormSq_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (norm_nonneg _) _

/-- Frobenius-trace bound: for any $A \in \mathbb{R}^{m \times n}$ and
$\Pi_{\mathrm{core}} \in \mathbb{R}^{n \times n}$ with Rayleigh-quotient upper bound
$\lambda_{\max}(\Pi_{\mathrm{core}}) \le \Lambda$,
$\mathrm{tr}(A \Pi_{\mathrm{core}} A^\top) \le \|A\|_F^2 \cdot \Lambda$. -/
theorem trace_mul_core_mul_transpose_le_frobenius_mul_lambdaMax {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (P_core : Matrix (Fin n) (Fin n) ℝ) {Λ : ℝ}
    (hΛ : ∀ v : Fin n → ℝ, v ⬝ᵥ (P_core *ᵥ v) ≤ Λ * (v ⬝ᵥ v)) :
    (A * P_core * Aᵀ).trace ≤ matrixFrobeniusNormSq A * Λ := by
  rw [matrixFrobeniusNormSq_def, Finset.sum_mul, Matrix.trace]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let row_i : Fin n → ℝ := fun j ↦ A i j
  have hdiag : (A * P_core * Aᵀ).diag i = row_i ⬝ᵥ (P_core *ᵥ row_i) := by
    change (∑ j : Fin n, (∑ k : Fin n, A i k * P_core k j) * A i j) =
      ∑ k : Fin n, A i k * ∑ j : Fin n, P_core k j * A i j
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrow : row_i ⬝ᵥ row_i = ∑ j : Fin n, (A i j) ^ 2 := by simp only [row_i, dotProduct, sq]
  rw [hdiag, mul_comm (∑ j : Fin n, (A i j) ^ 2) Λ, ← hrow]
  exact hΛ row_i

/-! ### 2. 7D Cartesian orbital measurement model and analytical Jacobian -/

/-- Position vector $r = (x_0, x_1, x_2) \in \mathbb{R}^3$ of a 7D orbital state. -/
def orbitalPosition (x : Fin 7 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ x ⟨i.val, by omega⟩

/-- Definitional unfolding of `orbitalPosition`. -/
theorem orbitalPosition_def (x : Fin 7 → ℝ) :
    orbitalPosition x = fun i ↦ x ⟨i.val, by omega⟩ := by rfl

/-- Coordinate evaluation of `orbitalPosition`. -/
@[simp]
theorem orbitalPosition_apply (x : Fin 7 → ℝ) (i : Fin 3) :
    orbitalPosition x i = x ⟨i.val, by omega⟩ := by rfl

/-- Velocity vector $\dot{r} = (x_3, x_4, x_5) \in \mathbb{R}^3$ of a 7D orbital state. -/
def orbitalVelocity (x : Fin 7 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ x ⟨i.val + 3, by omega⟩

/-- Definitional unfolding of `orbitalVelocity`. -/
theorem orbitalVelocity_def (x : Fin 7 → ℝ) :
    orbitalVelocity x = fun i ↦ x ⟨i.val + 3, by omega⟩ := by rfl

/-- Coordinate evaluation of `orbitalVelocity`. -/
@[simp]
theorem orbitalVelocity_apply (x : Fin 7 → ℝ) (i : Fin 3) :
    orbitalVelocity x i = x ⟨i.val + 3, by omega⟩ := by rfl

/-- Drag coefficient $C_d = x_6 \in \mathbb{R}$ of a 7D orbital state. -/
def orbitalDragCoeff (x : Fin 7 → ℝ) : ℝ :=
  x ⟨6, by omega⟩

/-- Definitional unfolding of `orbitalDragCoeff`. -/
theorem orbitalDragCoeff_def (x : Fin 7 → ℝ) :
    orbitalDragCoeff x = x ⟨6, by omega⟩ := by rfl

/-- Range measurement $\rho(x) = \|r - r_s\|_2$ from a ground station at $r_s \in \mathbb{R}^3$. -/
def orbitalRange (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) : ℝ :=
  Real.sqrt ((orbitalPosition x - r_s) ⬝ᵥ (orbitalPosition x - r_s))

/-- Definitional unfolding of `orbitalRange`. -/
theorem orbitalRange_def (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    orbitalRange r_s x =
      Real.sqrt ((orbitalPosition x - r_s) ⬝ᵥ (orbitalPosition x - r_s)) := by rfl

/-- Nonnegativity of `orbitalRange`. -/
theorem orbitalRange_nonneg (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    0 ≤ orbitalRange r_s x :=
  Real.sqrt_nonneg _

/-- Squared range $\rho(x)^2 = (r - r_s) \cdot (r - r_s)$. -/
theorem orbitalRange_sq (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    (orbitalRange r_s x) ^ 2 = (orbitalPosition x - r_s) ⬝ᵥ (orbitalPosition x - r_s) := by
  rw [orbitalRange_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Unit line-of-sight vector $\hat{u}(x) = (r - r_s) / \rho(x) \in \mathbb{R}^3$. -/
def orbitalLOS (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) : Fin 3 → ℝ :=
  (orbitalRange r_s x)⁻¹ • (orbitalPosition x - r_s)

/-- Definitional unfolding of `orbitalLOS`. -/
theorem orbitalLOS_def (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    orbitalLOS r_s x = (orbitalRange r_s x)⁻¹ • (orbitalPosition x - r_s) := by rfl

/-- Whenever $\rho(x) > 0$, the line-of-sight vector $\hat{u}(x)$ has unit Euclidean norm. -/
theorem orbitalLOS_dot_self_eq_one {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    orbitalLOS r_s x ⬝ᵥ orbitalLOS r_s x = 1 := by
  rw [orbitalLOS_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← orbitalRange_sq]
  field_simp [hρ.ne']

/-- Whenever $\rho(x) > 0$, the line-of-sight vector $\hat{u}(x)$ is nonzero. -/
theorem orbitalLOS_ne_zero {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    orbitalLOS r_s x ≠ 0 := by
  intro h0
  have h1 := orbitalLOS_dot_self_eq_one hρ
  rw [h0, zero_dotProduct] at h1
  norm_num at h1

/-- Range-rate measurement $\dot{\rho}(x) = (r - r_s) \cdot \dot{r} / \rho(x)$. -/
def orbitalRangeRate (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) : ℝ :=
  ((orbitalPosition x - r_s) ⬝ᵥ orbitalVelocity x) / orbitalRange r_s x

/-- Definitional unfolding of `orbitalRangeRate`. -/
theorem orbitalRangeRate_def (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    orbitalRangeRate r_s x =
      ((orbitalPosition x - r_s) ⬝ᵥ orbitalVelocity x) / orbitalRange r_s x := by rfl

/-- The range-rate equals $\hat{u}(x) \cdot \dot{r}$. -/
theorem orbitalRangeRate_eq_los_dot_vel (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    orbitalRangeRate r_s x = orbitalLOS r_s x ⬝ᵥ orbitalVelocity x := by
  rw [orbitalRangeRate_def, orbitalLOS_def, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]

/-- Combined 2D orbital measurement $h(x) = (\rho(x), \dot{\rho}(x)) \in \mathbb{R}^2$. -/
def orbitalMeasurement (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) : Fin 2 → ℝ :=
  ![orbitalRange r_s x, orbitalRangeRate r_s x]

/-- Definitional unfolding of `orbitalMeasurement`. -/
theorem orbitalMeasurement_def (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    orbitalMeasurement r_s x = ![orbitalRange r_s x, orbitalRangeRate r_s x] := by rfl

/-- First coordinate of `orbitalMeasurement` is `orbitalRange`. -/
@[simp]
theorem orbitalMeasurement_zero (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    orbitalMeasurement r_s x 0 = orbitalRange r_s x := by rfl

/-- Second coordinate of `orbitalMeasurement` is `orbitalRangeRate`. -/
@[simp]
theorem orbitalMeasurement_one (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    orbitalMeasurement r_s x 1 = orbitalRangeRate r_s x := by rfl

/-- Position gradient of range-rate:
$\nabla_r \dot{\rho}(x) = \rho(x)^{-1} (\dot{r} - (\hat{u}(x) \cdot \dot{r}) \hat{u}(x))$. -/
def orbitalGradPosRangeRate (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) : Fin 3 → ℝ :=
  (orbitalRange r_s x)⁻¹ • (orbitalVelocity x - orbitalRangeRate r_s x • orbitalLOS r_s x)

/-- Definitional unfolding of `orbitalGradPosRangeRate`. -/
theorem orbitalGradPosRangeRate_def (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    orbitalGradPosRangeRate r_s x =
      (orbitalRange r_s x)⁻¹ •
        (orbitalVelocity x - orbitalRangeRate r_s x • orbitalLOS r_s x) := by rfl

/-- Analytical $2 \times 7$ range / range-rate measurement Jacobian
$H = \partial(\rho, \dot{\rho}) / \partial x$. -/
def orbitalMeasurementJacobian (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    Matrix (Fin 2) (Fin 7) ℝ :=
  fun i j ↦
    if i = 0 then
      if h : j.val < 3 then orbitalLOS r_s x ⟨j.val, h⟩ else 0
    else
      if h1 : j.val < 3 then orbitalGradPosRangeRate r_s x ⟨j.val, h1⟩
      else if h2 : j.val < 6 then orbitalLOS r_s x ⟨j.val - 3, by omega⟩
      else 0

private theorem orbitalMeasurementJacobian_zero_pos (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ)
    (k : Fin 3) :
    orbitalMeasurementJacobian r_s x 0 ⟨k.val, by omega⟩ = orbitalLOS r_s x k := by
  simp [orbitalMeasurementJacobian, k.isLt]

private theorem orbitalMeasurementJacobian_zero_vel (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ)
    (k : Fin 3) :
    orbitalMeasurementJacobian r_s x 0 ⟨k.val + 3, by omega⟩ = 0 := by
  have hk : ¬ (k.val + 3 < 3) := by omega
  simp [orbitalMeasurementJacobian, hk]

private theorem orbitalMeasurementJacobian_one_vel (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ)
    (k : Fin 3) :
    orbitalMeasurementJacobian r_s x 1 ⟨k.val + 3, by omega⟩ = orbitalLOS r_s x k := by
  have hk1 : ¬ (k.val + 3 < 3) := by omega
  have hk2 : k.val + 3 < 6 := by omega
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [orbitalMeasurementJacobian, h10, ↓reduceIte, hk1, hk2, ↓reduceDIte]
  congr 1

/-- First row action of `orbitalMeasurementJacobian`: $(H v)_0 = \hat{u}(x) \cdot v_r$. -/
theorem orbitalMeasurementJacobian_mulVec_zero (r_s : Fin 3 → ℝ) (x v : Fin 7 → ℝ) :
    (orbitalMeasurementJacobian r_s x *ᵥ v) 0 =
      orbitalLOS r_s x ⬝ᵥ orbitalPosition v := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Fin.sum_univ_three,
    orbitalMeasurementJacobian, orbitalPosition_apply, Fin.isValue]
  dsimp
  ring

/-- Second row action of `orbitalMeasurementJacobian`:
$(H v)_1 = \nabla_r \dot{\rho}(x) \cdot v_r + \hat{u}(x) \cdot v_{\dot{r}}$. -/
theorem orbitalMeasurementJacobian_mulVec_one (r_s : Fin 3 → ℝ) (x v : Fin 7 → ℝ) :
    (orbitalMeasurementJacobian r_s x *ᵥ v) 1 =
      orbitalGradPosRangeRate r_s x ⬝ᵥ orbitalPosition v +
        orbitalLOS r_s x ⬝ᵥ orbitalVelocity v := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Fin.sum_univ_three,
    orbitalMeasurementJacobian, orbitalPosition_apply, orbitalVelocity_apply, Fin.isValue]
  dsimp
  ring

/-- Diagonal sensor-noise whitening matrix
$L_e^{-1} = \mathrm{diag}(\sigma_R^{-1}, \sigma_{\dot{R}}^{-1})$. -/
def orbitalWhiteningInv (σ_R σ_Rdot : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then σ_R⁻¹ else σ_Rdot⁻¹

/-- Definitional unfolding of `orbitalWhiteningInv`. -/
theorem orbitalWhiteningInv_def (σ_R σ_Rdot : ℝ) :
    orbitalWhiteningInv σ_R σ_Rdot =
      Matrix.diagonal fun i ↦ if i = 0 then σ_R⁻¹ else σ_Rdot⁻¹ := by rfl

/-! ### 3. Genuine Fréchet differentiability of the orbital measurement map -/

private theorem hasFDerivAt_orbitalRangeSq (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    HasFDerivAt (fun y : Fin 7 → ℝ ↦ (orbitalPosition y - r_s) ⬝ᵥ (orbitalPosition y - r_s))
      (∑ i : Fin 3,
        (2 * (orbitalPosition x i - r_s i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val, by omega⟩) x := by
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (fun y : Fin 7 → ℝ ↦ (orbitalPosition y i - r_s i) *
          (orbitalPosition y i - r_s i))
        ((2 * (orbitalPosition x i - r_s i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val, by omega⟩) x := by
    intro i
    have hp : HasFDerivAt (fun y : Fin 7 → ℝ ↦ orbitalPosition y i - r_s i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val, by omega⟩) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ)
        ⟨i.val, by omega⟩).hasFDerivAt.sub_const (r_s i)
    convert hp.fun_mul hp using 1
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  simpa [dotProduct, Pi.sub_apply] using
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i

/-- Genuine Fréchet derivative of `orbitalRange`: whenever $\rho(x) > 0$, the Fréchet derivative of
$\rho$ at $x$ is row $0$ of `orbitalMeasurementJacobian r_s x`. -/
theorem hasFDerivAt_orbitalRange {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    HasFDerivAt (orbitalRange r_s)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (Matrix.toLin' (orbitalMeasurementJacobian r_s x)).toContinuousLinearMap) x := by
  have hsq_pos : 0 < (orbitalPosition x - r_s) ⬝ᵥ (orbitalPosition x - r_s) := by
    rw [← orbitalRange_sq]
    exact sq_pos_of_pos hρ
  have hcomp := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt x
    (hasFDerivAt_orbitalRangeSq r_s x)
  have hfun : (Real.sqrt ∘ fun y : Fin 7 → ℝ ↦
      (orbitalPosition y - r_s) ⬝ᵥ (orbitalPosition y - r_s)) = orbitalRange r_s := by
    funext y; rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    orbitalMeasurementJacobian_mulVec_zero, FunLike.coe_smul, FunLike.coe_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [orbitalLOS_def, smul_dotProduct, smul_eq_mul, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hρeq : Real.sqrt ((orbitalPosition x - r_s) ⬝ᵥ (orbitalPosition x - r_s)) =
      orbitalRange r_s x := by rfl
  simp only [hρeq, Pi.sub_apply, orbitalPosition_apply]
  field_simp [hρ.ne']

private theorem hasFDerivAt_orbitalNum (r_s : Fin 3 → ℝ) (x : Fin 7 → ℝ) :
    HasFDerivAt (fun y : Fin 7 → ℝ ↦ (orbitalPosition y - r_s) ⬝ᵥ orbitalVelocity y)
      (∑ i : Fin 3,
        ((orbitalPosition x i - r_s i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val + 3, by omega⟩ +
          orbitalVelocity x i •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val, by omega⟩)) x := by
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (fun y : Fin 7 → ℝ ↦ (orbitalPosition y i - r_s i) * orbitalVelocity y i)
        ((orbitalPosition x i - r_s i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val + 3, by omega⟩ +
          orbitalVelocity x i •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val, by omega⟩) x := by
    intro i
    have hp : HasFDerivAt (fun y : Fin 7 → ℝ ↦ orbitalPosition y i - r_s i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val, by omega⟩) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ)
        ⟨i.val, by omega⟩).hasFDerivAt.sub_const (r_s i)
    have hv : HasFDerivAt (fun y : Fin 7 → ℝ ↦ orbitalVelocity y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) ⟨i.val + 3, by omega⟩) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ)
        ⟨i.val + 3, by omega⟩).hasFDerivAt
    exact hp.fun_mul hv
  simpa [dotProduct, Pi.sub_apply] using
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i

/-- Genuine Fréchet derivative of `orbitalRangeRate`: whenever $\rho(x) > 0$, the Fréchet
derivative of $\dot{\rho}$ at $x$ is row $1$ of `orbitalMeasurementJacobian r_s x`. -/
theorem hasFDerivAt_orbitalRangeRate {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    HasFDerivAt (orbitalRangeRate r_s)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (Matrix.toLin' (orbitalMeasurementJacobian r_s x)).toContinuousLinearMap) x := by
  have hnum := hasFDerivAt_orbitalNum r_s x
  have hden := hasFDerivAt_orbitalRange hρ
  have hinv := (hasDerivAt_inv hρ.ne').comp_hasFDerivAt x hden
  have hmul := hnum.fun_mul hinv
  have hfun : (fun y : Fin 7 → ℝ ↦
      ((orbitalPosition y - r_s) ⬝ᵥ orbitalVelocity y) *
        ((fun t : ℝ ↦ t⁻¹) ∘ orbitalRange r_s) y) = orbitalRangeRate r_s := by
    funext y
    simp only [Function.comp_apply, orbitalRangeRate_def, div_eq_mul_inv]
  rw [hfun] at hmul
  convert hmul using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    orbitalMeasurementJacobian_mulVec_one, orbitalMeasurementJacobian_mulVec_zero,
    FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Function.comp_apply]
  have h1 : (∑ i : Fin 3,
      ((orbitalPosition x i - r_s i) * v ⟨i.val + 3, by omega⟩ +
        orbitalVelocity x i * v ⟨i.val, by omega⟩)) =
      (orbitalPosition x - r_s) ⬝ᵥ orbitalVelocity v +
        orbitalVelocity x ⬝ᵥ orbitalPosition v := by
    rw [Finset.sum_add_distrib]
    simp only [dotProduct, Pi.sub_apply, orbitalPosition_apply, orbitalVelocity_apply]
  rw [h1, orbitalGradPosRangeRate_def, smul_dotProduct, sub_dotProduct, smul_dotProduct,
    orbitalLOS_def, smul_dotProduct, smul_dotProduct, orbitalRangeRate_def]
  simp only [smul_eq_mul]
  have hρne : orbitalRange r_s x ≠ 0 := hρ.ne'
  field_simp [hρne]
  ring

/-- Genuine Fréchet derivative of the 2D orbital measurement map `orbitalMeasurement`: whenever
$\rho(x) > 0$, `orbitalMeasurement r_s` has Fréchet derivative at $x$ given by
`orbitalMeasurementJacobian r_s x`. -/
theorem hasFDerivAt_orbitalMeasurement {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    HasFDerivAt (orbitalMeasurement r_s)
      (Matrix.toLin' (orbitalMeasurementJacobian r_s x)).toContinuousLinearMap x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · exact hasFDerivAt_orbitalRange hρ
  · exact hasFDerivAt_orbitalRangeRate hρ

/-! ### 4. Full rank 2, orthogonality, and radial vs. tangential geometry -/

/-- Whenever $\rho(x) > 0$, the two rows of `orbitalMeasurementJacobian r_s x` are linearly
independent over $\mathbb{R}$. -/
theorem orbitalMeasurementJacobian_row_linearIndependent {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ orbitalMeasurementJacobian r_s x i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hlos := orbitalLOS_dot_self_eq_one hρ
  have hsum_vel : c 1 * (orbitalLOS r_s x ⬝ᵥ orbitalLOS r_s x) = 0 := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hjk := congr_fun hc ⟨k.val + 3, by omega⟩
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Fin.isValue, orbitalMeasurementJacobian_zero_vel,
      orbitalMeasurementJacobian_one_vel, mul_zero, zero_add] at hjk
    calc c 1 * (orbitalLOS r_s x k * orbitalLOS r_s x k)
        = (c 1 * orbitalLOS r_s x k) * orbitalLOS r_s x k := by ring
      _ = 0 * orbitalLOS r_s x k := by rw [hjk]
      _ = 0 := zero_mul _
  rw [hlos, mul_one] at hsum_vel
  have hsum_pos : c 0 * (orbitalLOS r_s x ⬝ᵥ orbitalLOS r_s x) = 0 := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hjk := congr_fun hc ⟨k.val, by omega⟩
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Fin.isValue, hsum_vel, zero_mul, add_zero,
      orbitalMeasurementJacobian_zero_pos] at hjk
    calc c 0 * (orbitalLOS r_s x k * orbitalLOS r_s x k)
        = (c 0 * orbitalLOS r_s x k) * orbitalLOS r_s x k := by ring
      _ = 0 * orbitalLOS r_s x k := by rw [hjk]
      _ = 0 := zero_mul _
  rw [hlos, mul_one] at hsum_pos
  intro i
  fin_cases i
  · exact hsum_pos
  · exact hsum_vel

/-- Whenever $\rho(x) > 0$, `orbitalMeasurementJacobian r_s x` has full rank $2$. -/
theorem orbitalMeasurementJacobian_rank {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    Matrix.rank (orbitalMeasurementJacobian r_s x) = 2 := by
  have hsurj : Function.Surjective (orbitalMeasurementJacobian r_s x).mulVecLin := by
    intro y
    let dr : Fin 3 → ℝ := y 0 • orbitalLOS r_s x
    let dv : Fin 3 → ℝ :=
      (y 1 - orbitalGradPosRangeRate r_s x ⬝ᵥ dr) • orbitalLOS r_s x
    let v : Fin 7 → ℝ := fun j ↦
      if h1 : j.val < 3 then dr ⟨j.val, h1⟩
      else if h2 : j.val < 6 then dv ⟨j.val - 3, by omega⟩
      else 0
    refine ⟨v, ?_⟩
    have hv_pos : orbitalPosition v = dr := by
      ext k; simp [v, orbitalPosition_apply, k.isLt]
    have hv_vel : orbitalVelocity v = dv := by
      ext k
      have hk1 : ¬ (k.val + 3 < 3) := by omega
      have hk2 : k.val + 3 < 6 := by omega
      simp only [orbitalVelocity_apply, v, hk1, hk2, ↓reduceDIte]
      congr 1
    have hlos := orbitalLOS_dot_self_eq_one hρ
    ext i
    fin_cases i
    · change (orbitalMeasurementJacobian r_s x *ᵥ v) 0 = y 0
      rw [orbitalMeasurementJacobian_mulVec_zero, hv_pos, dotProduct_smul, hlos,
        smul_eq_mul, mul_one]
    · change (orbitalMeasurementJacobian r_s x *ᵥ v) 1 = y 1
      rw [orbitalMeasurementJacobian_mulVec_one, hv_vel, dotProduct_smul, hlos,
        smul_eq_mul, mul_one, hv_pos, add_sub_cancel]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

/-- Exact orthogonality of $\nabla_r \rho = \hat{u}$ and $\nabla_r \dot{\rho}$:
whenever $\rho(x) > 0$, $\hat{u}(x) \cdot \nabla_r \dot{\rho}(x) = 0$. -/
theorem orbitalLOS_dot_gradPosRangeRate_eq_zero {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    orbitalLOS r_s x ⬝ᵥ orbitalGradPosRangeRate r_s x = 0 := by
  rw [orbitalGradPosRangeRate_def, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    orbitalLOS_dot_self_eq_one hρ, smul_eq_mul, smul_eq_mul, mul_one,
    ← orbitalRangeRate_eq_los_dot_vel, sub_self, mul_zero]

/-- Under purely radial viewing ($\dot{r} = c \hat{u}$), $\nabla_r \dot{\rho}(x) = 0$. -/
theorem orbitalGradPosRangeRate_eq_zero_of_parallel {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) {c : ℝ} (hpar : orbitalVelocity x = c • orbitalLOS r_s x) :
    orbitalGradPosRangeRate r_s x = 0 := by
  rw [orbitalGradPosRangeRate_def, orbitalRangeRate_eq_los_dot_vel, hpar,
    dotProduct_smul, orbitalLOS_dot_self_eq_one hρ, smul_eq_mul, mul_one, sub_self, smul_zero]

/-- Whenever $\rho(x) > 0$, $\nabla_r \dot{\rho}(x) = 0$ if and only if $\dot{r}$ is parallel to
$\hat{u}(x)$ (purely radial viewing). -/
theorem orbitalGradPosRangeRate_eq_zero_iff_parallel {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    orbitalGradPosRangeRate r_s x = 0 ↔
      ∃ c : ℝ, orbitalVelocity x = c • orbitalLOS r_s x := by
  constructor
  · intro h0
    rw [orbitalGradPosRangeRate_def, smul_eq_zero] at h0
    exact ⟨orbitalRangeRate r_s x, sub_eq_zero.mp (h0.resolve_left (inv_ne_zero hρ.ne'))⟩
  · rintro ⟨c, hc⟩
    exact orbitalGradPosRangeRate_eq_zero_of_parallel hρ hc

/-- Under tangential viewing ($\hat{u} \cdot \dot{r} = 0$, $\dot{r} \ne 0$),
$\nabla_r \dot{\rho}(x) = \rho(x)^{-1} \dot{r} \ne 0$. -/
theorem orbitalGradPosRangeRate_ne_zero_of_orthogonal {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x)
    (horth : orbitalLOS r_s x ⬝ᵥ orbitalVelocity x = 0)
    (hvel : orbitalVelocity x ≠ 0) :
    orbitalGradPosRangeRate r_s x = (orbitalRange r_s x)⁻¹ • orbitalVelocity x ∧
      orbitalGradPosRangeRate r_s x ≠ 0 := by
  have heq : orbitalGradPosRangeRate r_s x = (orbitalRange r_s x)⁻¹ • orbitalVelocity x := by
    rw [orbitalGradPosRangeRate_def, orbitalRangeRate_eq_los_dot_vel, horth, zero_smul, sub_zero]
  exact ⟨heq, by rw [heq]; exact smul_ne_zero (inv_ne_zero hρ.ne') hvel⟩

/-- Exact squared norm of $\nabla_r \dot{\rho}$: whenever $\rho(x) > 0$,
$\|\nabla_r \dot{\rho}\|_2^2 = \rho^{-2} (\|\dot{r}\|_2^2 - (\hat{u} \cdot \dot{r})^2)$,
which is maximized under tangential viewing ($\hat{u} \cdot \dot{r} = 0$). -/
theorem orbitalGradPosRangeRate_normSq_eq {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (hρ : 0 < orbitalRange r_s x) :
    orbitalGradPosRangeRate r_s x ⬝ᵥ orbitalGradPosRangeRate r_s x =
      (orbitalRange r_s x)⁻¹ ^ 2 *
        (orbitalVelocity x ⬝ᵥ orbitalVelocity x -
          (orbitalLOS r_s x ⬝ᵥ orbitalVelocity x) ^ 2) := by
  rw [orbitalGradPosRangeRate_def, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_dotProduct, orbitalLOS_dot_self_eq_one hρ, orbitalRangeRate_eq_los_dot_vel,
    dotProduct_comm (orbitalVelocity x) (orbitalLOS r_s x)]
  simp only [smul_eq_mul]
  ring

/-! ### 5. Exact whitened Frobenius norm and refutation of the upper bound -/

/-- Exact squared Frobenius norm of the whitened orbital measurement Jacobian $L_e^{-1} H$:
$\|L_e^{-1} H\|_F^2 = \sigma_R^{-2} + \sigma_{\dot{R}}^{-2}(1 + \|\nabla_r \dot{\rho}\|_2^2)$. -/
theorem matrixFrobeniusNormSq_whitened_orbitalJacobian
    {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ} (hρ : 0 < orbitalRange r_s x)
    (σ_R σ_Rdot : ℝ) :
    matrixFrobeniusNormSq
        (orbitalWhiteningInv σ_R σ_Rdot * orbitalMeasurementJacobian r_s x) =
      σ_R⁻¹ ^ 2 +
        σ_Rdot⁻¹ ^ 2 *
          (1 + orbitalGradPosRangeRate r_s x ⬝ᵥ orbitalGradPosRangeRate r_s x) := by
  have hlos :
      (orbitalLOS r_s x 0) ^ 2 + (orbitalLOS r_s x 1) ^ 2 + (orbitalLOS r_s x 2) ^ 2 = 1 := by
    have h1 := orbitalLOS_dot_self_eq_one hρ
    simp only [dotProduct, Fin.sum_univ_three] at h1
    linarith
  have hgrad :
      orbitalGradPosRangeRate r_s x ⬝ᵥ orbitalGradPosRangeRate r_s x =
        (orbitalGradPosRangeRate r_s x 0) ^ 2 + (orbitalGradPosRangeRate r_s x 1) ^ 2 +
          (orbitalGradPosRangeRate r_s x 2) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  rw [matrixFrobeniusNormSq_def, Fin.sum_univ_two, hgrad]
  simp only [Fin.sum_univ_seven, orbitalWhiteningInv_def, Matrix.diagonal_mul,
    orbitalMeasurementJacobian, Fin.isValue]
  dsimp
  linear_combination (σ_R⁻¹ ^ 2 + σ_Rdot⁻¹ ^ 2) * hlos

/-- When $\nabla_r \dot{\rho} = 0$, $\|L_e^{-1} H\|_F^2 = \sigma_R^{-2} + \sigma_{\dot{R}}^{-2}$. -/
theorem matrixFrobeniusNormSq_whitened_orbitalJacobian_of_grad_zero
    {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ} (hρ : 0 < orbitalRange r_s x)
    (hgrad0 : orbitalGradPosRangeRate r_s x = 0) (σ_R σ_Rdot : ℝ) :
    matrixFrobeniusNormSq
        (orbitalWhiteningInv σ_R σ_Rdot * orbitalMeasurementJacobian r_s x) =
      σ_R⁻¹ ^ 2 + σ_Rdot⁻¹ ^ 2 := by
  rw [matrixFrobeniusNormSq_whitened_orbitalJacobian hρ, hgrad0, dotProduct_zero,
    add_zero, mul_one]

/-- Disproof of the upper bound $\|L_e^{-1} H\|_F^2 \le \sigma_R^{-2} + \sigma_{\dot{R}}^{-2}$:
whenever $\rho(x) > 0$, $\sigma_{\dot{R}} \ne 0$, and $\nabla_r \dot{\rho}(x) \ne 0$, the squared
whitened Frobenius norm strictly exceeds $\sigma_R^{-2} + \sigma_{\dot{R}}^{-2}$. -/
theorem matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_grad_ne_zero
    {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ} (hρ : 0 < orbitalRange r_s x)
    {σ_R σ_Rdot : ℝ} (hσ : σ_Rdot ≠ 0)
    (hgrad : orbitalGradPosRangeRate r_s x ≠ 0) :
    σ_R⁻¹ ^ 2 + σ_Rdot⁻¹ ^ 2 <
      matrixFrobeniusNormSq
        (orbitalWhiteningInv σ_R σ_Rdot * orbitalMeasurementJacobian r_s x) := by
  rw [matrixFrobeniusNormSq_whitened_orbitalJacobian hρ]
  have hdot_pos : 0 < orbitalGradPosRangeRate r_s x ⬝ᵥ orbitalGradPosRangeRate r_s x := by
    have hnn : 0 ≤ orbitalGradPosRangeRate r_s x ⬝ᵥ orbitalGradPosRangeRate r_s x :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    refine lt_of_le_of_ne hnn fun heq ↦ hgrad ?_
    ext i
    have hsum : ∑ j : Fin 3, (orbitalGradPosRangeRate r_s x j) ^ 2 = 0 := by
      simpa [dotProduct, sq] using heq.symm
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i
      (Finset.mem_univ i))
  have hσ_pos : 0 < σ_Rdot⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hσ)
  nlinarith

/-- Under tangential viewing ($\hat{u} \cdot \dot{r} = 0$, $\dot{r} \ne 0$) with $\rho(x) > 0$
and $\sigma_{\dot{R}} \ne 0$, the whitened Frobenius norm strictly exceeds
$\sigma_R^{-2} + \sigma_{\dot{R}}^{-2}$. -/
theorem matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_orthogonal
    {r_s : Fin 3 → ℝ} {x : Fin 7 → ℝ} (hρ : 0 < orbitalRange r_s x)
    {σ_R σ_Rdot : ℝ} (hσ : σ_Rdot ≠ 0)
    (horth : orbitalLOS r_s x ⬝ᵥ orbitalVelocity x = 0)
    (hvel : orbitalVelocity x ≠ 0) :
    σ_R⁻¹ ^ 2 + σ_Rdot⁻¹ ^ 2 <
      matrixFrobeniusNormSq
        (orbitalWhiteningInv σ_R σ_Rdot * orbitalMeasurementJacobian r_s x) :=
  matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_grad_ne_zero hρ hσ
    (orbitalGradPosRangeRate_ne_zero_of_orthogonal hρ horth hvel).2

/-! ### 6. Empirical variance and disproof of eq. (10) under diagonal sensor whitening -/

/-- Uniform finite empirical mean $\frac{1}{M} \sum_{i=1}^M f(i)$ on `Fin M`. -/
def empiricalMean {M : ℕ} (f : Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, f i) / (M : ℝ)

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def {M : ℕ} (f : Fin M → ℝ) :
    empiricalMean f = (∑ i : Fin M, f i) / (M : ℝ) := by rfl

/-- Uniform finite empirical variance
$\mathrm{Var}_{i \sim U(\mathrm{Fin}\, M)}[f(i)] = \frac{1}{M} \sum_{i=1}^M (f(i) - \bar{f})^2$. -/
def empiricalVar {M : ℕ} (f : Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, (f i - empiricalMean f) ^ 2) / (M : ℝ)

/-- Definitional unfolding of `empiricalVar`. -/
theorem empiricalVar_def {M : ℕ} (f : Fin M → ℝ) :
    empiricalVar f = (∑ i : Fin M, (f i - empiricalMean f) ^ 2) / (M : ℝ) := by rfl

/-- Nonnegativity of `empiricalVar`. -/
theorem empiricalVar_nonneg {M : ℕ} (f : Fin M → ℝ) :
    0 ≤ empiricalVar f :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M)

/-- Two-point lower bound for finite uniform empirical variance: for distinct $i \ne j$ in
`Fin M` ($M > 0$), $(f(i) - f(j))^2 / (2 M) \le \mathrm{Var}(f)$. -/
theorem empiricalVar_ge_pair_sq_div {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ)
    {i j : Fin M} (hij : i ≠ j) :
    (f i - f j) ^ 2 / (2 * (M : ℝ)) ≤ empiricalVar f := by
  rw [empiricalVar_def]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpair : (f i - f j) ^ 2 ≤
      2 * ((f i - empiricalMean f) ^ 2 + (f j - empiricalMean f) ^ 2) := by
    nlinarith [sq_nonneg ((f i - empiricalMean f) + (f j - empiricalMean f))]
  have hsum : (f i - empiricalMean f) ^ 2 + (f j - empiricalMean f) ^ 2 ≤
      ∑ k : Fin M, (f k - empiricalMean f) ^ 2 := by
    have hpair_sum : (f i - empiricalMean f) ^ 2 + (f j - empiricalMean f) ^ 2 =
        ∑ k ∈ ({i, j} : Finset (Fin M)), (f k - empiricalMean f) ^ 2 := by
      rw [Finset.sum_pair hij]
    rw [hpair_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [div_le_div_iff₀ (by positivity) hMpos]
  nlinarith

private theorem empiricalVar_le_one_of_mem_Icc {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ)
    (hf : ∀ i : Fin M, 0 ≤ f i ∧ f i ≤ 1) :
    empiricalVar f ≤ 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmean0 : 0 ≤ empiricalMean f :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ (hf i).1) hMpos.le
  have hmean1 : empiricalMean f ≤ 1 := by
    rw [empiricalMean_def, div_le_one hMpos]
    exact (Finset.sum_le_sum fun i _ ↦ (hf i).2).trans (by simp)
  rw [empiricalVar_def, div_le_one hMpos]
  calc ∑ i : Fin M, (f i - empiricalMean f) ^ 2
      ≤ ∑ _i : Fin M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlo : 0 ≤ 1 + (f i - empiricalMean f) := by linarith [(hf i).1]
        have hhi : 0 ≤ 1 - (f i - empiricalMean f) := by linarith [(hf i).2]
        nlinarith [mul_nonneg hlo hhi]
    _ = (M : ℝ) := by simp

private def leoCentroid : Fin 7 → ℝ :=
  fun j ↦
    if j.val = 0 then 7000
    else if j.val = 3 ∨ j.val = 4 then 5
    else if j.val = 6 then 2
    else 0

private def leoCloudOffset (i : Fin 16) : Fin 7 → ℝ :=
  if i.val < 14 then
    let s : ℝ := if i.val % 2 = 0 then 10 else -10
    fun j ↦ if j.val = i.val / 2 then s else 0
  else
    let s : ℝ := if i.val = 14 then 1 else -1
    fun j ↦ if j.val = 6 then s else 0

private def leoCloud (i : Fin 16) : Fin 7 → ℝ :=
  leoCentroid + leoCloudOffset i

private theorem leoCloud_injective : Function.Injective leoCloud := by
  intro i j hij
  have hdiff : leoCloudOffset i = leoCloudOffset j := by
    funext k
    have hk := congr_fun hij k
    simp only [leoCloud, Pi.add_apply] at hk
    linarith
  by_cases hi : i.val < 14 <;> by_cases hj : j.val < 14
  · have hval := congr_fun hdiff ⟨i.val / 2, by omega⟩
    simp only [leoCloudOffset, hi, hj, ↓reduceIte] at hval
    by_cases hdiv : i.val / 2 = j.val / 2
    · simp only [hdiv, ↓reduceIte] at hval
      by_cases hpi : i.val % 2 = 0 <;> by_cases hpj : j.val % 2 = 0
      · ext; omega
      · simp only [hpi, hpj, ↓reduceIte] at hval; norm_num at hval
      · simp only [hpi, hpj, ↓reduceIte] at hval; norm_num at hval
      · ext; omega
    · simp only [hdiv, ↓reduceIte] at hval
      by_cases hpi : i.val % 2 = 0 <;> simp [hpi] at hval
  · have hval := congr_fun hdiff ⟨i.val / 2, by omega⟩
    simp only [leoCloudOffset, hi, hj, ↓reduceIte] at hval
    by_cases hpi : i.val % 2 = 0 <;> by_cases h6 : i.val / 2 = 6 <;>
      by_cases hj14 : j.val = 14 <;> simp [hpi, h6, hj14] at hval <;> norm_num at hval
  · have hval := congr_fun hdiff ⟨j.val / 2, by omega⟩
    simp only [leoCloudOffset, hi, hj, ↓reduceIte] at hval
    by_cases hpj : j.val % 2 = 0 <;> by_cases h6 : j.val / 2 = 6 <;>
      by_cases hi14 : i.val = 14 <;> simp [hpj, h6, hi14] at hval <;> norm_num at hval
  · have hval := congr_fun hdiff 6
    simp only [leoCloudOffset, hi, hj, ↓reduceIte] at hval
    by_cases hi14 : i.val = 14 <;> by_cases hj14 : j.val = 14
    · ext; omega
    · simp only [hi14, hj14, ↓reduceIte] at hval; norm_num at hval
    · simp only [hi14, hj14, ↓reduceIte] at hval; norm_num at hval
    · ext; omega

private theorem leoCloud_normSq_bound (i : Fin 16) :
    (((10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ)) *ᵥ (leoCloud i - leoCentroid)) ⬝ᵥ
      (((10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ)) *ᵥ (leoCloud i - leoCentroid)) ≤ 1 := by
  rw [show leoCloud i - leoCentroid = leoCloudOffset i from add_sub_cancel_left _ _]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, leoCloudOffset] <;> norm_num

private theorem isMVEE_translate {n M : ℕ} {χ : Fin M → (Fin n → ℝ)} {S : Finset (Fin M)}
    {c a : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMVEE χ S c P) :
    IsMVEE (fun i ↦ a + χ i) S (a + c) P := by
  rw [isMVEE_def] at hM ⊢
  refine ⟨?_, fun c' P' hEnc' ↦ hM.2 (c' - a) P' ?_⟩
  · rw [isEnclosingEllipsoid_iff] at hM ⊢
    refine ⟨hM.1.1, fun i hi ↦ ?_⟩
    simpa [add_sub_add_left_eq_sub] using hM.1.2 i hi
  · rw [isEnclosingEllipsoid_iff] at hEnc' ⊢
    refine ⟨hEnc'.1, fun i hi ↦ ?_⟩
    have hsub : χ i - (c' - a) = (a + χ i) - c' := by abel
    rw [hsub]
    exact hEnc'.2 i hi

private theorem leoCloud_isMVEE :
    IsMVEE leoCloud Finset.univ leoCentroid ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) := by
  have h0 : IsMVEE leoCloudOffset Finset.univ 0
      (((10 : ℝ) ^ 2) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) := by
    refine isMVEE_crossPolytope (r := 10) (by norm_num) ?_ ?_ ?_
    · intro i _
      fin_cases i <;>
        simp [dotProduct, Fin.sum_univ_seven, leoCloudOffset] <;> norm_num
    · intro k
      refine ⟨⟨2 * k.val, by omega⟩, Finset.mem_univ _, ?_⟩
      ext j
      have hlt : 2 * k.val < 14 := by omega
      have hmod : 2 * k.val % 2 = 0 := by omega
      have hdiv : 2 * k.val / 2 = k.val := by omega
      simp only [leoCloudOffset, hlt, hmod, hdiv, ↓reduceIte, Pi.single_apply]
      by_cases hj : j = k
      · subst hj; simp
      · have hne : j.val ≠ k.val := fun h ↦ hj (Fin.ext h)
        simp [hj, hne]
    · intro k
      refine ⟨⟨2 * k.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext j
      have hlt : 2 * k.val + 1 < 14 := by omega
      have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
      simp only [leoCloudOffset, hlt, hmod, hdiv, ↓reduceIte, Pi.single_apply]
      by_cases hj : j = k
      · subst hj; simp
      · have hne : j.val ≠ k.val := fun h ↦ hj (Fin.ext h)
        simp [hj, hne]
  have ht := isMVEE_translate (a := leoCentroid) h0
  have h100 : ((10 : ℝ) ^ 2) = 100 := by norm_num
  have hcloud : (fun i ↦ leoCentroid + leoCloudOffset i) = leoCloud := rfl
  rw [hcloud, add_zero, h100] at ht
  exact ht

/-- Disproof of literal eq. (10) under diagonal sensor whitening
$L_e^{-1} = \mathrm{diag}(\sigma_R^{-1}, \sigma_{\dot{R}}^{-1})$ in LEO:
there exists a 16-point pairwise distinct 7D support cloud around the non-tangential LEO state
$\bar{x} = (7000, 0, 0, 5, 5, 0, 2)$ ($r_s = 0$, $\sigma_R = 10^{-3}\text{ km}$,
$\sigma_{\dot{R}} = 10^{-5}\text{ km/s}$, $y_k = h(\bar{x})$) whose exact 7D MVEE (`IsMVEE`)
is $(\bar{x}, \Pi_{\mathrm{core}})$ with $\Pi_{\mathrm{core}} = 100 I_7$ satisfying VFI
spectral bounds $\varepsilon = \Lambda = 100$ (`HasVFISpectralBounds`) and exact core whitening
$L_{\mathrm{core}}^{-1} \Pi_{\mathrm{core}} L_{\mathrm{core}}^{-\top} = I_7$
($L_{\mathrm{core}}^{-1} = 10^{-1} I_7$), such that every point has $\rho > 0$, strictly
non-tangential viewing ($\hat{u} \cdot \dot{r} \ne 0$), and unit $L_{\mathrm{core}}$-ellipsoid
containment, yet the whitened squared innovation variance strictly exceeds the whitened core
squared distance variance. -/
theorem refute_prop_3_10_diagonal_whitening_isotropy :
    let r_s : Fin 3 → ℝ := 0
    let x_bar : Fin 7 → ℝ := ![7000, 0, 0, 5, 5, 0, 2]
    let σ_R : ℝ := 1 / 1000
    let σ_Rdot : ℝ := 1 / 100000
    let L_e_inv : Matrix (Fin 2) (Fin 2) ℝ := orbitalWhiteningInv σ_R σ_Rdot
    let P_core : Matrix (Fin 7) (Fin 7) ℝ := (100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)
    let L_core_inv : Matrix (Fin 7) (Fin 7) ℝ := (10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ)
    let y_k : Fin 2 → ℝ := orbitalMeasurement r_s x_bar
    ∃ χ : Fin 16 → (Fin 7 → ℝ),
      Function.Injective χ ∧
      IsMVEE χ Finset.univ x_bar P_core ∧
      HasVFISpectralBounds P_core 100 100 ∧
      L_core_inv * P_core * L_core_invᵀ = 1 ∧
      (∀ j : Fin 7, empiricalMean (fun i ↦ χ i j) = x_bar j) ∧
      (0 < orbitalRange r_s x_bar ∧ orbitalLOS r_s x_bar ⬝ᵥ orbitalVelocity x_bar ≠ 0) ∧
      (∀ i : Fin 16,
        0 < orbitalRange r_s (χ i) ∧
          orbitalLOS r_s (χ i) ⬝ᵥ orbitalVelocity (χ i) ≠ 0) ∧
      (∀ i : Fin 16,
        (L_core_inv *ᵥ (χ i - x_bar)) ⬝ᵥ (L_core_inv *ᵥ (χ i - x_bar)) ≤ 1) ∧
      0 < empiricalVar (fun i ↦
        (L_core_inv *ᵥ (χ i - x_bar)) ⬝ᵥ (L_core_inv *ᵥ (χ i - x_bar))) ∧
      empiricalVar (fun i ↦
        (L_core_inv *ᵥ (χ i - x_bar)) ⬝ᵥ (L_core_inv *ᵥ (χ i - x_bar))) <
      empiricalVar (fun i ↦
        (L_e_inv *ᵥ (y_k - orbitalMeasurement r_s (χ i))) ⬝ᵥ
          (L_e_inv *ᵥ (y_k - orbitalMeasurement r_s (χ i)))) := by
  dsimp only
  have hxbar : (![7000, 0, 0, 5, 5, 0, 2] : Fin 7 → ℝ) = leoCentroid := by
    ext j; fin_cases j <;> rfl
  rw [hxbar]
  have hρ_bar : orbitalRange 0 leoCentroid = 7000 := by
    rw [orbitalRange_def]
    have hdot : (orbitalPosition leoCentroid - 0) ⬝ᵥ (orbitalPosition leoCentroid - 0) =
        7000 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, leoCentroid, orbitalPosition_apply]; norm_num
    rw [hdot, Real.sqrt_sq (by norm_num)]
  have hVFI : HasVFISpectralBounds ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) 100 100 :=
    hasVFISpectralBounds_scalar (by norm_num) (le_refl _) (le_refl _)
  have hwhiten :
      ((10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ)) *
          ((100 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) *
          ((10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ))ᵀ = 1 := by
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    norm_num
  refine ⟨leoCloud, leoCloud_injective, leoCloud_isMVEE, hVFI, hwhiten, ?_, ?_, ?_,
    leoCloud_normSq_bound, ?_, ?_⟩
  · intro j
    rw [empiricalMean_def]
    fin_cases j <;>
      simp [leoCloud, leoCentroid, leoCloudOffset, Fin.sum_univ_succ] <;> norm_num
  · refine ⟨by rw [hρ_bar]; norm_num, ?_⟩
    rw [orbitalLOS_def, smul_dotProduct, smul_eq_mul, hρ_bar]
    have hdot : (orbitalPosition leoCentroid - 0) ⬝ᵥ orbitalVelocity leoCentroid = 35000 := by
      simp [dotProduct, Fin.sum_univ_three, leoCentroid, orbitalPosition_apply,
        orbitalVelocity_apply]
      norm_num
    rw [hdot]; norm_num
  · intro i
    have hpos_sq : 0 < (orbitalPosition (leoCloud i) - 0) ⬝ᵥ
        (orbitalPosition (leoCloud i) - 0) := by
      fin_cases i <;>
        simp [dotProduct, Fin.sum_univ_three, leoCloud, leoCentroid, leoCloudOffset,
          orbitalPosition_apply] <;> norm_num
    have hρi : 0 < orbitalRange 0 (leoCloud i) := Real.sqrt_pos.mpr hpos_sq
    refine ⟨hρi, ?_⟩
    rw [orbitalLOS_def, smul_dotProduct, smul_eq_mul]
    refine mul_ne_zero (inv_ne_zero hρi.ne') ?_
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, leoCloud, leoCentroid, leoCloudOffset,
        orbitalPosition_apply, orbitalVelocity_apply] <;> norm_num
  · let c : Fin 16 → ℝ := fun i ↦
      (((10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ)) *ᵥ (leoCloud i - leoCentroid)) ⬝ᵥ
        (((10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ)) *ᵥ (leoCloud i - leoCentroid))
    have hc0 : c 0 = 1 := by
      simp only [c, show leoCloud 0 - leoCentroid = leoCloudOffset 0 from add_sub_cancel_left _ _]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, leoCloudOffset]
    have hc14 : c 14 = 1 / 100 := by
      simp only [c, show leoCloud 14 - leoCentroid = leoCloudOffset 14 from add_sub_cancel_left _ _]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, leoCloudOffset]; norm_num
    have hlb := empiricalVar_ge_pair_sq_div (by decide : 0 < 16) c (by decide : (0 : Fin 16) ≠ 14)
    rw [hc0, hc14] at hlb
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 - 1 / 100) ^ 2 / (2 * (16 : ℕ))) hlb
  · let c : Fin 16 → ℝ := fun i ↦
      (((10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ)) *ᵥ (leoCloud i - leoCentroid)) ⬝ᵥ
        (((10 : ℝ)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ)) *ᵥ (leoCloud i - leoCentroid))
    let q : Fin 16 → ℝ := fun i ↦
      (orbitalWhiteningInv (1 / 1000) (1 / 100000) *ᵥ
          (orbitalMeasurement 0 leoCentroid - orbitalMeasurement 0 (leoCloud i))) ⬝ᵥ
        (orbitalWhiteningInv (1 / 1000) (1 / 100000) *ᵥ
          (orbitalMeasurement 0 leoCentroid - orbitalMeasurement 0 (leoCloud i)))
    change empiricalVar c < empiricalVar q
    have hc_le : empiricalVar c ≤ 1 :=
      empiricalVar_le_one_of_mem_Icc (by decide : 0 < 16) c fun i ↦
        ⟨Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _, leoCloud_normSq_bound i⟩
    have hq14 : q 14 = 0 := by
      have hmeas : orbitalMeasurement 0 (leoCloud 14) = orbitalMeasurement 0 leoCentroid := by
        have hpos : orbitalPosition (leoCloud 14) = orbitalPosition leoCentroid := by
          ext k; fin_cases k <;>
            simp [leoCloud, leoCentroid, leoCloudOffset, orbitalPosition_apply]
        have hvel : orbitalVelocity (leoCloud 14) = orbitalVelocity leoCentroid := by
          ext k; fin_cases k <;>
            simp [leoCloud, leoCentroid, leoCloudOffset, orbitalVelocity_apply]
        simp only [orbitalMeasurement_def, orbitalRange_def, orbitalRangeRate_def, hpos, hvel]
      simp [q, hmeas]
    have hq0 : (10000 : ℝ) ^ 2 ≤ q 0 := by
      have hρ_0 : orbitalRange 0 (leoCloud 0) = 7010 := by
        rw [orbitalRange_def]
        have hdot : (orbitalPosition (leoCloud 0) - 0) ⬝ᵥ (orbitalPosition (leoCloud 0) - 0) =
            7010 ^ 2 := by
          simp [dotProduct, Fin.sum_univ_three, leoCloud, leoCentroid, leoCloudOffset,
            orbitalPosition_apply]
          norm_num
        rw [hdot, Real.sqrt_sq (by norm_num)]
      simp only [q, dotProduct, Fin.sum_univ_two, orbitalWhiteningInv_def,
        Matrix.mulVec_diagonal, Pi.sub_apply, orbitalMeasurement_zero, orbitalMeasurement_one,
        Fin.isValue, ↓reduceIte, one_ne_zero, hρ_bar, hρ_0]
      nlinarith [mul_self_nonneg
        ((1 / 100000 : ℝ)⁻¹ * (orbitalRangeRate 0 leoCentroid - orbitalRangeRate 0 (leoCloud 0)))]
    have hlb := empiricalVar_ge_pair_sq_div (by decide : 0 < 16) q (by decide : (0 : Fin 16) ≠ 14)
    rw [hq14, sub_zero] at hlb
    have hq0_sq : (10000 ^ 2 : ℝ) ^ 2 ≤ (q 0) ^ 2 := by nlinarith
    have hbig : (1 : ℝ) < (q 0) ^ 2 / (2 * (16 : ℕ)) :=
      lt_of_lt_of_le (by norm_num) (div_le_div_of_nonneg_right hq0_sq (by norm_num))
    exact lt_of_le_of_lt hc_le (lt_of_lt_of_le hbig hlb)

end Papers.arxiv_2603_10065
