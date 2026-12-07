module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "From Transition-State
   Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics",
   arXiv:2609.14378 (v2), https://arxiv.org/abs/2609.14378. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_14378.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow

import PaperLib.Analysis.Matrix.RealSchur
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Linear Saddle-Center Flow, Lagrangian Betweenness, and Lagrangian Descriptors

Formalizes Section 3.1-3.3 (`\label{sec:localtheory}`, Eqs. 166-258, 268) and Section 6
Eqs. (651-655, 730-739) of Stephen Wiggins, *From Transition-State Geometry to Gap Times: What
Lagrangian Betweenness Measures in Chemical Reaction Dynamics* (`arXiv:2609.14378v2`), under
standard Lean axioms. Source discrepancies: None.
-/

public section
open Filter MeasureTheory Set Topology
open scoped Matrix
namespace Papers.arxiv_2609_14378

/-! ### Multi-Center Phase Space and `k = 1` Equivalence -/

/-- Multi-center saddle phase space `ℝ² × (ℝ²)ᵏ`, indexed by `Fin 2 ⊕ (Fin k × Fin 2)`. -/
abbrev SaddleCenterPhase (k : ℕ) : Type := EuclideanSpace ℝ (Fin 2 ⊕ (Fin k × Fin 2))
/-- Construct a point in `SaddleCenterPhase k` from `(q, p)` and center coordinates `(x, y)`. -/
noncomputable def mkSaddleCenterPhase {k : ℕ} (q p : ℝ) (x y : Fin k → ℝ) :
    SaddleCenterPhase k := WithLp.toLp 2 (Sum.elim ![q, p] fun jv ↦ ![x jv.1, y jv.1] jv.2)
theorem mkSaddleCenterPhase_def {k : ℕ} (q p : ℝ) (x y : Fin k → ℝ) :
    mkSaddleCenterPhase q p x y = WithLp.toLp 2 (Sum.elim ![q, p] fun jv ↦
      ![x jv.1, y jv.1] jv.2) := by rw [mkSaddleCenterPhase]
@[simp] theorem mkSaddleCenterPhase_inl_zero {k : ℕ} (q p : ℝ) (x y : Fin k → ℝ) :
    mkSaddleCenterPhase q p x y (Sum.inl 0) = q := by rw [mkSaddleCenterPhase_def]; rfl
@[simp] theorem mkSaddleCenterPhase_inl_one {k : ℕ} (q p : ℝ) (x y : Fin k → ℝ) :
    mkSaddleCenterPhase q p x y (Sum.inl 1) = p := by rw [mkSaddleCenterPhase_def]; rfl
@[simp] theorem mkSaddleCenterPhase_inr_zero {k : ℕ} (q p : ℝ) (x y : Fin k → ℝ) (j : Fin k) :
    mkSaddleCenterPhase q p x y (Sum.inr (j, 0)) = x j := by rw [mkSaddleCenterPhase_def]; rfl
@[simp] theorem mkSaddleCenterPhase_inr_one {k : ℕ} (q p : ℝ) (x y : Fin k → ℝ) (j : Fin k) :
    mkSaddleCenterPhase q p x y (Sum.inr (j, 1)) = y j := by rw [mkSaddleCenterPhase_def]; rfl
theorem mkSaddleCenterPhase_eta {k : ℕ} (z : SaddleCenterPhase k) : mkSaddleCenterPhase
    (z (Sum.inl 0)) (z (Sum.inl 1)) (fun j ↦ z (Sum.inr (j, 0))) (fun j ↦ z (Sum.inr (j, 1)))
    = z := by ext i; rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> simp
/-- Index equivalence `(Fin 2 ⊕ (Fin 1 × Fin 2)) ≃ Fin 4` ordering `(q, p, x₀, y₀)`. -/
def fin2SumFin1ProdFin2EquivFin4 : (Fin 2 ⊕ (Fin 1 × Fin 2)) ≃ Fin 4 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr (_, 0) => 2 | Sum.inr (_, 1) => 3
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr (0, 0) | 3 => Sum.inr (0, 1)
  left_inv i := by rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> first | rfl | (fin_cases j; rfl)
  right_inv i := by fin_cases i <;> rfl
/-- Linear isometry equivalence between `SaddleCenterPhase 1` and `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def saddleCenterPhaseOneEquiv :
    SaddleCenterPhase 1 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ fin2SumFin1ProdFin2EquivFin4
theorem saddleCenterPhaseOneEquiv_def : saddleCenterPhaseOneEquiv =
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ fin2SumFin1ProdFin2EquivFin4 := by
  rw [saddleCenterPhaseOneEquiv]
@[simp] theorem saddleCenterPhaseOneEquiv_apply (z : SaddleCenterPhase 1) (i : Fin 4) :
    saddleCenterPhaseOneEquiv z i = z (fin2SumFin1ProdFin2EquivFin4.symm i) := by
  rw [saddleCenterPhaseOneEquiv_def]; rfl
@[simp] theorem saddleCenterPhaseOneEquiv_symm_apply (w : EuclideanSpace ℝ (Fin 4))
    (i : Fin 2 ⊕ (Fin 1 × Fin 2)) : saddleCenterPhaseOneEquiv.symm w i =
      w (fin2SumFin1ProdFin2EquivFin4 i) := by
  rw [saddleCenterPhaseOneEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-! ### Canonical Symplectic Form, Quadratic Hamiltonian, and Vector Field -/

/-- Canonical symplectic form `ω = dq ∧ dp + ∑_j dx_j ∧ dy_j` on `SaddleCenterPhase k`. -/
noncomputable def saddleSymplecticForm (k : ℕ) :
    TauCeti.SymplecticForm (SaddleCenterPhase k) where
  toBilinForm := LinearMap.mk₂ ℝ
    (fun u v ↦ (u (Sum.inl 0) * v (Sum.inl 1) - u (Sum.inl 1) * v (Sum.inl 0)) +
      ∑ j : Fin k, (u (Sum.inr (j, 0)) * v (Sum.inr (j, 1)) -
        u (Sum.inr (j, 1)) * v (Sum.inr (j, 0))))
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, mul_assoc]; ring)
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, mul_add,
        mul_sub, Finset.mul_sum]; exact congrArg₂ (· + ·) (by ring) (congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)))
  isAlt u := by simp [mul_comm]
  nondegenerate := (LinearMap.IsAlt.isRefl fun u ↦ by
      simp [mul_comm]).nondegenerate_iff_separatingLeft.mpr fun u hu ↦ by
    ext i; rcases i with i | ⟨j, i⟩ <;> fin_cases i
    · simpa using hu (EuclideanSpace.single (Sum.inl 1) 1)
    · simpa using hu (EuclideanSpace.single (Sum.inl 0) 1)
    · simpa using hu (EuclideanSpace.single (Sum.inr (j, 1)) 1)
    · simpa using hu (EuclideanSpace.single (Sum.inr (j, 0)) 1)
@[simp] theorem saddleSymplecticForm_apply (k : ℕ) (u v : SaddleCenterPhase k) :
    saddleSymplecticForm k u v = (u (Sum.inl 0) * v (Sum.inl 1) - u (Sum.inl 1) * v (Sum.inl 0)) +
      ∑ j : Fin k, (u (Sum.inr (j, 0)) * v (Sum.inr (j, 1)) -
        u (Sum.inr (j, 1)) * v (Sum.inr (j, 0))) := by
  change (saddleSymplecticForm k).toBilinForm u v = _; rw [saddleSymplecticForm]; rfl
section
variable {k : ℕ} (lam : ℝ) (ω : Fin k → ℝ)
/-- Linear saddle-center vector field `(λ q, -λ p, ω_j y_j, -ω_j x_j)` (Eqs. 174-177). -/
noncomputable def linearSaddleVectorField (z : SaddleCenterPhase k) : SaddleCenterPhase k :=
  mkSaddleCenterPhase (lam * z (Sum.inl 0)) (-lam * z (Sum.inl 1))
    (fun j ↦ ω j * z (Sum.inr (j, 1))) (fun j ↦ -ω j * z (Sum.inr (j, 0)))
theorem linearSaddleVectorField_def (z : SaddleCenterPhase k) : linearSaddleVectorField lam ω z =
    mkSaddleCenterPhase (lam * z (Sum.inl 0)) (-lam * z (Sum.inl 1))
      (fun j ↦ ω j * z (Sum.inr (j, 1))) (fun j ↦ -ω j * z (Sum.inr (j, 0))) := by
  rw [linearSaddleVectorField]
@[simp] theorem linearSaddleVectorField_inl_zero (z : SaddleCenterPhase k) :
    linearSaddleVectorField lam ω z (Sum.inl 0) = lam * z (Sum.inl 0) := by
  rw [linearSaddleVectorField_def, mkSaddleCenterPhase_inl_zero]
@[simp] theorem linearSaddleVectorField_inl_one (z : SaddleCenterPhase k) :
    linearSaddleVectorField lam ω z (Sum.inl 1) = -lam * z (Sum.inl 1) := by
  rw [linearSaddleVectorField_def, mkSaddleCenterPhase_inl_one]
@[simp] theorem linearSaddleVectorField_inr_zero (z : SaddleCenterPhase k) (j : Fin k) :
    linearSaddleVectorField lam ω z (Sum.inr (j, 0)) = ω j * z (Sum.inr (j, 1)) := by
  rw [linearSaddleVectorField_def, mkSaddleCenterPhase_inr_zero]
@[simp] theorem linearSaddleVectorField_inr_one (z : SaddleCenterPhase k) (j : Fin k) :
    linearSaddleVectorField lam ω z (Sum.inr (j, 1)) = -ω j * z (Sum.inr (j, 0)) := by
  rw [linearSaddleVectorField_def, mkSaddleCenterPhase_inr_one]
end
section
variable {k : ℕ} (E_s lam : ℝ) (ω : Fin k → ℝ)
/-- Quadratic saddle-center Hamiltonian `E_s + λ q p + ∑_j (ω_j / 2)(x_j² + y_j²)` (Eq. 166). -/
noncomputable def linearSaddleHamiltonian (z : SaddleCenterPhase k) : ℝ :=
  E_s + lam * (z (Sum.inl 0) * z (Sum.inl 1)) +
    ∑ j : Fin k, (ω j / 2) * (z (Sum.inr (j, 0)) ^ 2 + z (Sum.inr (j, 1)) ^ 2)
theorem linearSaddleHamiltonian_def (z : SaddleCenterPhase k) :
    linearSaddleHamiltonian E_s lam ω z = E_s + lam * (z (Sum.inl 0) * z (Sum.inl 1)) +
      ∑ j : Fin k, (ω j / 2) * (z (Sum.inr (j, 0)) ^ 2 + z (Sum.inr (j, 1)) ^ 2) := by
  rw [linearSaddleHamiltonian]
@[simp] theorem linearSaddleHamiltonian_mk (q p : ℝ) (x y : Fin k → ℝ) :
    linearSaddleHamiltonian E_s lam ω (mkSaddleCenterPhase q p x y) =
      E_s + lam * (q * p) + ∑ j : Fin k, (ω j / 2) * (x j ^ 2 + y j ^ 2) := by
  simp [linearSaddleHamiltonian_def]
/-- Directional derivative of `linearSaddleHamiltonian`. -/
theorem fderiv_linearSaddleHamiltonian_apply (z v : SaddleCenterPhase k) :
    fderiv ℝ (linearSaddleHamiltonian E_s lam ω) z v =
      lam * (z (Sum.inl 0) * v (Sum.inl 1) + z (Sum.inl 1) * v (Sum.inl 0)) + ∑ j : Fin k, ω j *
        (z (Sum.inr (j, 0)) * v (Sum.inr (j, 0)) + z (Sum.inr (j, 1)) * v (Sum.inr (j, 1))) := by
  let c (i) : SaddleCenterPhase k →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [show linearSaddleHamiltonian E_s lam ω = fun w ↦ E_s + lam * (c (Sum.inl 0) w *
      c (Sum.inl 1) w) + ∑ j : Fin k, (ω j / 2) * (c (Sum.inr (j, 0)) w ^ 2 +
        c (Sum.inr (j, 1)) w ^ 2) from funext fun w ↦ by
      simp [linearSaddleHamiltonian_def, c, PiLp.proj_apply],
    (((hasFDerivAt_const E_s z).fun_add (((c (Sum.inl 0)).hasFDerivAt.fun_mul
      (c (Sum.inl 1)).hasFDerivAt (x := z)).const_mul lam)).fun_add
      (HasFDerivAt.fun_sum fun j _ ↦ (((c (Sum.inr (j, 0))).hasFDerivAt.pow 2).fun_add
        ((c (Sum.inr (j, 1))).hasFDerivAt.pow 2)).const_mul (ω j / 2))).fderiv]
  simp only [add_apply, zero_add, smul_apply, FunLike.coe_sum, Finset.sum_apply, c,
    PiLp.proj_apply, smul_eq_mul]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- The Hamiltonian vector field of `linearSaddleHamiltonian` is `linearSaddleVectorField`. -/
theorem hamiltonianVectorField_linearSaddleHamiltonian (z : SaddleCenterPhase k) :
    (saddleSymplecticForm k).hamiltonianVectorField
      (linearSaddleHamiltonian E_s lam ω) z = linearSaddleVectorField lam ω z := by
  symm; rw [(saddleSymplecticForm k).eq_hamiltonianVectorField_iff]; intro v
  rw [fderiv_linearSaddleHamiltonian_apply, saddleSymplecticForm_apply]; simp only
    [linearSaddleVectorField_inl_zero, linearSaddleVectorField_inl_one,
      linearSaddleVectorField_inr_zero, linearSaddleVectorField_inr_one]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
end

/-! ### Matrix Exponential, Linear Saddle-Center Operator, and Global Flow -/

/-- Planar clockwise rotation matrix `R_θ = [[cos θ, sin θ], [-sin θ, cos θ]]` (Eq. 191). -/
noncomputable def centerRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
theorem centerRotationMatrix_def (θ : ℝ) : centerRotationMatrix θ =
    !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by rw [centerRotationMatrix]
@[simp] theorem centerRotationMatrix_zero : centerRotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [centerRotationMatrix_def]
theorem centerRotationMatrix_add (θ₁ θ₂ : ℝ) :
    centerRotationMatrix (θ₁ + θ₂) = centerRotationMatrix θ₁ * centerRotationMatrix θ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [centerRotationMatrix_def,
    Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
theorem centerRotationMatrix_mem_orthogonalGroup (θ : ℝ) :
    centerRotationMatrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp
    [centerRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, ← sq,
      Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq] <;> ring
/-- Block-diagonal `2×2` matrix assembly on `Fin k × Fin 2`. -/
def centerBlockMatrix {k : ℕ} (M : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0
theorem centerBlockMatrix_def {k : ℕ} (M : Fin k → Matrix (Fin 2) (Fin 2) ℝ) : centerBlockMatrix M
    = Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by rw [centerBlockMatrix]
@[simp] theorem centerBlockMatrix_apply {k : ℕ} (M : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin k × Fin 2) : centerBlockMatrix M p q = if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by
  rw [centerBlockMatrix_def]; rfl
private lemma centerBlockMatrix_eq_submatrix {k : ℕ} (M : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    centerBlockMatrix M = (Matrix.blockDiagonal M).submatrix
      (Equiv.prodComm (Fin k) (Fin 2)) (Equiv.prodComm (Fin k) (Fin 2)) := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp [Matrix.blockDiagonal_apply]
private lemma exp_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℝ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  have hpow (n : ℕ) : (A.submatrix e e) ^ n = (A ^ n).submatrix e e := by
    induction n with | zero => simp | succ n ih =>
      rw [pow_succ, ih, pow_succ, Matrix.submatrix_mul_equiv _ _ e e e]
  ext i j; exact Matrix.exp_apply_eq_of_forall_pow_apply_eq _ _ i j (e i) (e j) fun n ↦ by
    simp [hpow]
section
variable {k : ℕ} (lam : ℝ) (ω : Fin k → ℝ)
/-- Generator matrix `A_saddle` for the multi-center linear saddle-center ODE. -/
def saddleGeneratorMatrix : Matrix (Fin 2 ⊕ (Fin k × Fin 2)) (Fin 2 ⊕ (Fin k × Fin 2)) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal ![lam, -lam]) 0 0
    (centerBlockMatrix fun j ↦ !![0, ω j; -ω j, 0])
theorem saddleGeneratorMatrix_def : saddleGeneratorMatrix lam ω = Matrix.fromBlocks
    (Matrix.diagonal ![lam, -lam]) 0 0 (centerBlockMatrix fun j ↦ !![0, ω j; -ω j, 0]) := by
  rw [saddleGeneratorMatrix]
/-- Exact time-`T` flow matrix `diag(e^{λ T}, e^{-λ T}, R_{ω_j T})` (Eq. 201). -/
noncomputable def saddleFlowMatrix (T : ℝ) :
    Matrix (Fin 2 ⊕ (Fin k × Fin 2)) (Fin 2 ⊕ (Fin k × Fin 2)) ℝ := Matrix.fromBlocks
  (Matrix.diagonal ![Real.exp (lam * T), Real.exp (-(lam * T))]) 0 0
  (centerBlockMatrix fun j ↦ centerRotationMatrix (ω j * T))
theorem saddleFlowMatrix_def (T : ℝ) : saddleFlowMatrix lam ω T = Matrix.fromBlocks
    (Matrix.diagonal ![Real.exp (lam * T), Real.exp (-(lam * T))]) 0 0
    (centerBlockMatrix fun j ↦ centerRotationMatrix (ω j * T)) := by rw [saddleFlowMatrix]
/-- Matrix exponential identity `exp (T • A_saddle) = saddleFlowMatrix lam ω T` (Eq. 201). -/
theorem exp_saddleGeneratorMatrix (T : ℝ) :
    NormedSpace.exp (T • saddleGeneratorMatrix lam ω) = saddleFlowMatrix lam ω T := by
  rw [show T • saddleGeneratorMatrix lam ω = Matrix.fromBlocks
      (Matrix.diagonal ![lam * T, -(lam * T)]) 0 0
      (centerBlockMatrix fun j ↦ Matrix.rotGen2 (-(ω j * T))) by
    simp only [saddleGeneratorMatrix_def, Matrix.fromBlocks_smul, smul_zero]; congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
    · ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; by_cases hj : j₁ = j₂
      · subst hj; fin_cases i₁ <;> fin_cases i₂ <;> simp [Matrix.rotGen2_def, mul_comm]
      · simp [hj], Matrix.exp_fromBlocks_diagonal, Matrix.exp_diagonal, saddleFlowMatrix_def]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  · rw [centerBlockMatrix_eq_submatrix, exp_submatrix_equiv (Equiv.prodComm (Fin k) (Fin 2)),
      Matrix.exp_blockDiagonal, centerBlockMatrix_eq_submatrix]; congr 2; funext j
    rw [show NormedSpace.exp (fun j ↦ Matrix.rotGen2 (-(ω j * T))) j =
        NormedSpace.exp (Matrix.rotGen2 (-(ω j * T))) from by
      open scoped Matrix.Norms.Operator in exact Pi.coe_exp _ j,
      Matrix.exp_rotGen2, centerRotationMatrix_def]
    ext i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> simp
end
/-- Explicit `4×4` generator matrix `A` for `k = 1` (Eq. 268). -/
def saddleGeneratorMatrix4 (lam ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam, 0, 0, 0; 0, -lam, 0, 0; 0, 0, 0, ω; 0, 0, -ω, 0]
theorem saddleGeneratorMatrix4_def (lam ω : ℝ) : saddleGeneratorMatrix4 lam ω =
    !![lam, 0, 0, 0; 0, -lam, 0, 0; 0, 0, 0, ω; 0, 0, -ω, 0] := by rw [saddleGeneratorMatrix4]
/-- Exact `4×4` matrix exponential `exp (T • A)` for `k = 1` (Eqs. 201, 268). -/
theorem exp_saddleGeneratorMatrix4 (lam ω T : ℝ) :
    NormedSpace.exp (T • saddleGeneratorMatrix4 lam ω) =
      !![Real.exp (lam * T), 0, 0, 0; 0, Real.exp (-(lam * T)), 0, 0;
        0, 0, Real.cos (ω * T), Real.sin (ω * T); 0, 0, -Real.sin (ω * T), Real.cos (ω * T)] := by
  have hsub : T • saddleGeneratorMatrix4 lam ω = (T • saddleGeneratorMatrix lam fun _ : Fin 1 ↦
      ω).submatrix fin2SumFin1ProdFin2EquivFin4.symm fin2SumFin1ProdFin2EquivFin4.symm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [saddleGeneratorMatrix4_def, saddleGeneratorMatrix_def, fin2SumFin1ProdFin2EquivFin4]
  rw [hsub, exp_submatrix_equiv fin2SumFin1ProdFin2EquivFin4.symm, exp_saddleGeneratorMatrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [saddleFlowMatrix_def, centerRotationMatrix_def, fin2SumFin1ProdFin2EquivFin4]
section
variable {k : ℕ} (lam : ℝ) (ω : Fin k → ℝ)
/-- Linear time-`T` evolution operator `DΦᵀ` on `SaddleCenterPhase k`. -/
noncomputable def linearSaddleOp (T : ℝ) : SaddleCenterPhase k →L[ℝ] SaddleCenterPhase k :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (saddleFlowMatrix lam ω T)
theorem linearSaddleOp_def (T : ℝ) : linearSaddleOp lam ω T =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (saddleFlowMatrix lam ω T) := by rw [linearSaddleOp]
theorem linearSaddleOp_eq_toEuclideanCLM_exp (T : ℝ) : linearSaddleOp lam ω T =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • saddleGeneratorMatrix lam ω)) := by
  rw [linearSaddleOp_def, exp_saddleGeneratorMatrix]
private lemma linearSaddleOp_apply_eq (T : ℝ) (z : SaddleCenterPhase k)
    (i : Fin 2 ⊕ (Fin k × Fin 2)) : linearSaddleOp lam ω T z i = ∑ j, Matrix.fromBlocks
      (Matrix.diagonal ![Real.exp (lam * T), Real.exp (-(lam * T))]) 0 0
      (centerBlockMatrix fun j ↦ centerRotationMatrix (ω j * T)) i j * z j := by
  rw [linearSaddleOp_def, Matrix.toEuclideanCLM_apply_apply, saddleFlowMatrix_def]
@[simp] theorem linearSaddleOp_inl_zero (T : ℝ) (z : SaddleCenterPhase k) :
    linearSaddleOp lam ω T z (Sum.inl 0) = Real.exp (lam * T) * z (Sum.inl 0) := by
  rw [linearSaddleOp_apply_eq]; simp
@[simp] theorem linearSaddleOp_inl_one (T : ℝ) (z : SaddleCenterPhase k) :
    linearSaddleOp lam ω T z (Sum.inl 1) = Real.exp (-(lam * T)) * z (Sum.inl 1) := by
  rw [linearSaddleOp_apply_eq]; simp
@[simp] theorem linearSaddleOp_inr_zero (T : ℝ) (z : SaddleCenterPhase k) (j : Fin k) :
    linearSaddleOp lam ω T z (Sum.inr (j, 0)) =
      Real.cos (ω j * T) * z (Sum.inr (j, 0)) + Real.sin (ω j * T) * z (Sum.inr (j, 1)) := by
  rw [linearSaddleOp_apply_eq]
  simp [Fintype.sum_prod_type, centerRotationMatrix_def, Fin.sum_univ_two]
@[simp] theorem linearSaddleOp_inr_one (T : ℝ) (z : SaddleCenterPhase k) (j : Fin k) :
    linearSaddleOp lam ω T z (Sum.inr (j, 1)) =
      -Real.sin (ω j * T) * z (Sum.inr (j, 0)) + Real.cos (ω j * T) * z (Sum.inr (j, 1)) := by
  rw [linearSaddleOp_apply_eq]
  simp [Fintype.sum_prod_type, centerRotationMatrix_def, Fin.sum_univ_two]
theorem linearSaddleOp_zero : linearSaddleOp lam ω 0 = .id ℝ (SaddleCenterPhase k) := by
  ext z i; rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> simp
theorem linearSaddleOp_add (t s : ℝ) : linearSaddleOp lam ω (t + s) =
    (linearSaddleOp lam ω t).comp (linearSaddleOp lam ω s) := by
  ext z i; rcases i with i | ⟨j, i⟩ <;> fin_cases i <;>
    simp [mul_add, Real.exp_add, Real.cos_add, Real.sin_add] <;> ring
/-- Global autonomous `Flow ℝ (SaddleCenterPhase k)` of the linear saddle-center system. -/
noncomputable def linearSaddleFlow : Flow ℝ (SaddleCenterPhase k) where
  toFun T z := linearSaddleOp lam ω T z
  map_add' t s z := by rw [linearSaddleOp_add, ContinuousLinearMap.comp_apply]
  map_zero' z := by rw [linearSaddleOp_zero, ContinuousLinearMap.id_apply]
  cont' := by
    refine (EuclideanSpace.equiv _ ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    change Continuous fun p : ℝ × SaddleCenterPhase k ↦ linearSaddleOp lam ω p.1 p.2 i
    rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> dsimp <;> simp only [linearSaddleOp_inl_zero,
      linearSaddleOp_inl_one, linearSaddleOp_inr_zero, linearSaddleOp_inr_one] <;> fun_prop
theorem linearSaddleFlow_def : (linearSaddleFlow lam ω).toFun = fun T z ↦
    linearSaddleOp lam ω T z := by rw [linearSaddleFlow]
@[simp] theorem linearSaddleFlow_apply (T : ℝ) (z : SaddleCenterPhase k) :
    linearSaddleFlow lam ω T z = linearSaddleOp lam ω T z :=
  congrFun (congrFun (linearSaddleFlow_def lam ω) T) z
/-- Trajectories of `linearSaddleFlow` satisfy the linear saddle-center ODE (Eqs. 174-177). -/
theorem hasDerivAt_linearSaddleFlow (z : SaddleCenterPhase k) (t : ℝ) :
    HasDerivAt (fun s ↦ linearSaddleFlow lam ω s z)
      (linearSaddleVectorField lam ω (linearSaddleFlow lam ω t z)) t := by
  have hpi : HasDerivAt (fun s i ↦ linearSaddleFlow lam ω s z i)
      (fun i ↦ linearSaddleVectorField lam ω (linearSaddleFlow lam ω t z) i) t := by
    rw [hasDerivAt_pi]; intro i; let ht := hasDerivAt_id' t
    rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> dsimp <;> simp only [linearSaddleFlow_apply,
      linearSaddleVectorField_inl_zero, linearSaddleVectorField_inl_one,
      linearSaddleVectorField_inr_zero, linearSaddleVectorField_inr_one, linearSaddleOp_inl_zero,
      linearSaddleOp_inl_one, linearSaddleOp_inr_zero, linearSaddleOp_inr_one]
    · convert (ht.const_mul lam).exp.mul_const (z (Sum.inl 0)) using 1; simp; ring
    · convert (ht.const_mul lam).neg.exp.mul_const (z (Sum.inl 1)) using 1; simp; ring
    · convert ((ht.const_mul (ω j)).cos.mul_const (z (Sum.inr (j, 0)))).add
        ((ht.const_mul (ω j)).sin.mul_const (z (Sum.inr (j, 1)))) using 1; simp; ring
    · convert ((ht.const_mul (ω j)).sin.neg.mul_const (z (Sum.inr (j, 0)))).add
        ((ht.const_mul (ω j)).cos.mul_const (z (Sum.inr (j, 1)))) using 1; simp; ring
  exact (EuclideanSpace.equiv _ ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
theorem fderiv_linearSaddleFlow (T : ℝ) (z : SaddleCenterPhase k) :
    fderiv ℝ (linearSaddleFlow lam ω T) z = linearSaddleOp lam ω T :=
  ((linearSaddleOp lam ω T).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (linearSaddleFlow_apply lam ω T))).fderiv
theorem autoTangentMap_linearSaddleFlow (T : ℝ) (z : SaddleCenterPhase k) :
    autoTangentMap (linearSaddleFlow lam ω) T z = linearSaddleOp lam ω T := by
  rw [autoTangentMap_def, fderiv_linearSaddleFlow]
end
section
variable {k : ℕ} (E_s lam : ℝ) (ω : Fin k → ℝ)
theorem hasDerivAt_linearSaddleFlow_hamiltonian (z : SaddleCenterPhase k) (t : ℝ) :
    HasDerivAt (fun s ↦ linearSaddleFlow lam ω s z)
      ((saddleSymplecticForm k).hamiltonianVectorField
        (linearSaddleHamiltonian E_s lam ω) (linearSaddleFlow lam ω t z)) t := by
  rw [hamiltonianVectorField_linearSaddleHamiltonian]; exact hasDerivAt_linearSaddleFlow lam ω z t
theorem exists_lipschitzWith_linearSaddleVectorField : ∃ K : NNReal, LipschitzWith K
    ((saddleSymplecticForm k).hamiltonianVectorField (linearSaddleHamiltonian E_s lam ω)) := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (saddleGeneratorMatrix lam ω)
  refine ⟨‖A‖₊, ?_⟩; convert A.lipschitzWith using 1; ext z i
  rw [hamiltonianVectorField_linearSaddleHamiltonian]
  rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> dsimp <;> simp [A, saddleGeneratorMatrix_def,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
theorem hamiltonianFlow_linearSaddleHamiltonian_eq {K : NNReal} (hX : LipschitzWith K
    ((saddleSymplecticForm k).hamiltonianVectorField (linearSaddleHamiltonian E_s lam ω)))
    (t : ℝ) (z : SaddleCenterPhase k) : (saddleSymplecticForm k).hamiltonianFlow
      (linearSaddleHamiltonian E_s lam ω) hX t z = linearSaddleFlow lam ω t z := by
  rw [TauCeti.SymplecticForm.hamiltonianFlow_eq]
  simpa [linearSaddleOp_zero] using (TauCeti.eq_flowOfLipschitz hX
    (fun s ↦ hasDerivAt_linearSaddleFlow_hamiltonian E_s lam ω z s) t).symm
end

/-! ### Stretching Factors and Spatial Constancy of Lagrangian Betweenness -/

/-- Each center rotation block preserves the Euclidean norm on `Fin k × Fin 2`. -/
theorem norm_centerBlockMatrix_rotation {k : ℕ} (θ : Fin k → ℝ)
    (v : EuclideanSpace ℝ (Fin k × Fin 2)) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (centerBlockMatrix fun j ↦ centerRotationMatrix (θ j)) v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc (i : Fin 2) : (Matrix.toEuclideanCLM (𝕜 := ℝ) (centerBlockMatrix fun j ↦
      centerRotationMatrix (θ j)) v) (j, i) = centerRotationMatrix (θ j) i 0 * v (j, 0) +
        centerRotationMatrix (θ j) i 1 * v (j, 1) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hc 0, hc 1]; simp only [centerRotationMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  calc _ = (Real.cos (θ j) ^ 2 + Real.sin (θ j) ^ 2) * (v (j, 0) ^ 2 + v (j, 1) ^ 2) := by ring
    _ = v (j, 0) ^ 2 + v (j, 1) ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
private lemma sigmaMax_diag_fin_two (a b : ℝ) :
    sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![a, b])) = max |a| |b| := by
  set D := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![a, b])
  have hD (i : Fin 2) : |![a, b] i| ≤ sigmaMax D := by
    have h2 : D (EuclideanSpace.single i 1) = EuclideanSpace.single i (![a, b] i) := by
      ext k; fin_cases i <;> fin_cases k <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simpa [h2, PiLp.norm_single] using norm_apply_le_sigmaMax_mul D (EuclideanSpace.single i 1)
  refine le_antisymm ((sigmaMax_le_iff (le_max_of_le_left (abs_nonneg a))).mpr fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_) (max_le (hD 0) (hD 1))
  have ha := (sq_abs a).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_left |a| |b|) 2
  have hb := (sq_abs b).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_right |a| |b|) 2
  simp [D, EuclideanSpace.real_norm_sq_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_pow]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
theorem sigmaMax_linearSaddleOp {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (ω : Fin k → ℝ) (T : ℝ) :
    sigmaMax (linearSaddleOp lam ω T) = Real.exp (lam * |T|) := by
  rw [linearSaddleOp_def, saddleFlowMatrix_def, sigmaMax_blockDiagonal, sigmaMax_diag_fin_two]
  have hhyp : max |Real.exp (lam * T)| |Real.exp (-(lam * T))| = Real.exp (lam * |T|) := by
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 T with hT | hT <;> [rw [abs_of_nonneg hT, max_eq_left];
      rw [abs_of_nonpos hT, mul_neg, max_eq_right]] <;> exact Real.exp_le_exp.mpr (by nlinarith)
  rw [hhyp, max_eq_left (((sigmaMax_le_iff zero_le_one).mpr fun v ↦ by
    rw [norm_centerBlockMatrix_rotation, one_mul]).trans
      (Real.one_le_exp (mul_nonneg hlam (abs_nonneg T))))]
theorem autoStretchFwd_linearSaddleFlow {k : ℕ} {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (ω : Fin k → ℝ) (z : SaddleCenterPhase k) :
    autoStretchFwd (linearSaddleFlow lam ω) z T = Real.exp (lam * T) := by
  rw [autoStretchFwd_def, autoTangentMap_linearSaddleFlow, sigmaMax_linearSaddleOp hlam,
    abs_of_nonneg hT]
theorem autoStretchBwd_linearSaddleFlow {k : ℕ} {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (ω : Fin k → ℝ) (z : SaddleCenterPhase k) :
    autoStretchBwd (linearSaddleFlow lam ω) z T = Real.exp (lam * T) := by
  rw [autoStretchBwd_def, autoTangentMap_linearSaddleFlow, sigmaMax_linearSaddleOp hlam,
    abs_neg, abs_of_nonneg hT]
theorem autoSplitProduct_linearSaddleFlow {k : ℕ} {lam s τ : ℝ} (hlam : 0 ≤ lam)
    (hs : 0 ≤ s) (hsτ : s ≤ τ) (ω : Fin k → ℝ) (z : SaddleCenterPhase k) :
    autoSplitProduct (linearSaddleFlow lam ω) z s τ = Real.exp (lam * τ) := by
  rw [autoSplitProduct_def, autoStretchBwd_linearSaddleFlow hlam hs,
    autoStretchFwd_linearSaddleFlow hlam (sub_nonneg.mpr hsτ), ← Real.exp_add]; congr 1; ring

/-- Spatial constancy of LB for the linear saddle-center flow (Eq. 220): `B^L(z; τ) = e^{λ τ}`. -/
theorem autoLagrangianBetweenness_linearSaddleCenter {k : ℕ} {lam τ : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 < τ) (ω : Fin k → ℝ) (z : SaddleCenterPhase k) :
    autoLagrangianBetweenness (linearSaddleFlow lam ω) z τ = Real.exp (lam * τ) := by
  rw [autoLagrangianBetweenness_def, intervalIntegral.integral_congr fun s hs ↦
      autoSplitProduct_linearSaddleFlow hlam (Set.uIcc_of_le hτ.le ▸ hs).1
        (Set.uIcc_of_le hτ.le ▸ hs).2 ω z,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
    inv_mul_cancel₀ hτ.ne', one_mul]
theorem autoLagrangianBetweenness_linearSaddleCenter_const {k : ℕ} {lam τ : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 < τ) (ω : Fin k → ℝ) (z₁ z₂ : SaddleCenterPhase k) :
    autoLagrangianBetweenness (linearSaddleFlow lam ω) z₁ τ =
      autoLagrangianBetweenness (linearSaddleFlow lam ω) z₂ τ := by
  simp only [autoLagrangianBetweenness_linearSaddleCenter hlam hτ]
theorem autoLagrangianBetweenness_linearSaddleCenter_fin4 {lam τ : ℝ} (hlam : 0 ≤ lam)
    (hτ : 0 < τ) (ω₀ : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    autoLagrangianBetweenness (fun t y ↦ saddleCenterPhaseOneEquiv
        (linearSaddleFlow lam (fun _ ↦ ω₀) t (saddleCenterPhaseOneEquiv.symm y))) w τ =
      Real.exp (lam * τ) := by
  conv_lhs => rw [show w = saddleCenterPhaseOneEquiv (saddleCenterPhaseOneEquiv.symm w) by simp]
  rw [autoLagrangianBetweenness_conj_isometry,
    autoLagrangianBetweenness_linearSaddleCenter hlam hτ]

/-! ### Invariant Manifolds and NHIM Convergence -/

/-- Local stable manifold `{q = 0}`. -/
def linearStableManifold (k : ℕ) : Set (SaddleCenterPhase k) := {z | z (Sum.inl 0) = 0}
theorem linearStableManifold_def (k : ℕ) :
    linearStableManifold k = {z : SaddleCenterPhase k | z (Sum.inl 0) = 0} := by
  rw [linearStableManifold]
@[simp] theorem mem_linearStableManifold_iff {k : ℕ} (z : SaddleCenterPhase k) :
    z ∈ linearStableManifold k ↔ z (Sum.inl 0) = 0 := by rw [linearStableManifold_def]; rfl
/-- Local unstable manifold `{p = 0}`. -/
def linearUnstableManifold (k : ℕ) : Set (SaddleCenterPhase k) := {z | z (Sum.inl 1) = 0}
theorem linearUnstableManifold_def (k : ℕ) :
    linearUnstableManifold k = {z : SaddleCenterPhase k | z (Sum.inl 1) = 0} := by
  rw [linearUnstableManifold]
@[simp] theorem mem_linearUnstableManifold_iff {k : ℕ} (z : SaddleCenterPhase k) :
    z ∈ linearUnstableManifold k ↔ z (Sum.inl 1) = 0 := by rw [linearUnstableManifold_def]; rfl
/-- Local normally hyperbolic invariant manifold (NHIM) `{q = p = 0}`. -/
def linearNHIM (k : ℕ) : Set (SaddleCenterPhase k) := {z | z (Sum.inl 0) = 0 ∧ z (Sum.inl 1) = 0}
theorem linearNHIM_def (k : ℕ) :
    linearNHIM k = {z : SaddleCenterPhase k | z (Sum.inl 0) = 0 ∧ z (Sum.inl 1) = 0} := by
  rw [linearNHIM]
@[simp] theorem mem_linearNHIM_iff {k : ℕ} (z : SaddleCenterPhase k) :
    z ∈ linearNHIM k ↔ z (Sum.inl 0) = 0 ∧ z (Sum.inl 1) = 0 := by rw [linearNHIM_def]; rfl
/-- Orthogonal projection onto the NHIM `{q = p = 0}`. -/
noncomputable def nhimProj {k : ℕ} (z : SaddleCenterPhase k) : SaddleCenterPhase k :=
  mkSaddleCenterPhase 0 0 (fun j ↦ z (Sum.inr (j, 0))) (fun j ↦ z (Sum.inr (j, 1)))
theorem nhimProj_def {k : ℕ} (z : SaddleCenterPhase k) : nhimProj z =
    mkSaddleCenterPhase 0 0 (fun j ↦ z (Sum.inr (j, 0))) (fun j ↦ z (Sum.inr (j, 1))) := by
  rw [nhimProj]
@[simp] theorem nhimProj_inl_zero {k : ℕ} (z : SaddleCenterPhase k) :
    nhimProj z (Sum.inl 0) = 0 := by simp [nhimProj_def]
@[simp] theorem nhimProj_inl_one {k : ℕ} (z : SaddleCenterPhase k) :
    nhimProj z (Sum.inl 1) = 0 := by simp [nhimProj_def]
@[simp] theorem nhimProj_inr_zero {k : ℕ} (z : SaddleCenterPhase k) (j : Fin k) :
    nhimProj z (Sum.inr (j, 0)) = z (Sum.inr (j, 0)) := by simp [nhimProj_def]
@[simp] theorem nhimProj_inr_one {k : ℕ} (z : SaddleCenterPhase k) (j : Fin k) :
    nhimProj z (Sum.inr (j, 1)) = z (Sum.inr (j, 1)) := by simp [nhimProj_def]
theorem nhimProj_mem_linearNHIM {k : ℕ} (z : SaddleCenterPhase k) :
    nhimProj z ∈ linearNHIM k := by simp
section
variable {k : ℕ} (lam : ℝ) (ω : Fin k → ℝ)
theorem mem_linearStableManifold_flow_iff (t : ℝ) (z : SaddleCenterPhase k) :
    linearSaddleFlow lam ω t z ∈ linearStableManifold k ↔ z ∈ linearStableManifold k := by
  simp [Real.exp_ne_zero]
theorem mem_linearUnstableManifold_flow_iff (t : ℝ) (z : SaddleCenterPhase k) :
    linearSaddleFlow lam ω t z ∈ linearUnstableManifold k ↔ z ∈ linearUnstableManifold k := by
  simp [Real.exp_ne_zero]
theorem mem_linearNHIM_flow_iff (t : ℝ) (z : SaddleCenterPhase k) :
    linearSaddleFlow lam ω t z ∈ linearNHIM k ↔ z ∈ linearNHIM k := by
  simp [Real.exp_ne_zero]
private lemma dist_sq_linearSaddleFlow_nhimProj (z : SaddleCenterPhase k) (t : ℝ) :
    dist (linearSaddleFlow lam ω t z) (linearSaddleFlow lam ω t (nhimProj z)) ^ 2 =
      (Real.exp (lam * t) * z (Sum.inl 0)) ^ 2 + (Real.exp (-(lam * t)) * z (Sum.inl 1)) ^ 2 := by
  simp [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fintype.sum_prod_type]
private lemma tendsto_dist_nhim_of_exp (z : SaddleCenterPhase k) {F : Filter ℝ} (f : ℝ → ℝ)
    (c : ℝ) (hd : ∀ t, (Real.exp (lam * t) * z (Sum.inl 0)) ^ 2 +
      (Real.exp (-(lam * t)) * z (Sum.inl 1)) ^ 2 = (Real.exp (f t) * c) ^ 2)
    (hf : Tendsto f F atBot) : Tendsto (fun t ↦
      dist (linearSaddleFlow lam ω t z) (linearSaddleFlow lam ω t (nhimProj z))) F (𝓝 0) := by
  have h (t : ℝ) : dist (linearSaddleFlow lam ω t z) (linearSaddleFlow lam ω t (nhimProj z)) =
      Real.exp (f t) * |c| := (sq_eq_sq₀ dist_nonneg (by positivity)).mp <| by
    simpa [mul_pow, sq_abs] using (dist_sq_linearSaddleFlow_nhimProj lam ω z t).trans (hd t)
  simp_rw [h]; simpa using (Real.tendsto_exp_atBot.comp hf).mul_const |c|
end
/-- On `q = 0`, trajectories approach their NHIM projection in forward time `t → +∞`. -/
theorem tendsto_dist_nhim_linearStableManifold {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (ω : Fin k → ℝ) {z : SaddleCenterPhase k} (hz : z ∈ linearStableManifold k) : Tendsto
      (fun t ↦ dist (linearSaddleFlow lam ω t z) (linearSaddleFlow lam ω t (nhimProj z)))
      atTop (𝓝 0) := tendsto_dist_nhim_of_exp lam ω z (fun t ↦ -(lam * t)) (z (Sum.inl 1))
  (fun t ↦ by simp [(mem_linearStableManifold_iff z).mp hz])
  (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam))
/-- On `p = 0`, trajectories approach their NHIM projection in backward time `t → -∞`. -/
theorem tendsto_dist_nhim_linearUnstableManifold {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (ω : Fin k → ℝ) {z : SaddleCenterPhase k} (hz : z ∈ linearUnstableManifold k) : Tendsto
      (fun t ↦ dist (linearSaddleFlow lam ω t z) (linearSaddleFlow lam ω t (nhimProj z)))
      atBot (𝓝 0) := tendsto_dist_nhim_of_exp lam ω z (fun t ↦ lam * t) (z (Sum.inl 0))
  (fun t ↦ by simp [(mem_linearUnstableManifold_iff z).mp hz])
  (tendsto_id.const_mul_atBot hlam)

/-! ### Componentwise Lagrangian Descriptor `M_α` and Transverse Singularity -/

/-- Componentwise Lagrangian descriptor `M_α(z₀; τ) = ∫_{-τ}^τ ∑_j |ż_j|^α dt` (Eq. 231). -/
noncomputable def lagrangianDescriptor {ι : Type*} [Fintype ι]
    (φ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ)
    (z₀ : EuclideanSpace ℝ ι) (τ : ℝ) : ℝ :=
  ∫ t in (-τ)..τ, ∑ i : ι, |deriv (fun s ↦ φ s z₀ i) t| ^ α
theorem lagrangianDescriptor_def {ι : Type*} [Fintype ι]
    (φ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α : ℝ) (z₀ : EuclideanSpace ℝ ι)
    (τ : ℝ) : lagrangianDescriptor φ α z₀ τ =
      ∫ t in (-τ)..τ, ∑ i : ι, |deriv (fun s ↦ φ s z₀ i) t| ^ α := by rw [lagrangianDescriptor]
section
variable {k : ℕ} (φ : ℝ → SaddleCenterPhase k → SaddleCenterPhase k) (α : ℝ)
  (z₀ : SaddleCenterPhase k) (τ : ℝ)
/-- Hyperbolic part `M_α^hyp` of `M_α` on `SaddleCenterPhase k` (Eq. 238). -/
noncomputable def lagrangianDescriptorHyp : ℝ := ∫ t in (-τ)..τ,
  (|deriv (fun s ↦ φ s z₀ (Sum.inl 0)) t| ^ α + |deriv (fun s ↦ φ s z₀ (Sum.inl 1)) t| ^ α)
theorem lagrangianDescriptorHyp_def : lagrangianDescriptorHyp φ α z₀ τ = ∫ t in (-τ)..τ,
    (|deriv (fun s ↦ φ s z₀ (Sum.inl 0)) t| ^ α +
      |deriv (fun s ↦ φ s z₀ (Sum.inl 1)) t| ^ α) := by rw [lagrangianDescriptorHyp]
/-- Center part `M_α^cen` of `M_α` on `SaddleCenterPhase k` (Eq. 238). -/
noncomputable def lagrangianDescriptorCen : ℝ := ∫ t in (-τ)..τ, ∑ j : Fin k,
  (|deriv (fun s ↦ φ s z₀ (Sum.inr (j, 0))) t| ^ α +
    |deriv (fun s ↦ φ s z₀ (Sum.inr (j, 1))) t| ^ α)
theorem lagrangianDescriptorCen_def : lagrangianDescriptorCen φ α z₀ τ = ∫ t in (-τ)..τ,
    ∑ j : Fin k, (|deriv (fun s ↦ φ s z₀ (Sum.inr (j, 0))) t| ^ α +
      |deriv (fun s ↦ φ s z₀ (Sum.inr (j, 1))) t| ^ α) := by rw [lagrangianDescriptorCen]
end

section
variable {k : ℕ} (lam : ℝ) (ω : Fin k → ℝ)
private lemma deriv_linearSaddleFlow_coord (z₀ : SaddleCenterPhase k)
    (i : Fin 2 ⊕ (Fin k × Fin 2)) (t : ℝ) : deriv (fun s ↦ linearSaddleFlow lam ω s z₀ i) t =
      linearSaddleVectorField lam ω (linearSaddleFlow lam ω t z₀) i :=
  ((EuclideanSpace.proj i : SaddleCenterPhase k →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_linearSaddleFlow lam ω z₀ t)).deriv
private lemma continuous_ld_coord {α : ℝ} (hα : 0 < α) (z₀ : SaddleCenterPhase k)
    (i : Fin 2 ⊕ (Fin k × Fin 2)) :
    Continuous fun t ↦ |deriv (fun s ↦ linearSaddleFlow lam ω s z₀ i) t| ^ α := by
  have hc : Continuous fun t ↦ deriv (fun s ↦ linearSaddleFlow lam ω s z₀ i) t := by
    simp_rw [deriv_linearSaddleFlow_coord, linearSaddleFlow_apply]
    rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> dsimp <;> simp only [
      linearSaddleVectorField_inl_zero, linearSaddleVectorField_inl_one,
      linearSaddleVectorField_inr_zero, linearSaddleVectorField_inr_one, linearSaddleOp_inl_zero,
      linearSaddleOp_inl_one, linearSaddleOp_inr_zero, linearSaddleOp_inr_one] <;> fun_prop
  exact (continuous_abs.comp hc).rpow_const fun _ ↦ Or.inr hα.le
/-- Hyperbolic/center decomposition `M_α = M_α^hyp + M_α^cen` (Eq. 238). -/
theorem lagrangianDescriptor_split {α : ℝ} (hα : 0 < α) (z₀ : SaddleCenterPhase k) (τ : ℝ) :
    lagrangianDescriptor (linearSaddleFlow lam ω) α z₀ τ =
      lagrangianDescriptorHyp (linearSaddleFlow lam ω) α z₀ τ +
        lagrangianDescriptorCen (linearSaddleFlow lam ω) α z₀ τ := by
  let g (i) (t : ℝ) := |deriv (fun s ↦ linearSaddleFlow lam ω s z₀ i) t| ^ α
  have hc (i) : Continuous (g i) := continuous_ld_coord lam ω hα z₀ i
  have hh : IntervalIntegrable (fun t ↦ g (Sum.inl 0) t + g (Sum.inl 1) t) volume (-τ) τ :=
    ((hc _).add (hc _)).intervalIntegrable _ _
  have hcen : IntervalIntegrable (fun t ↦ ∑ j : Fin k, (g (Sum.inr (j, 0)) t +
      g (Sum.inr (j, 1)) t)) volume (-τ) τ := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [lagrangianDescriptor_def, lagrangianDescriptorHyp_def, lagrangianDescriptorCen_def,
    ← intervalIntegral.integral_add hh hcen]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp [g, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type]
theorem lagrangianDescriptorCen_mk_eq (α q₁ q₂ p₁ p₂ : ℝ) (x y : Fin k → ℝ) (τ : ℝ) :
    lagrangianDescriptorCen (linearSaddleFlow lam ω) α (mkSaddleCenterPhase q₁ p₁ x y) τ =
      lagrangianDescriptorCen (linearSaddleFlow lam ω) α (mkSaddleCenterPhase q₂ p₂ x y) τ := by
  rw [lagrangianDescriptorCen_def, lagrangianDescriptorCen_def]
  refine intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
end
private lemma integral_exp_mul_symm (c τ : ℝ) (hc : c ≠ 0) :
    ∫ t in (-τ)..τ, Real.exp (c * t) = (2 / c) * Real.sinh (c * τ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      convert ((hasDerivAt_id' t).const_mul c).exp.const_mul c⁻¹ using 1; simp; field_simp)
    ((by fun_prop : Continuous fun t ↦ Real.exp (c * t)).intervalIntegrable _ _), Real.sinh_eq]
  field_simp
private lemma rpow_abs_mul_exp {lam α : ℝ} (hlam : 0 < lam) (x c : ℝ) :
    |lam * (Real.exp c * x)| ^ α = (lam ^ α * |x| ^ α) * Real.exp (α * c) := by
  rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    Real.mul_rpow (mul_nonneg hlam.le (Real.exp_pos _).le) (abs_nonneg _),
    Real.mul_rpow hlam.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
/-- Exact formula `M_α^hyp(z₀; τ) = (2 λ^(α - 1) / α) sinh(α λ τ) (|q|ᵅ + |p|ᵅ)` (Eq. 246). -/
theorem lagrangianDescriptorHyp_eq {k : ℕ} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (ω : Fin k → ℝ) (z₀ : SaddleCenterPhase k) (τ : ℝ) :
    lagrangianDescriptorHyp (linearSaddleFlow lam ω) α z₀ τ =
      (2 * lam ^ (α - 1) / α) * Real.sinh (α * lam * τ) *
        (|z₀ (Sum.inl 0)| ^ α + |z₀ (Sum.inl 1)| ^ α) := by
  have h0 (t : ℝ) : |deriv (fun s ↦ linearSaddleFlow lam ω s z₀ (Sum.inl 0)) t| ^ α =
      (lam ^ α * |z₀ (Sum.inl 0)| ^ α) * Real.exp (α * lam * t) := by
    rw [deriv_linearSaddleFlow_coord, linearSaddleVectorField_inl_zero, linearSaddleFlow_apply,
      linearSaddleOp_inl_zero, rpow_abs_mul_exp hlam]; congr 2; ring
  have h1 (t : ℝ) : |deriv (fun s ↦ linearSaddleFlow lam ω s z₀ (Sum.inl 1)) t| ^ α =
      (lam ^ α * |z₀ (Sum.inl 1)| ^ α) * Real.exp (-(α * lam) * t) := by
    rw [deriv_linearSaddleFlow_coord, linearSaddleVectorField_inl_one, linearSaddleFlow_apply,
      linearSaddleOp_inl_one, neg_mul, abs_neg, rpow_abs_mul_exp hlam]; congr 2; ring
  have hne : α * lam ≠ 0 := (mul_pos hα hlam).ne'
  rw [lagrangianDescriptorHyp_def, intervalIntegral.integral_congr fun t _ ↦ by rw [h0 t, h1 t],
    intervalIntegral.integral_add ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_symm (α * lam) τ hne,
    integral_exp_mul_symm (-(α * lam)) τ (neg_ne_zero.mpr hne), neg_mul, Real.sinh_neg,
    Real.rpow_sub_one hlam.ne']; field_simp
/-- Transverse derivative `(d/dq)|q|^α = α sgn(q) |q|^(α - 1)` for `q ≠ 0` (Eq. 252). -/
theorem hasDerivAt_abs_rpow (α : ℝ) {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ α) (α * Real.sign q * |q| ^ (α - 1)) q := by
  rcases hq.lt_or_gt with hlt | hgt
  · refine (((Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hq))).comp q
      (hasDerivAt_id q).neg).congr_of_eventuallyEq ((gt_mem_nhds hlt).mono fun x (hx : x < 0) ↦
        by dsimp; rw [abs_of_neg hx])).congr_deriv ?_
    rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · refine ((Real.hasDerivAt_rpow_const (Or.inl hq)).congr_of_eventuallyEq ((lt_mem_nhds hgt).mono
      fun x (hx : 0 < x) ↦ by dsimp; rw [abs_of_pos hx])).congr_deriv ?_
    rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
private lemma lagrangianDescriptor_mk {k : ℕ} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (ω : Fin k → ℝ) (q p : ℝ) (x y : Fin k → ℝ) (τ : ℝ) :
    lagrangianDescriptor (linearSaddleFlow lam ω) α (mkSaddleCenterPhase q p x y) τ =
      (2 * lam ^ (α - 1) / α) * Real.sinh (α * lam * τ) * (|q| ^ α + |p| ^ α) +
        lagrangianDescriptorCen (linearSaddleFlow lam ω) α (mkSaddleCenterPhase 0 0 x y) τ := by
  rw [lagrangianDescriptor_split lam ω hα, lagrangianDescriptorHyp_eq hlam hα,
    mkSaddleCenterPhase_inl_zero, mkSaddleCenterPhase_inl_one,
    lagrangianDescriptorCen_mk_eq lam ω α q 0 p 0 x y τ]
/-- Transverse `q`-derivative of `M_α` away from `{q = 0}` (Eq. 252). -/
theorem hasDerivAt_lagrangianDescriptor_q {k : ℕ} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (ω : Fin k → ℝ) {q : ℝ} (hq : q ≠ 0) (p : ℝ) (x y : Fin k → ℝ) (τ : ℝ) :
    HasDerivAt (fun q' ↦ lagrangianDescriptor (linearSaddleFlow lam ω) α
        (mkSaddleCenterPhase q' p x y) τ)
      (2 * lam ^ (α - 1) * Real.sinh (α * lam * τ) * Real.sign q * |q| ^ (α - 1)) q := by
  simp_rw [lagrangianDescriptor_mk hlam hα]
  refine ((((hasDerivAt_abs_rpow α hq).add_const (|p| ^ α)).const_mul
    ((2 * lam ^ (α - 1) / α) * Real.sinh (α * lam * τ))).add_const _).congr_deriv ?_; field_simp
/-- Transverse `p`-derivative of `M_α` away from `{p = 0}`. -/
theorem hasDerivAt_lagrangianDescriptor_p {k : ℕ} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (ω : Fin k → ℝ) (q : ℝ) {p : ℝ} (hp : p ≠ 0) (x y : Fin k → ℝ) (τ : ℝ) :
    HasDerivAt (fun p' ↦ lagrangianDescriptor (linearSaddleFlow lam ω) α
        (mkSaddleCenterPhase q p' x y) τ)
      (2 * lam ^ (α - 1) * Real.sinh (α * lam * τ) * Real.sign p * |p| ^ (α - 1)) p := by
  simp_rw [lagrangianDescriptor_mk hlam hα]
  refine ((((hasDerivAt_abs_rpow α hp).const_add (|q| ^ α)).const_mul
    ((2 * lam ^ (α - 1) / α) * Real.sinh (α * lam * τ))).add_const _).congr_deriv ?_; field_simp
private lemma tendsto_abs_deriv_ld {lam α τ : ℝ} (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : 0 < τ) {f : ℝ → ℝ} (hf : ∀ x ≠ 0, HasDerivAt f
      (2 * lam ^ (α - 1) * Real.sinh (α * lam * τ) * Real.sign x * |x| ^ (α - 1)) x) :
    Tendsto (fun x : ℝ ↦ |deriv f x|) (𝓝[≠] 0) atTop := by
  have hc : 0 < 2 * lam ^ (α - 1) * Real.sinh (α * lam * τ) :=
    mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity))
  refine (((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα1)).comp
    tendsto_abs_nhdsNE_zero).const_mul_atTop hc).congr'
      (eventually_nhdsWithin_of_forall fun x (hx : x ≠ 0) ↦ ?_)
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [(hf x hx).deriv, abs_mul,
    abs_of_pos hc, h, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)]
/-- Divergence `|∂_q M_α| → ∞` as `q → 0` (`q ≠ 0`) across `{q = 0}` for `0 < α < 1`. -/
theorem tendsto_abs_deriv_lagrangianDescriptor_q {k : ℕ} {lam α τ : ℝ} (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) (ω : Fin k → ℝ) (p : ℝ) (x y : Fin k → ℝ) :
    Tendsto (fun q : ℝ ↦ |deriv (fun q' ↦ lagrangianDescriptor (linearSaddleFlow lam ω) α
        (mkSaddleCenterPhase q' p x y) τ) q|) (𝓝[≠] 0) atTop :=
  tendsto_abs_deriv_ld hlam hα0 hα1 hτ fun _ hq ↦
    hasDerivAt_lagrangianDescriptor_q hlam hα0 ω hq p x y τ
/-- Divergence `|∂_p M_α| → ∞` as `p → 0` (`p ≠ 0`) across `{p = 0}` for `0 < α < 1`. -/
theorem tendsto_abs_deriv_lagrangianDescriptor_p {k : ℕ} {lam α τ : ℝ} (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) (ω : Fin k → ℝ) (q : ℝ) (x y : Fin k → ℝ) :
    Tendsto (fun p : ℝ ↦ |deriv (fun p' ↦ lagrangianDescriptor (linearSaddleFlow lam ω) α
        (mkSaddleCenterPhase q p' x y) τ) p|) (𝓝[≠] 0) atTop :=
  tendsto_abs_deriv_ld hlam hα0 hα1 hτ fun _ hp ↦
    hasDerivAt_lagrangianDescriptor_p hlam hα0 ω q hp x y τ

/-! ### One-Sided Finite Differences (Eqs. 651-655) and Passage Time (Eqs. 730-739) -/

/-- Forward one-sided finite difference `D_h^+ G = (G(z + h e) - G(z)) / h` (Eq. 651). -/
noncomputable def oneSidedDiffFwd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → ℝ) (z e : E) (h : ℝ) : ℝ := (G (z + h • e) - G z) / h
theorem oneSidedDiffFwd_def {E : Type*} [AddCommGroup E] [Module ℝ E] (G : E → ℝ) (z e : E)
    (h : ℝ) : oneSidedDiffFwd G z e h = (G (z + h • e) - G z) / h := by rw [oneSidedDiffFwd]
/-- Backward one-sided finite difference `D_h^- G = (G(z) - G(z - h e)) / h` (Eq. 652). -/
noncomputable def oneSidedDiffBwd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → ℝ) (z e : E) (h : ℝ) : ℝ := (G z - G (z - h • e)) / h
theorem oneSidedDiffBwd_def {E : Type*} [AddCommGroup E] [Module ℝ E] (G : E → ℝ) (z e : E)
    (h : ℝ) : oneSidedDiffBwd G z e h = (G z - G (z - h • e)) / h := by rw [oneSidedDiffBwd]
/-- If `G` is differentiable at `z`, then `D_h^+ G - D_h^- G → 0` as `h → 0` (Sec. 6, l. 655). -/
theorem tendsto_oneSidedDiffFwd_sub_oneSidedDiffBwd_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {z : E}
    (hG : DifferentiableAt ℝ G z) (e : E) :
    Tendsto (fun h ↦ oneSidedDiffFwd G z e h - oneSidedDiffBwd G z e h) (𝓝[≠] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun t : ℝ ↦ G (z + t • e)) (fderiv ℝ G z e) 0 :=
    (by simpa using hG.hasFDerivAt : HasFDerivAt G (fderiv ℝ G z) (z + (0 : ℝ) • e)
      ).comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
  have hfwd : Tendsto (oneSidedDiffFwd G z e) (𝓝[≠] 0) (𝓝 (fderiv ℝ G z e)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun h ↦ by
      simp [slope_def_field, oneSidedDiffFwd_def]
  have hbwd : Tendsto (oneSidedDiffBwd G z e) (𝓝[≠] 0) (𝓝 (fderiv ℝ G z e)) := (hfwd.comp
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ h ↦ neg_ne_zero.mpr h⟩)).congr fun h ↦ by
    simp only [Function.comp_apply, oneSidedDiffFwd_def, oneSidedDiffBwd_def, neg_smul,
      ← sub_eq_add_neg]; ring
  simpa using hfwd.sub hbwd
/-- For `G(q) = |q|^α` at `0`, `D_h^+ G - D_h^- G = 2 h^(α - 1)` for `h > 0` (`α > 0`). -/
theorem oneSidedDiffFwd_sub_oneSidedDiffBwd_abs_rpow {α h : ℝ} (hα : 0 < α) (hh : 0 < h) :
    oneSidedDiffFwd (fun q : ℝ ↦ |q| ^ α) 0 1 h -
        oneSidedDiffBwd (fun q : ℝ ↦ |q| ^ α) 0 1 h = 2 * h ^ (α - 1) := by
  simp only [oneSidedDiffFwd_def, oneSidedDiffBwd_def, smul_eq_mul, mul_one, zero_add, zero_sub,
    abs_zero, Real.zero_rpow hα.ne', abs_neg, abs_of_pos hh, sub_zero, zero_sub,
    ← Real.rpow_sub_one hh.ne', neg_div]; ring
/-- For `0 < α < 1`, `D_h^+ (|·|^α) - D_h^- (|·|^α) → +∞` as `h → 0⁺` (Sec. 6, l. 655). -/
theorem tendsto_oneSidedDiffFwd_sub_oneSidedDiffBwd_abs_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun h : ℝ ↦ oneSidedDiffFwd (fun q : ℝ ↦ |q| ^ α) 0 1 h -
        oneSidedDiffBwd (fun q : ℝ ↦ |q| ^ α) 0 1 h) (𝓝[>] 0) atTop :=
  ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα1)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).congr' (eventually_nhdsWithin_of_forall fun _ hh ↦
      (oneSidedDiffFwd_sub_oneSidedDiffBwd_abs_rpow hα0 hh).symm)
/-- Local passage time `√I exp(Λ t) = C ↔ t = Λ⁻¹ log (C / √I)` (Eqs. 730-735). -/
theorem localPassageTime_eq {I C Λ t : ℝ} (hI : 0 < I) (hC : 0 < C) (hΛ : 0 < Λ) :
    Real.sqrt I * Real.exp (Λ * t) = C ↔ t = Λ⁻¹ * Real.log (C / Real.sqrt I) := by
  have hsI := Real.sqrt_pos.mpr hI; rw [mul_comm (Real.sqrt I), ← eq_div_iff hsI.ne']
  exact ⟨fun h ↦ by rw [← h, Real.log_exp, inv_mul_cancel_left₀ hΛ.ne'],
    fun ht ↦ by rw [ht, mul_inv_cancel_left₀ hΛ.ne', Real.exp_log (div_pos hC hsI)]⟩
/-- Local amplification `exp(Λ t) = C I^(-1/2)` when `√I exp(Λ t) = C` (Eq. 737). -/
theorem localPassageAmp_eq {I C Λ t : ℝ} (hI : 0 < I) (h : Real.sqrt I * Real.exp (Λ * t) = C) :
    Real.exp (Λ * t) = C * I ^ (-(1 / 2 : ℝ)) := by
  rw [(eq_div_iff (Real.sqrt_pos.mpr hI).ne').mpr ((mul_comm (Real.exp (Λ * t)) _).trans h),
    div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hI.le]
end Papers.arxiv_2609_14378
