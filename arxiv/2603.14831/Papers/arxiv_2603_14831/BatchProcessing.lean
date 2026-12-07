module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Bosca, Robert Ghrist, "Neural
   Networks as Local-to-Global Computations", arXiv:2603.14831,
   https://arxiv.org/abs/2603.14831v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cellular.GraphSheaf
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.LossAndPotentials
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.Calculus.Gradient

/-!
# Batch Processing Equivalence and Nonlinear Sheaf Laplacians

Formalizes two extensions of the neural cellular sheaf framework from `arXiv:2603.14831`:

1. **Batch processing and `M`-parallel-edge equivalence**: column extraction (`matCol`, `ofCols`),
   Frobenius decompositions, ReLU Hadamard masking `batchReluMask Z ⊙ Z`, `BatchState` and
   `batchCoboundary`, the `M`-parallel-edge sheaf `parallelBatchSheaf`, exact equivalence with `M`
   coupled `stateNeuralSheaf` instances, forward-pass cocycles, and Frobenius weight/bias gradients.
2. **Nonlinear sheaf Laplacians**: `nonlinearEnergy F f`, `nonlinearLaplacian F gradF`, local
   vertexwise formulas, chain-rule gradient identity, quadratic reduction, subdifferential /
   conservative-field lift `nonlinearLaplacianSet`, and neural training instantiations (`L²`, `L¹`,
   `p`-norm, Huber, softmax/sigmoid cross-entropy cancellations).

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  `\label{subsec:batch}`, `\label{eq:ce-simplification}`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Function MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2603_14831

/-! ## 1. Matrix Column Helpers and Frobenius Decomposition -/

section MatrixColumnHelpers
section GenericMatrix
variable {m n : Type*}

/-- Extract column `j` of a real matrix `A` as a vector in `EuclideanSpace ℝ m`. -/
noncomputable def matCol (A : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ A i j)
theorem matCol_def (A : Matrix m n ℝ) (j : n) :
    matCol A j = WithLp.toLp 2 (fun i ↦ A i j) := by rfl
@[simp, grind =] theorem matCol_apply (A : Matrix m n ℝ) (j : n) (i : m) :
    (matCol A j).ofLp i = A i j := by rfl

/-- Assemble a matrix from an indexed family of column vectors in `EuclideanSpace ℝ m`. -/
noncomputable def ofCols (cols : n → EuclideanSpace ℝ m) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (cols j).ofLp i
theorem ofCols_def (cols : n → EuclideanSpace ℝ m) :
    ofCols cols = Matrix.of fun i j ↦ (cols j).ofLp i := by rfl
@[simp, grind =] theorem ofCols_apply (cols : n → EuclideanSpace ℝ m) (i : m) (j : n) :
    ofCols cols i j = (cols j).ofLp i := by rfl
@[simp] theorem ofCols_matCol (A : Matrix m n ℝ) : ofCols (matCol A) = A := by ext i j; rfl
@[simp] theorem matCol_ofCols (cols : n → EuclideanSpace ℝ m) :
    matCol (ofCols cols) = cols := by ext j i; rfl
@[simp] theorem matCol_zero (j : n) : matCol (0 : Matrix m n ℝ) j = 0 := by ext i; simp
@[simp] theorem matCol_add (A B : Matrix m n ℝ) (j : n) :
    matCol (A + B) j = matCol A j + matCol B j := by ext i; simp
@[simp] theorem matCol_sub (A B : Matrix m n ℝ) (j : n) :
    matCol (A - B) j = matCol A j - matCol B j := by ext i; simp
@[simp] theorem matCol_neg (A : Matrix m n ℝ) (j : n) :
    matCol (-A) j = -matCol A j := by ext i; simp
@[simp] theorem matCol_smul (r : ℝ) (A : Matrix m n ℝ) (j : n) :
    matCol (r • A) j = r • matCol A j := by ext i; simp

/-- Frobenius inner product decomposes as the sum of columnwise Euclidean inner products. -/
theorem frobenius_inner_eq_sum_matCol [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = ∑ j : n, inner ℝ (matCol A j) (matCol B j) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matCol_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Squared Frobenius norm decomposes as the sum of squared column Euclidean norms. -/
theorem frobenius_norm_sq_eq_sum_matCol [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j : n, ‖matCol A j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_sum_matCol]
  exact Finset.sum_congr rfl fun j _ ↦ real_inner_self_eq_norm_sq _

/-- Isometric flattening between `Matrix m n ℝ` and `EuclideanSpace ℝ (m × n)`. -/
noncomputable def matToEuclid (A : Matrix m n ℝ) : EuclideanSpace ℝ (m × n) :=
  WithLp.toLp 2 fun p ↦ A p.1 p.2
/-- Inverse unflattening from `EuclideanSpace ℝ (m × n)` to `Matrix m n ℝ`. -/
noncomputable def euclidToMat (v : EuclideanSpace ℝ (m × n)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ v.ofLp (i, j)
@[simp, grind =] theorem matToEuclid_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    (matToEuclid A).ofLp (i, j) = A i j := by rfl
@[simp, grind =] theorem euclidToMat_apply (v : EuclideanSpace ℝ (m × n)) (i : m) (j : n) :
    euclidToMat v i j = v.ofLp (i, j) := by rfl
@[simp] theorem euclidToMat_matToEuclid (A : Matrix m n ℝ) :
    euclidToMat (matToEuclid A) = A := by ext i j; rfl
@[simp] theorem matToEuclid_euclidToMat (v : EuclideanSpace ℝ (m × n)) :
    matToEuclid (euclidToMat v) = v := by ext p; rfl
@[simp] theorem matToEuclid_sub (A B : Matrix m n ℝ) :
    matToEuclid (A - B) = matToEuclid A - matToEuclid B := by ext ⟨i, j⟩; simp

theorem norm_matToEuclid [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ‖matToEuclid A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, frobenius_norm_sq_eq_sum_matCol,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]

end GenericMatrix

/-- Column `j` of a matrix product `W * A` is `toEuclideanLinear W (matCol A j)`. -/
@[simp] theorem matCol_mul {p q n : Type*} [Fintype q] (W : Matrix p q ℝ) (A : Matrix q n ℝ)
    (j : n) : matCol (W * A) j = toEuclideanLinear W (matCol A j) := by
  ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Columnwise application of a map `φ : ℝⁿ → ℝⁿ` to a batch matrix `Z ∈ ℝ^{n × M}`. -/
noncomputable def batchColMap {n M : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin M) ℝ) : Matrix (Fin n) (Fin M) ℝ :=
  ofCols fun m ↦ φ (matCol Z m)
theorem batchColMap_def {n M : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin M) ℝ) : batchColMap φ Z = ofCols fun m ↦ φ (matCol Z m) := by rfl
@[simp, grind =] theorem batchColMap_apply {n M : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin M) ℝ) (i : Fin n) (m : Fin M) :
    batchColMap φ Z i m = (φ (matCol Z m)).ofLp i := by rfl
@[simp] theorem matCol_batchColMap {n M : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin M) ℝ) (m : Fin M) :
    matCol (batchColMap φ Z) m = φ (matCol Z m) := by ext i; rfl
@[simp] theorem batchColMap_id {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) :
    batchColMap id Z = Z := by ext i m; rfl

end MatrixColumnHelpers

/-! ## 2. Batch Extended Matrices, ReLU Mask, and Hadamard Masking -/

section BatchMaskAndExt

/-- All-ones matrix `1_{n × M} ∈ ℝ^{n × M}`. -/
noncomputable def onesMat (n M : ℕ) : Matrix (Fin n) (Fin M) ℝ := Matrix.of fun _ _ ↦ 1
@[simp, grind =] theorem onesMat_apply (n M : ℕ) (i : Fin n) (m : Fin M) :
    onesMat n M i m = 1 := by rfl
@[simp] theorem matCol_onesMat (n M : ℕ) (m : Fin M) :
    matCol (onesMat n M) m = onesVec n := by ext i; simp

section ExtAndProj
variable {m n M : ℕ}

/-- Row-concatenated extended batch matrix `(A ; C) ∈ ℝ^{(m + n) × M}`. -/
noncomputable def batchExtMat (A : Matrix (Fin m) (Fin M) ℝ) (C : Matrix (Fin n) (Fin M) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin M) ℝ := Matrix.of (Sum.elim A C)
theorem batchExtMat_def (A : Matrix (Fin m) (Fin M) ℝ) (C : Matrix (Fin n) (Fin M) ℝ) :
    batchExtMat A C = Matrix.of (Sum.elim A C) := by rfl
@[simp, grind =] theorem batchExtMat_apply_inl (A : Matrix (Fin m) (Fin M) ℝ)
    (C : Matrix (Fin n) (Fin M) ℝ) (i : Fin m) (j : Fin M) :
    batchExtMat A C (Sum.inl i) j = A i j := by rfl
@[simp, grind =] theorem batchExtMat_apply_inr (A : Matrix (Fin m) (Fin M) ℝ)
    (C : Matrix (Fin n) (Fin M) ℝ) (i : Fin n) (j : Fin M) :
    batchExtMat A C (Sum.inr i) j = C i j := by rfl
@[simp] theorem matCol_batchExtMat (A : Matrix (Fin m) (Fin M) ℝ)
    (C : Matrix (Fin n) (Fin M) ℝ) (j : Fin M) :
    matCol (batchExtMat A C) j = extVec (matCol A j) (matCol C j) := by ext (i | i) <;> simp

/-- Projection `P_{m × M}` onto the first `m` rows of a row-block batch matrix. -/
noncomputable def batchProjFirst (E : Matrix (Fin m ⊕ Fin n) (Fin M) ℝ) :
    Matrix (Fin m) (Fin M) ℝ := Matrix.of fun i j ↦ E (Sum.inl i) j
@[simp, grind =] theorem batchProjFirst_apply (E : Matrix (Fin m ⊕ Fin n) (Fin M) ℝ)
    (i : Fin m) (j : Fin M) : batchProjFirst E i j = E (Sum.inl i) j := by rfl
@[simp] theorem batchProjFirst_batchExtMat (A : Matrix (Fin m) (Fin M) ℝ)
    (C : Matrix (Fin n) (Fin M) ℝ) : batchProjFirst (batchExtMat A C) = A := by ext i j; rfl
@[simp] theorem matCol_batchProjFirst (E : Matrix (Fin m ⊕ Fin n) (Fin M) ℝ) (j : Fin M) :
    matCol (batchProjFirst E) j = projFirstLinear (matCol E j) := by ext i; simp

/-- Extended weight matrix times extended batch activation adds the broadcast bias columnwise. -/
theorem extWeightMatrix_mul_batchExtMat_ones (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin M) ℝ) :
    extWeightMatrix W b * batchExtMat A (onesMat n M) =
      W * A + Matrix.of fun i _ ↦ b.ofLp i := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, extWeightMatrix_apply_inl,
    extWeightMatrix_apply_inr, batchExtMat_apply_inl, batchExtMat_apply_inr, onesMat_apply,
    Matrix.add_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp

/-- Column `j` of `extWeightMatrix W b * batchExtMat A (onesMat n M)` matches `extWeightLinear`.
-/
theorem matCol_extWeightMatrix_mul_batchExtMat_ones (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin M) ℝ) (j : Fin M) :
    matCol (extWeightMatrix W b * batchExtMat A (onesMat n M)) j =
      extWeightLinear W b (extVec (matCol A j) (onesVec n)) := by
  rw [extWeightLinear_extVec_ones, extWeightMatrix_mul_batchExtMat_ones]
  ext i; simp [Matrix.mulVec, dotProduct]

end ExtAndProj

/-- Batch ReLU mask matrix `MASK^Z ∈ {0, 1}^{n × M}` with `1` where `Z_{im} ≥ 0`. -/
noncomputable def batchReluMask {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ) :
    Matrix (Fin n) (Fin M) ℝ := Matrix.of fun i m ↦ if 0 ≤ Z i m then 1 else 0

section ReluMaskLemmas
variable {n M : ℕ} (Z : Matrix (Fin n) (Fin M) ℝ)

theorem batchReluMask_def :
    batchReluMask Z = Matrix.of fun i m ↦ if 0 ≤ Z i m then 1 else 0 := by rfl
@[simp, grind =] theorem batchReluMask_apply (i : Fin n) (m : Fin M) :
    batchReluMask Z i m = if 0 ≤ Z i m then 1 else 0 := by rfl
@[simp] theorem batchReluMask_hadamard_self :
    batchReluMask Z ⊙ batchReluMask Z = batchReluMask Z := by
  ext i m; by_cases h : 0 ≤ Z i m <;> simp [h]

/-- Entrywise evaluation of the Hadamard ReLU product `batchReluMask Z ⊙ Z`. -/
theorem batchReluMask_hadamard_apply (i : Fin n) (m : Fin M) :
    (batchReluMask Z ⊙ Z) i m = reluScalar (Z i m) := by
  rw [Matrix.hadamard_apply, batchReluMask_apply]
  by_cases h : 0 ≤ Z i m
  · simp [h, reluScalar_of_nonneg h]
  · simp [h, reluScalar_of_neg (lt_of_not_ge h)]

/-- Column `m` of `batchReluMask Z ⊙ Z` equals `reluLinear` with sample `m`'s sign pattern. -/
theorem matCol_batchReluMask_hadamard_eq_reluLinear (m : Fin M) :
    matCol (batchReluMask Z ⊙ Z) m = reluLinear (fun i ↦ decide (0 ≤ Z i m)) (matCol Z m) := by
  ext i; rw [matCol_apply, batchReluMask_hadamard_apply, reluLinear_apply]
  by_cases h : 0 ≤ Z i m
  · simp [h, reluScalar_of_nonneg h]
  · simp [h, reluScalar_of_neg (lt_of_not_ge h)]

/-- Column `m` of `batchReluMask Z ⊙ Z` equals `reluVec (matCol Z m)`. -/
@[simp] theorem matCol_batchReluMask_hadamard (m : Fin M) :
    matCol (batchReluMask Z ⊙ Z) m = reluVec (matCol Z m) := by
  ext i; rw [matCol_apply, batchReluMask_hadamard_apply, reluVec_apply, matCol_apply]

end ReluMaskLemmas
end BatchMaskAndExt

/-! ## 3. Batch Sheaf, `M`-Parallel-Edge Equivalence, and Weight Gradients -/

section BatchSheafAndParallel

private def localVertexEquiv (k : ℕ) : NeuralVertex k ≃ Unit ⊕ Fin (k + 1) ⊕ Fin k ⊕ Unit where
  toFun
    | .vx => .inl () | .vz ℓ => .inr (.inl ℓ)
    | .va ℓ => .inr (.inr (.inl ℓ)) | .vy => .inr (.inr (.inr ()))
  invFun
    | .inl () => .vx | .inr (.inl ℓ) => .vz ℓ
    | .inr (.inr (.inl ℓ)) => .va ℓ | .inr (.inr (.inr ())) => .vy
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ℓ | ℓ | ⟨⟩ <;> rfl
private def localEdgeEquiv (k : ℕ) : NeuralEdge k ≃ Fin (k + 1) ⊕ Fin k ⊕ Unit where
  toFun | .ew ℓ => .inl ℓ | .ea ℓ => .inr (.inl ℓ) | .ey => .inr (.inr ())
  invFun | .inl ℓ => .ew ℓ | .inr (.inl ℓ) => .ea ℓ | .inr (.inr ()) => .ey
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ℓ | ℓ | ⟨⟩ <;> rfl
private def localRedEdgeEquiv (k : ℕ) : ReducedEdge k ≃ Fin (k + 1) ⊕ Fin k where
  toFun | .rw ℓ => .inl ℓ | .ra ℓ => .inr ℓ
  invFun | .inl ℓ => .rw ℓ | .inr ℓ => .ra ℓ
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ℓ | ℓ <;> rfl

private lemma sum_neuralVertex {k : ℕ} {α : Type*} [AddCommMonoid α] (f : NeuralVertex k → α) :
    ∑ v : NeuralVertex k, f v =
      f .vx + (∑ ℓ : Fin (k + 1), f (.vz ℓ)) + (∑ ℓ : Fin k, f (.va ℓ)) + f .vy := by
  rw [Fintype.sum_equiv (localVertexEquiv k) f (fun s ↦ f ((localVertexEquiv k).symm s))
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, add_assoc]; rfl
private lemma sum_neuralEdge {k : ℕ} {α : Type*} [AddCommMonoid α] (f : NeuralEdge k → α) :
    ∑ e : NeuralEdge k, f e =
      (∑ ℓ : Fin (k + 1), f (.ew ℓ)) + (∑ ℓ : Fin k, f (.ea ℓ)) + f .ey := by
  rw [Fintype.sum_equiv (localEdgeEquiv k) f (fun s ↦ f ((localEdgeEquiv k).symm s))
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, add_assoc]; rfl
private lemma sum_reducedEdge {k : ℕ} {α : Type*} [AddCommMonoid α] (f : ReducedEdge k → α) :
    ∑ e : ReducedEdge k, f e = (∑ ℓ : Fin (k + 1), f (.rw ℓ)) + ∑ ℓ : Fin k, f (.ra ℓ) := by
  rw [Fintype.sum_equiv (localRedEdgeEquiv k) f (fun s ↦ f ((localRedEdgeEquiv k).symm s))
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type]; rfl

/-- Free batch coordinates `(Z^{(1)}, A^{(1)}, ..., A^{(k)}, Z^{(k+1)}, YHat)` for batch size
`M`. -/
@[ext] structure BatchState {k : ℕ} (widths : Fin (k + 2) → ℕ) (M : ℕ) : Type where
  /-- Batch pre-activation matrices `Z^{(ℓ+1)} ∈ ℝ^{n_{ℓ+1} × M}`. -/
  Z : ∀ ℓ : Fin (k + 1), Matrix (Fin (widths ℓ.succ)) (Fin M) ℝ
  /-- Batch post-activation matrices `A^{(ℓ)} ∈ ℝ^{n_ℓ × M}` for hidden layers `1 .. k`. -/
  A : ∀ ℓ : Fin k, Matrix (Fin (widths ℓ.castSucc.succ)) (Fin M) ℝ
  /-- Batch output prediction matrix `YHat ∈ ℝ^{n_{k+1} × M}`. -/
  YHat : Matrix (Fin (widths (Fin.last (k + 1)))) (Fin M) ℝ

namespace BatchState
variable {k M : ℕ} {widths : Fin (k + 2) → ℕ}

/-- Extract sample `m`'s single-input free coordinates from a `BatchState`. -/
noncomputable def colFree (S : BatchState widths M) (m : Fin M) : FreeCoords widths :=
  mkFreeCoords (fun ℓ ↦ matCol (S.Z ℓ) m) (fun ℓ ↦ matCol (S.A ℓ) m) (matCol S.YHat m)
/-- Assemble a `BatchState` from `M` single-sample `FreeCoords` vectors. -/
noncomputable def ofCols (cols : Fin M → FreeCoords widths) : BatchState widths M where
  Z ℓ := Papers.arxiv_2603_14831.ofCols fun m ↦ (cols m) (.ew ℓ)
  A ℓ := Papers.arxiv_2603_14831.ofCols fun m ↦ (cols m) (.ea ℓ)
  YHat := Papers.arxiv_2603_14831.ofCols fun m ↦ (cols m) .ey
/-- Sample `m`'s activation pattern induced by the pre-activation columns of `S`. -/
noncomputable def pattern (S : BatchState widths M) (m : Fin M) : ActPattern widths :=
  patternOfPreAct (fun ℓ ↦ matCol (S.Z ℓ.castSucc) m)

@[simp] theorem colFree_ew (S : BatchState widths M) (m : Fin M) (ℓ : Fin (k + 1)) :
    S.colFree m (.ew ℓ) = matCol (S.Z ℓ) m := by simp [colFree]
@[simp] theorem colFree_ea (S : BatchState widths M) (m : Fin M) (ℓ : Fin k) :
    S.colFree m (.ea ℓ) = matCol (S.A ℓ) m := by simp [colFree]
@[simp] theorem colFree_ey (S : BatchState widths M) (m : Fin M) :
    S.colFree m .ey = matCol S.YHat m := by simp [colFree]
@[simp] theorem colFree_ofCols (cols : Fin M → FreeCoords widths) (m : Fin M) :
    (BatchState.ofCols cols).colFree m = cols m := by ext e : 1; cases e <;> simp [colFree, ofCols]
@[simp] theorem ofCols_colFree (S : BatchState widths M) :
    BatchState.ofCols S.colFree = S := by ext ℓ i m <;> simp [ofCols]
theorem pattern_apply (S : BatchState widths M) (m : Fin M) (ℓ : Fin k)
    (j : Fin (widths ℓ.castSucc.succ)) :
    S.pattern m ℓ j = decide (0 ≤ (S.Z ℓ.castSucc) j m) := by simp [pattern]

end BatchState

/-- Batch coboundary `δ_batch` (`tgt - src`, matching `CellularSheaf.Sheaf.coboundary`). -/
noncomputable def batchCoboundary {k : ℕ} (N : ReLUNetwork k) {M : ℕ}
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ)
    (φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (S : BatchState N.widths M) : ∀ e : NeuralEdge k, Matrix (EdgeStalkIdx N.widths e) (Fin M) ℝ
  | .ew ℓ => Fin.cases (motive := fun ℓ : Fin (k + 1) ↦ Matrix (Fin (N.widths ℓ.succ)) (Fin M) ℝ)
      (S.Z 0 - extWeightMatrix (N.weights 0) (N.biases 0) *
        (batchExtMat X (onesMat (N.widths 1) M) :
          Matrix (Fin (N.widths (Fin.castSucc 0)) ⊕ Fin (N.widths (Fin.succ 0))) (Fin M) ℝ))
      (fun j ↦ S.Z j.succ - extWeightMatrix (N.weights j.succ) (N.biases j.succ) *
        (batchExtMat (S.A j) (onesMat (N.widths j.succ.succ) M) :
          Matrix (Fin (N.widths j.succ.castSucc) ⊕ Fin (N.widths j.succ.succ)) (Fin M) ℝ)) ℓ
  | .ea ℓ => S.A ℓ - batchReluMask (S.Z ℓ.castSucc) ⊙ S.Z ℓ.castSucc
  | .ey => S.YHat - batchColMap φ (S.Z (Fin.last k))

/-- Total Frobenius batch discrepancy energy `∑ e, ‖batchCoboundary N X φ S e‖²`. -/
noncomputable def batchDiscord {k : ℕ} (N : ReLUNetwork k) {M : ℕ}
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ)
    (φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (S : BatchState N.widths M) : ℝ :=
  ∑ e : NeuralEdge k, ‖batchCoboundary N X φ S e‖ ^ 2

section BatchCoboundarySimp
variable {k M : ℕ} (N : ReLUNetwork k) (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ)
variable (φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
  EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) (S : BatchState N.widths M)

@[simp] theorem batchCoboundary_ew_zero :
    batchCoboundary N X φ S (.ew 0) = S.Z 0 - extWeightMatrix (N.weights 0) (N.biases 0) *
      (batchExtMat X (onesMat (N.widths 1) M) :
        Matrix (Fin (N.widths (Fin.castSucc 0)) ⊕ Fin (N.widths (Fin.succ 0))) (Fin M) ℝ) := by rfl
@[simp] theorem batchCoboundary_ew_succ (j : Fin k) :
    batchCoboundary N X φ S (.ew j.succ) =
      S.Z j.succ - extWeightMatrix (N.weights j.succ) (N.biases j.succ) *
        (batchExtMat (S.A j) (onesMat (N.widths j.succ.succ) M) : Matrix
          (Fin (N.widths j.succ.castSucc) ⊕ Fin (N.widths j.succ.succ)) (Fin M) ℝ) := by rfl
@[simp] theorem batchCoboundary_ea (ℓ : Fin k) : batchCoboundary N X φ S (.ea ℓ) =
    S.A ℓ - batchReluMask (S.Z ℓ.castSucc) ⊙ S.Z ℓ.castSucc := by rfl
@[simp] theorem batchCoboundary_ey :
    batchCoboundary N X φ S .ey = S.YHat - batchColMap φ (S.Z (Fin.last k)) := by rfl
theorem batchDiscord_def :
    batchDiscord N X φ S = ∑ e : NeuralEdge k, ‖batchCoboundary N X φ S e‖ ^ 2 := by rfl
theorem batchDiscord_nonneg : 0 ≤ batchDiscord N X φ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end BatchCoboundarySimp

/-- Column `m` of `batchCoboundary` agrees with the `stateNeuralSheaf` coboundary of sample `m`.
-/
theorem matCol_batchCoboundary {k M : ℕ} (N : ReLUNetwork k)
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (S : BatchState N.widths M) (e : NeuralEdge k) (m : Fin M) :
    matCol (batchCoboundary N X φOut S e) m =
      ((stateNeuralSheaf N (embedState N.widths (matCol X m) (S.colFree m)) φOut).coboundary
        (embedState N.widths (matCol X m) (S.colFree m))) e := by
  cases e with
  | ew ℓ =>
      refine Fin.cases ?_ (fun j ↦ ?_) ℓ
      · rw [batchCoboundary_ew_zero, matCol_sub, matCol_mul, ← extWeightLinear_def]
        let xCol : EuclideanSpace ℝ (Fin (N.widths (Fin.castSucc 0))) := matCol X m
        have hcol : matCol (batchExtMat X (onesMat (N.widths 1) M) :
            Matrix (Fin (N.widths (Fin.castSucc 0)) ⊕ Fin (N.widths (Fin.succ 0))) (Fin M) ℝ) m =
            extVec xCol (onesVec (N.widths (Fin.succ 0))) := by ext (i | i) <;> simp [xCol]
        rw [hcol, extWeightLinear_extVec_ones, stateNeuralSheaf_def,
          coboundary_neuralSheaf_embedState_ew_zero, BatchState.colFree_ew]; rfl
      · rw [batchCoboundary_ew_succ, matCol_sub, matCol_mul, ← extWeightLinear_def]
        have hcol : matCol (batchExtMat (S.A j) (onesMat (N.widths j.succ.succ) M) :
            Matrix (Fin (N.widths j.succ.castSucc) ⊕ Fin (N.widths j.succ.succ)) (Fin M) ℝ) m =
            extVec (matCol (S.A j) m) (onesVec (N.widths j.succ.succ)) := by ext (i | i) <;> simp
        rw [hcol, extWeightLinear_extVec_ones, stateNeuralSheaf_def,
          coboundary_neuralSheaf_embedState_ew_succ, BatchState.colFree_ew, BatchState.colFree_ea]
  | ea ℓ => rw [batchCoboundary_ea, matCol_sub, matCol_batchReluMask_hadamard,
      coboundary_stateNeuralSheaf_embedState_ea, BatchState.colFree_ea, BatchState.colFree_ew]
  | ey => rw [batchCoboundary_ey, matCol_sub, matCol_batchColMap, stateNeuralSheaf_def,
      coboundary_neuralSheaf_embedState_ey, BatchState.colFree_ey, BatchState.colFree_ew]

/-- Total batch discrepancy energy equals the sum of single-sample `stateNeuralSheaf` discords.
-/
theorem batchDiscord_eq_sum_stateNeuralSheaf {k M : ℕ} (N : ReLUNetwork k)
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (S : BatchState N.widths M) :
    batchDiscord N X φOut S = ∑ m : Fin M,
      (stateNeuralSheaf N (embedState N.widths (matCol X m) (S.colFree m)) φOut).discord
        (embedState N.widths (matCol X m) (S.colFree m)) := by
  rw [batchDiscord_def]; simp_rw [frobenius_norm_sq_eq_sum_matCol, matCol_batchCoboundary]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ (Sheaf.discord_eq_sum _ _).symm

private lemma coboundary_stateNeuralSheaf_forwardPassFreeCoords {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    (stateNeuralSheaf N (embedState N.widths xIn (forwardPassFreeCoords N xIn))
      LinearMap.id).coboundary (embedState N.widths xIn (forwardPassFreeCoords N xIn)) = 0 := by
  ext e : 1; rw [PiLp.zero_apply]; cases e with
  | ew ℓ =>
      refine Fin.cases ?_ (fun j ↦ ?_) ℓ
      · rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_zero,
          forwardPassFreeCoords_ew, ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero,
          sub_self]
      · rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_succ,
          forwardPassFreeCoords_ew, forwardPassFreeCoords_ea, ReLUNetwork.layerPreAct_eq, sub_self]
  | ea ℓ => rw [coboundary_stateNeuralSheaf_embedState_ea, forwardPassFreeCoords_ea,
      forwardPassFreeCoords_ew, ReLUNetwork.layerPostAct_succ, sub_self]
  | ey => rw [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ey,
      forwardPassFreeCoords_ey, forwardPassFreeCoords_ew, LinearMap.id_apply,
      ReLUNetwork.forwardPreOut_eq, sub_self]

/-- Vanishing batch coboundary with identity output map characterizes the forward pass on every
sample column. -/
theorem batchCoboundary_eq_zero_iff {k M : ℕ} (N : ReLUNetwork k)
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ) (S : BatchState N.widths M) :
    batchCoboundary N X id S = 0 ↔
      ∀ m : Fin M, S.colFree m = forwardPassFreeCoords N (matCol X m) := by
  constructor
  · intro hδ m; refine eq_forwardPassFreeCoords_of_coboundary_stateNeuralSheaf_eq_zero N _ _ ?_
    ext e : 1; have he := congrArg (fun c ↦ matCol (c e) m) hδ
    change matCol (batchCoboundary N X (⇑(LinearMap.id : _ →ₗ[ℝ] _)) S e) m = 0 at he
    rwa [matCol_batchCoboundary] at he
  · intro hm; funext e; ext i m
    change (matCol (batchCoboundary N X (⇑(LinearMap.id : _ →ₗ[ℝ] _)) S e) m).ofLp i = 0
    rw [matCol_batchCoboundary, hm m, coboundary_stateNeuralSheaf_forwardPassFreeCoords]; rfl

/-- Vanishing batch discord with identity output map holds iff every sample realizes the forward
pass. -/
theorem batchDiscord_eq_zero_iff {k M : ℕ} (N : ReLUNetwork k)
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ) (S : BatchState N.widths M) :
    batchDiscord N X id S = 0 ↔
      ∀ m : Fin M, S.colFree m = forwardPassFreeCoords N (matCol X m) := by
  rw [batchDiscord_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    ← batchCoboundary_eq_zero_iff]
  simp [funext_iff]

/-- Vanishing batch coboundary for general (possibly nonlinear) final activation `φ` characterizes
the full forward pass on every sample column. -/
theorem batchCoboundary_eq_zero_iff_forwardEval {k M : ℕ} (N : ReLUNetwork k)
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ)
    (φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (S : BatchState N.widths M) :
    batchCoboundary N X φ S = 0 ↔
      ∀ m : Fin M,
        (∀ ℓ : Fin (k + 1), matCol (S.Z ℓ) m = N.layerPreAct (matCol X m) ℓ) ∧
        (∀ ℓ : Fin k, matCol (S.A ℓ) m = N.layerPostAct (matCol X m) ℓ.succ) ∧
        matCol S.YHat m = N.forwardEval φ (matCol X m) := by
  let S₀ : BatchState N.widths M := ⟨S.Z, S.A, S.Z (Fin.last k)⟩
  have hred (m : Fin M) :
      ((∀ ℓ : Fin (k + 1), matCol (S.Z ℓ) m = N.layerPreAct (matCol X m) ℓ) ∧
        (∀ ℓ : Fin k, matCol (S.A ℓ) m = N.layerPostAct (matCol X m) ℓ.succ)) ↔
        S₀.colFree m = forwardPassFreeCoords N (matCol X m) := by
    refine ⟨fun ⟨hZ, hA⟩ ↦ PiLp.ext fun
      | .ew ℓ => by simpa [S₀] using hZ ℓ | .ea ℓ => by simpa [S₀] using hA ℓ
      | .ey => by simpa [S₀, ReLUNetwork.forwardPreOut_eq] using hZ (Fin.last k),
      fun h ↦ ⟨fun ℓ ↦ by simpa [S₀] using congrArg (fun c : FreeCoords N.widths ↦ c (.ew ℓ)) h,
        fun ℓ ↦ by simpa [S₀] using congrArg (fun c : FreeCoords N.widths ↦ c (.ea ℓ)) h⟩⟩
  constructor
  · intro hδ
    have hδ₀ : batchCoboundary N X id S₀ = 0 := funext fun
      | .ew ℓ => Fin.cases (by simpa [S₀] using congrFun hδ (.ew 0))
          (fun j ↦ by simpa [S₀] using congrFun hδ (.ew j.succ)) ℓ
      | .ea ℓ => by simpa [S₀] using congrFun hδ (.ea ℓ)
      | .ey => by simp [S₀]
    intro m; obtain ⟨hZ, hA⟩ := (hred m).mpr ((batchCoboundary_eq_zero_iff N X S₀).mp hδ₀ m)
    refine ⟨hZ, hA, ?_⟩
    have hey := congrArg (fun c ↦ matCol (c .ey) m) hδ
    rw [Pi.zero_apply, matCol_zero, batchCoboundary_ey, matCol_sub, matCol_batchColMap,
      sub_eq_zero] at hey
    rw [hey, ReLUNetwork.forwardEval_eq, ReLUNetwork.forwardPreOut_eq, hZ (Fin.last k)]
  · intro hm
    have hδ₀ := (batchCoboundary_eq_zero_iff N X S₀).mpr fun m ↦ (hred m).mp ⟨(hm m).1, (hm m).2.1⟩
    funext e; cases e with
    | ew ℓ =>
        refine Fin.cases (by simpa [S₀] using congrFun hδ₀ (.ew 0))
          (fun j ↦ by simpa [S₀] using congrFun hδ₀ (.ew j.succ)) ℓ
    | ea ℓ => simpa [S₀] using congrFun hδ₀ (.ea ℓ)
    | ey =>
        rw [batchCoboundary_ey, Pi.zero_apply, sub_eq_zero]; ext i m
        simpa [ReLUNetwork.forwardEval_eq, ReLUNetwork.forwardPreOut_eq, (hm m).1 (Fin.last k)]
          using congrArg (fun v : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) ↦
            v.ofLp i) (hm m).2.2

/-- Edges of the `M`-parallel-edge batch graph: shared weight edges `ew ℓ`, `M` parallel
activation edges `ea ℓ m`, and shared output edge `ey`. -/
inductive ParallelEdge (k M : ℕ) : Type
  | ew (ℓ : Fin (k + 1)) | ea (ℓ : Fin k) (m : Fin M) | ey
  deriving DecidableEq

/-- Equivalence packaging `ParallelEdge k M` as a finite disjoint sum. -/
def parallelEdgeEquiv (k M : ℕ) : ParallelEdge k M ≃ Fin (k + 1) ⊕ (Fin k × Fin M) ⊕ Unit where
  toFun | .ew ℓ => .inl ℓ | .ea ℓ m => .inr (.inl (ℓ, m)) | .ey => .inr (.inr ())
  invFun | .inl ℓ => .ew ℓ | .inr (.inl p) => .ea p.1 p.2 | .inr (.inr ()) => .ey
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ℓ | ⟨ℓ, m⟩ | ⟨⟩ <;> rfl

instance instFintypeParallelEdge (k M : ℕ) : Fintype (ParallelEdge k M) :=
  Fintype.ofEquiv _ (parallelEdgeEquiv k M).symm

private lemma sum_parallelEdge {k M : ℕ} {α : Type*} [AddCommMonoid α]
    (f : ParallelEdge k M → α) : ∑ e : ParallelEdge k M, f e =
      (∑ ℓ : Fin (k + 1), f (.ew ℓ)) + (∑ ℓ : Fin k, ∑ m : Fin M, f (.ea ℓ m)) + f .ey := by
  rw [Fintype.sum_equiv (parallelEdgeEquiv k M) f (fun s ↦ f ((parallelEdgeEquiv k M).symm s))
    (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton, add_assoc]; rfl

/-- Oriented graph for the `M`-parallel-edge batch sheaf representation. -/
@[expose] def parallelBatchGraph (k M : ℕ) :
    OrientedGraph (NeuralVertex k) (ParallelEdge k M) where
  src | .ew ℓ => Fin.cases .vx .va ℓ | .ea ℓ _ => .vz ℓ.castSucc | .ey => .vz (Fin.last k)
  tgt | .ew ℓ => .vz ℓ | .ea ℓ _ => .va ℓ | .ey => .vy

@[simp] theorem parallelBatchGraph_src_ew_zero (k M : ℕ) :
    (parallelBatchGraph k M).src (.ew 0) = .vx := by rfl
@[simp] theorem parallelBatchGraph_src_ew_succ (k M : ℕ) (j : Fin k) :
    (parallelBatchGraph k M).src (.ew j.succ) = .va j := by rfl
@[simp] theorem parallelBatchGraph_src_ea (k M : ℕ) (ℓ : Fin k) (m : Fin M) :
    (parallelBatchGraph k M).src (.ea ℓ m) = .vz ℓ.castSucc := by rfl
@[simp] theorem parallelBatchGraph_src_ey (k M : ℕ) :
    (parallelBatchGraph k M).src .ey = .vz (Fin.last k) := by rfl
@[simp] theorem parallelBatchGraph_tgt_ew (k M : ℕ) (ℓ : Fin (k + 1)) :
    (parallelBatchGraph k M).tgt (.ew ℓ) = .vz ℓ := by rfl
@[simp] theorem parallelBatchGraph_tgt_ea (k M : ℕ) (ℓ : Fin k) (m : Fin M) :
    (parallelBatchGraph k M).tgt (.ea ℓ m) = .va ℓ := by rfl
@[simp] theorem parallelBatchGraph_tgt_ey (k M : ℕ) :
    (parallelBatchGraph k M).tgt .ey = .vy := by rfl

/-- The `M`-parallel-edge batch graph is loopless. -/
theorem parallelBatchGraph_isLoopless (k M : ℕ) : (parallelBatchGraph k M).IsLoopless := by
  rw [OrientedGraph.isLoopless_iff]; intro e h; cases e with
  | ew ℓ => refine Fin.cases (fun h' ↦ by cases h') (fun _ h' ↦ by cases h') ℓ h
  | ea _ _ => cases h | ey => cases h

/-- Coordinate index type for batch vertex stalks on `NeuralVertex k`. -/
abbrev BatchVertexStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (M : ℕ) (v : NeuralVertex k) :
    Type := VertexStalkIdx widths v × Fin M
/-- Coordinate index type for `M`-parallel-edge batch stalks. -/
abbrev ParallelEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (M : ℕ) : ParallelEdge k M → Type
  | .ew ℓ => Fin (widths ℓ.succ) × Fin M | .ea ℓ _ => Fin (widths ℓ.castSucc.succ)
  | .ey => Fin (widths (Fin.last (k + 1))) × Fin M
instance instFintypeParallelEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (M : ℕ)
    (e : ParallelEdge k M) : Fintype (ParallelEdgeStalkIdx widths M e) :=
  match e with
  | .ew ℓ => inferInstanceAs (Fintype (Fin (widths ℓ.succ) × Fin M))
  | .ea ℓ _ => inferInstanceAs (Fintype (Fin (widths ℓ.castSucc.succ)))
  | .ey => inferInstanceAs (Fintype (Fin (widths (Fin.last (k + 1))) × Fin M))
/-- Euclidean batch vertex stalk `ℝ^{dim(v) × M}` for `parallelBatchSheaf`. -/
abbrev batchVertexStalk {k : ℕ} (widths : Fin (k + 2) → ℕ) (M : ℕ) (v : NeuralVertex k) : Type :=
  EuclideanSpace ℝ (BatchVertexStalkIdx widths M v)
/-- Euclidean edge stalk for the `M`-parallel-edge batch sheaf. -/
abbrev parallelEdgeStalk {k : ℕ} (widths : Fin (k + 2) → ℕ) (M : ℕ) (e : ParallelEdge k M) :
    Type := EuclideanSpace ℝ (ParallelEdgeStalkIdx widths M e)

private noncomputable def euclidMatMulLinear {ι κ : Type*} [Fintype ι] {M : ℕ}
    (L : Matrix κ ι ℝ) : EuclideanSpace ℝ (ι × Fin M) →ₗ[ℝ] EuclideanSpace ℝ (κ × Fin M) where
  toFun v := matToEuclid (L * euclidToMat v)
  map_add' _ _ := by ext ⟨i, m⟩; simp only [matToEuclid_apply, Matrix.mul_apply,
    euclidToMat_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r _ := by
    ext ⟨i, m⟩; simp only [matToEuclid_apply, Matrix.mul_apply, euclidToMat_apply,
      PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
private noncomputable def euclidColLinear {ι : Type*} {M : ℕ} (m : Fin M) :
    EuclideanSpace ℝ (ι × Fin M) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := matCol (euclidToMat v) m
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
private noncomputable def euclidColMapLinear {n M : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n × Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin M) where
  toFun v := matToEuclid (batchColMap φ (euclidToMat v))
  map_add' a b := by
    ext ⟨i, m⟩; have hc : matCol (euclidToMat (a + b)) m =
      matCol (euclidToMat a) m + matCol (euclidToMat b) m := by ext j; simp
    simp only [matToEuclid_apply, batchColMap_apply, PiLp.add_apply, hc, map_add]
  map_smul' r a := by
    ext ⟨i, m⟩; have hc : matCol (euclidToMat (r • a)) m = r • matCol (euclidToMat a) m := by
      ext j; simp
    simp only [matToEuclid_apply, batchColMap_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply, hc, map_smul]

/-- Embed batch input `X` and free state `S` into `ZeroCochain (batchVertexStalk widths M)`. -/
noncomputable def batchEmbedState {k : ℕ} (widths : Fin (k + 2) → ℕ) {M : ℕ}
    (X : Matrix (Fin (widths 0)) (Fin M) ℝ) (S : BatchState widths M) :
    ZeroCochain (batchVertexStalk widths M) :=
  WithLp.toLp 2 fun
    | .vx => matToEuclid (batchExtMat X (onesMat (widths 1) M)) | .vz ℓ => matToEuclid (S.Z ℓ)
    | .va ℓ => matToEuclid (batchExtMat (S.A ℓ) (onesMat (widths ℓ.succ.succ) M))
    | .vy => matToEuclid S.YHat

section BatchEmbedSimp
variable {k M : ℕ} (widths : Fin (k + 2) → ℕ)
variable (X : Matrix (Fin (widths 0)) (Fin M) ℝ) (S : BatchState widths M)
@[simp] theorem batchEmbedState_vx : batchEmbedState widths X S .vx =
    matToEuclid (batchExtMat X (onesMat (widths 1) M)) := by rfl
@[simp] theorem batchEmbedState_vz (ℓ : Fin (k + 1)) :
    batchEmbedState widths X S (.vz ℓ) = matToEuclid (S.Z ℓ) := by rfl
@[simp] theorem batchEmbedState_va (ℓ : Fin k) : batchEmbedState widths X S (.va ℓ) =
    matToEuclid (batchExtMat (S.A ℓ) (onesMat (widths ℓ.succ.succ) M)) := by rfl
@[simp] theorem batchEmbedState_vy :
    batchEmbedState widths X S .vy = matToEuclid S.YHat := by rfl
end BatchEmbedSimp

/-- Frozen `M`-parallel-edge neural batch sheaf with shared weight/output maps and per-sample
activation patterns `σBatch : Fin M → ActPattern N.widths`. -/
noncomputable def parallelBatchSheaf {k : ℕ} (N : ReLUNetwork k) {M : ℕ}
    (σBatch : Fin M → ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    Sheaf (parallelBatchGraph k M) (batchVertexStalk N.widths M)
      (parallelEdgeStalk N.widths M) where
  srcMap
    | .ew ℓ => Fin.cases (motive := fun ℓ : Fin (k + 1) ↦
          batchVertexStalk N.widths M ((parallelBatchGraph k M).src (.ew ℓ)) →ₗ[ℝ]
            parallelEdgeStalk N.widths M (.ew ℓ))
          (euclidMatMulLinear (extWeightMatrix (N.weights 0) (N.biases 0)))
          (fun j ↦ euclidMatMulLinear (extWeightMatrix (N.weights j.succ) (N.biases j.succ))) ℓ
    | .ea ℓ m => (reluLinear (σBatch m ℓ)).comp (euclidColLinear m)
    | .ey => euclidColMapLinear φOut
  tgtMap
    | .ew _ => LinearMap.id | .ea _ m => projFirstLinear.comp (euclidColLinear m)
    | .ey => LinearMap.id

/-- State-dependent `M`-parallel-edge neural batch sheaf reading patterns from `S`. -/
noncomputable def stateParallelBatchSheaf {k M : ℕ} (N : ReLUNetwork k)
    (S : BatchState N.widths M)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    Sheaf (parallelBatchGraph k M) (batchVertexStalk N.widths M)
      (parallelEdgeStalk N.widths M) :=
  parallelBatchSheaf N S.pattern φOut
theorem stateParallelBatchSheaf_def {k M : ℕ} (N : ReLUNetwork k) (S : BatchState N.widths M)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    stateParallelBatchSheaf N S φOut = parallelBatchSheaf N S.pattern φOut := by rfl

section ParallelSheafCoboundary
variable {k M : ℕ} (N : ReLUNetwork k) (σBatch : Fin M → ActPattern N.widths)
variable (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
  EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
variable (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ) (S : BatchState N.widths M)

theorem parallelBatchSheaf_ew_zero_coboundary :
    ((parallelBatchSheaf N σBatch φOut).coboundary (batchEmbedState N.widths X S)) (.ew 0) =
      matToEuclid (batchCoboundary N X φOut S (.ew 0)) := by
  rw [Sheaf.coboundary_apply]; ext ⟨i, m⟩
  simp only [PiLp.sub_apply, matToEuclid_apply, batchCoboundary_ew_zero, Matrix.sub_apply]; rfl
theorem parallelBatchSheaf_ew_succ_coboundary (j : Fin k) :
    ((parallelBatchSheaf N σBatch φOut).coboundary (batchEmbedState N.widths X S)) (.ew j.succ) =
      matToEuclid (batchCoboundary N X φOut S (.ew j.succ)) := by
  rw [Sheaf.coboundary_apply]; ext ⟨i, m⟩
  simp only [PiLp.sub_apply, matToEuclid_apply, batchCoboundary_ew_succ, Matrix.sub_apply]; rfl
theorem parallelBatchSheaf_ey_coboundary :
    ((parallelBatchSheaf N σBatch φOut).coboundary (batchEmbedState N.widths X S)) .ey =
      matToEuclid (batchCoboundary N X φOut S .ey) := by
  rw [Sheaf.coboundary_apply]; ext ⟨i, m⟩
  simp only [PiLp.sub_apply, matToEuclid_apply, batchCoboundary_ey, Matrix.sub_apply]; rfl
theorem parallelBatchSheaf_ea_coboundary (ℓ : Fin k) (m : Fin M) :
    ((parallelBatchSheaf N σBatch φOut).coboundary (batchEmbedState N.widths X S)) (.ea ℓ m) =
      matCol (S.A ℓ) m - reluLinear (σBatch m ℓ) (matCol (S.Z ℓ.castSucc) m) := by
  rw [Sheaf.coboundary_apply]
  change projFirstLinear (matCol (euclidToMat (batchEmbedState N.widths X S (.va ℓ))) m) -
    reluLinear (σBatch m ℓ)
      (matCol (euclidToMat (batchEmbedState N.widths X S (.vz ℓ.castSucc))) m) = _
  rw [batchEmbedState_va, batchEmbedState_vz, euclidToMat_matToEuclid, euclidToMat_matToEuclid,
    matCol_batchExtMat, projFirstLinear_extVec]
theorem stateParallelBatchSheaf_ea_coboundary (ℓ : Fin k) (m : Fin M) :
    ((stateParallelBatchSheaf N S φOut).coboundary (batchEmbedState N.widths X S)) (.ea ℓ m) =
      matCol (batchCoboundary N X φOut S (.ea ℓ)) m := by
  rw [stateParallelBatchSheaf_def, parallelBatchSheaf_ea_coboundary, batchCoboundary_ea,
    matCol_sub, matCol_batchReluMask_hadamard_eq_reluLinear]
  exact congrArg (fun p ↦ matCol (S.A ℓ) m - reluLinear p (matCol (S.Z ℓ.castSucc) m))
    (funext fun i ↦ S.pattern_apply m ℓ i)

end ParallelSheafCoboundary

/-- Frozen `M`-parallel-edge sheaf discord equals the sum of `M` frozen `neuralSheaf` discords
sharing weights. -/
theorem parallelBatchSheaf_discord_eq_sum {k M : ℕ} (N : ReLUNetwork k)
    (σBatch : Fin M → ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ) (S : BatchState N.widths M) :
    (parallelBatchSheaf N σBatch φOut).discord (batchEmbedState N.widths X S) =
      ∑ m : Fin M, (neuralSheaf N (σBatch m) φOut).discord
        (embedState N.widths (matCol X m) (S.colFree m)) := by
  rw [Sheaf.discord_eq_sum, sum_parallelEdge]
  have hew : (∑ ℓ : Fin (k + 1), ‖((parallelBatchSheaf N σBatch φOut).coboundary
        (batchEmbedState N.widths X S)) (.ew ℓ)‖ ^ 2) =
      ∑ m : Fin M, ∑ ℓ : Fin (k + 1), ‖((neuralSheaf N (σBatch m) φOut).coboundary
        (embedState N.widths (matCol X m) (S.colFree m))) (.ew ℓ)‖ ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ Fin.cases ?_ (fun j ↦ ?_) ℓ
    · rw [parallelBatchSheaf_ew_zero_coboundary, norm_matToEuclid, frobenius_norm_sq_eq_sum_matCol]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [matCol_batchCoboundary, stateNeuralSheaf_def,
        coboundary_neuralSheaf_embedState_ew_zero, coboundary_neuralSheaf_embedState_ew_zero]
    · rw [parallelBatchSheaf_ew_succ_coboundary, norm_matToEuclid, frobenius_norm_sq_eq_sum_matCol]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [matCol_batchCoboundary, stateNeuralSheaf_def,
        coboundary_neuralSheaf_embedState_ew_succ, coboundary_neuralSheaf_embedState_ew_succ]
  have hea : (∑ ℓ : Fin k, ∑ m : Fin M, ‖((parallelBatchSheaf N σBatch φOut).coboundary
        (batchEmbedState N.widths X S)) (.ea ℓ m)‖ ^ 2) =
      ∑ m : Fin M, ∑ ℓ : Fin k, ‖((neuralSheaf N (σBatch m) φOut).coboundary
        (embedState N.widths (matCol X m) (S.colFree m))) (.ea ℓ)‖ ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [parallelBatchSheaf_ea_coboundary, coboundary_neuralSheaf_embedState_ea,
        BatchState.colFree_ea, BatchState.colFree_ew]
  have hey : ‖((parallelBatchSheaf N σBatch φOut).coboundary
      (batchEmbedState N.widths X S)) .ey‖ ^ 2 = ∑ m : Fin M,
        ‖((neuralSheaf N (σBatch m) φOut).coboundary
          (embedState N.widths (matCol X m) (S.colFree m))) .ey‖ ^ 2 := by
    rw [parallelBatchSheaf_ey_coboundary, norm_matToEuclid, frobenius_norm_sq_eq_sum_matCol]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [matCol_batchCoboundary, stateNeuralSheaf_def,
      coboundary_neuralSheaf_embedState_ey, coboundary_neuralSheaf_embedState_ey]
  rw [hew, hea, hey, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Sheaf.discord_eq_sum, sum_neuralEdge]

private lemma stateNeuralSheaf_coboundary_embedState_eq_pattern {k M : ℕ} (N : ReLUNetwork k)
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ) (S : BatchState N.widths M)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) (m : Fin M) :
    (stateNeuralSheaf N (embedState N.widths (matCol X m) (S.colFree m)) φOut).coboundary
        (embedState N.widths (matCol X m) (S.colFree m)) =
      (neuralSheaf N (S.pattern m) φOut).coboundary
        (embedState N.widths (matCol X m) (S.colFree m)) := by
  ext e : 1; cases e with
  | ew ℓ =>
      refine Fin.cases ?_ (fun j ↦ ?_) ℓ <;>
        simp only [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_zero,
          coboundary_neuralSheaf_embedState_ew_succ]
  | ea ℓ =>
      rw [coboundary_stateNeuralSheaf_embedState_ea, coboundary_neuralSheaf_embedState_ea,
        BatchState.colFree_ew]
      rw [show S.pattern m ℓ = fun j ↦ decide (0 ≤ (matCol (S.Z ℓ.castSucc) m).ofLp j) from
        funext fun j ↦ S.pattern_apply m ℓ j, reluLinear_decide_eq_reluVec]
  | ey => simp only [stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ey]

/-- The state-dependent `M`-parallel-edge sheaf discord equals `batchDiscord`. -/
theorem stateParallelBatchSheaf_discord_eq_batchDiscord {k M : ℕ} (N : ReLUNetwork k)
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ) (S : BatchState N.widths M)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    (stateParallelBatchSheaf N S φOut).discord (batchEmbedState N.widths X S) =
      batchDiscord N X φOut S := by
  change (parallelBatchSheaf N S.pattern φOut).discord (batchEmbedState N.widths X S) = _
  rw [parallelBatchSheaf_discord_eq_sum, batchDiscord_eq_sum_stateNeuralSheaf]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Sheaf.discord_def, Sheaf.discord_def, stateNeuralSheaf_coboundary_embedState_eq_pattern]

/-- Rank-1 outer product matrix `u ⊗ v = u vᵀ` for Euclidean vectors `u ∈ ℝ^p`, `v ∈ ℝ^q`. -/
noncomputable def batchOuterProd {p q : ℕ} (u : EuclideanSpace ℝ (Fin p))
    (v : EuclideanSpace ℝ (Fin q)) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j
@[simp, grind =] theorem batchOuterProd_apply {p q : ℕ} (u : EuclideanSpace ℝ (Fin p))
    (v : EuclideanSpace ℝ (Fin q)) (i : Fin p) (j : Fin q) :
    batchOuterProd u v i j = u.ofLp i * v.ofLp j := by rfl

/-- Trainable-map projection `Π_W` onto extended weight matrices `(W | diag(b))`. -/
noncomputable def trainableWeightProj {dIn dOut : ℕ}
    (M : Matrix (Fin dOut) (Fin dIn ⊕ Fin dOut) ℝ) :
    Matrix (Fin dOut) (Fin dIn ⊕ Fin dOut) ℝ :=
  extWeightMatrix (Matrix.of fun i j ↦ M i (Sum.inl j)) (WithLp.toLp 2 fun i ↦ M i (Sum.inr i))
theorem trainableWeightProj_def {dIn dOut : ℕ} (M : Matrix (Fin dOut) (Fin dIn ⊕ Fin dOut) ℝ) :
    trainableWeightProj M = extWeightMatrix (Matrix.of fun i j ↦ M i (Sum.inl j))
      (WithLp.toLp 2 fun i ↦ M i (Sum.inr i)) := by rfl
@[simp] theorem trainableWeightProj_extWeightMatrix {dIn dOut : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : EuclideanSpace ℝ (Fin dOut)) :
    trainableWeightProj (extWeightMatrix W b) = extWeightMatrix W b := by
  ext i (j | k) <;> simp [trainableWeightProj_def, extWeightMatrix_apply_inr]

private lemma frobenius_inner_mul_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (C : Matrix α γ ℝ) (H : Matrix α β ℝ) (A : Matrix β γ ℝ) :
    ⟪C, H * A⟫_ℝ = ⟪C * Aᵀ, H⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private lemma hasGradientAt_half_norm_sq_affine {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (z : F) (T T₀ : E → F) (x g : E) (C : ℝ)
    (haff : ∀ h, z - T (x + h) = (z - T x) - T₀ h)
    (hbound : ∀ h, ‖T₀ h‖ ≤ C * ‖h‖) (hadj : ∀ h, ⟪z - T x, T₀ h⟫_ℝ = ⟪g, h⟫_ℝ) :
    HasGradientAt (fun u ↦ (1 / 2 : ℝ) * ‖z - T u‖ ^ 2) (-g) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; set K : ℝ := (1 / 2 : ℝ) * C ^ 2 + 1; have hK : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc hK)] with h hh
  have hh' : ‖h‖ < c / K := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  rw [haff h, norm_sub_sq_real, inner_neg_left, hadj h, show (1 / 2 : ℝ) * (‖z - T x‖ ^ 2 -
      2 * ⟪g, h⟫_ℝ + ‖T₀ h‖ ^ 2) - (1 / 2 : ℝ) * ‖z - T x‖ ^ 2 - -⟪g, h⟫_ℝ =
      (1 / 2 : ℝ) * ‖T₀ h‖ ^ 2 by ring, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsq : ‖T₀ h‖ ^ 2 ≤ (C * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound h) 2
  have h1 : (1 / 2 : ℝ) * ‖T₀ h‖ ^ 2 ≤ K * ‖h‖ * ‖h‖ := by dsimp [K]; nlinarith [sq_nonneg ‖h‖]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (((lt_div_iff₀ hK).mp hh').le.trans_eq' (mul_comm _ _)) (norm_nonneg _))

/-- Frobenius gradient of `(1 / 2) * ‖Z - Wb * Ā‖²` w.r.t. `Wb` is `-(E_z * Āᵀ)`. -/
theorem hasGradientAt_batchWeightEdgeEnergy {dIn dOut M : ℕ}
    (Z : Matrix (Fin dOut) (Fin M) ℝ) (Abar : Matrix (Fin dIn ⊕ Fin dOut) (Fin M) ℝ)
    (Wb : Matrix (Fin dOut) (Fin dIn ⊕ Fin dOut) ℝ) :
    HasGradientAt (fun X : Matrix (Fin dOut) (Fin dIn ⊕ Fin dOut) ℝ ↦
        (1 / 2 : ℝ) * ‖Z - X * Abar‖ ^ 2) (-((Z - Wb * Abar) * Abarᵀ)) Wb :=
  hasGradientAt_half_norm_sq_affine (E := Matrix (Fin dOut) (Fin dIn ⊕ Fin dOut) ℝ)
    Z (fun X ↦ X * Abar) (fun H ↦ H * Abar) Wb ((Z - Wb * Abar) * Abarᵀ) ‖Abar‖
    (fun H ↦ by rw [Matrix.add_mul, sub_add_eq_sub_sub])
    (fun H ↦ (Matrix.frobenius_norm_mul H Abar).trans_eq (mul_comm _ _))
    (fun H ↦ frobenius_inner_mul_right _ H Abar)

/-- Weight-matrix gradient of `(1 / 2) * ‖Z - extWeightMatrix W b * Ā‖²` is `-(E_z * Aᵀ)`. -/
theorem hasGradientAt_batchWeightEnergy_weights {dIn dOut M : ℕ}
    (Z : Matrix (Fin dOut) (Fin M) ℝ) (A : Matrix (Fin dIn) (Fin M) ℝ)
    (b : EuclideanSpace ℝ (Fin dOut)) (W : Matrix (Fin dOut) (Fin dIn) ℝ) :
    HasGradientAt (fun W' : Matrix (Fin dOut) (Fin dIn) ℝ ↦
        (1 / 2 : ℝ) * ‖Z - extWeightMatrix W' b * batchExtMat A (onesMat dOut M)‖ ^ 2)
      (-((Z - extWeightMatrix W b * batchExtMat A (onesMat dOut M)) * Aᵀ)) W :=
  hasGradientAt_half_norm_sq_affine (E := Matrix (Fin dOut) (Fin dIn) ℝ)
    Z (fun W' ↦ extWeightMatrix W' b * batchExtMat A (onesMat dOut M)) (fun H ↦ H * A) W
    ((Z - extWeightMatrix W b * batchExtMat A (onesMat dOut M)) * Aᵀ) ‖A‖
    (fun H ↦ by simp only [extWeightMatrix_mul_batchExtMat_ones, Matrix.add_mul]; abel)
    (fun H ↦ (Matrix.frobenius_norm_mul H A).trans_eq (mul_comm _ _))
    (fun H ↦ frobenius_inner_mul_right _ H A)

/-- Bias gradient of `(1 / 2) * ‖Z - extWeightMatrix W b * Ā‖²` is `-∑ m, matCol E_z m`. -/
theorem hasGradientAt_batchWeightEnergy_bias {dIn dOut M : ℕ}
    (Z : Matrix (Fin dOut) (Fin M) ℝ) (A : Matrix (Fin dIn) (Fin M) ℝ)
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : EuclideanSpace ℝ (Fin dOut)) :
    HasGradientAt (fun b' : EuclideanSpace ℝ (Fin dOut) ↦
        (1 / 2 : ℝ) * ‖Z - extWeightMatrix W b' * batchExtMat A (onesMat dOut M)‖ ^ 2)
      (-∑ m : Fin M, matCol (Z - extWeightMatrix W b * batchExtMat A (onesMat dOut M)) m) b := by
  refine hasGradientAt_half_norm_sq_affine (E := EuclideanSpace ℝ (Fin dOut))
    Z (fun b' ↦ extWeightMatrix W b' * batchExtMat A (onesMat dOut M))
    (fun h ↦ Matrix.of fun i _ ↦ h.ofLp i) b
    (∑ m : Fin M, matCol (Z - extWeightMatrix W b * batchExtMat A (onesMat dOut M)) m)
    (Real.sqrt M) (fun h ↦ by simp only [extWeightMatrix_mul_batchExtMat_ones]; ext i m; simp; ring)
    (fun h ↦ le_of_sq_le_sq ?_ (by positivity)) fun h ↦ ?_
  · rw [frobenius_norm_sq_eq_sum_matCol, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    have hcol : ∀ m : Fin M, ‖matCol (Matrix.of fun i _ ↦ h.ofLp i) m‖ ^ 2 = ‖h‖ ^ 2 :=
      fun _ ↦ by congr 1
    simp [hcol, Finset.sum_const, nsmul_eq_mul]
  · rw [Matrix.frobenius_real_inner_eq_sum_mul, sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matCol_apply, Matrix.sub_apply,
      Matrix.of_apply, mul_comm]

/-- Projecting `-(E_z * Āᵀ)` onto trainable extended weights extracts `-(E_z * Aᵀ)` and
`-∑ m, matCol E_z m`. -/
theorem trainableWeightProj_neg_mul_transpose {dIn dOut M : ℕ}
    (E_z : Matrix (Fin dOut) (Fin M) ℝ) (A : Matrix (Fin dIn) (Fin M) ℝ) :
    trainableWeightProj (-(E_z * (batchExtMat A (onesMat dOut M))ᵀ)) =
      extWeightMatrix (-(E_z * Aᵀ)) (-∑ m : Fin M, matCol E_z m) := by
  rw [trainableWeightProj_def]; ext i (j | k)
  · simp [Matrix.mul_apply]
  · simp only [extWeightMatrix_apply_inr, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, batchExtMat_apply_inr, onesMat_apply, mul_one, PiLp.neg_apply]
    split_ifs with h <;> simp [h]

/-- Batch weight update `-(E_z * Aᵀ)` decomposes as the sum of `M` per-sample rank-1 updates. -/
theorem neg_mul_transpose_eq_sum_batchOuterProd {dIn dOut M : ℕ}
    (E_z : Matrix (Fin dOut) (Fin M) ℝ) (A : Matrix (Fin dIn) (Fin M) ℝ) :
    -(E_z * Aᵀ) = ∑ m : Fin M, -(batchOuterProd (matCol E_z m) (matCol A m)) := by
  ext i j; simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sum_apply, batchOuterProd_apply, matCol_apply, Finset.sum_neg_distrib]

end BatchSheafAndParallel

/-! ## 4. General Nonlinear Sheaf Laplacian (`L_F^{∇f} = δ^* ∘ ∇f ∘ δ`) -/

section NonlinearLaplacian

variable {V : Type*} {E : Type*} {G : OrientedGraph V E}
variable {Fv : V → Type*} {Fe : E → Type*}
variable [Fintype V] [Fintype E]
variable [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
variable [∀ v, FiniteDimensional ℝ (Fv v)]
variable [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]

/-- Nonlinear sheaf energy `∑ e, f e ((F.coboundary x) e)` for an edge-potential family `f`. -/
noncomputable def nonlinearEnergy (F : Sheaf G Fv Fe) (f : ∀ e : E, Fe e → ℝ)
    (x : ZeroCochain Fv) : ℝ := ∑ e : E, f e ((F.coboundary x) e)
theorem nonlinearEnergy_def (F : Sheaf G Fv Fe) (f : ∀ e : E, Fe e → ℝ) (x : ZeroCochain Fv) :
    nonlinearEnergy F f x = ∑ e : E, f e ((F.coboundary x) e) := by rfl

/-- Quadratic edge potentials `(1 / 2) * ‖·‖²` reduce `nonlinearEnergy` to `(1 / 2) * F.discord`.
-/
theorem nonlinearEnergy_sq_eq_half_discord (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    nonlinearEnergy F (fun _ (y : Fe _) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x =
      (1 / 2 : ℝ) * F.discord x := by
  rw [nonlinearEnergy_def, F.discord_eq_sum, ← Finset.mul_sum]

section WithCompleteEdgeStalks
variable [∀ e, CompleteSpace (Fe e)]

/-- Nonlinear sheaf Laplacian `L_F^{∇f} x := δ_F^* (∇f (δ_F x))`. -/
noncomputable def nonlinearLaplacian (F : Sheaf G Fv Fe) (gradF : ∀ e : E, Fe e → Fe e)
    (x : ZeroCochain Fv) : ZeroCochain Fv :=
  F.coboundary.adjoint (WithLp.toLp 2 fun e ↦ gradF e ((F.coboundary x) e))
theorem nonlinearLaplacian_def (F : Sheaf G Fv Fe) (gradF : ∀ e : E, Fe e → Fe e)
    (x : ZeroCochain Fv) : nonlinearLaplacian F gradF x =
      F.coboundary.adjoint (WithLp.toLp 2 fun e ↦ gradF e ((F.coboundary x) e)) := by rfl

/-- Local vertexwise action of the nonlinear sheaf Laplacian summed over all edges. -/
theorem nonlinearLaplacian_apply [DecidableEq V] (F : Sheaf G Fv Fe)
    (gradF : ∀ e : E, Fe e → Fe e) (x : ZeroCochain Fv) (v : V) :
    nonlinearLaplacian F gradF x v =
      ∑ e : E, ((F.tgtIncMap v e).adjoint (gradF e ((F.coboundary x) e)) -
        (F.srcIncMap v e).adjoint (gradF e ((F.coboundary x) e))) :=
  F.coboundary_adjoint_apply _ v

/-- Edge-filtered local vertexwise action of the nonlinear sheaf Laplacian. -/
theorem nonlinearLaplacian_apply_filter [DecidableEq V] (F : Sheaf G Fv Fe)
    (gradF : ∀ e : E, Fe e → Fe e) (x : ZeroCochain Fv) (v : V) :
    nonlinearLaplacian F gradF x v =
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        (F.tgtIncMap v e).adjoint (gradF e ((F.coboundary x) e))) -
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        (F.srcIncMap v e).adjoint (gradF e ((F.coboundary x) e))) :=
  F.coboundary_adjoint_apply_filter _ v

/-- Local neighbor-only formula for the nonlinear sheaf Laplacian on a loopless graph. -/
theorem nonlinearLaplacian_apply_of_isLoopless [DecidableEq V] (F : Sheaf G Fv Fe)
    (hG : G.IsLoopless) (gradF : ∀ e : E, Fe e → Fe e) (x : ZeroCochain Fv) (v : V) :
    nonlinearLaplacian F gradF x v =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v ∨ G.src e = v),
        if G.tgt e = v then (F.tgtIncMap v e).adjoint (gradF e ((F.coboundary x) e))
        else -(F.srcIncMap v e).adjoint (gradF e ((F.coboundary x) e)) := by
  classical
  rw [nonlinearLaplacian_apply_filter]
  have hG' := (OrientedGraph.isLoopless_iff G).mp hG
  rw [show Finset.univ.filter (fun e ↦ G.tgt e = v ∨ G.src e = v) =
      Finset.univ.filter (fun e ↦ G.tgt e = v) ∪ Finset.univ.filter (fun e ↦ G.src e = v) from by
    ext e; simp [Finset.mem_filter], Finset.sum_union (Finset.disjoint_left.mpr fun e het hes ↦
    hG' e ((Finset.mem_filter.mp hes).2.trans (Finset.mem_filter.mp het).2.symm)),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  · exact Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
  · exact Finset.sum_congr rfl fun e he ↦ by
      simp [show G.tgt e ≠ v from fun h ↦ hG' e ((Finset.mem_filter.mp he).2.trans h.symm)]

/-- Chain-rule gradient identity: `∇(nonlinearEnergy F f) = nonlinearLaplacian F gradF`. -/
theorem hasGradientAt_nonlinearEnergy (F : Sheaf G Fv Fe) (f : ∀ e : E, Fe e → ℝ)
    (gradF : ∀ e : E, Fe e → Fe e) (x : ZeroCochain Fv)
    (hf : ∀ e : E, HasGradientAt (f e) (gradF e ((F.coboundary x) e)) ((F.coboundary x) e)) :
    HasGradientAt (nonlinearEnergy F f) (nonlinearLaplacian F gradF x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show nonlinearEnergy F f =
    (∑ e : E, fun y : ZeroCochain Fv ↦ f e ((F.coboundary y) e)) from
    funext fun y ↦ by simp [nonlinearEnergy_def]]
  have hterm : ∀ e : E, HasFDerivAt (fun y : ZeroCochain Fv ↦ f e ((F.coboundary y) e))
      (((InnerProductSpace.toDual ℝ (Fe e)) (gradF e ((F.coboundary x) e))).comp
        ((PiLp.proj 2 Fe e).comp F.coboundary)) x := fun e ↦ by
    simpa [Function.comp_def] using
      ((hf e).hasFDerivAt).comp x ((PiLp.proj 2 Fe e).comp F.coboundary).hasFDerivAt
  refine (HasFDerivAt.sum fun e _ ↦ hterm e).congr_fderiv ?_; ext h
  simp only [InnerProductSpace.toDual_apply_apply, nonlinearLaplacian_def,
    ContinuousLinearMap.adjoint_inner_left, OneCochain.inner_eq_sum, sum_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply]

/-- Identity edge gradient maps reduce `nonlinearLaplacian` to the linear sheaf Laplacian. -/
theorem nonlinearLaplacian_id_eq_laplacian (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    nonlinearLaplacian F (fun _ ↦ id) x = F.laplacian x := by
  rw [nonlinearLaplacian_def, F.laplacian_def, ContinuousLinearMap.comp_apply]; congr 1

/-- Set-valued nonlinear sheaf Laplacian `δ_F^* (∏_e D_e (δ_F x_e))`. -/
noncomputable def nonlinearLaplacianSet (F : Sheaf G Fv Fe)
    (D : ∀ e : E, Fe e → Set (Fe e)) (x : ZeroCochain Fv) : Set (ZeroCochain Fv) :=
  F.coboundary.adjoint '' {g : OneCochain Fe | ∀ e : E, g e ∈ D e ((F.coboundary x) e)}
theorem nonlinearLaplacianSet_def (F : Sheaf G Fv Fe) (D : ∀ e : E, Fe e → Set (Fe e))
    (x : ZeroCochain Fv) : nonlinearLaplacianSet F D x = F.coboundary.adjoint ''
      {g : OneCochain Fe | ∀ e : E, g e ∈ D e ((F.coboundary x) e)} := by rfl
@[simp, grind =] theorem mem_nonlinearLaplacianSet_iff (F : Sheaf G Fv Fe)
    (D : ∀ e : E, Fe e → Set (Fe e)) (x η : ZeroCochain Fv) :
    η ∈ nonlinearLaplacianSet F D x ↔ ∃ g : OneCochain Fe,
      (∀ e : E, g e ∈ D e ((F.coboundary x) e)) ∧ F.coboundary.adjoint g = η := by
  simp [nonlinearLaplacianSet_def]

/-- Singleton-valued edge fields collapse `nonlinearLaplacianSet` to `{nonlinearLaplacian}`. -/
theorem nonlinearLaplacianSet_singleton (F : Sheaf G Fv Fe) (gradF : ∀ e : E, Fe e → Fe e)
    (x : ZeroCochain Fv) :
    nonlinearLaplacianSet F (fun e z ↦ {gradF e z}) x = {nonlinearLaplacian F gradF x} := by
  ext η; simp only [mem_nonlinearLaplacianSet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨g, hg, rfl⟩; rw [nonlinearLaplacian_def]; congr 1; ext e : 1; exact hg e
  · rintro rfl; exact ⟨WithLp.toLp 2 fun e ↦ gradF e ((F.coboundary x) e), fun _ ↦ rfl, rfl⟩

/-- Subdifferential chain-rule inclusion: `δ^* (∏_e ∂f_e(δ x)) ⊆ ∂(nonlinearEnergy F f)(x)`. -/
theorem mem_subdifferential_nonlinearEnergy_of_mem_nonlinearLaplacianSet
    (F : Sheaf G Fv Fe) (f : ∀ e : E, Fe e → ℝ) {x η : ZeroCochain Fv}
    (hη : η ∈ nonlinearLaplacianSet F
      (fun e z ↦ TauCeti.subdifferential (innerₗ (Fe e)) (fun u ↦ (f e u : EReal)) z) x) :
    η ∈ TauCeti.subdifferential (innerₗ (ZeroCochain Fv))
      (fun u ↦ (nonlinearEnergy F f u : EReal)) x := by
  obtain ⟨g, hg, rfl⟩ := (mem_nonlinearLaplacianSet_iff F _ x η).mp hη
  rw [TauCeti.mem_subdifferential_coe_iff]; intro x'
  rw [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right, OneCochain.inner_eq_sum,
    nonlinearEnergy_def, nonlinearEnergy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hge := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Fe e)) (f e)).mp (hg e)
    ((F.coboundary x') e)
  rwa [innerₗ_apply_apply, ← PiLp.sub_apply, ← map_sub] at hge

/-- Bolte–Pauwels conservative-field chain rule for `nonlinearEnergy F f`. -/
theorem isConservativeField_nonlinearEnergy (F : Sheaf G Fv Fe) (f : ∀ e : E, Fe e → ℝ)
    (D : ∀ e : E, Fe e → Set (Fe e)) (hf : ∀ e : E, ODE.IsConservativeField (f e) (D e)) :
    ODE.IsConservativeField (nonlinearEnergy F f) (nonlinearLaplacianSet F D) := by
  intro T hT γ v ⟨M, hM⟩ hv hrep
  have hedge : ∀ e : E, ∃ ge : ℝ → ℝ, IntervalIntegrable ge volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        f e ((F.coboundary (γ t)) e) = f e ((F.coboundary (γ 0)) e) + ∫ s in (0 : ℝ)..t, ge s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ de ∈ D e ((F.coboundary (γ t)) e), ge t = ⟪de, (F.coboundary (v t)) e⟫_ℝ := fun e ↦ by
    let δe : ZeroCochain Fv →L[ℝ] Fe e := (PiLp.proj 2 Fe e).comp F.coboundary
    refine hf e T hT (fun t ↦ δe (γ t)) (fun t ↦ δe (v t))
      ⟨‖δe‖ * M, hM.mono fun t ht ↦ (δe.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht
        (norm_nonneg _))⟩ ⟨δe.integrable_comp hv.1, δe.integrable_comp hv.2⟩ fun t ht ↦ by
      rw [hrep t ht, map_add, ← δe.intervalIntegral_comp_comm
        (hv.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])))]
  choose ge hge_int hge_rep hge_ae using hedge
  refine ⟨fun t ↦ ∑ e : E, ge e t, ?_, fun t ht ↦ ?_, ?_⟩
  · convert IntervalIntegrable.sum Finset.univ fun e _ ↦ hge_int e using 1; ext t; simp
  · have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    rw [intervalIntegral.integral_finsetSum fun e _ ↦ (hge_int e).mono_set hsub]
    simp only [nonlinearEnergy_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ hge_rep e t ht
  · filter_upwards [Filter.eventually_all.mpr hge_ae] with t ht η hη
    obtain ⟨y, hy, rfl⟩ := (mem_nonlinearLaplacianSet_iff F D (γ t) η).mp hη
    rw [ContinuousLinearMap.adjoint_inner_left, OneCochain.inner_eq_sum]
    exact Finset.sum_congr rfl fun e _ ↦ ht e (y e) (hy e)

end WithCompleteEdgeStalks
end NonlinearLaplacian

/-! ## 5. Neural Sheaf Training Instantiations and Cross-Entropy Cancellation -/

section NeuralInstantiations

/-- Negation symmetry `pNormGrad p (-d) = -pNormGrad p d`. -/
theorem pNormGrad_neg {n : ℕ} (p : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    pNormGrad p (-d) = -pNormGrad p d := by ext i; simp [pNormGrad_apply]
/-- Negation symmetry `huberGrad τ (-d) = -huberGrad τ d` for `0 < τ`. -/
theorem huberGrad_neg {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (d : EuclideanSpace ℝ (Fin n)) :
    huberGrad τ (-d) = -huberGrad τ d := by
  ext i; simp only [huberGrad_eq_piecewise hτ, PiLp.neg_apply, abs_neg, ODE.scalarSgn_neg]
  by_cases h : |d.ofLp i| ≤ τ <;> simp [h]

/-- Componentwise binary cross-entropy loss `∑ i, binaryCrossEntropyLoss (p_i) (y_i)`. -/
noncomputable def binaryCrossEntropyVecLoss {n : ℕ} (p y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, binaryCrossEntropyLoss (p.ofLp i) (y.ofLp i)
theorem binaryCrossEntropyVecLoss_def {n : ℕ} (p y : EuclideanSpace ℝ (Fin n)) :
    binaryCrossEntropyVecLoss p y = ∑ i : Fin n, binaryCrossEntropyLoss (p.ofLp i) (y.ofLp i) := by
  rfl

private lemma hasGradientAt_binaryCrossEntropyVecLoss_comp_sigmoidVec {n : ℕ}
    (z y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w ↦ binaryCrossEntropyVecLoss (sigmoidVec w) y) (sigmoidVec z - y) z := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun w ↦ binaryCrossEntropyVecLoss (sigmoidVec w) y) =
    ∑ i : Fin n, fun w : EuclideanSpace ℝ (Fin n) ↦
      binaryCrossEntropyLoss (sigmoidScalar (w.ofLp i)) (y.ofLp i) from
    funext fun w ↦ by simp [binaryCrossEntropyVecLoss]]
  have hterm : ∀ i : Fin n, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
      binaryCrossEntropyLoss (sigmoidScalar (w.ofLp i)) (y.ofLp i))
      ((sigmoidScalar (z.ofLp i) - y.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i) z := fun i ↦ by
    simpa [Function.comp_def, EuclideanSpace.coe_proj] using
      (hasDerivAt_binaryCrossEntropyLoss_comp_sigmoidScalar (z.ofLp i) (y.ofLp i)).comp_hasFDerivAt
        z (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  refine (HasFDerivAt.sum fun i _ ↦ hterm i).congr_fderiv ?_
  ext h; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sub_mul, mul_comm]

section NeuralTraining
variable {k : ℕ} (N : ReLUNetwork k)

/-- Edge potential family for neural sheaf training (`sqErrorPotential` internally, `fOut` on
`.ey`). -/
noncomputable def neuralEdgePotentials
    (fOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) → ℝ) :
    ∀ e : NeuralEdge k, edgeStalk N.widths e → ℝ
  | .ew _ => sqErrorPotential | .ea _ => sqErrorPotential | .ey => fOut

/-- Edge gradient family for neural sheaf training (`id` internally, `gradOut` on `.ey`). -/
noncomputable def neuralEdgeGrads
    (gradOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    ∀ e : NeuralEdge k, edgeStalk N.widths e → edgeStalk N.widths e
  | .ew _ => id | .ea _ => id | .ey => gradOut

/-- Set-valued neural edge fields, using `{id}` on internal edges and `DOut` on `.ey`. -/
noncomputable def neuralEdgeSetFields
    (DOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      Set (EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))) :
    ∀ e : NeuralEdge k, edgeStalk N.widths e → Set (edgeStalk N.widths e)
  | .ew _ => fun z ↦ {z} | .ea _ => fun z ↦ {z} | .ey => DOut

section WithPattern
variable (σ : ActPattern N.widths)

/-- Nonlinear neural sheaf energy with output edge potential `fOut`. -/
noncomputable def neuralNonlinearEnergy
    (fOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) → ℝ)
    (x : ZeroCochain (vertexStalk N.widths)) : ℝ :=
  nonlinearEnergy (neuralSheaf N σ LinearMap.id) (neuralEdgePotentials N fOut) x
theorem neuralNonlinearEnergy_def
    (fOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) → ℝ)
    (x : ZeroCochain (vertexStalk N.widths)) : neuralNonlinearEnergy N σ fOut x =
      nonlinearEnergy (neuralSheaf N σ LinearMap.id) (neuralEdgePotentials N fOut) x := by rfl

/-- Nonlinear neural sheaf Laplacian with output edge gradient `gradOut`. -/
noncomputable def neuralNonlinearLaplacian
    (gradOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (x : ZeroCochain (vertexStalk N.widths)) : ZeroCochain (vertexStalk N.widths) :=
  nonlinearLaplacian (neuralSheaf N σ LinearMap.id) (neuralEdgeGrads N gradOut) x
theorem neuralNonlinearLaplacian_def
    (gradOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (x : ZeroCochain (vertexStalk N.widths)) : neuralNonlinearLaplacian N σ gradOut x =
      nonlinearLaplacian (neuralSheaf N σ LinearMap.id) (neuralEdgeGrads N gradOut) x := by rfl

/-- Squared error output potential recovers `(1 / 2) * discord` on the neural sheaf. -/
theorem neuralNonlinearEnergy_sqError (x : ZeroCochain (vertexStalk N.widths)) :
    neuralNonlinearEnergy N σ sqErrorPotential x =
      (1 / 2 : ℝ) * (neuralSheaf N σ LinearMap.id).discord x := by
  rw [neuralNonlinearEnergy_def,
    ← nonlinearEnergy_sq_eq_half_discord (neuralSheaf N σ LinearMap.id) x]
  exact Finset.sum_congr rfl fun e _ ↦ by
    cases e <;> simp [neuralEdgePotentials, sqErrorPotential_def]

/-- Identity output gradient recovers the linear neural sheaf Laplacian. -/
theorem neuralNonlinearLaplacian_sqError (x : ZeroCochain (vertexStalk N.widths)) :
    neuralNonlinearLaplacian N σ id x = (neuralSheaf N σ LinearMap.id).laplacian x := by
  rw [neuralNonlinearLaplacian_def,
    ← nonlinearLaplacian_id_eq_laplacian (neuralSheaf N σ LinearMap.id) x]
  congr 1; ext e : 1; cases e <;> rfl

/-- General gradient theorem for `neuralNonlinearEnergy` with a differentiable output potential.
-/
theorem hasGradientAt_neuralNonlinearEnergy
    (fOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) → ℝ)
    (gradOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (x : ZeroCochain (vertexStalk N.widths))
    (hf : HasGradientAt fOut (gradOut (((neuralSheaf N σ LinearMap.id).coboundary x) .ey))
      (((neuralSheaf N σ LinearMap.id).coboundary x) .ey)) :
    HasGradientAt (neuralNonlinearEnergy N σ fOut)
      (neuralNonlinearLaplacian N σ gradOut x) x := by
  refine hasGradientAt_nonlinearEnergy (neuralSheaf N σ LinearMap.id) _ _ x fun
    | .ew _ => hasGradientAt_sqErrorPotential _ | .ea _ => hasGradientAt_sqErrorPotential _
    | .ey => hf

/-- Gradient identity for the `p`-norm neural sheaf energy (`1 < p`). -/
theorem hasGradientAt_neuralNonlinearEnergy_pNorm {p : ℝ} (hp : 1 < p)
    (x : ZeroCochain (vertexStalk N.widths)) :
    HasGradientAt (neuralNonlinearEnergy N σ (pNormPotential p))
      (neuralNonlinearLaplacian N σ (pNormGrad p) x) x :=
  hasGradientAt_neuralNonlinearEnergy N σ _ _ x (hasGradientAt_pNormPotential hp _)

/-- Gradient identity for the Huber neural sheaf energy (`0 < τ`). -/
theorem hasGradientAt_neuralNonlinearEnergy_huber {τ : ℝ} (hτ : 0 < τ)
    (x : ZeroCochain (vertexStalk N.widths)) :
    HasGradientAt (neuralNonlinearEnergy N σ (huberPotential τ))
      (neuralNonlinearLaplacian N σ (huberGrad τ) x) x :=
  hasGradientAt_neuralNonlinearEnergy N σ _ _ x (hasGradientAt_huberPotential hτ _)

/-- Output-vertex discrepancy sign alignment: on `.ey`, `-(srcIncMap^* (gradOut (y - z)))` matches
`gradOut (-δx_{e_y}) = gradOut (z - y)` whenever `gradOut` is odd. -/
theorem neuralNonlinearLaplacian_ey_term_of_neg
    (gradOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (hodd : ∀ d, gradOut (-d) = -gradOut d) (x : ZeroCochain (vertexStalk N.widths)) :
    -((neuralSheaf N σ LinearMap.id).srcIncMap (.vz (Fin.last k)) .ey).adjoint
        (gradOut (((neuralSheaf N σ LinearMap.id).coboundary x) .ey)) =
      gradOut (-(((neuralSheaf N σ LinearMap.id).coboundary x) .ey)) := by
  have hsrc : (neuralSheaf N σ LinearMap.id).srcIncMap (.vz (Fin.last k)) .ey =
      ContinuousLinearMap.id ℝ _ := by
    rw [Sheaf.srcIncMap_def]; split_ifs with h
    · simp [neuralSheaf_ey_srcMap]; rfl
    · exact absurd rfl h
  rw [hsrc, ContinuousLinearMap.adjoint_id]
  change -(gradOut (((neuralSheaf N σ LinearMap.id).coboundary x) .ey)) = _
  rw [hodd]

/-- Conservative-field theorem for the `L¹` neural sheaf energy using `ODE.euclideanSetValuedSgn`
on the output edge. -/
theorem isConservativeField_neuralNonlinearEnergy_l1 :
    ODE.IsConservativeField (neuralNonlinearEnergy N σ l1Potential)
      (nonlinearLaplacianSet (neuralSheaf N σ LinearMap.id)
        (neuralEdgeSetFields N ODE.euclideanSetValuedSgn)) := by
  refine isConservativeField_nonlinearEnergy (neuralSheaf N σ LinearMap.id) _ _ fun
    | .ew _ => ODE.isConservativeField_of_hasGradientAt hasGradientAt_sqErrorPotential continuous_id
    | .ea _ => ODE.isConservativeField_of_hasGradientAt hasGradientAt_sqErrorPotential continuous_id
    | .ey => isConservativeField_l1Potential

/-- Subdifferential inclusion for the `L¹` neural sheaf energy via `ODE.euclideanSetValuedSgn`. -/
theorem mem_subdifferential_neuralNonlinearEnergy_l1 {x η : ZeroCochain (vertexStalk N.widths)}
    (hη : η ∈ nonlinearLaplacianSet (neuralSheaf N σ LinearMap.id)
      (neuralEdgeSetFields N ODE.euclideanSetValuedSgn) x) :
    η ∈ TauCeti.subdifferential (innerₗ (ZeroCochain (vertexStalk N.widths)))
      (fun u ↦ (neuralNonlinearEnergy N σ l1Potential u : EReal)) x := by
  refine mem_subdifferential_nonlinearEnergy_of_mem_nonlinearLaplacianSet _ _ ?_
  obtain ⟨g, hg, rfl⟩ := (mem_nonlinearLaplacianSet_iff _ _ _ _).mp hη
  refine (mem_nonlinearLaplacianSet_iff _ _ _ _).mpr ⟨g, fun e ↦ ?_, rfl⟩
  have hsq : ∀ {n : ℕ} (d g₀ : EuclideanSpace ℝ (Fin n)), g₀ = d →
      g₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun u ↦ (sqErrorPotential u : EReal)) d := by
    intro n d g₀ hgd; subst g₀; refine (TauCeti.mem_subdifferential_coe_iff _ _).mpr fun z' ↦ ?_
    rw [innerₗ_apply_apply, sqErrorPotential_def, sqErrorPotential_def]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖z' - d‖ ^ 2 := by positivity
    rw [show (1 / 2 : ℝ) * ‖z'‖ ^ 2 = (1 / 2 : ℝ) * ‖d‖ ^ 2 +
        inner ℝ (z' - d) d + (1 / 2 : ℝ) * ‖z' - d‖ ^ 2 from by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]; ring]
    linarith
  cases e with
  | ew ℓ => exact hsq _ _ (by simpa [neuralEdgeSetFields] using hg (.ew ℓ))
  | ea ℓ => exact hsq _ _ (by simpa [neuralEdgeSetFields] using hg (.ea ℓ))
  | ey =>
      have he : g .ey ∈ ODE.euclideanSetValuedSgn
          (((neuralSheaf N σ LinearMap.id).coboundary x) .ey) := hg .ey
      rw [TauCeti.mem_subdifferential_coe_iff]; intro z'
      rw [innerₗ_apply_apply, neuralEdgePotentials, l1Potential_def, l1Potential_def]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨ha, hm⟩ := ODE.mem_setValuedSgn_iff.mp (he i)
      calc |(((neuralSheaf N σ LinearMap.id).coboundary x) .ey).ofLp i| + (g .ey).ofLp i *
            (z'.ofLp i - (((neuralSheaf N σ LinearMap.id).coboundary x) .ey).ofLp i)
          = z'.ofLp i * (g .ey).ofLp i := by rw [← hm]; ring
        _ ≤ |z'.ofLp i| := (le_abs_self _).trans <| by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans_eq (mul_one _)

end WithPattern

private lemma inner_zeroCochain_single {widths : Fin (k + 2) → ℕ}
    (u : ZeroCochain (vertexStalk widths)) (v : NeuralVertex k) (w : vertexStalk widths v) :
    inner ℝ u (WithLp.toLp 2 (Pi.single v w)) = inner ℝ (u v) w := by
  rw [ZeroCochain.inner_eq_sum, Finset.sum_eq_single v
    (fun v' _ hv' ↦ by simp [Pi.single_eq_of_ne hv'])
    (fun h ↦ absurd (Finset.mem_univ v) h)]; simp [Pi.single_eq_same]
private lemma inner_single_zeroCochain {widths : Fin (k + 2) → ℕ}
    (v : NeuralVertex k) (w : vertexStalk widths v) (u : ZeroCochain (vertexStalk widths)) :
    inner ℝ (WithLp.toLp 2 (Pi.single v w)) u = inner ℝ w (u v) := by
  rw [real_inner_comm, inner_zeroCochain_single, real_inner_comm]

private lemma reducedFreeInclude_adjoint_eq (widths : Fin (k + 2) → ℕ) :
    (reducedFreeInclude widths).toContinuousLinearMap.adjoint =
      extractReducedFreeCoords widths := by
  ext u : 1; refine ext_inner_left ℝ fun ω ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (reducedFreeInclude widths ω) u = inner ℝ ω (extractReducedFreeCoords widths u)
  rw [ZeroCochain.inner_eq_sum, sum_neuralVertex]
  conv_rhs => rw [PiLp.inner_apply, sum_reducedEdge]
  simp only [reducedFreeInclude_vx, inner_zero_left, zero_add, reducedFreeInclude_vz,
    reducedFreeInclude_va, reducedFreeInclude_vy, add_zero, extractReducedFreeCoords_rw,
    extractReducedFreeCoords_ra]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [← projFirstLinear_adjoint_apply, ContinuousLinearMap.adjoint_inner_left]; rfl

private lemma reducedEmbedState_eq_add (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (ω : ReducedFreeCoords widths) : reducedEmbedState widths xIn yTarget ω =
      reducedBoundaryCochain widths xIn yTarget + reducedFreeInclude widths ω := by
  ext v : 1; cases v <;> simp [← extVec_add]

private lemma hasGradientAt_neuralReducedPart (σ : ActPattern N.widths)
    (x : ZeroCochain (vertexStalk N.widths)) :
    HasGradientAt (fun u : ZeroCochain (vertexStalk N.widths) ↦ ∑ e : ReducedEdge k,
        (1 / 2 : ℝ) * ‖(neuralSheaf N σ LinearMap.id).coboundary u e.toNeuralEdge‖ ^ 2)
      ((neuralSheaf N σ LinearMap.id).coboundary.adjoint (WithLp.toLp 2 (fun
        | .ew ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ew ℓ)
        | .ea ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ea ℓ) | .ey => 0))) x := by
  let fRed : ∀ e : NeuralEdge k, edgeStalk N.widths e → ℝ :=
    fun | .ew _ => sqErrorPotential | .ea _ => sqErrorPotential | .ey => fun _ ↦ 0
  let gRed : ∀ e : NeuralEdge k, edgeStalk N.widths e → edgeStalk N.widths e :=
    fun | .ew _ => id | .ea _ => id | .ey => fun _ ↦ 0
  have hfun : (fun u : ZeroCochain (vertexStalk N.widths) ↦ ∑ e : ReducedEdge k,
      (1 / 2 : ℝ) * ‖(neuralSheaf N σ LinearMap.id).coboundary u e.toNeuralEdge‖ ^ 2) =
      nonlinearEnergy (neuralSheaf N σ LinearMap.id) fRed := funext fun u ↦ by
    rw [nonlinearEnergy_def, sum_reducedEdge, sum_neuralEdge]; simp [fRed, sqErrorPotential_def]
  have hgrad := hasGradientAt_nonlinearEnergy (neuralSheaf N σ LinearMap.id) fRed gRed x fun
    | .ew _ => hasGradientAt_sqErrorPotential _ | .ea _ => hasGradientAt_sqErrorPotential _
    | .ey => by simpa [fRed, gRed] using hasGradientAt_const _ (0 : ℝ)
  rw [← hfun, nonlinearLaplacian_def] at hgrad
  rwa [show (WithLp.toLp 2 fun e ↦ gRed e (((neuralSheaf N σ LinearMap.id).coboundary x) e)) =
      WithLp.toLp 2 (fun
        | .ew ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ew ℓ)
        | .ea ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ea ℓ) | .ey => 0) from by
    ext e : 1; cases e <;> rfl] at hgrad

private lemma coboundary_adjoint_ey_residual (σ : ActPattern N.widths)
    (r : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) :
    ((neuralSheaf N σ LinearMap.id).coboundary.adjoint (WithLp.toLp 2 (fun
      | .ew _ => 0 | .ea _ => 0 | .ey => r))) =
    WithLp.toLp 2 (Pi.single (.vz (Fin.last k)) (-r)) + WithLp.toLp 2 (Pi.single .vy r) := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, OneCochain.inner_eq_sum, sum_neuralEdge]
  simp only [inner_zero_right, Finset.sum_const_zero, zero_add]
  rw [coboundary_neuralSheaf_ey, LinearMap.id_apply, inner_sub_left, inner_add_right,
    inner_zeroCochain_single, inner_zeroCochain_single, inner_neg_right]; ring

private lemma hasGradientAt_full_plus_outLoss (σ : ActPattern N.widths)
    (Lout : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) → ℝ)
    (r : ZeroCochain (vertexStalk N.widths) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (x : ZeroCochain (vertexStalk N.widths))
    (hL : HasGradientAt Lout (-r x) ((PiLp.proj (𝕜 := ℝ) 2 (vertexStalk N.widths)
      (.vz (Fin.last k)) x : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))))
    (ceff : OneCochain (edgeStalk N.widths))
    (hceff : ceff = WithLp.toLp 2 (fun
      | .ew ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ew ℓ)
      | .ea ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ea ℓ) | .ey => r x)) :
    HasGradientAt (fun u ↦ (∑ e : ReducedEdge k,
        (1 / 2 : ℝ) * ‖(neuralSheaf N σ LinearMap.id).coboundary u e.toNeuralEdge‖ ^ 2) +
        Lout (PiLp.proj (𝕜 := ℝ) 2 (vertexStalk N.widths) (.vz (Fin.last k)) u))
      ((neuralSheaf N σ LinearMap.id).coboundary.adjoint ceff -
        WithLp.toLp 2 (Pi.single .vy (r x))) x := by
  let proj : ZeroCochain (vertexStalk N.widths) →L[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) :=
    PiLp.proj (𝕜 := ℝ) 2 (vertexStalk N.widths) (.vz (Fin.last k))
  have hcomp : HasGradientAt (fun u ↦ Lout (proj u))
      (WithLp.toLp 2 (Pi.single (.vz (Fin.last k)) (-r x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hL.hasFDerivAt.comp x proj.hasFDerivAt).congr_fderiv ?_; ext h
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, inner_single_zeroCochain]; rfl
  have hsplit : ceff = (WithLp.toLp 2 (fun
        | .ew ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ew ℓ)
        | .ea ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ea ℓ) | .ey => 0)) +
      (WithLp.toLp 2 (fun
        | .ew _ => 0 | .ea _ => 0 | .ey => r x)) := by
    rw [hceff]; ext e : 1; cases e <;> simp
  have hsum := (hasGradientAt_neuralReducedPart N σ x).add hcomp
  rw [← map_add] at hsum
  rwa [show ((neuralSheaf N σ LinearMap.id).coboundary.adjoint (WithLp.toLp 2 (fun
        | .ew ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ew ℓ)
        | .ea ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ea ℓ) | .ey => 0)) :
        ZeroCochain (vertexStalk N.widths)) +
      WithLp.toLp 2 (Pi.single (.vz (Fin.last k)) (-r x)) =
      (neuralSheaf N σ LinearMap.id).coboundary.adjoint ceff -
        WithLp.toLp 2 (Pi.single .vy (r x)) from by
    rw [hsplit, map_add, coboundary_adjoint_ey_residual]; abel] at hsum

private lemma hasGradientAt_reduced_of_full (E : ZeroCochain (vertexStalk N.widths) → ℝ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (ω : ReducedFreeCoords N.widths) (g : ZeroCochain (vertexStalk N.widths))
    (r : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (hfull : HasGradientAt E (g - WithLp.toLp 2 (Pi.single .vy r))
      (reducedEmbedState N.widths xIn yTarget ω)) :
    HasGradientAt (fun ω' ↦ E (reducedEmbedState N.widths xIn yTarget ω'))
      (extractReducedFreeCoords N.widths g) ω := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have haff : HasFDerivAt (fun ω' ↦ reducedEmbedState N.widths xIn yTarget ω')
      (reducedFreeInclude N.widths).toContinuousLinearMap ω := by
    rw [show (fun ω' ↦ reducedEmbedState N.widths xIn yTarget ω') =
      (fun _ ↦ reducedBoundaryCochain N.widths xIn yTarget) +
        ⇑(reducedFreeInclude N.widths).toContinuousLinearMap from
      funext (reducedEmbedState_eq_add N.widths xIn yTarget)]
    simpa using (hasFDerivAt_const _ ω).add
      (reducedFreeInclude N.widths).toContinuousLinearMap.hasFDerivAt
  refine (hfull.hasFDerivAt.comp ω haff).congr_fderiv ?_; ext h
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, ← reducedFreeInclude_adjoint_eq,
    ContinuousLinearMap.adjoint_inner_left, inner_sub_left, inner_single_zeroCochain]
  change ⟪g, (reducedFreeInclude N.widths).toContinuousLinearMap h⟫_ℝ -
    ⟪r, (reducedFreeInclude N.widths h) .vy⟫_ℝ = _
  rw [reducedFreeInclude_vy, inner_zero_right, sub_zero]

section CrossEntropy
variable (σ : ActPattern N.widths)
variable (yTarget : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))

/-- Neural training energy with softmax + categorical cross-entropy on the output edge. -/
noncomputable def neuralSoftmaxCEEnergy (x : ZeroCochain (vertexStalk N.widths)) : ℝ :=
  (∑ e : ReducedEdge k, (1 / 2 : ℝ) *
    ‖(neuralSheaf N σ LinearMap.id).coboundary x e.toNeuralEdge‖ ^ 2) +
    crossEntropyLoss (softmaxVec (n := N.widths (Fin.last (k + 1))) (x (.vz (Fin.last k))))
      yTarget
/-- Effective `1`-cochain encoding the cancelled softmax–cross-entropy residual on `.ey`. -/
noncomputable def neuralCEEffectiveCoboundary
    (x : ZeroCochain (vertexStalk N.widths)) : OneCochain (edgeStalk N.widths) :=
  WithLp.toLp 2 fun
    | .ew ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ew ℓ)
    | .ea ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ea ℓ)
    | .ey => yTarget - softmaxVec (n := N.widths (Fin.last (k + 1))) (x (.vz (Fin.last k)))

/-- Full-cochain gradient of `neuralSoftmaxCEEnergy` via the Jacobian cancellation identity. -/
theorem hasGradientAt_neuralSoftmaxCEEnergy [NeZero (N.widths (Fin.last (k + 1)))]
    {yTarget : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))}
    (hy : ∑ i : Fin (N.widths (Fin.last (k + 1))), yTarget.ofLp i = 1)
    (x : ZeroCochain (vertexStalk N.widths)) :
    HasGradientAt (neuralSoftmaxCEEnergy N σ yTarget)
      ((neuralSheaf N σ LinearMap.id).coboundary.adjoint
        (neuralCEEffectiveCoboundary N σ yTarget x) - WithLp.toLp 2 (Pi.single .vy (yTarget -
          softmaxVec (n := N.widths (Fin.last (k + 1))) (x (.vz (Fin.last k)))))) x := by
  refine hasGradientAt_full_plus_outLoss N σ (fun w ↦ crossEntropyLoss (softmaxVec w) yTarget)
    (fun u ↦ yTarget - softmaxVec (n := N.widths (Fin.last (k + 1))) (u (.vz (Fin.last k)))) x
    ?_ (neuralCEEffectiveCoboundary N σ yTarget x) rfl
  rw [neg_sub]; exact hasGradientAt_crossEntropyLoss_comp_softmaxVec _ hy

/-- On free coordinates `ω : ReducedFreeCoords N.widths`, softmax + cross-entropy cancels
identically to the linear sheaf adjoint applied to `neuralCEEffectiveCoboundary`. -/
theorem hasGradientAt_neuralSoftmaxCEEnergy_reduced [NeZero (N.widths (Fin.last (k + 1)))]
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    {yTarget : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))}
    (hy : ∑ i : Fin (N.widths (Fin.last (k + 1))), yTarget.ofLp i = 1)
    (ω : ReducedFreeCoords N.widths) :
    HasGradientAt (fun ω' ↦ neuralSoftmaxCEEnergy N σ yTarget
        (reducedEmbedState N.widths xIn yTarget ω'))
      (extractReducedFreeCoords N.widths ((neuralSheaf N σ LinearMap.id).coboundary.adjoint
        (neuralCEEffectiveCoboundary N σ yTarget
          (reducedEmbedState N.widths xIn yTarget ω)))) ω :=
  hasGradientAt_reduced_of_full N (neuralSoftmaxCEEnergy N σ yTarget) xIn yTarget ω _ _
    (hasGradientAt_neuralSoftmaxCEEnergy N σ hy _)

/-- Neural training energy with sigmoid + binary cross-entropy on the output edge. -/
noncomputable def neuralBinaryCEEnergy (x : ZeroCochain (vertexStalk N.widths)) : ℝ :=
  (∑ e : ReducedEdge k, (1 / 2 : ℝ) *
    ‖(neuralSheaf N σ LinearMap.id).coboundary x e.toNeuralEdge‖ ^ 2) +
    binaryCrossEntropyVecLoss
      (sigmoidVec (n := N.widths (Fin.last (k + 1))) (x (.vz (Fin.last k)))) yTarget
/-- Effective `1`-cochain encoding the cancelled sigmoid–binary cross-entropy residual on `.ey`. -/
noncomputable def neuralBinaryCEEffectiveCoboundary
    (x : ZeroCochain (vertexStalk N.widths)) : OneCochain (edgeStalk N.widths) :=
  WithLp.toLp 2 fun
    | .ew ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ew ℓ)
    | .ea ℓ => (neuralSheaf N σ LinearMap.id).coboundary x (.ea ℓ)
    | .ey => yTarget - sigmoidVec (n := N.widths (Fin.last (k + 1))) (x (.vz (Fin.last k)))

/-- On free coordinates `ω : ReducedFreeCoords N.widths`, sigmoid + binary cross-entropy cancels
identically to the linear sheaf adjoint applied to `neuralBinaryCEEffectiveCoboundary`. -/
theorem hasGradientAt_neuralBinaryCEEnergy_reduced
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : ReducedFreeCoords N.widths) :
    HasGradientAt (fun ω' ↦ neuralBinaryCEEnergy N σ yTarget
        (reducedEmbedState N.widths xIn yTarget ω'))
      (extractReducedFreeCoords N.widths ((neuralSheaf N σ LinearMap.id).coboundary.adjoint
        (neuralBinaryCEEffectiveCoboundary N σ yTarget
          (reducedEmbedState N.widths xIn yTarget ω)))) ω := by
  refine hasGradientAt_reduced_of_full N (neuralBinaryCEEnergy N σ yTarget) xIn yTarget ω _ _
    (hasGradientAt_full_plus_outLoss N σ (fun w ↦ binaryCrossEntropyVecLoss (sigmoidVec w) yTarget)
      (fun u ↦ yTarget - sigmoidVec (n := N.widths (Fin.last (k + 1))) (u (.vz (Fin.last k))))
      _ ?_ (neuralBinaryCEEffectiveCoboundary N σ yTarget _) rfl)
  rw [neg_sub]; exact hasGradientAt_binaryCrossEntropyVecLoss_comp_sigmoidVec _ yTarget

end CrossEntropy
end NeuralTraining
end NeuralInstantiations

end Papers.arxiv_2603_14831
