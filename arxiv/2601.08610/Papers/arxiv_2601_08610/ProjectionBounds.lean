module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2601_08610.DyadicModel

/-!
# Matrix Projection Trace Bounds and Cluster Incidence Matrices

This module formalizes the Frobenius-norm, permutation-trace (Lemma 9), projection-trace
(Lemma 11), and cluster incidence matrix ($A_1, A_2$) structural identities and inequalities from
Appendix G and Appendix J of Guo, Toulis,
and Wang (2026), *Finite-sample Valid Permutation Inference under Multi-way Clustering*
(`arXiv:2601.08610v2`).

## Main declarations

* `frobeniusNormSq`, `offDiagMatrix`, `permMatrixOp`: Matrix Frobenius norm, off-diagonal part,
  and general permutation matrices.
* `abs_trace_mul_permMatrixOp_le_trace`, `abs_trace_mul_dyadicPermMat_le_trace`: Lemma 9:
  $|\mathrm{tr}(MP_\sigma)| \le \mathrm{tr}(M)$ for symmetric PSD $M$.
* `IsSymmIdempotent`, `max_zero_trace_add_sub_le_trace_mul`,
  `abs_trace_proj_mul_proj_mul_orth_le_min`: Lemma 11: lower and upper bounds
  for traces of projection matrix products.
* `rowClusterMatrix`, `colClusterMatrix`, `dyadicCellVec`: Cluster incidence matrices
  $A_1, A_2 \in \mathbb{R}^{n^2 \times n}$ and stacked cell errors $\zeta$.

## Source correspondence

* Appendix G: Random-effects matrix decomposition, cluster
  incidence matrices $A_1, A_2$, Frobenius bounds, and diagonal entry bounds.
* Appendix J: Lemma 9 and Lemma 11 (compiled from source Lemmas 5 and 7 via
  `\addtocounter{lemma}{4}` at line 1632).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open Matrix
open scoped Finset Matrix

/-! ### 1. Frobenius Norm, Lemma 9, and Lemma 11 -/

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i,j} A_{ij}^2$ (Appendix G, line 1268). -/
def frobeniusNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2

theorem frobeniusNormSq_def {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq A = ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2 := by rfl

/-- `frobeniusNormSq A` is nonnegative. -/
theorem frobeniusNormSq_nonneg {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Trace representation $\|A\|_F^2 = \mathrm{tr}(A^\top A)$. -/
theorem frobeniusNormSq_eq_trace_transpose_mul {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq A = (Aᵀ * A).trace := by
  rw [frobeniusNormSq_def, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

@[simp, grind =]
theorem frobeniusNormSq_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq Aᵀ = frobeniusNormSq A := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.sum_comm]; rfl

/-- Cauchy–Schwarz inequality $(\mathrm{tr}(A^\top B))^2 \le \|A\|_F^2 \|B\|_F^2$ for matrices. -/
theorem sq_trace_transpose_mul_le_frobeniusNormSq_mul {m k : ℕ}
    (A B : Matrix (Fin m) (Fin k) ℝ) :
    ((Aᵀ * B).trace) ^ 2 ≤ frobeniusNormSq A * frobeniusNormSq B := by
  have htr : (Aᵀ * B).trace = ∑ p : Fin m × Fin k, A p.1 p.2 * B p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have hA : frobeniusNormSq A = ∑ p : Fin m × Fin k, (A p.1 p.2) ^ 2 := by
    rw [frobeniusNormSq_def, Fintype.sum_prod_type]
  have hB : frobeniusNormSq B = ∑ p : Fin m × Fin k, (B p.1 p.2) ^ 2 := by
    rw [frobeniusNormSq_def, Fintype.sum_prod_type]
  rw [htr, hA, hB]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin m × Fin k ↦ A p.1 p.2) (fun p : Fin m × Fin k ↦ B p.1 p.2)

/-- Right-multiplying by a row-orthonormal matrix ($P P^\top = I$) preserves `frobeniusNormSq`. -/
theorem frobeniusNormSq_mul_of_mul_transpose_eq_one {m k l : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {P : Matrix (Fin k) (Fin l) ℝ} (hP : P * Pᵀ = 1) :
    frobeniusNormSq (A * P) = frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_trace_transpose_mul, Matrix.trace_mul_comm, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc A P Pᵀ, hP, Matrix.mul_one, ← Matrix.trace_mul_comm,
    ← frobeniusNormSq_eq_trace_transpose_mul]

/-- Left-multiplying by a column-orthonormal matrix ($P^\top P = I$) preserves `frobeniusNormSq`. -/
theorem frobeniusNormSq_orth_mul_eq {m k l : ℕ}
    {P : Matrix (Fin m) (Fin k) ℝ} (hP : Pᵀ * P = 1) (A : Matrix (Fin k) (Fin l) ℝ) :
    frobeniusNormSq (P * A) = frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Pᵀ P A, hP, Matrix.one_mul, ← frobeniusNormSq_eq_trace_transpose_mul]

/-- The matrix $M - \mathrm{diag}(M)$ with zeroed diagonal (Appendix G.1, line 1395). -/
def offDiagMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else M i j

theorem offDiagMatrix_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    offDiagMatrix M = Matrix.of fun i j ↦ if i = j then 0 else M i j := by rfl

@[simp, grind =]
theorem offDiagMatrix_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    offDiagMatrix M i j = if i = j then 0 else M i j := by rfl

/-- Diagonal entries of `offDiagMatrix M` vanish. -/
theorem offDiagMatrix_diag {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    offDiagMatrix M i i = 0 := by simp [offDiagMatrix_apply]

/-- Zeroing the diagonal does not increase `frobeniusNormSq`. -/
theorem frobeniusNormSq_offDiagMatrix_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    frobeniusNormSq (offDiagMatrix M) ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [offDiagMatrix_apply, hij, sq_nonneg]

/-- Permutation matrix $P_\sigma \in \mathbb{R}^{N \times N}$ (Appendix J, Lemma 9). -/
def permMatrixOp {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = σ i then 1 else 0

theorem permMatrixOp_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permMatrixOp σ = Matrix.of fun i j ↦ if j = σ i then 1 else 0 := by rfl

@[simp, grind =]
theorem permMatrixOp_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    permMatrixOp σ i j = if j = σ i then 1 else 0 := by rfl

/-- Right-orthogonality $P_\sigma P_\sigma^\top = I_N$ of a permutation matrix. -/
@[simp, grind =]
theorem permMatrixOp_mul_transpose_self {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permMatrixOp σ * (permMatrixOp σ)ᵀ = 1 := by
  ext i j; simp [Matrix.mul_apply, permMatrixOp_apply, Matrix.one_apply, eq_comm]

/-- `dyadicPermMat π σ` coincides with `permMatrixOp (dyadicIndexPerm π σ)`. -/
theorem dyadicPermMat_eq_permMatrixOp {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    dyadicPermMat π σ = permMatrixOp (dyadicIndexPerm π σ) := by ext i j; simp

/-- Entrywise bound $|M_{ij}| \le (M_{ii} + M_{jj}) / 2$ for PSD matrices (Lemma 9). -/
theorem abs_apply_le_half_add_diag_of_posSemidef {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) (i j : Fin N) :
    |M i j| ≤ (M i i + M j j) / 2 := by
  have hsymm : M j i = M i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian i) j
  let e_i : Fin N → ℝ := fun k ↦ if k = i then 1 else 0
  let e_j : Fin N → ℝ := fun k ↦ if k = j then 1 else 0
  have he_eval : ∀ a b : Fin N, dotProduct (fun k ↦ (if k = a then (1 : ℝ) else 0))
      (M.mulVec (fun k ↦ if k = b then 1 else 0)) = M a b := fun a b ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h : ∀ x y : Fin N, (if x = a then (1 : ℝ) else 0) * (M x y * (if y = b then 1 else 0)) =
        if x = a then if y = b then M a b else 0 else 0 := fun x y ↦ by
      by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]
    simp_rw [h]; simp
  have hplus := hM.dotProduct_mulVec_nonneg (e_i + e_j)
  have hminus := hM.dotProduct_mulVec_nonneg (e_i - e_j)
  simp only [star_trivial, dotProduct_add, dotProduct_sub, Matrix.mulVec_add,
    Matrix.mulVec_sub, add_dotProduct, sub_dotProduct, e_i, e_j, he_eval, hsymm]
    at hplus hminus
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 9** (source Lemma 5): $|\mathrm{tr}(M P_\sigma)| \le \mathrm{tr}(M)$ for
symmetric positive semidefinite $M$. -/
theorem abs_trace_mul_permMatrixOp_le_trace {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) (σ : Equiv.Perm (Fin N)) :
    |(M * permMatrixOp σ).trace| ≤ M.trace := by
  have hsymm : ∀ i j : Fin N, M j i = M i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian i) j
  have htr : (M * permMatrixOp σ).trace = ∑ i : Fin N, M i (σ i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permMatrixOp_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp [hsymm k (σ k)]
  rw [htr]
  calc |∑ i : Fin N, M i (σ i)|
      ≤ ∑ i : Fin N, (M i i + M (σ i) (σ i)) / 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ abs_apply_le_half_add_diag_of_posSemidef hM i (σ i))
    _ = ((∑ i : Fin N, M i i) + (∑ i : Fin N, M (σ i) (σ i))) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = M.trace := by
        rw [Equiv.sum_comp σ (fun i : Fin N ↦ M i i), Matrix.trace]
        simp only [Matrix.diag_apply]; ring

/-- Two-way permutation specialization of Lemma 9: $|\mathrm{tr}(M P_{\pi,\sigma})| \le
\mathrm{tr}(M)$ for symmetric positive semidefinite $M$. -/
theorem abs_trace_mul_dyadicPermMat_le_trace {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ} (hM : M.PosSemidef) (π σ : Equiv.Perm (Fin n)) :
    |(M * dyadicPermMat π σ).trace| ≤ M.trace := by
  rw [dyadicPermMat_eq_permMatrixOp]
  exact abs_trace_mul_permMatrixOp_le_trace hM (dyadicIndexPerm π σ)

/-- Symmetric idempotent (orthogonal projection) matrix $M^\top = M \wedge M^2 = M$ (Lemma 11). -/
def IsSymmIdempotent {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Mᵀ = M ∧ M * M = M

theorem isSymmIdempotent_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsSymmIdempotent M = (Mᵀ = M ∧ M * M = M) := by rfl

@[simp, grind =]
theorem isSymmIdempotent_iff {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsSymmIdempotent M ↔ Mᵀ = M ∧ M * M = M := Iff.rfl

/-- Orthogonal complement $I_N - M$ of a symmetric idempotent matrix is symmetric idempotent. -/
theorem IsSymmIdempotent.sub_from_one {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsSymmIdempotent M) : IsSymmIdempotent (1 - M) := by
  refine ⟨by rw [Matrix.transpose_sub, Matrix.transpose_one, hM.1], ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hM.2, sub_self, sub_zero]

/-- If $V^\top V = I_r$, then $V V^\top$ is symmetric idempotent. -/
theorem isSymmIdempotent_mul_transpose_of_transpose_mul_self {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1) : IsSymmIdempotent (V * Vᵀ) :=
  ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
   by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, hV, Matrix.one_mul]⟩

/-- If $V^\top V = I_r$, then $I_N - V V^\top$ is positive semidefinite. -/
theorem posSemidef_one_sub_mul_transpose {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1) : (1 - V * Vᵀ).PosSemidef := by
  have h1 := (isSymmIdempotent_mul_transpose_of_transpose_mul_self hV).sub_from_one
  have h2 : (1 - V * Vᵀ)ᴴ * (1 - V * Vᵀ) = 1 - V * Vᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, h1.1, h1.2]
  rw [← h2]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - V * Vᵀ)

/-- General bound $|\mathrm{tr}(V V^\top P_{\pi,\sigma})| \le |\mathrm{tr}(P_{\pi,\sigma})| +
(n^2 - r)$ when $V^\top V = I_r$. -/
theorem abs_trace_proj_mul_dyadicPermMat_le_add_abs_trace {n r : ℕ}
    {V : Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (π σ : Equiv.Perm (Fin n)) :
    |(V * Vᵀ * dyadicPermMat π σ).trace| ≤
      |(dyadicPermMat π σ).trace| + (((n ^ 2 : ℕ) : ℝ) - (r : ℝ)) := by
  have hdecomp : (V * Vᵀ * dyadicPermMat π σ).trace =
      (dyadicPermMat π σ).trace - ((1 - V * Vᵀ) * dyadicPermMat π σ).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, sub_sub_cancel]
  have htrV : (V * Vᵀ).trace = (r : ℝ) := by
    rw [Matrix.trace_mul_comm, hV, Matrix.trace_one, Fintype.card_fin]
  have hle := abs_trace_mul_dyadicPermMat_le_trace (posSemidef_one_sub_mul_transpose hV) π σ
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htrV] at hle
  rw [hdecomp]
  exact (abs_sub _ _).trans (add_le_add_right hle _)

/-- Bound $|\mathrm{tr}(V V^\top P)| \le \mathrm{tr}(I - V V^\top) = n^2 - r$ when
$\mathrm{tr}(P) = 0$ (Appendix G.1, lines 1441–1443). -/
theorem abs_trace_proj_mul_dyadicPermMat_le {n r : ℕ}
    {V : Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    {π σ : Equiv.Perm (Fin n)} (htrP : (dyadicPermMat π σ).trace = 0) :
    |(V * Vᵀ * dyadicPermMat π σ).trace| ≤ ((n ^ 2 : ℕ) : ℝ) - (r : ℝ) := by
  have h := abs_trace_proj_mul_dyadicPermMat_le_add_abs_trace hV π σ
  simpa [htrP] using h

/-- Alias for `abs_trace_proj_mul_dyadicPermMat_le`. -/
theorem abs_trace_proj_mul_dyadicPermMat_le_rank_orth {n r : ℕ}
    {V : Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    {π σ : Equiv.Perm (Fin n)} (htrP : (dyadicPermMat π σ).trace = 0) :
    |(V * Vᵀ * dyadicPermMat π σ).trace| ≤ ((n ^ 2 : ℕ) : ℝ) - (r : ℝ) :=
  abs_trace_proj_mul_dyadicPermMat_le hV htrP

theorem trace_mul_eq_frobeniusNormSq_of_isSymmIdempotent {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsSymmIdempotent A) (hB : IsSymmIdempotent B) :
    (A * B).trace = frobeniusNormSq (A * B) := by
  rw [frobeniusNormSq_eq_trace_transpose_mul, Matrix.transpose_mul, hA.1, hB.1,
    Matrix.mul_assoc, ← Matrix.mul_assoc A A B, hA.2, Matrix.trace_mul_comm B (A * B),
    Matrix.mul_assoc, hB.2]

theorem trace_mul_nonneg_of_isSymmIdempotent {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsSymmIdempotent A) (hB : IsSymmIdempotent B) :
    0 ≤ (A * B).trace := by
  rw [trace_mul_eq_frobeniusNormSq_of_isSymmIdempotent hA hB]; exact frobeniusNormSq_nonneg (A * B)

theorem IsSymmIdempotent.frobeniusNormSq_eq_trace {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsSymmIdempotent M) : frobeniusNormSq M = M.trace := by
  have h := trace_mul_eq_frobeniusNormSq_of_isSymmIdempotent hM hM; rwa [hM.2, eq_comm] at h

theorem IsSymmIdempotent.trace_nonneg {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsSymmIdempotent M) : 0 ≤ M.trace := by
  rw [← hM.frobeniusNormSq_eq_trace]; exact frobeniusNormSq_nonneg M

theorem trace_mul_le_left_of_isSymmIdempotent {N : ℕ}
    {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ} (hM₁ : IsSymmIdempotent M₁) (hM₂ : IsSymmIdempotent M₂) :
    (M₁ * M₂).trace ≤ M₁.trace := by
  have h := trace_mul_nonneg_of_isSymmIdempotent hM₁ hM₂.sub_from_one
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub] at h; linarith

theorem trace_mul_le_right_of_isSymmIdempotent {N : ℕ}
    {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ} (hM₁ : IsSymmIdempotent M₁) (hM₂ : IsSymmIdempotent M₂) :
    (M₁ * M₂).trace ≤ M₂.trace := by
  have h := trace_mul_nonneg_of_isSymmIdempotent hM₁.sub_from_one hM₂
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub] at h; linarith

/-- **Lemma 11 (source Lemma 7), Part 1**. -/
theorem max_zero_trace_add_sub_le_trace_mul {N : ℕ}
    {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ} (hM₁ : IsSymmIdempotent M₁) (hM₂ : IsSymmIdempotent M₂) :
    max 0 (M₁.trace + M₂.trace - (N : ℝ)) ≤ (M₁ * M₂).trace := by
  refine max_le (trace_mul_nonneg_of_isSymmIdempotent hM₁ hM₂) ?_
  have h := trace_mul_nonneg_of_isSymmIdempotent hM₁.sub_from_one hM₂.sub_from_one
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin] at h
  linarith

/-- **Lemma 11 (source Lemma 7), Part 2**. -/
theorem abs_trace_proj_mul_proj_mul_orth_le_min {N : ℕ}
    {M₁ M₂ P : Matrix (Fin N) (Fin N) ℝ}
    (hM₁ : IsSymmIdempotent M₁) (hM₂ : IsSymmIdempotent M₂) (hP : P * Pᵀ = 1) :
    |(M₁ * M₂ * P).trace| ≤ min M₁.trace M₂.trace := by
  have hle1 : |(M₁ * M₂ * P).trace| ≤ M₁.trace := by
    have hrew : M₁ * M₂ * P = M₁ᵀ * (M₁ * M₂ * P) := by
      rw [hM₁.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM₁.2]
    have hcs := sq_trace_transpose_mul_le_frobeniusNormSq_mul M₁ (M₁ * M₂ * P)
    rw [← hrew, frobeniusNormSq_mul_of_mul_transpose_eq_one (M₁ * M₂) hP,
      hM₁.frobeniusNormSq_eq_trace,
      ← trace_mul_eq_frobeniusNormSq_of_isSymmIdempotent hM₁ hM₂] at hcs
    have hsq : ((M₁ * M₂ * P).trace) ^ 2 ≤ (M₁.trace) ^ 2 :=
      (hcs.trans (mul_le_mul_of_nonneg_left
        (trace_mul_le_left_of_isSymmIdempotent hM₁ hM₂) hM₁.trace_nonneg)).trans_eq (sq _).symm
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hM₁.trace_nonneg)
  have hle2 : |(M₁ * M₂ * P).trace| ≤ M₂.trace := by
    have hrew : M₁ * M₂ * P = (M₂ * M₁)ᵀ * (M₂ * P) := by
      rw [Matrix.transpose_mul, hM₁.1, hM₂.1, ← Matrix.mul_assoc, Matrix.mul_assoc M₁ M₂ M₂, hM₂.2]
    have hcs := sq_trace_transpose_mul_le_frobeniusNormSq_mul (M₂ * M₁) (M₂ * P)
    rw [← hrew, frobeniusNormSq_mul_of_mul_transpose_eq_one M₂ hP, hM₂.frobeniusNormSq_eq_trace,
      ← trace_mul_eq_frobeniusNormSq_of_isSymmIdempotent hM₂ hM₁,
      Matrix.trace_mul_comm M₂ M₁] at hcs
    have hsq : ((M₁ * M₂ * P).trace) ^ 2 ≤ (M₂.trace) ^ 2 :=
      (hcs.trans (mul_le_mul_of_nonneg_right
        (trace_mul_le_right_of_isSymmIdempotent hM₁ hM₂) hM₂.trace_nonneg)).trans_eq (sq _).symm
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hM₂.trace_nonneg)
  exact le_min hle1 hle2

theorem trace_proj_mul_proj_mul_orth_le_min {N : ℕ}
    {M₁ M₂ P : Matrix (Fin N) (Fin N) ℝ}
    (hM₁ : IsSymmIdempotent M₁) (hM₂ : IsSymmIdempotent M₂) (hP : P * Pᵀ = 1) :
    (M₁ * M₂ * P).trace ≤ min M₁.trace M₂.trace :=
  (le_abs_self _).trans (abs_trace_proj_mul_proj_mul_orth_le_min hM₁ hM₂ hP)

/-! ### 2. Row and Column Cluster Incidence Matrices $A_1, A_2$ -/

/-- Row-cluster incidence matrix $A_1 \in \mathbb{R}^{n^2 \times n}$ (Appendix G.1,
lines 1288–1293). -/
def rowClusterMatrix (n : ℕ) : Matrix (Fin (n ^ 2)) (Fin n) ℝ :=
  Matrix.of fun r i ↦ if ((dyadicIdxEquiv n).symm r).1 = i then 1 else 0

theorem rowClusterMatrix_def (n : ℕ) :
    rowClusterMatrix n =
      Matrix.of fun r i ↦ if ((dyadicIdxEquiv n).symm r).1 = i then 1 else 0 := by rfl

@[simp, grind =]
theorem rowClusterMatrix_apply (n : ℕ) (r : Fin (n ^ 2)) (i : Fin n) :
    rowClusterMatrix n r i = if ((dyadicIdxEquiv n).symm r).1 = i then 1 else 0 := by rfl

/-- Column-cluster incidence matrix $A_2 \in \mathbb{R}^{n^2 \times n}$ (Appendix G.1,
lines 1294–1299). -/
def colClusterMatrix (n : ℕ) : Matrix (Fin (n ^ 2)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if ((dyadicIdxEquiv n).symm r).2 = j then 1 else 0

theorem colClusterMatrix_def (n : ℕ) :
    colClusterMatrix n =
      Matrix.of fun r j ↦ if ((dyadicIdxEquiv n).symm r).2 = j then 1 else 0 := by rfl

@[simp, grind =]
theorem colClusterMatrix_apply (n : ℕ) (r : Fin (n ^ 2)) (j : Fin n) :
    colClusterMatrix n r j = if ((dyadicIdxEquiv n).symm r).2 = j then 1 else 0 := by rfl

/-- Stacked idiosyncratic cell vector $\zeta \in \mathbb{R}^{n^2}$ (Appendix G.1,
line 1285). -/
def dyadicCellVec (n : ℕ) (ζ : Fin n × Fin n → ℝ) : Fin (n ^ 2) → ℝ :=
  fun r ↦ ζ ((dyadicIdxEquiv n).symm r)

theorem dyadicCellVec_def (n : ℕ) (ζ : Fin n × Fin n → ℝ) :
    dyadicCellVec n ζ = fun r ↦ ζ ((dyadicIdxEquiv n).symm r) := by rfl

@[simp, grind =]
theorem dyadicCellVec_apply (n : ℕ) (ζ : Fin n × Fin n → ℝ) (r : Fin (n ^ 2)) :
    dyadicCellVec n ζ r = ζ ((dyadicIdxEquiv n).symm r) := by rfl

@[simp, grind =]
theorem rowClusterMatrix_mulVec (n : ℕ) (η : Fin n → ℝ) (r : Fin (n ^ 2)) :
    (rowClusterMatrix n).mulVec η r = η ((dyadicIdxEquiv n).symm r).1 := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem colClusterMatrix_mulVec (n : ℕ) (ξ : Fin n → ℝ) (r : Fin (n ^ 2)) :
    (colClusterMatrix n).mulVec ξ r = ξ ((dyadicIdxEquiv n).symm r).2 := by
  simp [Matrix.mulVec, dotProduct]

theorem dyadicStackVec_randomEffectsError_eq (n : ℕ) (ω : RandomEffectsSpace n) :
    dyadicStackVec (randomEffectsError n ω) =
      (rowClusterMatrix n).mulVec ω.1 + (colClusterMatrix n).mulVec ω.2.1 +
        dyadicCellVec n ω.2.2 := by ext r; simp

theorem sum_rowClusterMatrix_sq (n : ℕ) (i : Fin n) :
    (∑ r : Fin (n ^ 2), (rowClusterMatrix n r i) ^ 2) = (n : ℝ) := by
  rw [← Equiv.sum_comp (dyadicIdxEquiv n) (fun r ↦ (rowClusterMatrix n r i) ^ 2),
    Fintype.sum_prod_type]
  simp [rowClusterMatrix_apply]

theorem sum_colClusterMatrix_sq (n : ℕ) (j : Fin n) :
    (∑ r : Fin (n ^ 2), (colClusterMatrix n r j) ^ 2) = (n : ℝ) := by
  rw [← Equiv.sum_comp (dyadicIdxEquiv n) (fun r ↦ (colClusterMatrix n r j) ^ 2),
    Fintype.sum_prod_type]
  simp [colClusterMatrix_apply]

@[simp, grind =]
theorem frobeniusNormSq_rowClusterMatrix (n : ℕ) :
    frobeniusNormSq (rowClusterMatrix n) = (n : ℝ) ^ 2 := by
  rw [frobeniusNormSq_def, Finset.sum_comm]; simp_rw [sum_rowClusterMatrix_sq]; simp [sq]

@[simp, grind =]
theorem frobeniusNormSq_colClusterMatrix (n : ℕ) :
    frobeniusNormSq (colClusterMatrix n) = (n : ℝ) ^ 2 := by
  rw [frobeniusNormSq_def, Finset.sum_comm]; simp_rw [sum_colClusterMatrix_sq]; simp [sq]

@[simp, grind =]
theorem rowClusterMatrix_transpose_mul_self (n : ℕ) :
    (rowClusterMatrix n)ᵀ * rowClusterMatrix n =
      (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [← Equiv.sum_comp (dyadicIdxEquiv n)
    (fun r ↦ rowClusterMatrix n r i₁ * rowClusterMatrix n r i₂), Fintype.sum_prod_type]
  by_cases h : i₁ = i₂
  · subst h; simp [rowClusterMatrix_apply]
  · have h' : i₂ ≠ i₁ := Ne.symm h; simp [rowClusterMatrix_apply, h, h']

@[simp, grind =]
theorem colClusterMatrix_transpose_mul_self (n : ℕ) :
    (colClusterMatrix n)ᵀ * colClusterMatrix n =
      (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [← Equiv.sum_comp (dyadicIdxEquiv n)
    (fun r ↦ colClusterMatrix n r j₁ * colClusterMatrix n r j₂), Fintype.sum_prod_type]
  by_cases h : j₁ = j₂
  · subst h; simp [colClusterMatrix_apply]
  · have h' : j₂ ≠ j₁ := Ne.symm h; simp [colClusterMatrix_apply, h, h']

theorem isSymmIdempotent_rowClusterProj {n : ℕ} (hn : 0 < n) :
    IsSymmIdempotent ((1 / (n : ℝ)) • (rowClusterMatrix n * (rowClusterMatrix n)ᵀ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨by rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose], ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rowClusterMatrix n)ᵀ (rowClusterMatrix n) (rowClusterMatrix n)ᵀ,
    rowClusterMatrix_transpose_mul_self, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    smul_smul]
  congr 1; field_simp [hn0]

theorem trace_rowClusterProj {n : ℕ} (hn : 0 < n) :
    ((1 / (n : ℝ)) • (rowClusterMatrix n * (rowClusterMatrix n)ᵀ)).trace = (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Matrix.trace_smul, Matrix.trace_mul_comm, rowClusterMatrix_transpose_mul_self,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  field_simp [hn0]

theorem isSymmIdempotent_colClusterProj {n : ℕ} (hn : 0 < n) :
    IsSymmIdempotent ((1 / (n : ℝ)) • (colClusterMatrix n * (colClusterMatrix n)ᵀ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨by rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose], ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (colClusterMatrix n)ᵀ (colClusterMatrix n) (colClusterMatrix n)ᵀ,
    colClusterMatrix_transpose_mul_self, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    smul_smul]
  congr 1; field_simp [hn0]

theorem trace_colClusterProj {n : ℕ} (hn : 0 < n) :
    ((1 / (n : ℝ)) • (colClusterMatrix n * (colClusterMatrix n)ᵀ)).trace = (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Matrix.trace_smul, Matrix.trace_mul_comm, colClusterMatrix_transpose_mul_self,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  field_simp [hn0]

theorem sum_mulVec_proj_sq_le_of_transpose_mul_self {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1) (w : Fin N → ℝ) :
    ∑ i : Fin N, ((V * Vᵀ).mulVec w i) ^ 2 ≤ ∑ i : Fin N, (w i) ^ 2 := by
  have hsymm := isSymmIdempotent_mul_transpose_of_transpose_mul_self hV
  let u := (V * Vᵀ).mulVec w
  let z := w - u
  have horth : dotProduct u z = 0 := by
    have hu : dotProduct u u = dotProduct u w := by
      dsimp [u]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.1,
        Matrix.mulVec_mulVec, hsymm.2]
    simp only [z, dotProduct_sub, hu, sub_self]
  have hpyth : (∑ i : Fin N, (w i) ^ 2) =
      (∑ i : Fin N, (u i) ^ 2) + (∑ i : Fin N, (z i) ^ 2) := by
    have h1 : ∀ i : Fin N, (w i) ^ 2 = (u i) ^ 2 + 2 * (u i * z i) + (z i) ^ 2 := by
      intro i; simp only [z, Pi.sub_apply]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : (∑ i : Fin N, u i * z i) = dotProduct u z := rfl
    rw [h2, horth, mul_zero, add_zero]
  rw [hpyth]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))

theorem sum_mulVec_sq_eq_of_transpose_mul_self {N : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Qᵀ * Q = 1) (w : Fin N → ℝ) :
    ∑ i : Fin N, (Q.mulVec w i) ^ 2 = ∑ i : Fin N, (w i) ^ 2 := by
  let B : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun s _ ↦ w s
  have h1 : (∑ s : Fin N, (Q.mulVec w s) ^ 2) = ((Q * B)ᵀ * (Q * B)) 0 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, B, of_apply,
      sq]
  have h2 : (Q * B)ᵀ * (Q * B) = Bᵀ * B := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q B, hQ, Matrix.one_mul]
  rw [h1, h2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, B, of_apply, sq]

theorem frobeniusNormSq_eq_sum_col {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq A = ∑ j : Fin k, ∑ i : Fin m, (A i j) ^ 2 := by
  rw [frobeniusNormSq_def, Finset.sum_comm]

theorem frobeniusNormSq_proj_mul_le {N r k : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1) (B : Matrix (Fin N) (Fin k) ℝ) :
    frobeniusNormSq (V * Vᵀ * B) ≤ frobeniusNormSq B := by
  rw [frobeniusNormSq_eq_sum_col, frobeniusNormSq_eq_sum_col]
  exact Finset.sum_le_sum fun l _ ↦ sum_mulVec_proj_sq_le_of_transpose_mul_self hV (fun s ↦ B s l)

theorem sum_rowClusterMatrix_mulVec_sq (n : ℕ) (u : Fin n → ℝ) :
    (∑ r : Fin (n ^ 2), ((rowClusterMatrix n).mulVec u r) ^ 2) =
      (n : ℝ) * ∑ i : Fin n, (u i) ^ 2 := by
  simp_rw [rowClusterMatrix_mulVec]
  rw [← Equiv.sum_comp (dyadicIdxEquiv n) (fun r ↦ (u ((dyadicIdxEquiv n).symm r).1) ^ 2),
    Fintype.sum_prod_type]
  simp [Finset.mul_sum]

theorem sum_colClusterMatrix_mulVec_sq (n : ℕ) (u : Fin n → ℝ) :
    (∑ r : Fin (n ^ 2), ((colClusterMatrix n).mulVec u r) ^ 2) =
      (n : ℝ) * ∑ j : Fin n, (u j) ^ 2 := by
  simp_rw [colClusterMatrix_mulVec]
  rw [← Equiv.sum_comp (dyadicIdxEquiv n) (fun r ↦ (u ((dyadicIdxEquiv n).symm r).2) ^ 2),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp [Finset.mul_sum]

theorem sum_rowClusterMatrix_transpose_mulVec_sq_le (n : ℕ) (w : Fin (n ^ 2) → ℝ) :
    (∑ i : Fin n, ((rowClusterMatrix n)ᵀ.mulVec w i) ^ 2) ≤
      (n : ℝ) * ∑ r : Fin (n ^ 2), (w r) ^ 2 := by
  have h1 : ∀ i : Fin n,
      (rowClusterMatrix n)ᵀ.mulVec w i = ∑ j : Fin n, w (dyadicIdxEquiv n (i, j)) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Equiv.sum_comp (dyadicIdxEquiv n) (fun r ↦ rowClusterMatrix n r i * w r),
      Fintype.sum_prod_type]
    simp [rowClusterMatrix_apply]
  have h2 : ∀ i : Fin n, ((rowClusterMatrix n)ᵀ.mulVec w i) ^ 2 ≤
      (n : ℝ) * ∑ j : Fin n, (w (dyadicIdxEquiv n (i, j))) ^ 2 := fun i ↦ by
    rw [h1 i]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ w (dyadicIdxEquiv n (i, j)))
  calc (∑ i : Fin n, ((rowClusterMatrix n)ᵀ.mulVec w i) ^ 2)
      ≤ ∑ i : Fin n, (n : ℝ) * ∑ j : Fin n, (w (dyadicIdxEquiv n (i, j))) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ h2 i
    _ = (n : ℝ) * ∑ r : Fin (n ^ 2), (w r) ^ 2 := by
        rw [← Finset.mul_sum, ← Equiv.sum_comp (dyadicIdxEquiv n) (fun r ↦ (w r) ^ 2),
          Fintype.sum_prod_type]

theorem sum_colClusterMatrix_transpose_mulVec_sq_le (n : ℕ) (w : Fin (n ^ 2) → ℝ) :
    (∑ j : Fin n, ((colClusterMatrix n)ᵀ.mulVec w j) ^ 2) ≤
      (n : ℝ) * ∑ r : Fin (n ^ 2), (w r) ^ 2 := by
  have h1 : ∀ j : Fin n,
      (colClusterMatrix n)ᵀ.mulVec w j = ∑ i : Fin n, w (dyadicIdxEquiv n (i, j)) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Equiv.sum_comp (dyadicIdxEquiv n) (fun r ↦ colClusterMatrix n r j * w r),
      Fintype.sum_prod_type, Finset.sum_comm]
    simp [colClusterMatrix_apply]
  have h2 : ∀ j : Fin n, ((colClusterMatrix n)ᵀ.mulVec w j) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (w (dyadicIdxEquiv n (i, j))) ^ 2 := fun j ↦ by
    rw [h1 j]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ w (dyadicIdxEquiv n (i, j)))
  calc (∑ j : Fin n, ((colClusterMatrix n)ᵀ.mulVec w j) ^ 2)
      ≤ ∑ j : Fin n, (n : ℝ) * ∑ i : Fin n, (w (dyadicIdxEquiv n (i, j))) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ h2 j
    _ = (n : ℝ) * ∑ r : Fin (n ^ 2), (w r) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm,
          ← Equiv.sum_comp (dyadicIdxEquiv n) (fun r ↦ (w r) ^ 2), Fintype.sum_prod_type]

theorem frobeniusNormSq_rowClusterMatrix_transpose_mul_le {n k : ℕ}
    (B : Matrix (Fin (n ^ 2)) (Fin k) ℝ) :
    frobeniusNormSq ((rowClusterMatrix n)ᵀ * B) ≤ (n : ℝ) * frobeniusNormSq B := by
  rw [frobeniusNormSq_eq_sum_col, frobeniusNormSq_eq_sum_col, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ sum_rowClusterMatrix_transpose_mulVec_sq_le n (fun r ↦ B r l)

theorem frobeniusNormSq_colClusterMatrix_transpose_mul_le {n k : ℕ}
    (B : Matrix (Fin (n ^ 2)) (Fin k) ℝ) :
    frobeniusNormSq ((colClusterMatrix n)ᵀ * B) ≤ (n : ℝ) * frobeniusNormSq B := by
  rw [frobeniusNormSq_eq_sum_col, frobeniusNormSq_eq_sum_col, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ sum_colClusterMatrix_transpose_mulVec_sq_le n (fun r ↦ B r l)

/-- Diagonal entry bound $|(B^\top V V^\top Q B)_{ii}| \le \sum_s B_{s,i}^2$ when
$V^\top V = I_r$ and $Q^\top Q = I_N$ (Appendix G.1, lines 1407–1408). -/
theorem abs_diag_transpose_mul_proj_mul_orth_mul_le {N r k : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Qᵀ * Q = 1)
    (B : Matrix (Fin N) (Fin k) ℝ) (i : Fin k) :
    |(Bᵀ * (V * Vᵀ * Q) * B) i i| ≤ ∑ s : Fin N, (B s i) ^ 2 := by
  let b : Fin N → ℝ := fun s ↦ B s i
  have hquad : ∀ A : Matrix (Fin N) (Fin N) ℝ,
      (Bᵀ * A * B) i i = ∑ s₁ : Fin N, b s₁ * (A.mulVec b s₁) := fun A ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul, b]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by ring
  have hentry : (Bᵀ * (V * Vᵀ * Q) * B) i i =
      ∑ s₁ : Fin N, b s₁ * ((V * Vᵀ).mulVec (Q.mulVec b) s₁) := by
    rw [hquad (V * Vᵀ * Q)]
    exact Finset.sum_congr rfl fun s₁ _ ↦ by rw [Matrix.mulVec_mulVec]
  have hQ_norm : (∑ s : Fin N, (Q.mulVec b s) ^ 2) = ∑ s : Fin N, (b s) ^ 2 :=
    sum_mulVec_sq_eq_of_transpose_mul_self hQ b
  have hV_norm : (∑ s : Fin N, ((V * Vᵀ).mulVec (Q.mulVec b) s) ^ 2) ≤ ∑ s : Fin N, (b s) ^ 2 :=
    (sum_mulVec_proj_sq_le_of_transpose_mul_self hV (Q.mulVec b)).trans_eq hQ_norm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    b (fun s ↦ (V * Vᵀ).mulVec (Q.mulVec b) s)
  have hsq : ((Bᵀ * (V * Vᵀ * Q) * B) i i) ^ 2 ≤ (∑ s : Fin N, (b s) ^ 2) ^ 2 := by
    rw [hentry]
    exact (hcs.trans (mul_le_mul_of_nonneg_left hV_norm
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq (sq _).symm
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end Papers.arxiv_2601_08610
