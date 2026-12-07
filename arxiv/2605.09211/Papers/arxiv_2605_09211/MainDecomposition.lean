module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "A Variational Equation and
   Lower Bound for the Linear Least-Squares Backward Error", arXiv:2605.09211 (v1),
   https://arxiv.org/abs/2605.09211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Basic

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.NumericalAnalysis.LinearAlgebra.IndefinitePencil.HyperbolicCS
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Spectral
import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_09211.IndefiniteVariational
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.PosDef

/-!
# Main Backward-Error Decomposition and Single-Right-Hand-Side Formula

Formalization of Section 4 (`main.tex:403-553`) and the matching statement in Section 1 of
Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward Error*
(`arXiv:2605.09211v1`):

1. **Main decomposition theorem (`isGreatest_mainDecomposition_sq`,
   `isGreatest_mainDecomposition`, `lsBinaryBackwardError_eq_sSup_mainDecomposition`)**:
   for any $A \in \mathbb{R}^{m \times n}$ and $R \in \mathbb{R}^{m \times d}$ with
   $k = \min(n, d)$,
   $$ \mu(A, R) = \max_{P \in V_k(\mathbb{R}^n),\; Q \in V_k(\mathbb{R}^d)}
        \left(\sum_{i=0}^{k-1} \mu(A p_i, R q_i)^2\right)^{1/2}, $$
   proved via the hyperbolic CS decomposition (`Matrix.exists_hyperbolicCS`,
   `Matrix.hyperbolicCS_converse`), compactness of the Stiefel manifold
   (`Matrix.isCompact_stiefelMatrixSet`), and continuity of symmetric eigenvalues
   (`Matrix.continuous_eigenvalues`).
2. **Rank-two closed-form formula (`lsBinaryBackwardError_replicateCol_eq_half_abs_sub_norm`,
   `lsBinaryBackwardError_replicateCol_eq_div_add_norm`)**:
   for $a, r \in \mathbb{R}^m$ with $a \neq 0 \lor r \neq 0$,
   $$ \mu([a], [r]) = \frac{\lvert \|a + r\|_2 - \|a - r\|_2 \rvert}{2}
                    = \frac{2 |a^{\top} r|}{\|a + r\|_2 + \|a - r\|_2}. $$
3. **Single-right-hand-side maximization and optimal direction**:
   - `lsBinaryBackwardError_single_rhs_eq_max_pinv` & `lsBinaryBackwardError_single_rhs_eq_sSup`:
     when $0 < \mu(A, [r])$, $\mu(A, [r])$ equals the attained maximum of
     $\frac{2 |p^{\top} A^{\top} r|}{\|A p + r\|_2 + \|A p - r\|_2}$ over unit vectors
     $\|p\|_2 = 1$, and is attained unconditionally by normalizing the pseudoinverse vector
     $(A^{\top} A + (\|r\|_2^2 - \mu^2) I_n)^\dagger A^{\top} r$.
   - `lsBinaryBackwardError_single_rhs_attainment_inv_of_lt` and
     `lsBinaryBackwardError_single_rhs_attainment_inv_of_injective`: conditional ordinary-inverse
     attainment theorems when $\mu(A, [r]) < \|r\|_2$ or `Function.Injective A.mulVec`.

## Main declarations

- `Papers.arxiv_2605_09211.isGreatest_mainDecomposition_sq`
- `Papers.arxiv_2605_09211.isGreatest_mainDecomposition`
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_sq_eq_sSup_mainDecomposition`
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_eq_sSup_mainDecomposition`
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_replicateCol_eq_half_abs_sub_norm`
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_replicateCol_eq_div_add_norm`
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_single_rhs_eq_max_pinv`
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_single_rhs_eq_sSup`
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_single_rhs_attainment_inv_of_lt`
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_single_rhs_attainment_inv_of_injective`

## Source correspondence

- `main.tex` (Sections 1 and 4):
  - Theorem 1 (`main.tex:175-181`, proof `main.tex:406-417`) and Eq. (3) (`main.tex:177`):
    `isGreatest_mainDecomposition_sq`, `isGreatest_mainDecomposition`,
    `lsBinaryBackwardError_sq_eq_sSup_mainDecomposition`,
    `lsBinaryBackwardError_eq_sSup_mainDecomposition`.
  - Theorem 3 (`main.tex:421-427`):
    `lsBinaryBackwardError_replicateCol_eq_half_abs_sub_norm`,
    `lsBinaryBackwardError_replicateCol_eq_div_add_norm`.
  - Theorem 4 (`main.tex:467-473`) and Eq. (11) (`main.tex:469`):
    `lsBinaryBackwardError_single_rhs_eq_max_pinv`, `lsBinaryBackwardError_single_rhs_eq_sSup`,
    `lsBinaryBackwardError_single_rhs_attainment_inv_of_lt`,
    `lsBinaryBackwardError_single_rhs_attainment_inv_of_injective`.
-/

public section

open Filter
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped MatrixOrder Topology

namespace Papers.arxiv_2605_09211

/-! ### 1. Private Helpers for Euclidean Norms, Stiefel Products, and Continuity -/

section PrivateHelpers

private lemma dotProduct_mulVec_comm' {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (K : Matrix α β ℝ) (w : β → ℝ) : (K *ᵥ w) ⬝ᵥ u = (Kᵀ *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma dotProduct_mulVec_eq' {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (K : Matrix α β ℝ) (w : β → ℝ) : u ⬝ᵥ (K *ᵥ w) = (Kᵀ *ᵥ u) ⬝ᵥ w :=
  (dotProduct_comm u (K *ᵥ w)).trans (dotProduct_mulVec_comm' u K w)

private lemma norm_toLp_sq_eq_dotProduct {α : Type*} [Fintype α] (x : α → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private lemma norm_toLp_pos_of_ne_zero {α : Type*} [Fintype α] {x : α → ℝ} (hx : x ≠ 0) :
    0 < ‖WithLp.toLp 2 x‖ :=
  norm_pos_iff.mpr fun h0 ↦ hx (by simpa using congrArg WithLp.ofLp h0)

private lemma frobenius_norm_sq_replicateCol' {m : ℕ} (r : Fin m → ℝ) :
    ‖Matrix.replicateCol (Fin 1) r‖ ^ 2 = ‖WithLp.toLp 2 r‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul, EuclideanSpace.norm_sq_eq]
  simp [Matrix.trace, Matrix.mul_apply, sq]

private lemma frobenius_norm_replicateCol' {m : ℕ} (r : Fin m → ℝ) :
    ‖Matrix.replicateCol (Fin 1) r‖ = ‖WithLp.toLp 2 r‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_replicateCol' r)

private lemma transpose_replicateCol_mul_self' {m : ℕ} (r : Fin m → ℝ) :
    (Matrix.replicateCol (Fin 1) r)ᵀ * Matrix.replicateCol (Fin 1) r =
      (‖WithLp.toLp 2 r‖ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_apply, EuclideanSpace.norm_sq_eq]; simp [sq]

private lemma frobenius_norm_sq_mul_orthogonal_right {m d : ℕ}
    (R : Matrix (Fin m) (Fin d) ℝ) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    ‖R * Q‖ ^ 2 = ‖R‖ ^ 2 := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [Matrix.frobenius_norm_sq_eq_trace_mul_transpose,
    Matrix.frobenius_norm_sq_eq_trace_mul_transpose, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]

private lemma frobenius_norm_sq_eq_sum_col {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin d, ‖WithLp.toLp 2 (M.col i)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Matrix.col_apply]

private lemma col_mul_eq_mulVec_col {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (i : Fin k) :
    (A * P).col i = A *ᵥ P.col i := by
  ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]

private lemma mul_fromCols_hyperbolicCS_col {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (P : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (s c : Fin d → ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) (hZ : Zᵀ * Z = 1) :
    let X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ :=
      Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (Matrix.diagonal s) (Matrix.diagonal c) * Zᵀ
    ‖Matrix.fromCols A R * X‖ ^ 2 = ∑ i : Fin d,
      ‖Matrix.fromCols (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
          (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) *
        Matrix.fromRows (Matrix.of ![![s i]]) (Matrix.of ![![c i]])‖ ^ 2 := by
  intro X
  let M : Matrix (Fin m) (Fin d) ℝ :=
    Matrix.fromCols A R *
      (Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (Matrix.diagonal s) (Matrix.diagonal c))
  have hX_eq : Matrix.fromCols A R * X = M * Zᵀ := by
    dsimp [X, M]; simp only [Matrix.mul_assoc]
  have hZt_ortho : (Zᵀ)ᵀ * Zᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hZ
  rw [hX_eq, frobenius_norm_sq_mul_orthogonal_right M hZt_ortho, frobenius_norm_sq_eq_sum_col]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : M.col i = s i • (A *ᵥ P.col i) + c i • (R *ᵥ Q.col i) := by
    ext r
    have hM1 :
        Matrix.fromCols A R * Matrix.fromBlocks P 0 0 Q = Matrix.fromCols (A * P) (R * Q) := by
      ext x (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
    have hM2 : M = A * P * Matrix.diagonal s + R * Q * Matrix.diagonal c := by
      dsimp [M]; rw [← Matrix.mul_assoc, hM1, Matrix.fromCols_mul_fromRows]
    rw [hM2, Matrix.col_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_diagonal,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← col_mul_eq_mulVec_col A P i, ← col_mul_eq_mulVec_col R Q i, mul_comm (s i), mul_comm (c i)]
    rfl
  have hrhs_col :
      Matrix.fromCols (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
          (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) *
        Matrix.fromRows (Matrix.of ![![s i]]) (Matrix.of ![![c i]]) =
        Matrix.replicateCol (Fin 1) (M.col i) := by
    ext r j; fin_cases j
    rw [Matrix.replicateCol_apply, hcol]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  rw [hrhs_col, frobenius_norm_sq_replicateCol']

private lemma exists_hyperbolicCS_pair_of_indefinite_fin_one {Y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ}
    (hY : Yᵀ * Matrix.indefiniteSignature 1 1 * Y = -1) :
    Y (Sum.inr 0) 0 ^ 2 - Y (Sum.inl 0) 0 ^ 2 = 1 := by
  have h00 := congrFun (congrFun hY 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.indefiniteSignature_inl_inl, Matrix.indefiniteSignature_inl_inr,
    Matrix.indefiniteSignature_inr_inl, Matrix.indefiniteSignature_inr_inr,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, mul_neg, Matrix.neg_apply,
    Matrix.one_apply] at h00
  linarith

private lemma continuous_sum_univ' {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih

private lemma continuous_lsBinaryBackwardError_replicateCol_sq {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    Continuous fun pq : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
      ∑ i : Fin d, Matrix.lsBinaryBackwardError
        (Matrix.replicateCol (Fin 1) (A *ᵥ pq.1.col i))
        (Matrix.replicateCol (Fin 1) (R *ᵥ pq.2.col i)) ^ 2 := by
  refine continuous_sum_univ' fun i ↦ ?_
  let Afun : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m) (Fin 1) ℝ :=
    fun pq ↦ Matrix.replicateCol (Fin 1) (A *ᵥ pq.1.col i)
  let Rfun : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m) (Fin 1) ℝ :=
    fun pq ↦ Matrix.replicateCol (Fin 1) (R *ᵥ pq.2.col i)
  have hA_cont : Continuous Afun := by
    refine continuous_pi fun r ↦ continuous_pi fun _ ↦ ?_
    simp only [Afun, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
    exact continuous_sum_univ' fun j ↦
      continuous_const.mul ((continuous_apply i).comp ((continuous_apply j).comp continuous_fst))
  have hR_cont : Continuous Rfun := by
    refine continuous_pi fun r ↦ continuous_pi fun _ ↦ ?_
    simp only [Rfun, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
    exact continuous_sum_univ' fun j ↦
      continuous_const.mul ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))
  let Hfun : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun pq ↦ Afun pq * (Afun pq)ᵀ - Rfun pq * (Rfun pq)ᵀ
  have hH_herm : ∀ pq, (Hfun pq).IsHermitian := fun pq ↦
    Matrix.isHermitian_sub_mul_transpose (Afun pq) (Rfun pq)
  have hH_cont : Continuous Hfun :=
    (hA_cont.matrix_mul hA_cont.matrix_transpose).sub
      (hR_cont.matrix_mul hR_cont.matrix_transpose)
  have heig_cont : Continuous fun pq ↦
      ∑ j : Fin m, min ((hH_herm pq).eigenvalues j) 0 := by
    refine continuous_sum_univ' fun j ↦ ?_
    exact ((continuous_apply j).comp (Matrix.continuous_eigenvalues.comp
      (Continuous.subtype_mk hH_cont hH_herm))).min continuous_const
  simp_rw [Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum]
  exact ((hR_cont.norm).pow 2).add heig_cont

end PrivateHelpers

/-! ### 2. Main Decomposition Theorem (Theorem 1, `main.tex:175-181`) -/

section MainDecomposition

private lemma finset_sum_le_of_iterated_choice {d : ℕ}
    (S : Fin d → Set ℝ) (hSne : ∀ i, (S i).Nonempty)
    {B : ℝ} (hbound : ∀ f : Fin d → ℝ, (∀ i, f i ∈ S i) → ∑ i : Fin d, f i ≤ B) :
    ∑ i : Fin d, sSup (S i) ≤ B := by
  have haux : ∀ k : ℕ, k ≤ d →
      ∀ f : Fin d → ℝ, (∀ i : Fin d, k ≤ i.1 → f i ∈ S i) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), sSup (S i)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1), f i) ≤ B := by
    intro k
    induction k with
    | zero =>
      intro _ f hf
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add,
        Nat.zero_le, Finset.filter_true]
      exact hbound f fun i ↦ hf i (Nat.zero_le _)
    | succ k ih =>
      intro hk f hf
      have hk_lt : k < d := hk
      let idx : Fin d := ⟨k, hk_lt⟩
      have hf_rem : ∀ i : Fin d, k ≤ i.1 → i ≠ idx → f i ∈ S i := fun i hi hne ↦
        hf i (Nat.succ_le_of_lt (lt_of_le_of_ne hi (fun h ↦ hne (Fin.ext h.symm))))
      have hsub_le : sSup (S idx) ≤
          B - (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), sSup (S i)) -
            (∑ i ∈ (Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1)).erase idx, f i) := by
        refine csSup_le (hSne idx) fun x hx ↦ ?_
        let g : Fin d → ℝ := fun i ↦ if i = idx then x else f i
        have hg : ∀ i : Fin d, k ≤ i.1 → g i ∈ S i := fun i hi ↦ by
          by_cases hie : i = idx
          · simp only [g, hie, ↓reduceIte]; exact hx
          · simp only [g, hie, ↓reduceIte]; exact hf_rem i hi hie
        have hstep := ih (Nat.le_of_lt hk_lt) g hg
        have hidx_mem : idx ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ idx, le_rfl⟩
        have hsum_g :
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1), g i =
              x + ∑ i ∈ (Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1)).erase idx, f i := by
          rw [← Finset.add_sum_erase _ g hidx_mem]
          congr 1
          · simp [g]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [g, Finset.ne_of_mem_erase hi]
        linarith
      have hsplit_lt : Finset.univ.filter (fun i : Fin d ↦ i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin d ↦ i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hidx_nmem : idx ∉ Finset.univ.filter (fun i : Fin d ↦ i.1 < k) := by
        simp [idx]
      have hsplit_ge : (Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1)).erase idx =
          Finset.univ.filter (fun i : Fin d ↦ k + 1 ≤ i.1) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff, idx]; omega
      rw [hsplit_lt, Finset.sum_insert hidx_nmem, ← hsplit_ge]
      linarith
  have hfinal := haux d le_rfl (fun i ↦ (hSne i).some) (fun i hi ↦ absurd hi (not_le.mpr i.2))
  simp only [Fin.is_lt, Finset.filter_true, not_le_of_gt, Finset.filter_false,
    Finset.sum_empty, add_zero] at hfinal
  exact hfinal

private lemma isGreatest_mainDecomposition_sq_of_le {m n d : ℕ} (hnd : d ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    IsGreatest
      {v : ℝ | ∃ (P : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ),
        P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin d) ∧
        Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin d) ∧
        v = ∑ i : Fin d,
          Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
            (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) ^ 2}
      (Matrix.lsBinaryBackwardError A R ^ 2) := by
  let obj : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → ℝ := fun pq ↦
    ∑ i : Fin d, Matrix.lsBinaryBackwardError
      (Matrix.replicateCol (Fin 1) (A *ᵥ pq.1.col i))
      (Matrix.replicateCol (Fin 1) (R *ᵥ pq.2.col i)) ^ 2
  let K : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.stiefelMatrixSet (Fin n) (Fin d) ×ˢ Matrix.stiefelMatrixSet (Fin d) (Fin d)
  have hS_eq :
      {v : ℝ | ∃ (P : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ),
        P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin d) ∧
        Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin d) ∧ v = obj (P, Q)} = obj '' K := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists, K]
    constructor
    · rintro ⟨P, Q, hP, hQ, rfl⟩; exact ⟨P, Q, ⟨hP, hQ⟩, rfl⟩
    · rintro ⟨P, Q, ⟨hP, hQ⟩, hv⟩; exact ⟨P, Q, hP, hQ, hv.symm⟩
  have hK_ne : K.Nonempty :=
    ⟨(((Matrix.stiefelMatrixSet_nonempty_iff (Fin n) (Fin d)).mpr
        (by simpa only [Fintype.card_fin] using hnd)).some,
      ((Matrix.stiefelMatrixSet_nonempty_iff (Fin d) (Fin d)).mpr le_rfl).some),
      ((Matrix.stiefelMatrixSet_nonempty_iff (Fin n) (Fin d)).mpr
        (by simpa only [Fintype.card_fin] using hnd)).some_mem,
      ((Matrix.stiefelMatrixSet_nonempty_iff (Fin d) (Fin d)).mpr le_rfl).some_mem⟩
  have hK_comp : IsCompact K :=
    (Matrix.isCompact_stiefelMatrixSet (Fin n) (Fin d)).prod
      (Matrix.isCompact_stiefelMatrixSet (Fin d) (Fin d))
  have hupper : ∀ pq ∈ K, obj pq ≤ Matrix.lsBinaryBackwardError A R ^ 2 := by
    rintro ⟨P, Q⟩ ⟨hP, hQ⟩
    have hPT : Pᵀ * P = 1 := Matrix.isOrthonormalCols_iff.mp hP
    have hQT : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
    let T : Fin d → Set ℝ := fun i ↦
      {v : ℝ | ∃ Y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ,
        Yᵀ * Matrix.indefiniteSignature 1 1 * Y = -1 ∧
        v = ‖Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)‖ ^ 2 -
          ‖Matrix.fromCols (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
            (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) * Y‖ ^ 2}
    have hT_eq : ∀ i, Matrix.lsBinaryBackwardError
        (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
        (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) ^ 2 = sSup (T i) := fun i ↦
      lsBinaryBackwardError_sq_eq_sSup_indefinite _ _
    simp_rw [obj, hT_eq]
    refine finset_sum_le_of_iterated_choice T
      (fun i ↦ nonempty_indefiniteVariationalSet _ _) ?_
    intro f hf
    choose Y hYJ hfY using hf
    let s : Fin d → ℝ := fun i ↦ Y i (Sum.inl 0) 0
    let c : Fin d → ℝ := fun i ↦ Y i (Sum.inr 0) 0
    have hcs : ∀ i, c i ^ 2 - s i ^ 2 = 1 := fun i ↦
      exists_hyperbolicCS_pair_of_indefinite_fin_one (hYJ i)
    let X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ :=
      Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (Matrix.diagonal s) (Matrix.diagonal c) *
        (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ
    have hX_feas : Xᵀ * Matrix.indefiniteSignature n d * X = -1 :=
      Matrix.hyperbolicCS_converse hQT (by simp) hPT hcs rfl
    have hX_obj : ∑ i : Fin d, f i = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2 := by
      have hY_eq : ∀ i : Fin d,
          Y i = Matrix.fromRows (Matrix.of ![![s i]]) (Matrix.of ![![c i]]) := fun i ↦ by
        ext (a | a) b <;> fin_cases a <;> fin_cases b <;> rfl
      have hsum_R : ∑ i : Fin d, ‖Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)‖ ^ 2 = ‖R‖ ^ 2 := by
        calc ∑ i : Fin d, ‖Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)‖ ^ 2
            = ∑ i : Fin d, ‖WithLp.toLp 2 ((R * Q).col i)‖ ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [frobenius_norm_sq_replicateCol', col_mul_eq_mulVec_col]
          _ = ‖R * Q‖ ^ 2 := (frobenius_norm_sq_eq_sum_col (R * Q)).symm
          _ = ‖R‖ ^ 2 := frobenius_norm_sq_mul_orthogonal_right R hQT
      have hsum_AX := mul_fromCols_hyperbolicCS_col A R P Q s c 1 (by simp)
      have hsum_terms :
          ∑ i : Fin d, ‖Matrix.fromCols (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
              (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) * Y i‖ ^ 2 =
            ‖Matrix.fromCols A R * X‖ ^ 2 := by
        rw [hsum_AX]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hY_eq i]
      calc ∑ i : Fin d, f i
          = ∑ i : Fin d, (‖Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)‖ ^ 2 -
              ‖Matrix.fromCols (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
                (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) * Y i‖ ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ hfY i
        _ = (∑ i : Fin d, ‖Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)‖ ^ 2) -
              ∑ i : Fin d, ‖Matrix.fromCols (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
                (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) * Y i‖ ^ 2 := by
              rw [Finset.sum_sub_distrib]
        _ = ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2 := by rw [hsum_R, hsum_terms]
    rw [hX_obj, lsBinaryBackwardError_sq_eq_sSup_indefinite]
    exact le_csSup (bddAbove_indefiniteVariationalSet A R) ⟨X, hX_feas, rfl⟩
  obtain ⟨pq_opt, hpq_mem, hpq_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne (continuous_lsBinaryBackwardError_replicateCol_sq A R).continuousOn
  have hlower : Matrix.lsBinaryBackwardError A R ^ 2 ≤ obj pq_opt := by
    rw [lsBinaryBackwardError_sq_eq_sSup_indefinite]
    apply Real.sSup_le _
    · exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    · rintro _ ⟨X, hX, rfl⟩
      obtain ⟨Q, Z, P, s, c, hQT, hZT, hPT, hcs, _, _, hXeq⟩ := Matrix.exists_hyperbolicCS hnd hX
      have hpq_mem' : (P, Q) ∈ K :=
        ⟨Matrix.isOrthonormalCols_iff.mpr hPT, Matrix.isOrthonormalCols_iff.mpr hQT⟩
      have hX_obj : ‖R‖ ^ 2 - ‖Matrix.fromCols A R * X‖ ^ 2 ≤ obj (P, Q) := by
        have hsum_R : ‖R‖ ^ 2 = ∑ i : Fin d, ‖Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)‖ ^ 2 := by
          calc ‖R‖ ^ 2 = ‖R * Q‖ ^ 2 := (frobenius_norm_sq_mul_orthogonal_right R hQT).symm
            _ = ∑ i : Fin d, ‖WithLp.toLp 2 ((R * Q).col i)‖ ^ 2 :=
                frobenius_norm_sq_eq_sum_col (R * Q)
            _ = ∑ i : Fin d, ‖Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)‖ ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [frobenius_norm_sq_replicateCol', col_mul_eq_mulVec_col]
        have hsum_AX := mul_fromCols_hyperbolicCS_col A R P Q s c Z hZT
        rw [← hXeq] at hsum_AX
        rw [hsum_R, hsum_AX, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let Yi : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
          Matrix.fromRows (Matrix.of ![![s i]]) (Matrix.of ![![c i]])
        have hYi : Yiᵀ * Matrix.indefiniteSignature 1 1 * Yi = -1 := by
          ext r t; fin_cases r; fin_cases t
          simp [Yi, Matrix.mul_apply, Fintype.sum_sum_type]
          linarith [hcs i]
        rw [lsBinaryBackwardError_sq_eq_sSup_indefinite]
        exact le_csSup (bddAbove_indefiniteVariationalSet _ _) ⟨Yi, hYi, rfl⟩
      exact hX_obj.trans (hpq_max hpq_mem')
  have heq : obj pq_opt = Matrix.lsBinaryBackwardError A R ^ 2 :=
    le_antisymm (hupper pq_opt hpq_mem) hlower
  rw [hS_eq]
  exact ⟨⟨pq_opt, hpq_mem, heq⟩, fun v ⟨pq, hpq, hv⟩ ↦ hv ▸ hupper pq hpq⟩

private lemma isGreatest_mainDecomposition_sq_congr_min {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    IsGreatest
      {v : ℝ | ∃ (P : Matrix (Fin n) (Fin (min n d)) ℝ)
          (Q : Matrix (Fin d) (Fin (min n d)) ℝ),
        P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (min n d)) ∧
        Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (min n d)) ∧
        v = ∑ i : Fin (min n d),
          Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
            (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) ^ 2}
      (Matrix.lsBinaryBackwardError A R ^ 2) := by
  by_cases hnd : d ≤ n
  · have hmin : min n d = d := Nat.min_eq_right hnd
    let e : Fin (min n d) ≃ Fin d := finCongr hmin
    have hbase := isGreatest_mainDecomposition_sq_of_le hnd A R
    convert hbase using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, Q, hP, hQ, rfl⟩
      refine ⟨P.submatrix id e.symm, Q.submatrix id e.symm,
        Matrix.isOrthonormalCols_iff.mpr ?_, Matrix.isOrthonormalCols_iff.mpr ?_, ?_⟩
      · ext j₁ j₂
        have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hP) (e.symm j₁)) (e.symm j₂)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
      · ext j₁ j₂
        have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) (e.symm j₁)) (e.symm j₂)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
      · symm
        refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
        have hPcol : (P.submatrix id e.symm).col j = P.col (e.symm j) := by ext k; rfl
        have hQcol : (Q.submatrix id e.symm).col j = Q.col (e.symm j) := by ext k; rfl
        rw [hPcol, hQcol]
    · rintro ⟨P, Q, hP, hQ, rfl⟩
      refine ⟨P.submatrix id e, Q.submatrix id e,
        Matrix.isOrthonormalCols_iff.mpr ?_, Matrix.isOrthonormalCols_iff.mpr ?_, ?_⟩
      · ext j₁ j₂
        have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hP) (e j₁)) (e j₂)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
      · ext j₁ j₂
        have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) (e j₁)) (e j₂)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
      · refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
        have hPcol : (P.submatrix id e).col (e.symm i) = P.col i := by
          ext k; simp [Matrix.col_apply]
        have hQcol : (Q.submatrix id e).col (e.symm i) = Q.col i := by
          ext k; simp [Matrix.col_apply]
        rw [hPcol, hQcol]
  · have hdn : n ≤ d := le_of_not_ge hnd
    let e : Fin (min n d) ≃ Fin n := finCongr (by omega)
    have hbase := isGreatest_mainDecomposition_sq_of_le hdn R A
    rw [Matrix.lsBinaryBackwardError_comm R A] at hbase
    convert hbase using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, Q, hP, hQ, rfl⟩
      refine ⟨Q.submatrix id e.symm, P.submatrix id e.symm,
        Matrix.isOrthonormalCols_iff.mpr ?_, Matrix.isOrthonormalCols_iff.mpr ?_, ?_⟩
      · ext j₁ j₂
        have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) (e.symm j₁)) (e.symm j₂)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
      · ext j₁ j₂
        have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hP) (e.symm j₁)) (e.symm j₂)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
      · refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        rw [Matrix.lsBinaryBackwardError_comm]
        have hPcol : (P.submatrix id e.symm).col (e i) = P.col i := by
          ext k; simp [Matrix.col_apply]
        have hQcol : (Q.submatrix id e.symm).col (e i) = Q.col i := by
          ext k; simp [Matrix.col_apply]
        rw [hPcol, hQcol]
    · rintro ⟨Q, P, hQ, hP, rfl⟩
      refine ⟨P.submatrix id e, Q.submatrix id e,
        Matrix.isOrthonormalCols_iff.mpr ?_, Matrix.isOrthonormalCols_iff.mpr ?_, ?_⟩
      · ext j₁ j₂
        have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hP) (e j₁)) (e j₂)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
      · ext j₁ j₂
        have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) (e j₁)) (e j₂)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
      · refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
        rw [Matrix.lsBinaryBackwardError_comm]
        have hPcol : (P.submatrix id e).col (e.symm i) = P.col i := by
          ext k; simp [Matrix.col_apply]
        have hQcol : (Q.submatrix id e).col (e.symm i) = Q.col i := by
          ext k; simp [Matrix.col_apply]
        rw [hPcol, hQcol]

/-- **Main decomposition theorem (squared, with attainment)**: for $A \in \mathbb{R}^{m \times n}$
and $R \in \mathbb{R}^{m \times d}$ with $k = \min(n, d)$, $\mu(A, R)^2$ is the greatest value of
$\sum_{i=0}^{k-1} \mu(A p_i, R q_i)^2$ over all Stiefel pairs $P^{\top} P = I_k$ and
$Q^{\top} Q = I_k$. -/
theorem isGreatest_mainDecomposition_sq {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    IsGreatest
      {v : ℝ | ∃ (P : Matrix (Fin n) (Fin (min n d)) ℝ)
          (Q : Matrix (Fin d) (Fin (min n d)) ℝ),
        P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (min n d)) ∧
        Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (min n d)) ∧
        v = ∑ i : Fin (min n d),
          Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
            (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) ^ 2}
      (Matrix.lsBinaryBackwardError A R ^ 2) :=
  isGreatest_mainDecomposition_sq_congr_min A R

/-- **Main decomposition theorem (with attainment)**: for
$A \in \mathbb{R}^{m \times n}$ and $R \in \mathbb{R}^{m \times d}$ with $k = \min(n, d)$,
$\mu(A, R)$ is the greatest value of $\sqrt{\sum_{i=0}^{k-1} \mu(A p_i, R q_i)^2}$ over all Stiefel
pairs $P^{\top} P = I_k$ and $Q^{\top} Q = I_k$. -/
theorem isGreatest_mainDecomposition {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    IsGreatest
      {v : ℝ | ∃ (P : Matrix (Fin n) (Fin (min n d)) ℝ)
          (Q : Matrix (Fin d) (Fin (min n d)) ℝ),
        P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (min n d)) ∧
        Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (min n d)) ∧
        v = Real.sqrt (∑ i : Fin (min n d),
          Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
            (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) ^ 2)}
      (Matrix.lsBinaryBackwardError A R) := by
  have hsq := isGreatest_mainDecomposition_sq A R
  refine ⟨?_, ?_⟩
  · obtain ⟨P, Q, hP, hQ, heq⟩ := hsq.1
    exact ⟨P, Q, hP, hQ, by rw [← heq, Real.sqrt_sq (Matrix.lsBinaryBackwardError_nonneg A R)]⟩
  · rintro _ ⟨P, Q, hP, hQ, rfl⟩
    have hle := hsq.2 ⟨P, Q, hP, hQ, rfl⟩
    simpa only [Real.sqrt_sq (Matrix.lsBinaryBackwardError_nonneg A R)] using Real.sqrt_le_sqrt hle

/-- **Main decomposition theorem (squared supremum form)**:
$\mu(A, R)^2 = \sup_{P, Q} \sum_{i=0}^{k-1} \mu(A p_i, R q_i)^2$. -/
theorem lsBinaryBackwardError_sq_eq_sSup_mainDecomposition {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.lsBinaryBackwardError A R ^ 2 =
      sSup {v : ℝ | ∃ (P : Matrix (Fin n) (Fin (min n d)) ℝ)
          (Q : Matrix (Fin d) (Fin (min n d)) ℝ),
        P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (min n d)) ∧
        Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (min n d)) ∧
        v = ∑ i : Fin (min n d),
          Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
            (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) ^ 2} :=
  (isGreatest_mainDecomposition_sq A R).csSup_eq.symm

/-- **Main decomposition theorem (supremum form)**:
$\mu(A, R) = \sup_{P, Q} \sqrt{\sum_{i=0}^{k-1} \mu(A p_i, R q_i)^2}$. -/
theorem lsBinaryBackwardError_eq_sSup_mainDecomposition {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.lsBinaryBackwardError A R =
      sSup {v : ℝ | ∃ (P : Matrix (Fin n) (Fin (min n d)) ℝ)
          (Q : Matrix (Fin d) (Fin (min n d)) ℝ),
        P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (min n d)) ∧
        Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (min n d)) ∧
        v = Real.sqrt (∑ i : Fin (min n d),
          Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
            (Matrix.replicateCol (Fin 1) (R *ᵥ Q.col i)) ^ 2)} :=
  (isGreatest_mainDecomposition A R).csSup_eq.symm

end MainDecomposition

/-! ### 3. Rank-Two Closed-Form Expression (Theorem 3, `main.tex:421-427`) -/

section RankTwoFormula

private lemma norm_toLp_add_sq_sub_sq {m : ℕ} (a r : Fin m → ℝ) :
    ‖WithLp.toLp 2 (a + r)‖ ^ 2 + ‖WithLp.toLp 2 (a - r)‖ ^ 2 =
        2 * (‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) ∧
      ‖WithLp.toLp 2 (a + r)‖ ^ 2 - ‖WithLp.toLp 2 (a - r)‖ ^ 2 = 4 * (a ⬝ᵥ r) := by
  simp only [norm_toLp_sq_eq_dotProduct, dotProduct_add, add_dotProduct, dotProduct_sub,
    sub_dotProduct]
  have hc : r ⬝ᵥ a = a ⬝ᵥ r := dotProduct_comm r a
  constructor <;> linarith

private lemma replicateCol_shiftedGram_pinv_quad {m : ℕ} (a r : Fin m → ℝ) (t : ℝ) :
    let A1 : Matrix (Fin m) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) a
    dotProduct r (A1 *ᵥ
      ((A1ᵀ * A1 + (‖WithLp.toLp 2 r‖ ^ 2 - t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).pinv *ᵥ
        (A1ᵀ *ᵥ r))) =
      (a ⬝ᵥ r) ^ 2 * (‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 - t)⁻¹ := by
  intro A1
  let c : ℝ := ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 - t
  have hM : A1ᵀ * A1 + (‖WithLp.toLp 2 r‖ ^ 2 - t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [transpose_replicateCol_mul_self']
    ext i j; fin_cases i; fin_cases j; simp [c]; ring
  have hMpinv : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).pinv =
      c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    by_cases hc : c = 0
    · rw [hc]; simp
    · refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
      all_goals
        try (rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial])
        ext i j; fin_cases i; fin_cases j; simp [hc, Matrix.mul_apply]
  have hAtr : (A1ᵀ *ᵥ r) 0 = a ⬝ᵥ r := by simp [A1, Matrix.mulVec, dotProduct]
  rw [hM, hMpinv]
  rw [dotProduct_mulVec_eq']
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, hAtr]
  ring

/-- Intermediate algebraic form of the rank-two backward-error identity: for arbitrary
`a r : Fin m → ℝ`, `μ([a], [r]) = |‖a + r‖₂ - ‖a - r‖₂| / 2`. -/
theorem lsBinaryBackwardError_replicateCol_eq_half_abs_sub_norm {m : ℕ}
    (a r : Fin m → ℝ) :
    Matrix.lsBinaryBackwardError (Matrix.replicateCol (Fin 1) a)
        (Matrix.replicateCol (Fin 1) r) =
      |‖WithLp.toLp 2 (a + r)‖ - ‖WithLp.toLp 2 (a - r)‖| / 2 := by
  by_cases ha : a = 0
  · subst ha
    rw [Matrix.replicateCol_zero, Matrix.lsBinaryBackwardError_zero_left]
    simp
  by_cases hr : r = 0
  · subst hr
    rw [Matrix.replicateCol_zero, Matrix.lsBinaryBackwardError_zero_right]
    simp only [add_zero, sub_zero, sub_self, abs_zero, zero_div]
  let A1 := Matrix.replicateCol (Fin 1) a
  let R1 := Matrix.replicateCol (Fin 1) r
  let α := ‖WithLp.toLp 2 (a + r)‖
  let β := ‖WithLp.toLp 2 (a - r)‖
  let μstar := |α - β| / 2
  have hpar := (norm_toLp_add_sq_sub_sq a r).1
  have hpol := (norm_toLp_add_sq_sub_sq a r).2
  have ha_pos : 0 < ‖WithLp.toLp 2 a‖ ^ 2 := sq_pos_of_pos (norm_toLp_pos_of_ne_zero ha)
  have hr_pos : 0 < ‖WithLp.toLp 2 r‖ ^ 2 := sq_pos_of_pos (norm_toLp_pos_of_ne_zero hr)
  have hden_star_pos : 0 < ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 - μstar ^ 2 := by
    have hμ_sq : μstar ^ 2 = (α - β) ^ 2 / 4 := by dsimp [μstar]; rw [div_pow, sq_abs]; ring
    have hsum : ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 = (α ^ 2 + β ^ 2) / 2 := by linarith
    rw [hsum, hμ_sq]
    have hcalc : (α ^ 2 + β ^ 2) / 2 - (α - β) ^ 2 / 4 = (α + β) ^ 2 / 4 := by ring
    rw [hcalc]
    have h2a_pos : 0 < α + β := by
      have htri : ‖WithLp.toLp 2 ((2 : ℝ) • a)‖ ≤ α + β := by
        have hvec : (WithLp.toLp 2 ((2 : ℝ) • a) : EuclideanSpace ℝ (Fin m)) =
            WithLp.toLp 2 (a + r) + WithLp.toLp 2 (a - r) := by
          ext i; simp; ring
        rw [hvec]; exact norm_add_le _ _
      have h2a : 0 < ‖WithLp.toLp 2 ((2 : ℝ) • a)‖ := by
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_pos two_pos (norm_toLp_pos_of_ne_zero ha)
      linarith
    positivity
  have hisLeast :
      IsLeast
        {μ : ℝ | 0 ≤ μ ∧ μ ^ 2 = dotProduct r (A1 *ᵥ
            ((A1ᵀ * A1 + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) •
              (1 : Matrix (Fin 1) (Fin 1) ℝ)).pinv *ᵥ (A1ᵀ *ᵥ r)))}
        μstar := by
    refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · rw [replicateCol_shiftedGram_pinv_quad]
      have hμ_sq : μstar ^ 2 = (α - β) ^ 2 / 4 := by dsimp [μstar]; rw [div_pow, sq_abs]; ring
      have hdiff_eq : ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 - μstar ^ 2 =
          (α + β) ^ 2 / 4 := by linarith
      rw [hdiff_eq, hμ_sq, inv_div]
      have har : (a ⬝ᵥ r) ^ 2 = ((α ^ 2 - β ^ 2) / 4) ^ 2 := by
        rw [show a ⬝ᵥ r = (α ^ 2 - β ^ 2) / 4 by linarith]
      rw [har]
      have hne : α + β ≠ 0 := by
        intro h0
        have : (α + β) ^ 2 / 4 = 0 := by rw [h0]; ring
        linarith
      field_simp [hne]; ring
    · rintro t ⟨ht0, hfp⟩
      rw [replicateCol_shiftedGram_pinv_quad] at hfp
      by_cases hden : ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 - t ^ 2 = 0
      · rw [hden, inv_zero, mul_zero] at hfp
        nlinarith [ha_pos, hr_pos]
      · have hmul := congrArg (· * (‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 - t ^ 2)) hfp
        rw [mul_assoc, inv_mul_cancel₀ hden, mul_one] at hmul
        have h1 : ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 = (α ^ 2 + β ^ 2) / 2 := by
          linarith
        have h2 : (a ⬝ᵥ r) ^ 2 = ((α ^ 2 - β ^ 2) / 4) ^ 2 := by
          rw [show a ⬝ᵥ r = (α ^ 2 - β ^ 2) / 4 by linarith]
        rw [h1, h2] at hmul
        have hfac : (t ^ 2 - (α - β) ^ 2 / 4) * (t ^ 2 - (α + β) ^ 2 / 4) = 0 := by
          calc (t ^ 2 - (α - β) ^ 2 / 4) * (t ^ 2 - (α + β) ^ 2 / 4)
              = -(t ^ 2 * ((α ^ 2 + β ^ 2) / 2 - t ^ 2) - ((α ^ 2 - β ^ 2) / 4) ^ 2) := by ring
            _ = 0 := by rw [hmul, sub_self, neg_zero]
        have ht_sq_ge : μstar ^ 2 ≤ t ^ 2 := by
          have hμ_sq : μstar ^ 2 = (α - β) ^ 2 / 4 := by dsimp [μstar]; rw [div_pow, sq_abs]; ring
          rcases mul_eq_zero.mp hfac with h | h
          · linarith
          · have hαnn : 0 ≤ α := norm_nonneg _
            have hβnn : 0 ≤ β := norm_nonneg _
            nlinarith [mul_nonneg hαnn hβnn]
        exact (sq_le_sq₀ (by positivity) ht0).mp ht_sq_ge
  exact (isLeast_fixedPoint_pinv_lsBinaryBackwardError A1 r).unique hisLeast

/-- **Rank-two closed-form backward error**:
for $a, r \in \mathbb{R}^m$ with at least one nonzero,
$\mu([a], [r]) = \frac{2 |a^{\top} r|}{\|a + r\|_2 + \|a - r\|_2}$. -/
theorem lsBinaryBackwardError_replicateCol_eq_div_add_norm {m : ℕ}
    (a r : Fin m → ℝ) (h : a ≠ 0 ∨ r ≠ 0) :
    Matrix.lsBinaryBackwardError (Matrix.replicateCol (Fin 1) a)
        (Matrix.replicateCol (Fin 1) r) =
      2 * |a ⬝ᵥ r| / (‖WithLp.toLp 2 (a + r)‖ + ‖WithLp.toLp 2 (a - r)‖) := by
  let α := ‖WithLp.toLp 2 (a + r)‖
  let β := ‖WithLp.toLp 2 (a - r)‖
  have hden_pos : 0 < α + β := by
    rcases h with ha | hr
    · have htri : ‖WithLp.toLp 2 ((2 : ℝ) • a)‖ ≤ α + β := by
        have hvec : (WithLp.toLp 2 ((2 : ℝ) • a) : EuclideanSpace ℝ (Fin m)) =
            WithLp.toLp 2 (a + r) + WithLp.toLp 2 (a - r) := by
          ext i; simp; ring
        rw [hvec]; exact norm_add_le _ _
      have h2a : 0 < ‖WithLp.toLp 2 ((2 : ℝ) • a)‖ := by
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_pos two_pos (norm_toLp_pos_of_ne_zero ha)
      linarith
    · have htri : ‖WithLp.toLp 2 ((2 : ℝ) • r)‖ ≤ α + β := by
        have hvec : (WithLp.toLp 2 ((2 : ℝ) • r) : EuclideanSpace ℝ (Fin m)) =
            WithLp.toLp 2 (a + r) - WithLp.toLp 2 (a - r) := by
          ext i; simp; ring
        rw [hvec]; exact norm_sub_le _ _
      have h2r : 0 < ‖WithLp.toLp 2 ((2 : ℝ) • r)‖ := by
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_pos two_pos (norm_toLp_pos_of_ne_zero hr)
      linarith
  rw [lsBinaryBackwardError_replicateCol_eq_half_abs_sub_norm, eq_div_iff hden_pos.ne']
  have hmul : (|α - β| / 2) * (α + β) = |α ^ 2 - β ^ 2| / 2 := by
    rw [← abs_of_pos hden_pos]; ring_nf; rw [← abs_mul]; congr 2; ring
  have hpol := (norm_toLp_add_sq_sub_sq a r).2
  have hpol_abs : |α ^ 2 - β ^ 2| = 4 * |a ⬝ᵥ r| := by
    rw [hpol, abs_mul, abs_of_pos (by norm_num)]
  rw [hmul, hpol_abs]; ring

end RankTwoFormula

/-! ### 4. Single-Right-Hand-Side Optimization and Attainment (Theorem 4, `main.tex:467-473`) -/

section SingleRhsOptimization

private lemma symm_mul_pinv_mul_pinv {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (M * M.pinv) * M.pinv = M.pinv := by
  classical
  have hP : M.pinvᵀ = M.pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]
  have hcomm : M * M.pinv = M.pinv * M := by
    calc M * M.pinv = (M * M.pinv)ᵀ := (Matrix.isSymm_mul_pinv M).eq.symm
      _ = M.pinvᵀ * Mᵀ := Matrix.transpose_mul M M.pinv
      _ = M.pinv * M := by rw [hP, hM.eq]
  rw [hcomm, Matrix.pinv_mul_self_mul_pinv]

private lemma single_rhs_norm_pinv_le_one_of_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (hμ_eq : Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) =
      ‖WithLp.toLp 2 r‖) :
    let pHat := (Aᵀ * A).pinv *ᵥ (Aᵀ *ᵥ r)
    A *ᵥ pHat = r ∧ ‖WithLp.toLp 2 pHat‖ ≤ 1 := by
  intro pHat
  let R1 := Matrix.replicateCol (Fin 1) r
  have hsum0 :
      ∑ i : Fin m, min ((Matrix.isHermitian_sub_mul_transpose A R1).eigenvalues i) 0 = 0 := by
    have hspec := Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum A R1
    rw [hμ_eq, frobenius_norm_sq_replicateCol'] at hspec; linarith
  have hH_psd : (A * Aᵀ - R1 * R1ᵀ).PosSemidef := by
    let hH := Matrix.isHermitian_sub_mul_transpose A R1
    refine hH.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ ?_
    have hle := (Finset.sum_eq_zero_iff_of_nonpos
      (fun j _ ↦ min_le_right (hH.eigenvalues j) (0 : ℝ))).mp hsum0 i (Finset.mem_univ i)
    rcases le_total (0 : ℝ) (hH.eigenvalues i) with h | h
    · exact h
    · rw [min_eq_left h] at hle; exact hle.ge
  have hnorm_pinv : Aᵀ * A * A.pinv = Aᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mul_pinv A
  let z := (1 - A * A.pinv) *ᵥ r
  have hAtz : Aᵀ *ᵥ z = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hnorm_pinv,
      sub_self, Matrix.zero_mulVec]
  have hrz : r ⬝ᵥ z = 0 := by
    have hq := hH_psd.dotProduct_mulVec_nonneg z
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec z A Aᵀ,
      dotProduct_mulVec_eq' z A (Aᵀ *ᵥ z), hAtz, dotProduct_zero,
      ← Matrix.mulVec_mulVec z R1 R1ᵀ, dotProduct_mulVec_eq' z R1 (R1ᵀ *ᵥ z)] at hq
    have hR1z : (R1ᵀ *ᵥ z) ⬝ᵥ (R1ᵀ *ᵥ z) = (r ⬝ᵥ z) ^ 2 := by
      have h0 : (R1ᵀ *ᵥ z) 0 = r ⬝ᵥ z := by simp [R1, Matrix.mulVec, dotProduct]
      simp [dotProduct, h0, sq]
    rw [hR1z] at hq; nlinarith
  have hAApinvr : (A * A.pinv) *ᵥ r = r := by
    have hzz : z ⬝ᵥ z = 0 := by
      calc z ⬝ᵥ z = ((1 - A * A.pinv) *ᵥ r) ⬝ᵥ z := rfl
        _ = ((1 - A * A.pinv)ᵀ *ᵥ z) ⬝ᵥ r := dotProduct_mulVec_comm' z (1 - A * A.pinv) r
        _ = r ⬝ᵥ ((1 - A * A.pinv) *ᵥ ((1 - A * A.pinv) *ᵥ r)) := by
            rw [(Matrix.isSymm_one_sub_mul_pinv A).eq, dotProduct_comm]
        _ = r ⬝ᵥ z := by
            rw [Matrix.mulVec_mulVec, Matrix.one_sub_mul_pinv_mul_self]
        _ = 0 := hrz
    have hz0 : z = 0 := dotProduct_self_eq_zero.mp hzz
    dsimp only [z] at hz0; rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz0
    exact hz0.symm
  have hAtApHat : (Aᵀ * A) *ᵥ pHat = Aᵀ *ᵥ r := by
    dsimp only [pHat]
    conv_lhs => rhs; rhs; rw [← hnorm_pinv, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self,
      Matrix.mulVec_mulVec, hnorm_pinv]
  have hApHat : A *ᵥ pHat = r := by
    have hA_eq : (A.pinv)ᵀ * (Aᵀ * A) = A := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
        congrArg Matrix.transpose hnorm_pinv
    calc A *ᵥ pHat = ((A.pinv)ᵀ * (Aᵀ * A)) *ᵥ pHat := by rw [hA_eq]
      _ = (A.pinv)ᵀ *ᵥ ((Aᵀ * A) *ᵥ pHat) := (Matrix.mulVec_mulVec pHat _ _).symm
      _ = (A.pinv)ᵀ *ᵥ (Aᵀ *ᵥ r) := by rw [hAtApHat]
      _ = (A * A.pinv) *ᵥ r := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, (Matrix.isSymm_mul_pinv A).eq]
      _ = r := hAApinvr
  refine ⟨hApHat, ?_⟩
  have hAtA_symm : (Aᵀ * A).IsSymm := by simp [Matrix.IsSymm, Matrix.transpose_mul]
  let u : Fin m → ℝ := A *ᵥ ((Aᵀ * A).pinv *ᵥ pHat)
  have hAtu : Aᵀ *ᵥ u = pHat := by
    dsimp only [u, pHat]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [symm_mul_pinv_mul_pinv hAtA_symm]
  have hru : r ⬝ᵥ u = pHat ⬝ᵥ pHat := by
    calc r ⬝ᵥ u
        = (Aᵀ *ᵥ r) ⬝ᵥ ((Aᵀ * A).pinv *ᵥ pHat) := dotProduct_mulVec_eq' r A _
      _ = ((Aᵀ * A) *ᵥ pHat) ⬝ᵥ ((Aᵀ * A).pinv *ᵥ pHat) := by rw [← hAtApHat]
      _ = pHat ⬝ᵥ ((Aᵀ * A)ᵀ *ᵥ ((Aᵀ * A).pinv *ᵥ pHat)) :=
          (dotProduct_mulVec_comm' _ _ _).trans (dotProduct_comm _ _)
      _ = pHat ⬝ᵥ (((Aᵀ * A) * (Aᵀ * A).pinv) *ᵥ pHat) := by
          rw [hAtA_symm.eq, Matrix.mulVec_mulVec]
      _ = pHat ⬝ᵥ (((Aᵀ * A) * (Aᵀ * A).pinv) *ᵥ ((Aᵀ * A).pinv *ᵥ (Aᵀ *ᵥ r))) := rfl
      _ = pHat ⬝ᵥ (((Aᵀ * A) * (Aᵀ * A).pinv * (Aᵀ * A).pinv) *ᵥ (Aᵀ *ᵥ r)) := by
          rw [Matrix.mulVec_mulVec]
      _ = pHat ⬝ᵥ pHat := by rw [symm_mul_pinv_mul_pinv hAtA_symm]
  have hpsd_u := hH_psd.dotProduct_mulVec_nonneg u
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec u A Aᵀ,
    dotProduct_mulVec_eq' u A (Aᵀ *ᵥ u), hAtu,
    ← Matrix.mulVec_mulVec u R1 R1ᵀ, dotProduct_mulVec_eq' u R1 (R1ᵀ *ᵥ u)] at hpsd_u
  have hR1u : (R1ᵀ *ᵥ u) ⬝ᵥ (R1ᵀ *ᵥ u) = (r ⬝ᵥ u) ^ 2 := by
    have h0 : (R1ᵀ *ᵥ u) 0 = r ⬝ᵥ u := by simp [R1, Matrix.mulVec, dotProduct]
    simp [dotProduct, h0, sq]
  rw [hR1u, hru] at hpsd_u
  have hnorm_sq : ‖WithLp.toLp 2 pHat‖ ^ 2 ≤ 1 := by
    rw [norm_toLp_sq_eq_dotProduct]
    nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 pHat)]

private lemma single_rhs_obj_eq_of_pinv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (hμ_pos : 0 < Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)) :
    let μ : ℝ := Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)
    let pHat : Fin n → ℝ :=
      (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv *ᵥ
        (Aᵀ *ᵥ r)
    let p : Fin n → ℝ := ‖WithLp.toLp 2 pHat‖⁻¹ • pHat
    pHat ≠ 0 ∧ ‖WithLp.toLp 2 p‖ = 1 ∧
      2 * |dotProduct p (Aᵀ *ᵥ r)| /
        (‖WithLp.toLp 2 (A *ᵥ p + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p - r)‖) = μ := by
  intro μ pHat p
  let R1 := Matrix.replicateCol (Fin 1) r
  have hr_ne : r ≠ 0 := by
    intro hr0; subst hr0
    rw [Matrix.replicateCol_zero, Matrix.lsBinaryBackwardError_zero_right] at hμ_pos
    exact lt_irrefl _ hμ_pos
  have hρ_pos : 0 < ‖WithLp.toLp 2 r‖ := norm_toLp_pos_of_ne_zero hr_ne
  have hμ_le : μ ≤ ‖WithLp.toLp 2 r‖ := by
    dsimp only [μ]
    simpa only [frobenius_norm_replicateCol'] using
      Matrix.lsBinaryBackwardError_le_frobenius A (Matrix.replicateCol (Fin 1) r)
  have hAtr_ne : Aᵀ *ᵥ r ≠ 0 := by
    intro h0
    have hbd := Matrix.lsBinaryBackwardError_replicateCol_le_div A hr_ne
    rw [h0, WithLp.toLp_zero, norm_zero, zero_div] at hbd
    exact not_lt_of_ge hbd hμ_pos
  rcases eq_or_lt_of_le hμ_le with hμ_eq | hμ_lt
  · have hpHat_eq : pHat = (Aᵀ * A).pinv *ᵥ (Aᵀ *ᵥ r) := by
      simp [pHat, hμ_eq]
    obtain ⟨hApHat, hpHat_norm_le⟩ := single_rhs_norm_pinv_le_one_of_eq A r hμ_eq
    rw [← hpHat_eq] at hApHat hpHat_norm_le
    have hpHat_ne : pHat ≠ 0 := by
      intro h0; rw [h0, Matrix.mulVec_zero] at hApHat; exact hr_ne hApHat.symm
    have hpHat_pos : 0 < ‖WithLp.toLp 2 pHat‖ := norm_toLp_pos_of_ne_zero hpHat_ne
    let γ : ℝ := ‖WithLp.toLp 2 pHat‖⁻¹
    have hγ_ge : 1 ≤ γ := one_le_inv₀ hpHat_pos |>.mpr hpHat_norm_le
    have hp_norm : ‖WithLp.toLp 2 p‖ = 1 := by
      rw [show p = γ • pHat from rfl, WithLp.toLp_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpHat_pos.le), inv_mul_cancel₀ hpHat_pos.ne']
    have hAp : A *ᵥ p = γ • r := by
      rw [show p = γ • pHat from rfl, Matrix.mulVec_smul, hApHat]
    have hdot : p ⬝ᵥ (Aᵀ *ᵥ r) = γ * ‖WithLp.toLp 2 r‖ ^ 2 := by
      rw [dotProduct_comm p (Aᵀ *ᵥ r), ← dotProduct_mulVec_eq' r A p, dotProduct_comm, hAp,
        smul_dotProduct, smul_eq_mul, norm_toLp_sq_eq_dotProduct]
    have hadd : ‖WithLp.toLp 2 (A *ᵥ p + r)‖ = (γ + 1) * ‖WithLp.toLp 2 r‖ := by
      rw [hAp, show γ • r + r = (γ + 1) • r by ext i; simp [add_mul],
        WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsub : ‖WithLp.toLp 2 (A *ᵥ p - r)‖ = (γ - 1) * ‖WithLp.toLp 2 r‖ := by
      rw [hAp, show γ • r - r = (γ - 1) • r by ext i; simp [sub_mul],
        WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hγ_ge)]
    refine ⟨hpHat_ne, hp_norm, ?_⟩
    rw [hdot, hadd, hsub, abs_of_pos (mul_pos (by linarith) (sq_pos_of_pos hρ_pos)), hμ_eq]
    have hγ_ne : γ ≠ 0 := by linarith
    field_simp [hγ_ne, hρ_pos.ne']; ring
  · have hδ_pos : 0 < ‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2 :=
      sub_pos.mpr (sq_lt_sq' (by linarith) hμ_lt)
    let M0 : Matrix (Fin n) (Fin n) ℝ :=
      Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hM0_pd : M0.PosDef := by
      dsimp only [M0]
      rw [add_comm]
      exact (Matrix.PosDef.one.smul hδ_pos).add_posSemidef (by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self A)
    have hM0_det : IsUnit M0.det := (Matrix.isUnit_iff_isUnit_det M0).mp hM0_pd.isUnit
    have hM0_pinv : M0.pinv = M0⁻¹ := Matrix.IsUnit.pinv_eq_inv hM0_pd.isUnit
    have hM0pHat : M0 *ᵥ pHat = Aᵀ *ᵥ r := by
      change M0 *ᵥ (M0.pinv *ᵥ (Aᵀ *ᵥ r)) = Aᵀ *ᵥ r
      rw [hM0_pinv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M0 hM0_det, Matrix.one_mulVec]
    have hpHat_ne : pHat ≠ 0 := by
      intro h0; rw [h0, Matrix.mulVec_zero] at hM0pHat; exact hAtr_ne hM0pHat.symm
    have hpHat_pos : 0 < ‖WithLp.toLp 2 pHat‖ := norm_toLp_pos_of_ne_zero hpHat_ne
    have hfp := (isLeast_fixedPoint_pinv_lsBinaryBackwardError A r).1.2
    have hdot_pHat : r ⬝ᵥ (A *ᵥ pHat) = μ ^ 2 := by
      change μ ^ 2 = r ⬝ᵥ (A *ᵥ pHat) at hfp
      exact hfp.symm
    have hquad_pHat :
        ‖WithLp.toLp 2 (A *ᵥ pHat)‖ ^ 2 + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) *
          ‖WithLp.toLp 2 pHat‖ ^ 2 = μ ^ 2 := by
      have h1 : pHat ⬝ᵥ (M0 *ᵥ pHat) = pHat ⬝ᵥ (Aᵀ *ᵥ r) := congrArg (pHat ⬝ᵥ ·) hM0pHat
      rw [dotProduct_comm pHat (Aᵀ *ᵥ r), ← dotProduct_mulVec_eq' r A pHat] at h1
      rw [hdot_pHat] at h1
      simp only [M0, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec pHat Aᵀ A,
        dotProduct_mulVec_eq' pHat Aᵀ (A *ᵥ pHat), Matrix.transpose_transpose] at h1
      rw [← norm_toLp_sq_eq_dotProduct (A *ᵥ pHat), ← norm_toLp_sq_eq_dotProduct pHat] at h1
      exact h1
    have hpHat_le_one : ‖WithLp.toLp 2 pHat‖ ≤ 1 := by
      have hdiff_nn : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ pHat - r)‖ ^ 2 := sq_nonneg _
      have hexp : ‖WithLp.toLp 2 (A *ᵥ pHat - r)‖ ^ 2 =
          (μ ^ 2 - ‖WithLp.toLp 2 r‖ ^ 2) * (‖WithLp.toLp 2 pHat‖ ^ 2 - 1) := by
        rw [norm_toLp_sq_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          dotProduct_comm (A *ᵥ pHat) r, hdot_pHat, ← norm_toLp_sq_eq_dotProduct (A *ᵥ pHat),
          ← norm_toLp_sq_eq_dotProduct r]
        linarith
      have hnonpos : ‖WithLp.toLp 2 pHat‖ ^ 2 - 1 ≤ 0 := by nlinarith [hδ_pos]
      nlinarith [norm_nonneg (WithLp.toLp 2 pHat)]
    let γ : ℝ := ‖WithLp.toLp 2 pHat‖⁻¹
    have hγ_ge : 1 ≤ γ := one_le_inv₀ hpHat_pos |>.mpr hpHat_le_one
    have hp_norm : ‖WithLp.toLp 2 p‖ = 1 := by
      rw [show p = γ • pHat from rfl, WithLp.toLp_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpHat_pos.le), inv_mul_cancel₀ hpHat_pos.ne']
    have hAp_sq : ‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 = (1 + γ ^ 2) * μ ^ 2 := by
      have hAp_scale : ‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 = γ ^ 2 * ‖WithLp.toLp 2 (A *ᵥ pHat)‖ ^ 2 := by
        rw [show p = γ • pHat from rfl, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, mul_pow,
          Real.norm_of_nonneg (by positivity)]
      have hγ_norm : γ ^ 2 * ‖WithLp.toLp 2 pHat‖ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hpHat_pos.ne', one_pow]
      have hscaled := congrArg (γ ^ 2 * ·) hquad_pHat
      nlinarith
    have hdot_p : p ⬝ᵥ (Aᵀ *ᵥ r) = γ * μ ^ 2 := by
      rw [show p = γ • pHat from rfl, smul_dotProduct, smul_eq_mul,
        show pHat ⬝ᵥ (Aᵀ *ᵥ r) = r ⬝ᵥ (A *ᵥ pHat) from
          (dotProduct_comm _ _).trans (dotProduct_mulVec_eq' r A pHat).symm,
        hdot_pHat]
    have hAp_dot : (A *ᵥ p) ⬝ᵥ r = γ * μ ^ 2 := by
      rw [dotProduct_mulVec_comm', dotProduct_comm, hdot_p]
    have hadd_sq : ‖WithLp.toLp 2 (A *ᵥ p + r)‖ ^ 2 = ((γ + 1) * μ) ^ 2 := by
      rw [norm_toLp_sq_eq_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm r (A *ᵥ p), hAp_dot, ← norm_toLp_sq_eq_dotProduct (A *ᵥ p),
        ← norm_toLp_sq_eq_dotProduct r]
      linarith
    have hsub_sq : ‖WithLp.toLp 2 (A *ᵥ p - r)‖ ^ 2 = ((γ - 1) * μ) ^ 2 := by
      rw [norm_toLp_sq_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_comm r (A *ᵥ p), hAp_dot, ← norm_toLp_sq_eq_dotProduct (A *ᵥ p),
        ← norm_toLp_sq_eq_dotProduct r]
      linarith
    have hadd : ‖WithLp.toLp 2 (A *ᵥ p + r)‖ = (γ + 1) * μ :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hadd_sq
    have hsub : ‖WithLp.toLp 2 (A *ᵥ p - r)‖ = (γ - 1) * μ :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hγ_ge) hμ_pos.le)).mp hsub_sq
    refine ⟨hpHat_ne, hp_norm, ?_⟩
    rw [hdot_p, hadd, hsub, abs_of_pos (mul_pos (by linarith) (sq_pos_of_pos hμ_pos))]
    have hγ_ne : γ ≠ 0 := by linarith
    dsimp only [μ]
    field_simp [hγ_ne, hμ_pos.ne']; ring

/-- **Single-right-hand-side theorem (unconditional `.pinv`)**:
for any $A \in \mathbb{R}^{m \times n}$ and $r \in \mathbb{R}^m$ with
$0 < \mu(A, [r])$, $\mu(A, [r])$ is the greatest value of
$\frac{2 |p^{\top} A^{\top} r|}{\|A p + r\|_2 + \|A p - r\|_2}$ over all unit vectors $\|p\|_2 = 1$,
and is attained by normalizing the pseudoinverse direction
$\hat{p} = (A^{\top} A + (\|r\|_2^2 - \mu^2) I_n)^{\dagger} A^{\top} r$. -/
theorem lsBinaryBackwardError_single_rhs_eq_max_pinv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (hμ_pos : 0 < Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)) :
    let μ : ℝ := Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)
    let pHat : Fin n → ℝ :=
      (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv *ᵥ
        (Aᵀ *ᵥ r)
    let p_opt : Fin n → ℝ := ‖WithLp.toLp 2 pHat‖⁻¹ • pHat
    pHat ≠ 0 ∧ ‖WithLp.toLp 2 p_opt‖ = 1 ∧
      IsGreatest
        {x : ℝ | ∃ p : Fin n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
          x = 2 * |dotProduct p (Aᵀ *ᵥ r)| /
            (‖WithLp.toLp 2 (A *ᵥ p + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p - r)‖)} μ ∧
      2 * |dotProduct p_opt (Aᵀ *ᵥ r)| /
        (‖WithLp.toLp 2 (A *ᵥ p_opt + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p_opt - r)‖) = μ := by
  intro μ pHat p_opt
  obtain ⟨hpHat_ne, hp_norm, hp_obj⟩ := single_rhs_obj_eq_of_pinv A r hμ_pos
  have hr_ne : r ≠ 0 := by
    intro hr0; subst hr0
    rw [Matrix.replicateCol_zero, Matrix.lsBinaryBackwardError_zero_right] at hμ_pos
    exact lt_irrefl _ hμ_pos
  have hS_le : ∀ x ∈ {x : ℝ | ∃ p : Fin n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
      x = 2 * |dotProduct p (Aᵀ *ᵥ r)| /
        (‖WithLp.toLp 2 (A *ᵥ p + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p - r)‖)}, x ≤ μ := by
    rintro _ ⟨p, hp, rfl⟩
    have hrank2 :
        2 * |dotProduct p (Aᵀ *ᵥ r)| /
            (‖WithLp.toLp 2 (A *ᵥ p + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p - r)‖) =
          Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ p)) (Matrix.replicateCol (Fin 1) r) := by
      have hdot : (A *ᵥ p) ⬝ᵥ r = p ⬝ᵥ (Aᵀ *ᵥ r) :=
        (dotProduct_mulVec_comm' r A p).trans (dotProduct_comm _ _)
      rw [← hdot, lsBinaryBackwardError_replicateCol_eq_div_add_norm (A *ᵥ p) r (Or.inr hr_ne)]
    rw [hrank2]
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn : n = 0 := by omega
      subst hn
      have hp0 : p = 0 := Subsingleton.elim p 0
      rw [hp0, WithLp.toLp_zero, norm_zero] at hp
      exact one_ne_zero hp.symm
    have hmin : min n 1 = 1 := Nat.min_eq_right hn_pos
    let P : Matrix (Fin n) (Fin (min n 1)) ℝ :=
      (Matrix.replicateCol (Fin 1) p).submatrix id (finCongr hmin)
    let Q : Matrix (Fin 1) (Fin (min n 1)) ℝ :=
      (1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix id (finCongr hmin)
    have hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (min n 1)) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext i j
      have hpp : p ⬝ᵥ p = 1 := by rw [← norm_toLp_sq_eq_dotProduct, hp, one_pow]
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.replicateCol_apply, Matrix.one_apply, ↓reduceIte]
      exact hpp
    have hQ : Q ∈ Matrix.stiefelMatrixSet (Fin 1) (Fin (min n 1)) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext i j; have hij : i = j := Fin.ext (by omega)
      subst hij
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      split_ifs with h
      · ring
      · exact absurd (Subsingleton.elim _ _) h
    have hdecomp := (isGreatest_mainDecomposition_sq A (Matrix.replicateCol (Fin 1) r)).2
      ⟨P, Q, hP, hQ, rfl⟩
    let i0 : Fin (min n 1) := ⟨0, by omega⟩
    have hcolP : P.col i0 = p := by ext k; rfl
    have hcolQ : Matrix.replicateCol (Fin 1) r *ᵥ Q.col i0 = r := by
      ext k
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.submatrix_apply, id_eq,
        Matrix.replicateCol_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply]
      split_ifs with h
      · exact mul_one _
      · exact absurd (Subsingleton.elim _ _) h
    have hsum_single :
        Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i0))
            (Matrix.replicateCol (Fin 1) (Matrix.replicateCol (Fin 1) r *ᵥ Q.col i0)) ^ 2 =
          ∑ i : Fin (min n 1), Matrix.lsBinaryBackwardError
            (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
            (Matrix.replicateCol (Fin 1) (Matrix.replicateCol (Fin 1) r *ᵥ Q.col i)) ^ 2 := by
      symm
      exact Finset.sum_eq_single i0 (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
        (fun h ↦ absurd (Finset.mem_univ i0) h)
    rw [← hsum_single, hcolP, hcolQ] at hdecomp
    exact (sq_le_sq₀ (Matrix.lsBinaryBackwardError_nonneg _ _)
      (Matrix.lsBinaryBackwardError_nonneg _ _)).mp hdecomp
  exact ⟨hpHat_ne, hp_norm, ⟨⟨p_opt, hp_norm, hp_obj.symm⟩, hS_le⟩, hp_obj⟩

/-- **Single-right-hand-side variational equation**:
for $0 < \mu(A, [r])$,
$\mu(A, [r]) = \sup_{\|p\|_2 = 1} \frac{2 |p^{\top} A^{\top} r|}{\|A p + r\|_2 + \|A p - r\|_2}$. -/
theorem lsBinaryBackwardError_single_rhs_eq_sSup {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (hμ_pos : 0 < Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)) :
    Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) =
      sSup {x : ℝ | ∃ p : Fin n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
        x = 2 * |dotProduct p (Aᵀ *ᵥ r)| /
          (‖WithLp.toLp 2 (A *ᵥ p + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p - r)‖)} :=
  (lsBinaryBackwardError_single_rhs_eq_max_pinv A r hμ_pos).2.2.1.csSup_eq.symm

/-- Conditional inverse attainment for the single-right-hand-side variational equation under strict
backward-error bound `0 < μ(A, [r]) < ‖r‖₂`: normalizing `(Aᵀ A + (‖r‖₂² - μ²) I_n)⁻¹ Aᵀ r`
attains `μ(A, [r])`. -/
theorem lsBinaryBackwardError_single_rhs_attainment_inv_of_lt {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (hμ_pos : 0 < Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r))
    (hlt : Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) < ‖WithLp.toLp 2 r‖) :
    let μ : ℝ := Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)
    let pHat : Fin n → ℝ :=
      (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        (Aᵀ *ᵥ r)
    let p_opt : Fin n → ℝ := ‖WithLp.toLp 2 pHat‖⁻¹ • pHat
    pHat ≠ 0 ∧ ‖WithLp.toLp 2 p_opt‖ = 1 ∧
      2 * |dotProduct p_opt (Aᵀ *ᵥ r)| /
        (‖WithLp.toLp 2 (A *ᵥ p_opt + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p_opt - r)‖) = μ := by
  intro μ pHat p_opt
  have hδ_pos : 0 < ‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2 :=
    sub_pos.mpr (sq_lt_sq' (by linarith) hlt)
  let M0 : Matrix (Fin n) (Fin n) ℝ :=
    Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM0_pd : M0.PosDef := by
    dsimp only [M0]
    rw [add_comm]
    exact (Matrix.PosDef.one.smul hδ_pos).add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A)
  have hpinv : M0.pinv = M0⁻¹ := Matrix.IsUnit.pinv_eq_inv hM0_pd.isUnit
  have hmain := lsBinaryBackwardError_single_rhs_eq_max_pinv A r hμ_pos
  have hp_eq : pHat = M0.pinv *ᵥ (Aᵀ *ᵥ r) := by rw [hpinv]
  dsimp only [p_opt]; rw [hp_eq]
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.2⟩

/-- Conditional inverse attainment for the single-right-hand-side variational equation under full
column rank of `A` (`0 < μ(A, [r])` and `Function.Injective A.mulVec`): normalizing
`(Aᵀ A + (‖r‖₂² - μ²) I_n)⁻¹ Aᵀ r` attains `μ(A, [r])`. -/
theorem lsBinaryBackwardError_single_rhs_attainment_inv_of_injective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (hμ_pos : 0 < Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r))
    (hA : Function.Injective A.mulVec) :
    let μ : ℝ := Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)
    let pHat : Fin n → ℝ :=
      (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        (Aᵀ *ᵥ r)
    let p_opt : Fin n → ℝ := ‖WithLp.toLp 2 pHat‖⁻¹ • pHat
    pHat ≠ 0 ∧ ‖WithLp.toLp 2 p_opt‖ = 1 ∧
      2 * |dotProduct p_opt (Aᵀ *ᵥ r)| /
        (‖WithLp.toLp 2 (A *ᵥ p_opt + r)‖ + ‖WithLp.toLp 2 (A *ᵥ p_opt - r)‖) = μ := by
  intro μ pHat p_opt
  have hμ_le : μ ≤ ‖WithLp.toLp 2 r‖ := by
    simpa only [frobenius_norm_replicateCol'] using
      Matrix.lsBinaryBackwardError_le_frobenius A (Matrix.replicateCol (Fin 1) r)
  have hAtA : (Aᵀ * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective hA
  let M0 : Matrix (Fin n) (Fin n) ℝ :=
    Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM0_pd : M0.PosDef := hAtA.add_posSemidef
    (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (pow_le_pow_left₀ hμ_pos.le hμ_le 2)))
  have hpinv : M0.pinv = M0⁻¹ := Matrix.IsUnit.pinv_eq_inv hM0_pd.isUnit
  have hmain := lsBinaryBackwardError_single_rhs_eq_max_pinv A r hμ_pos
  have hp_eq : pHat = M0.pinv *ᵥ (Aᵀ *ᵥ r) := by rw [hpinv]
  dsimp only [p_opt]; rw [hp_eq]
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.2⟩

end SingleRhsOptimization

end Papers.arxiv_2605_09211
