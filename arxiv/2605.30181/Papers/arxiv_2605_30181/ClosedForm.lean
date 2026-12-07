module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Thomas Wang, Chi-Kwong Li,
   Lek-Heng Lim, "Generalized matrix nearness problems II", arXiv:2605.30181,
   https://arxiv.org/abs/2605.30181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2605_30181.Defs

import PaperLib.Analysis.Matrix.BlockSVD
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Closed-Form Solutions and Kronecker/Partial-Trace Reductions (Section 3)

This module formalizes Section 3 of Wang, Li, and Lim (*Generalized matrix nearness problems II*,
`arXiv:2605.30181`):

* **Section 3.1 (Affine generalized matrix nearness)**: normal-equation rank-one solver
  `rankOneNormalMinimizer` (`isMinOn_rankOneNormalMinimizer`, Lemma 3.1) and reduction of
  affine nearness `min_{X ∈ S, x} ‖A - B * X * C + D * x * eᵀ‖_F` to standard generalized
  nearness (`isMinOn_affineNearness`, Proposition 3.2).
* **Section 3.2 (Nearest separable Kronecker product)**: three-factor rearrangement reduction
  of `min_{X ∈ S} ‖A - (B ⊗ₖ X) ⊗ₖ C‖_F` to `min_{X ∈ S} ‖X - H‖_F`
  (`isMinOn_separableKronecker`, Proposition 3.3).
* **Section 3.3 (Nearest Kronecker rank-`r` & Algorithm 1)**: equivalence with low-rank
  generalized nearness (`isNearnessMinimizer_kroneckerRank_iff`, Proposition 3.4) and explicit
  block-SVD / Eckart–Young closed-form solution (`kroneckerRankAlgApprox` and
  `isNearnessMinimizer_kroneckerRankAlgApprox`, Algorithm 1).
* **Section 3.4 (Nearest prescribed partial trace)**: repaired eigenvalue and rank-`(p² - 1)`
  equivalences (`isNearnessMinimizer_partialTrace_iff`, `isNearnessMinimizer_partialTrace_rank_iff`,
  repaired Proposition 3.5 and Corollary 3.6) together with the unpermuted transposed-`W`
  variants.

## Formalization Notes

Proposition 3.5 and Corollary 3.6 in `arXiv:2605.30181v1` omit the swap matrix `K_{p,p}` in
`R(X) K_{p,p} vec(W) = vec(tr_L(X (W ⊗ I)))` (or equivalently require `Wᵀ` in `Wᵀ ⊗ I`). Both
the repaired statements with `K_{p,p}` and the transposed-`W` statements are proved below; see
`README.md#formalization-notes` and `Papers/arxiv_2605_30181/ErrataWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2605_30181

open scoped Kronecker Matrix Matrix.Norms.Frobenius

/-! ### Helper Identities for Frobenius Inner Products, Rank, and Orthogonal Conjugation -/

section Helpers

private lemma frobenius_norm_sq_add {m n : Type*} [Fintype m] [Fintype n]
    (U V : Matrix m n ℝ) :
    ‖U + V‖ ^ 2 = ‖U‖ ^ 2 + 2 * Matrix.frobeniusBilin m n U V + ‖V‖ ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq,
    ← Matrix.frobeniusBilin_self_eq_norm_sq]
  have hsym : Matrix.frobeniusBilin m n V U = Matrix.frobeniusBilin m n U V := by
    simp only [Matrix.frobeniusBilin_eq_trace_transpose_mul]
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [map_add, LinearMap.add_apply, hsym]
  ring

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

private lemma frobeniusBilin_mul_vecMulVec {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (M : Matrix m n ℝ) (B : Matrix m p ℝ) (u : p → ℝ) (c : n → ℝ) :
    Matrix.frobeniusBilin m n M (B * Matrix.vecMulVec u c) =
      ((Bᵀ * M) *ᵥ c) ⬝ᵥ u := by
  simp only [Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  have hswap : ∀ j : n,
      (∑ i : m, ∑ k : p, M i j * (B i k * (u k * c j))) =
      ∑ k : p, ∑ i : m, M i j * (B i k * (u k * c j)) := fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma frobeniusBilin_vecMulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    Matrix.frobeniusBilin m n M (Matrix.vecMulVec u v) = u ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsum : ∑ i : n, v i * v i = 0 := h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))] at hsum
    ext i
    exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))
  · rintro rfl
    simp

private lemma frobenius_norm_orth_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ)
    {V : Matrix n n ℝ} (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (M : Matrix m n ℝ) :
    ‖U * M * V‖ = ‖M‖ := by
  have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hU
  have hV' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hV
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq,
    Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_eq_trace_transpose_mul]
  have h1 : (U * M * V)ᵀ * (U * M * V) = (Vᵀ * (Mᵀ * (Uᵀ * U) * M)) * V := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, hU', Matrix.mul_one, Matrix.trace_mul_comm (Vᵀ * (Mᵀ * M)) V,
    ← Matrix.mul_assoc V Vᵀ (Mᵀ * M), hV', Matrix.one_mul]

private lemma frobenius_norm_submatrix_equiv {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    ‖M.submatrix e₁ e₂‖ = ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  refine (Fintype.sum_equiv e₁ _ (fun i ↦ ∑ j : n, M i j ^ 2) fun i ↦ ?_).trans rfl
  exact Fintype.sum_equiv e₂ _ (fun j ↦ M (e₁ i) j ^ 2) fun _ ↦ rfl

private lemma rank_orth_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ)
    {V : Matrix n n ℝ} (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (M : Matrix m n ℝ) :
    (U * M * V).rank = M.rank := by
  have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hU
  have hV' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hV
  have h1 : (U * M * V).rank = (U * M).rank := by
    refine le_antisymm (Matrix.rank_mul_le_left (U * M) V) ?_
    simpa only [Matrix.mul_assoc, hV', Matrix.mul_one] using
      Matrix.rank_mul_le_left (U * M * V) Vᵀ
  have h2 : (U * M).rank = M.rank := by
    refine le_antisymm (Matrix.rank_mul_le_right U M) ?_
    simpa only [← Matrix.mul_assoc, hU', Matrix.one_mul] using
      Matrix.rank_mul_le_right Uᵀ (U * M)
  exact h1.trans h2

private lemma rank_submatrix_le {m n m' n' : Type*}
    [Fintype n] [Fintype n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    (M.submatrix e₁ e₂).rank ≤ M.rank := by
  obtain ⟨L, R, hLR⟩ := M.exists_eq_mul_fin_rank
  have hsub : M.submatrix e₁ e₂ = (L.submatrix e₁ id) * (R.submatrix id e₂) := by
    ext i j
    simp [hLR, Matrix.mul_apply]
  rw [hsub]
  exact (Matrix.rank_mul_le_right _ _).trans
    ((R.submatrix id e₂).rank_le_card_height.trans_eq (Fintype.card_fin M.rank))

private lemma rank_submatrix_equiv {m n m' n' : Type*}
    [Fintype n] [Fintype n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    (M.submatrix e₁ e₂).rank = M.rank := by
  refine le_antisymm (rank_submatrix_le e₁ e₂ M) ?_
  have h := rank_submatrix_le e₁.symm e₂.symm (M.submatrix e₁ e₂)
  have heq : (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = M := by
    ext i j
    simp
  rwa [heq] at h

private lemma rank_fromBlocks_tl_le {a₁ a₂ b₁ b₂ : Type*}
    [Fintype b₁] [Fintype b₂]
    (X₁₁ : Matrix a₁ b₁ ℝ) (X₁₂ : Matrix a₁ b₂ ℝ)
    (X₂₁ : Matrix a₂ b₁ ℝ) (X₂₂ : Matrix a₂ b₂ ℝ) :
    X₁₁.rank ≤ (Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).rank := by
  let proj : (a₁ ⊕ a₂ → ℝ) →ₗ[ℝ] (a₁ → ℝ) :=
    { toFun := fun v i ↦ v (Sum.inl i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let inj : (b₁ → ℝ) →ₗ[ℝ] (b₁ ⊕ b₂ → ℝ) :=
    { toFun := fun u ↦ Sum.elim u 0
      map_add' := fun u v ↦ by ext (i | j) <;> simp
      map_smul' := fun c u ↦ by ext (i | j) <;> simp }
  have hcomp : X₁₁.mulVecLin =
      proj ∘ₗ (Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).mulVecLin ∘ₗ inj := by
    ext u i
    simp [proj, inj, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change Module.finrank ℝ (LinearMap.range X₁₁.mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range (Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).mulVecLin)
  rw [hcomp, LinearMap.range_comp]
  have hsub : LinearMap.range ((Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).mulVecLin ∘ₗ inj) ≤
      LinearMap.range (Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨inj x, rfl⟩
  exact (Submodule.finrank_map_le proj _).trans (Submodule.finrank_mono hsub)

private lemma rank_fromBlocks_tl_zero {a₁ a₂ b₁ b₂ : Type*}
    [Fintype b₁] [Fintype b₂] (X₁₁ : Matrix a₁ b₁ ℝ) :
    (Matrix.fromBlocks X₁₁ (0 : Matrix a₁ b₂ ℝ) (0 : Matrix a₂ b₁ ℝ) (0 : Matrix a₂ b₂ ℝ)).rank =
      X₁₁.rank := by
  refine le_antisymm ?_ (rank_fromBlocks_tl_le X₁₁ 0 0 0)
  let emb : (a₁ → ℝ) →ₗ[ℝ] (a₁ ⊕ a₂ → ℝ) :=
    { toFun := fun u ↦ Sum.elim u 0
      map_add' := fun u v ↦ by ext (i | j) <;> simp
      map_smul' := fun c u ↦ by ext (i | j) <;> simp }
  let proj : (b₁ ⊕ b₂ → ℝ) →ₗ[ℝ] (b₁ → ℝ) :=
    { toFun := fun v i ↦ v (Sum.inl i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : (Matrix.fromBlocks X₁₁ (0 : Matrix a₁ b₂ ℝ) (0 : Matrix a₂ b₁ ℝ)
      (0 : Matrix a₂ b₂ ℝ)).mulVecLin = emb ∘ₗ X₁₁.mulVecLin ∘ₗ proj := by
    ext v (i | j) <;>
      simp [emb, proj, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change Module.finrank ℝ (LinearMap.range (Matrix.fromBlocks X₁₁ (0 : Matrix a₁ b₂ ℝ)
      (0 : Matrix a₂ b₁ ℝ) (0 : Matrix a₂ b₂ ℝ)).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range X₁₁.mulVecLin)
  rw [hcomp, LinearMap.range_comp]
  have hsub : LinearMap.range (X₁₁.mulVecLin ∘ₗ proj) ≤ LinearMap.range X₁₁.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨proj x, rfl⟩
  exact (Submodule.finrank_map_le emb _).trans (Submodule.finrank_mono hsub)

private lemma frobenius_norm_sq_fromBlocks {a₁ a₂ b₁ b₂ : Type*}
    [Fintype a₁] [Fintype a₂] [Fintype b₁] [Fintype b₂]
    (X₁₁ : Matrix a₁ b₁ ℝ) (X₁₂ : Matrix a₁ b₂ ℝ)
    (X₂₁ : Matrix a₂ b₁ ℝ) (X₂₂ : Matrix a₂ b₂ ℝ) :
    ‖Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂‖ ^ 2 =
      ‖X₁₁‖ ^ 2 + ‖X₁₂‖ ^ 2 + ‖X₂₁‖ ^ 2 + ‖X₂₂‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Finset.sum_add_distrib]
  ring

end Helpers

/-! ### 1. Rank-One and Affine Generalized Matrix Nearness (Section 3.1) -/

section AffineNearness

/-- Normal-equation closed-form minimizer `x_* = (cᵀ c)⁻¹ B† A c` of
`min_{x ∈ ℝ^p} ‖A - B x cᵀ‖_F` (Lemma 3.1). -/
@[expose] noncomputable def rankOneNormalMinimizer {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] (A : Matrix m n ℝ) (B : Matrix m p ℝ) (c : n → ℝ) : p → ℝ :=
  ((c ⬝ᵥ c)⁻¹) • (B.pinv *ᵥ (A *ᵥ c))

/-- Definitional expansion of `rankOneNormalMinimizer`. -/
theorem rankOneNormalMinimizer_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (c : n → ℝ) :
    rankOneNormalMinimizer A B c = ((c ⬝ᵥ c)⁻¹) • (B.pinv *ᵥ (A *ᵥ c)) := rfl

/-- **Lemma 3.1 (`lem:rank-1`)**: for `c ≠ 0`, `x_* = (cᵀ c)⁻¹ B† A c` globally minimizes
`x ↦ ‖A - B * vecMulVec x c‖` over `p → ℝ`. -/
theorem isMinOn_rankOneNormalMinimizer {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) {c : n → ℝ} (hc : c ≠ 0) :
    IsMinOn (fun x : p → ℝ ↦ ‖A - B * Matrix.vecMulVec x c‖) Set.univ
      (rankOneNormalMinimizer A B c) := by
  intro x _
  set xstar := rankOneNormalMinimizer A B c
  have hcc : c ⬝ᵥ c ≠ 0 := mt (dotProduct_self_eq_zero_iff c).mp hc
  have hnorm : (Bᵀ * B) *ᵥ xstar = ((c ⬝ᵥ c)⁻¹) • (Bᵀ *ᵥ (A *ᵥ c)) := by
    simp only [xstar, rankOneNormalMinimizer_def, Matrix.mulVec_smul]
    congr 1
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      B.conjTranspose_mul_self_mulVec_pinv (A *ᵥ c)
  have horth_vec : (Bᵀ * (A - B * Matrix.vecMulVec xstar c)) *ᵥ c = 0 := by
    have hvec : (Matrix.vecMulVec xstar c) *ᵥ c = (c ⬝ᵥ c) • xstar := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    rw [Matrix.mul_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec c Bᵀ A,
      ← Matrix.mul_assoc Bᵀ B (Matrix.vecMulVec xstar c),
      ← Matrix.mulVec_mulVec c (Bᵀ * B) (Matrix.vecMulVec xstar c), hvec, Matrix.mulVec_smul,
      hnorm, smul_smul, mul_inv_cancel₀ hcc, one_smul, sub_self]
  have horth :
      Matrix.frobeniusBilin m n (A - B * Matrix.vecMulVec xstar c)
        (B * Matrix.vecMulVec (xstar - x) c) = 0 := by
    rw [frobeniusBilin_mul_vecMulVec, horth_vec, zero_dotProduct]
  have hsplit :
      A - B * Matrix.vecMulVec x c =
        (A - B * Matrix.vecMulVec xstar c) + B * Matrix.vecMulVec (xstar - x) c := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply]
    rw [sub_add, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsq : ‖A - B * Matrix.vecMulVec xstar c‖ ^ 2 ≤ ‖A - B * Matrix.vecMulVec x c‖ ^ 2 := by
    rw [hsplit, frobenius_norm_sq_add, horth]
    nlinarith [sq_nonneg ‖B * Matrix.vecMulVec (xstar - x) c‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Orthogonal projector `I - (eᵀ e)⁻¹ e eᵀ` onto the hyperplane orthogonal to `e`. -/
@[expose] noncomputable def orthProjComplement {n : Type*} [Fintype n] [DecidableEq n]
    (e : n → ℝ) : Matrix n n ℝ :=
  1 - ((e ⬝ᵥ e)⁻¹) • Matrix.vecMulVec e e

/-- Definitional expansion of `orthProjComplement`. -/
theorem orthProjComplement_def {n : Type*} [Fintype n] [DecidableEq n] (e : n → ℝ) :
    orthProjComplement e = 1 - ((e ⬝ᵥ e)⁻¹) • Matrix.vecMulVec e e := rfl

/-- Optimal affine translation vector `x_*(X) = (eᵀ e)⁻¹ D† (B X C - A) e` for a fixed
matrix `X` (Proposition 3.2). -/
@[expose] noncomputable def affineNearnessVec {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    (D : Matrix m m ℝ) (e : n → ℝ) (X : Matrix p q ℝ) : m → ℝ :=
  ((e ⬝ᵥ e)⁻¹) • (D.pinv *ᵥ ((B * X * C - A) *ᵥ e))

/-- Definitional expansion of `affineNearnessVec`. -/
theorem affineNearnessVec_def {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    (D : Matrix m m ℝ) (e : n → ℝ) (X : Matrix p q ℝ) :
    affineNearnessVec A B C D e X = ((e ⬝ᵥ e)⁻¹) • (D.pinv *ᵥ ((B * X * C - A) *ᵥ e)) := rfl

private lemma affine_residual_eq_mul_orthProjComplement {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    {D : Matrix m m ℝ} (hD : IsUnit D) (e : n → ℝ) (X : Matrix p q ℝ) :
    A - B * X * C + D * Matrix.vecMulVec (affineNearnessVec A B C D e X) e =
      A * orthProjComplement e - B * X * (C * orthProjComplement e) := by
  have hDD : D * D.pinv = 1 := by
    rcases hD with ⟨u, rfl⟩
    have : Invertible (u : Matrix m m ℝ) := u.invertible
    rw [Matrix.IsUnit.pinv_eq_inv ⟨u, rfl⟩, Matrix.mul_inv_of_invertible]
  have hvec_mul₁ : ∀ (M : Matrix m m ℝ) (u : m → ℝ) (v : n → ℝ),
      Matrix.vecMulVec (M *ᵥ u) v = M * Matrix.vecMulVec u v := by
    intro M u v
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  have hvec_mul₂ : ∀ (M : Matrix m n ℝ) (u : n → ℝ) (v : n → ℝ),
      Matrix.vecMulVec (M *ᵥ u) v = M * Matrix.vecMulVec u v := by
    intro M u v
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  have hterm :
      D * Matrix.vecMulVec (affineNearnessVec A B C D e X) e =
        ((e ⬝ᵥ e)⁻¹) • ((B * X * C - A) * Matrix.vecMulVec e e) := by
    rw [affineNearnessVec_def, Matrix.smul_vecMulVec, Matrix.mul_smul, hvec_mul₁,
      ← Matrix.mul_assoc D D.pinv, hDD, Matrix.one_mul, hvec_mul₂]
  rw [hterm, orthProjComplement_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_one,
    ← Matrix.mul_assoc (B * X) C (((e ⬝ᵥ e)⁻¹) • Matrix.vecMulVec e e),
    Matrix.mul_smul, Matrix.mul_smul, Matrix.sub_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Proposition 3.2 (`prop:affine`)**: if `D` is nonsingular, `e ≠ 0`, and `X_*` solves the
projected nearness problem `min_{X ∈ S} ‖A (I - e eᵀ / ‖e‖²) - B X C (I - e eᵀ / ‖e‖²)‖_F`,
then `(X_*, x_*)` with `x_* = (eᵀ e)⁻¹ D† (B X_* C - A) e` globally minimizes
`(X, x) ↦ ‖A - B X C + D x eᵀ‖_F` over `S ×ˢ Set.univ`. -/
theorem isMinOn_affineNearness {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    {D : Matrix m m ℝ} (hD : IsUnit D) {e : n → ℝ} (he : e ≠ 0)
    {S : Set (Matrix p q ℝ)} {Xstar : Matrix p q ℝ}
    (hXstar : IsNearnessMinimizer (fun M ↦ ‖M‖)
      (A * orthProjComplement e) B (C * orthProjComplement e) S Xstar) :
    IsMinOn (fun p' : Matrix p q ℝ × (m → ℝ) ↦ ‖A - B * p'.1 * C + D * Matrix.vecMulVec p'.2 e‖)
      (S ×ˢ Set.univ) (Xstar, affineNearnessVec A B C D e Xstar) := by
  rintro ⟨X, x⟩ ⟨hX, _⟩
  have hinner :
      ‖A - B * X * C + D * Matrix.vecMulVec (affineNearnessVec A B C D e X) e‖ ≤
        ‖A - B * X * C + D * Matrix.vecMulVec x e‖ := by
    have hmin := isMinOn_rankOneNormalMinimizer (B * X * C - A) D he (Set.mem_univ x)
    dsimp only [Set.mem_ofPred_eq] at hmin
    have h1 :
        (B * X * C - A) - D * Matrix.vecMulVec (rankOneNormalMinimizer (B * X * C - A) D e) e =
          -(A - B * X * C + D * Matrix.vecMulVec (affineNearnessVec A B C D e X) e) := by
      ext i j
      simp only [rankOneNormalMinimizer_def, affineNearnessVec_def, Matrix.sub_apply,
        Matrix.add_apply, Matrix.neg_apply]
      ring
    have h2 : (B * X * C - A) - D * Matrix.vecMulVec x e =
        -(A - B * X * C + D * Matrix.vecMulVec x e) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
      ring
    rw [h1, h2, norm_neg, norm_neg] at hmin
    exact hmin
  calc ‖A - B * Xstar * C + D * Matrix.vecMulVec (affineNearnessVec A B C D e Xstar) e‖
      = ‖A * orthProjComplement e - B * Xstar * (C * orthProjComplement e)‖ := by
          rw [affine_residual_eq_mul_orthProjComplement A B C hD e Xstar]
    _ ≤ ‖A * orthProjComplement e - B * X * (C * orthProjComplement e)‖ := hXstar.2 hX
    _ = ‖A - B * X * C + D * Matrix.vecMulVec (affineNearnessVec A B C D e X) e‖ := by
          rw [affine_residual_eq_mul_orthProjComplement A B C hD e X]
    _ ≤ ‖A - B * X * C + D * Matrix.vecMulVec x e‖ := hinner

end AffineNearness

/-! ### 2. Nearest Separable Kronecker Product (Section 3.2) -/

section SeparableKronecker

/-- Target matrix `H ∈ ℝ^{p × q}` characterized by
`vec(H) = (‖B‖_F² ‖C‖_F²)⁻¹ R₃(A)ᵀ vec(B ⊗ₖ C)` for `min_{X ∈ S} ‖A - (B ⊗ₖ X) ⊗ₖ C‖_F`
(Section 3.2). -/
@[expose] noncomputable def separableKroneckerTarget {m₁ p m₂ n₁ q n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) ℝ)
    (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) : Matrix p q ℝ :=
  (Matrix.vecLinearEquiv ℝ p q).symm
    (((‖B‖ ^ 2 * ‖C‖ ^ 2)⁻¹) •
      ((Matrix.kroneckerRearrange3 ℝ m₁ p m₂ n₁ q n₂ A)ᵀ *ᵥ (B ⊗ₖ C).vec))

/-- Definitional expansion of `separableKroneckerTarget`. -/
theorem separableKroneckerTarget_def {m₁ p m₂ n₁ q n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) ℝ)
    (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    separableKroneckerTarget A B C =
      (Matrix.vecLinearEquiv ℝ p q).symm
        (((‖B‖ ^ 2 * ‖C‖ ^ 2)⁻¹) •
          ((Matrix.kroneckerRearrange3 ℝ m₁ p m₂ n₁ q n₂ A)ᵀ *ᵥ (B ⊗ₖ C).vec)) := rfl

/-- Vectorization of `separableKroneckerTarget`. -/
theorem vec_separableKroneckerTarget {m₁ p m₂ n₁ q n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) ℝ)
    (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    (separableKroneckerTarget A B C).vec =
      ((‖B‖ ^ 2 * ‖C‖ ^ 2)⁻¹) •
        ((Matrix.kroneckerRearrange3 ℝ m₁ p m₂ n₁ q n₂ A)ᵀ *ᵥ (B ⊗ₖ C).vec) := by
  have h := LinearEquiv.apply_symm_apply (Matrix.vecLinearEquiv ℝ p q)
    (((‖B‖ ^ 2 * ‖C‖ ^ 2)⁻¹) •
      ((Matrix.kroneckerRearrange3 ℝ m₁ p m₂ n₁ q n₂ A)ᵀ *ᵥ (B ⊗ₖ C).vec))
  rwa [Matrix.coe_vecLinearEquiv] at h

private lemma dotProduct_vec_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    A.vec ⬝ᵥ B.vec = (Aᵀ * B).trace := by
  simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  rfl

private lemma dotProduct_vec_self {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    M.vec ⬝ᵥ M.vec = ‖M‖ ^ 2 := by
  rw [dotProduct_vec_eq_trace, ← Matrix.frobeniusBilin_eq_trace_transpose_mul,
    Matrix.frobeniusBilin_self_eq_norm_sq]

private lemma norm_kronecker_sq {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    ‖B ⊗ₖ C‖ ^ 2 = ‖B‖ ^ 2 * ‖C‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i₂ : m₂,
      (∑ i₁ : m₁, ∑ j₁ : n₁, ∑ j₂ : n₂, (B i₁ j₁ * C i₂ j₂) ^ 2) =
      ∑ j₂ : n₂, ∑ i₁ : m₁, ∑ j₁ : n₁, B i₁ j₁ ^ 2 * C i₂ j₂ ^ 2 := by
    intro i₂
    have h2 : ∀ i₁ : m₁,
        (∑ j₁ : n₁, ∑ j₂ : n₂, (B i₁ j₁ * C i₂ j₂) ^ 2) =
        ∑ j₂ : n₂, ∑ j₁ : n₁, (B i₁ j₁ * C i₂ j₂) ^ 2 := fun _ ↦ Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    ring
  exact Finset.sum_congr rfl fun i₂ _ ↦ h1 i₂

/-- **Section 3.2 Proposition**: for nonzero `B` and `C`, any minimizer `X_*` of
`min_{X ∈ S} ‖X - H‖_F` (with `H = separableKroneckerTarget A B C`) globally minimizes
`X ↦ ‖A - (B ⊗ₖ X) ⊗ₖ C‖_F` over `S`. -/
theorem isMinOn_separableKronecker {m₁ p m₂ n₁ q n₂ : Type*}
    [Fintype m₁] [Fintype p] [Fintype m₂] [Fintype n₁] [Fintype q] [Fintype n₂]
    (A : Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) ℝ)
    {B : Matrix m₁ n₁ ℝ} (hB : B ≠ 0) {C : Matrix m₂ n₂ ℝ} (hC : C ≠ 0)
    {S : Set (Matrix p q ℝ)} {Xstar : Matrix p q ℝ}
    (hXstar : IsMinOn (fun X ↦ ‖X - separableKroneckerTarget A B C‖) S Xstar) :
    IsMinOn (fun X ↦ ‖A - (B ⊗ₖ X) ⊗ₖ C‖) S Xstar := by
  set RA := Matrix.kroneckerRearrange3 ℝ m₁ p m₂ n₁ q n₂ A
  set u := (B ⊗ₖ C).vec
  set H := separableKroneckerTarget A B C
  set α := ‖B‖ ^ 2 * ‖C‖ ^ 2
  have hα : α ≠ 0 := mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hB))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hC))
  have hu : u ⬝ᵥ u = α := by
    rw [dotProduct_vec_self, norm_kronecker_sq]
  have hid : ∀ X : Matrix p q ℝ,
      ‖A - (B ⊗ₖ X) ⊗ₖ C‖ ^ 2 = (‖RA‖ ^ 2 - α * ‖H‖ ^ 2) + α * ‖X - H‖ ^ 2 := by
    intro X
    rw [← Matrix.frobeniusNorm_kroneckerRearrange3 (R := ℝ) (A - (B ⊗ₖ X) ⊗ₖ C),
      map_sub, Matrix.kroneckerRearrange3_kronecker]
    have hsub : RA - Matrix.vecMulVec u X.vec = RA + Matrix.vecMulVec (-u) X.vec := by
      ext a b
      simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
    rw [hsub, frobenius_norm_sq_add, frobeniusBilin_vecMulVec]
    have h1 : (-u) ⬝ᵥ (RA *ᵥ X.vec) = -(H.vec ⬝ᵥ X.vec) * α := by
      have hHvec : H.vec = α⁻¹ • (RAᵀ *ᵥ u) := vec_separableKroneckerTarget A B C
      rw [hHvec, smul_dotProduct, smul_eq_mul]
      have htr : (RAᵀ *ᵥ u) ⬝ᵥ X.vec = u ⬝ᵥ (RA *ᵥ X.vec) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [htr, neg_dotProduct]
      field_simp [hα]
    have h2 : ‖Matrix.vecMulVec (-u) X.vec‖ ^ 2 = α * ‖X‖ ^ 2 := by
      rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
      have htr : ((Matrix.vecMulVec (-u) X.vec)ᵀ * Matrix.vecMulVec (-u) X.vec).trace =
          (u ⬝ᵥ u) * (X.vec ⬝ᵥ X.vec) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, Finset.mul_sum, Pi.neg_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [htr, hu, dotProduct_vec_self]
    have hXH : ‖X - H‖ ^ 2 = ‖X‖ ^ 2 - 2 * (H.vec ⬝ᵥ X.vec) + ‖H‖ ^ 2 := by
      have hsub' : X - H = X + (-H) := sub_eq_add_neg X H
      rw [hsub', frobenius_norm_sq_add]
      have hb : Matrix.frobeniusBilin p q X (-H) = -(H.vec ⬝ᵥ X.vec) := by
        rw [Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.mul_neg, Matrix.trace_neg,
          dotProduct_vec_eq_trace, ← Matrix.trace_transpose (Hᵀ * X),
          Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hb, norm_neg]
      ring
    rw [h1, h2, hXH]
    ring
  intro X hX
  have hle : ‖Xstar - H‖ ^ 2 ≤ ‖X - H‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hXstar hX)
  have hαpos : 0 ≤ α := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq : ‖A - (B ⊗ₖ Xstar) ⊗ₖ C‖ ^ 2 ≤ ‖A - (B ⊗ₖ X) ⊗ₖ C‖ ^ 2 := by
    rw [hid Xstar, hid X]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end SeparableKronecker

/-! ### 3. Nearest Kronecker Rank-`r` and Algorithm 1 (Section 3.3) -/

section KroneckerRankNearness

/-- **Proposition 3.4 (`prop:Kronecker-vecb`)**: `X_*` is a global minimizer of
`min_{rank_⊗(X) ≤ r} ‖A - (B₁ ⊗ₖ B₂) X (C₁ ⊗ₖ C₂)‖_F` if and only if `R(X_*)` is a global
minimizer of `min_{rank(Xhat) ≤ r} ‖R(A) - (C₂ᵀ ⊗ₖ B₂) Xhat (C₁ ⊗ₖ B₁ᵀ)‖_F`. -/
theorem isNearnessMinimizer_kroneckerRank_iff {m₁ m₂ p₁ p₂ q₁ q₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype p₁] [Fintype p₂]
    [Fintype q₁] [Fintype q₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (B₁ : Matrix m₁ p₁ ℝ) (B₂ : Matrix m₂ p₂ ℝ)
    (C₁ : Matrix q₁ n₁ ℝ) (C₂ : Matrix q₂ n₂ ℝ)
    (r : ℕ) (Xstar : Matrix (p₁ × p₂) (q₁ × q₂) ℝ) :
    IsNearnessMinimizer (fun M ↦ ‖M‖) A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂)
      (kroneckerRankConstraintSet r) Xstar ↔
    IsNearnessMinimizer (fun M ↦ ‖M‖)
      (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A)
      (C₂ᵀ ⊗ₖ B₂) (C₁ ⊗ₖ B₁ᵀ)
      (rankConstraintSet r) (Matrix.kroneckerRearrange ℝ p₁ p₂ q₁ q₂ Xstar) := by
  set R₁ := Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
  set R₂ := Matrix.kroneckerRearrange ℝ p₁ p₂ q₁ q₂
  have hobj : ∀ X : Matrix (p₁ × p₂) (q₁ × q₂) ℝ,
      ‖A - (B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)‖ =
        ‖R₁ A - (C₂ᵀ ⊗ₖ B₂) * R₂ X * (C₁ ⊗ₖ B₁ᵀ)‖ := by
    intro X
    rw [← Matrix.frobeniusNorm_kroneckerRearrange (R := ℝ) (A - (B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)),
      map_sub, Matrix.kroneckerRearrange_mul_kronecker]
  have hmem : ∀ X : Matrix (p₁ × p₂) (q₁ × q₂) ℝ,
      X ∈ kroneckerRankConstraintSet r ↔ R₂ X ∈ rankConstraintSet r := by
    intro X
    change X.kroneckerRank ≤ r ↔ (R₂ X).rank ≤ r
    rw [Matrix.kroneckerRank_eq_rank_kroneckerRearrange]
  simp only [isNearnessMinimizer_iff, hmem, hobj]
  refine and_congr Iff.rfl ⟨fun h Xhat hXhat ↦ ?_, fun h X hX ↦ h (R₂ X) hX⟩
  have hX : R₂ (R₂.symm Xhat) ∈ rankConstraintSet r := by
    rwa [LinearEquiv.apply_symm_apply]
  have hle := h (R₂.symm Xhat) hX
  rwa [LinearEquiv.apply_symm_apply] at hle

/-! #### Rank-`r` Truncated SVD and Two-Sided Generalized Rank-`r` Solver (Algorithm 1) -/

/-- Rank-`r` truncated singular value decomposition `U_r Σ_r V_rᵀ` of `M : Matrix m n ℝ`
(Eckart–Young best Frobenius rank-`r` approximation). -/
@[expose] noncomputable def truncatedSVDApprox {m n : Type*} [Fintype m] [Fintype n]
    (r : ℕ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let D := Matrix.canonicalThinSVD (M.submatrix em en)
  let Z : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    D.U * Matrix.diagonal (fun k ↦ if k.1 < r then D.s k else 0) * D.Vᵀ
  Z.submatrix em.symm en.symm

/-- Definitional expansion of `truncatedSVDApprox`. -/
theorem truncatedSVDApprox_def {m n : Type*} [Fintype m] [Fintype n]
    (r : ℕ) (M : Matrix m n ℝ) :
    truncatedSVDApprox r M =
      let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
      let en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
      let D := Matrix.canonicalThinSVD (M.submatrix em en)
      let Z : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
        D.U * Matrix.diagonal (fun k ↦ if k.1 < r then D.s k else 0) * D.Vᵀ
      Z.submatrix em.symm en.symm := rfl

private lemma rank_sum_finset_le {α β : Type*} [Fintype β]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix α β ℝ) :
    (∑ k ∈ s, f k).rank ≤ ∑ k ∈ s, (f k).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma rank_truncatedSVDApprox_le {m n : Type*} [Fintype m] [Fintype n]
    (r : ℕ) (M : Matrix m n ℝ) :
    (truncatedSVDApprox r M).rank ≤ r := by
  rw [truncatedSVDApprox_def]
  dsimp only
  rw [rank_submatrix_equiv]
  set em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  set en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  set D := Matrix.canonicalThinSVD (M.submatrix em en)
  set s_trunc : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ :=
    fun k ↦ if k.1 < r then D.s k else 0
  have hZ : D.U * Matrix.diagonal s_trunc * D.Vᵀ =
      ∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
        s_trunc k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) := by
    let D' : Matrix.CompactSVD (Fintype.card m) (Fintype.card n)
        (min (Fintype.card m) (Fintype.card n)) := ⟨D.U, s_trunc, D.V⟩
    exact D'.eval_eq_sum_vecMulVec
  rw [hZ]
  let S_idx := Finset.univ.filter (fun k : Fin (min (Fintype.card m) (Fintype.card n)) ↦
    k.1 < r)
  have hsum : (∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
      s_trunc k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)) =
      ∑ k ∈ S_idx, s_trunc k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [s_trunc, hk]
  rw [hsum]
  calc (∑ k ∈ S_idx,
        s_trunc k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)).rank
      ≤ ∑ k ∈ S_idx,
          (s_trunc k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)).rank :=
        rank_sum_finset_le S_idx _
    _ ≤ ∑ _k ∈ S_idx, 1 := Finset.sum_le_sum fun k _ ↦ by
        rw [← Matrix.smul_vecMulVec]
        exact Matrix.rank_vecMulVec_le _ _
    _ = S_idx.card := by simp
    _ ≤ r := by
        have hinj : Set.InjOn (fun k : Fin (min (Fintype.card m) (Fintype.card n)) ↦ k.1)
            (S_idx : Set (Fin (min (Fintype.card m) (Fintype.card n)))) :=
          fun _ _ _ _ h ↦ Fin.ext h
        have hsub : Finset.image (fun k : Fin (min (Fintype.card m) (Fintype.card n)) ↦ k.1)
            S_idx ⊆ Finset.range r := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
          simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr hk
        calc S_idx.card = (Finset.image (fun k : Fin (min (Fintype.card m) (Fintype.card n)) ↦
              k.1) S_idx).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range r).card := Finset.card_le_card hsub
          _ = r := Finset.card_range r

private lemma isMinOn_truncatedSVDApprox {m n : Type*} [Fintype m] [Fintype n]
    (r : ℕ) (M : Matrix m n ℝ) :
    IsMinOn (fun Z ↦ ‖M - Z‖) (rankConstraintSet r) (truncatedSVDApprox r M) := by
  let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let M_fin := M.submatrix em en
  let D := Matrix.canonicalThinSVD M_fin
  have hD : D.IsOrderedThinSVD M_fin := Matrix.isOrderedThinSVD_canonicalThinSVD M_fin
  let s_tail : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ :=
    fun k ↦ if k.1 < r then 0 else D.s k
  let D_tail : Matrix.CompactSVD (Fintype.card m) (Fintype.card n)
      (min (Fintype.card m) (Fintype.card n)) := ⟨D.U, s_tail, D.V⟩
  have hD_tail : D_tail.IsCompactSVD (M_fin - (truncatedSVDApprox r M).submatrix em en) := by
    refine ⟨hD.1.1, hD.1.2.1, fun k ↦ ?_, ?_⟩
    · dsimp only [D_tail, s_tail]
      split_ifs
      · exact le_rfl
      · exact hD.1.2.2.1 k
    · have hsub_eq : (truncatedSVDApprox r M).submatrix em en =
          D.U * Matrix.diagonal (fun k ↦ if k.1 < r then D.s k else 0) * D.Vᵀ := by
        ext i j
        simp [truncatedSVDApprox_def, D, M_fin, em, en]
      rw [hsub_eq]
      nth_rw 1 [hD.1.2.2.2]
      rw [Matrix.CompactSVD.eval_def]
      dsimp only [D_tail]
      rw [Matrix.CompactSVD.eval_def]
      ext i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, s_tail,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
  have htail_sq :
      ‖M - truncatedSVDApprox r M‖ ^ 2 =
        ∑ k : Fin (min (Fintype.card m) (Fintype.card n)), s_tail k ^ 2 := by
    have hsub_mat : (M - truncatedSVDApprox r M).submatrix em en =
        M_fin - (truncatedSVDApprox r M).submatrix em en := rfl
    rw [← frobenius_norm_submatrix_equiv em en (M - truncatedSVDApprox r M), hsub_mat,
      frobenius_norm_sq_eq_sum_sq, ← hD_tail.sum_sq_eq_sum_sq_entries]
  intro Z hZ
  dsimp only [Set.mem_ofPred_eq]
  let Z_fin := Z.submatrix em en
  let DZ := Matrix.canonicalThinSVD Z_fin
  have hDZ : DZ.IsOrderedThinSVD Z_fin := Matrix.isOrderedThinSVD_canonicalThinSVD Z_fin
  have hZ_rank : Z_fin.rank ≤ r := by
    rw [rank_submatrix_equiv]
    exact hZ
  have hDZ_zero : ∀ k : Fin (min (Fintype.card m) (Fintype.card n)), r ≤ k.1 → DZ.s k = 0 := by
    intro k hk
    have hnot : ¬ (k.1 < Z_fin.rank) := by omega
    rw [← hDZ.singularValues_pos_iff_lt_rank] at hnot
    exact le_antisymm (not_lt.mp hnot) (hDZ.1.2.2.1 k)
  have hhw := hD.sum_sq_sub_le_sum_sq_entries hDZ
  have hterm :
      ∑ k : Fin (min (Fintype.card m) (Fintype.card n)), s_tail k ^ 2 ≤
        ∑ k : Fin (min (Fintype.card m) (Fintype.card n)), (D.s k - DZ.s k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp only [s_tail]
    split_ifs with hlt
    · simp [sq_nonneg]
    · have hk : r ≤ k.1 := Nat.not_lt.mp hlt
      rw [hDZ_zero k hk, sub_zero]
  have hZ_sq :
      ∑ i : Fin (Fintype.card m), ∑ j : Fin (Fintype.card n), (M_fin i j - Z_fin i j) ^ 2 =
        ‖M - Z‖ ^ 2 := by
    have hsub_mat : (M - Z).submatrix em en = M_fin - Z_fin := rfl
    rw [← frobenius_norm_submatrix_equiv em en (M - Z), hsub_mat, frobenius_norm_sq_eq_sum_sq]
    rfl
  have hsq : ‖M - truncatedSVDApprox r M‖ ^ 2 ≤ ‖M - Z‖ ^ 2 := by
    rw [htail_sq, ← hZ_sq]
    exact hterm.trans hhw
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical left index equivalence from `Matrix.exists_isBlockSVD`. -/
noncomputable def blockSVDEquivLeft {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    Fin M.rank ⊕ Fin (Fintype.card m - M.rank) ≃ m :=
  (Matrix.exists_isBlockSVD M).choose

/-- Canonical right index equivalence from `Matrix.exists_isBlockSVD`. -/
noncomputable def blockSVDEquivRight {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    Fin M.rank ⊕ Fin (Fintype.card n - M.rank) ≃ n :=
  (Matrix.exists_isBlockSVD M).choose_spec.choose

/-- Canonical left orthogonal matrix from `Matrix.exists_isBlockSVD`. -/
noncomputable def blockSVDU {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) : Matrix m m ℝ :=
  (Matrix.exists_isBlockSVD M).choose_spec.choose_spec.choose

/-- Canonical strictly positive singular value vector from `Matrix.exists_isBlockSVD`. -/
noncomputable def blockSVDd {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) : Fin M.rank → ℝ :=
  (Matrix.exists_isBlockSVD M).choose_spec.choose_spec.choose_spec.choose

/-- Canonical right orthogonal matrix from `Matrix.exists_isBlockSVD`. -/
noncomputable def blockSVDV {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) : Matrix n n ℝ :=
  (Matrix.exists_isBlockSVD M).choose_spec.choose_spec.choose_spec.choose_spec.choose

private lemma isBlockSVD_canonical {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    Matrix.IsBlockSVD (blockSVDEquivLeft M) (blockSVDEquivRight M) M
      (blockSVDU M) (blockSVDd M) (blockSVDV M) :=
  (Matrix.exists_isBlockSVD M).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- Closed-form global minimizer of `min_{rank(Xhat) ≤ r} ‖M - F * Xhat * G‖_F` via
rank-partitioned SVDs of `F` and `G` and rank-`r` truncated SVD of the `(1,1)` block
(Sondermann–Friedland–Torokhti–Li–Lim formula used in Algorithm 1). -/
@[expose] noncomputable def generalizedRankMinimizer {m n p q : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (r : ℕ) (M : Matrix m n ℝ) (F : Matrix m p ℝ) (G : Matrix q n ℝ) : Matrix p q ℝ :=
  let eRowF := blockSVDEquivLeft F
  let eColF := blockSVDEquivRight F
  let U₂ := blockSVDU F
  let d₂ := blockSVDd F
  let V₂ := blockSVDV F
  let eRowG := blockSVDEquivLeft G
  let eColG := blockSVDEquivRight G
  let U₁ := blockSVDU G
  let d₁ := blockSVDd G
  let V₁ := blockSVDV G
  let M₁₁ := Matrix.toBlocks₁₁ ((U₂ᵀ * M * V₁).submatrix eRowF eColG)
  let Zstar := truncatedSVDApprox r M₁₁
  V₂ * Matrix.reindex eColF eRowG
    (Matrix.fromBlocks (Matrix.diagonal d₂⁻¹ * Zstar * Matrix.diagonal d₁⁻¹) 0 0 0) * U₁ᵀ

/-- Definitional expansion of `generalizedRankMinimizer`. -/
theorem generalizedRankMinimizer_def {m n p q : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (r : ℕ) (M : Matrix m n ℝ) (F : Matrix m p ℝ) (G : Matrix q n ℝ) :
    generalizedRankMinimizer r M F G =
      let eRowF := blockSVDEquivLeft F
      let eColF := blockSVDEquivRight F
      let U₂ := blockSVDU F
      let d₂ := blockSVDd F
      let V₂ := blockSVDV F
      let eRowG := blockSVDEquivLeft G
      let eColG := blockSVDEquivRight G
      let U₁ := blockSVDU G
      let d₁ := blockSVDd G
      let V₁ := blockSVDV G
      let M₁₁ := Matrix.toBlocks₁₁ ((U₂ᵀ * M * V₁).submatrix eRowF eColG)
      let Zstar := truncatedSVDApprox r M₁₁
      V₂ * Matrix.reindex eColF eRowG
        (Matrix.fromBlocks (Matrix.diagonal d₂⁻¹ * Zstar * Matrix.diagonal d₁⁻¹) 0 0 0) * U₁ᵀ :=
  rfl

private lemma submatrix_orth_mul_blockSVD {m n p q r₂ m₂ p₂ r₁ q₂ n₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [Fintype r₂] [DecidableEq r₂] [Fintype r₁] [DecidableEq r₁]
    {eRowF : r₂ ⊕ m₂ ≃ m} {eColF : r₂ ⊕ p₂ ≃ p}
    {F : Matrix m p ℝ} {U₂ : Matrix m m ℝ} {d₂ : r₂ → ℝ} {V₂ : Matrix p p ℝ}
    (hF : Matrix.IsBlockSVD eRowF eColF F U₂ d₂ V₂)
    {eRowG : r₁ ⊕ q₂ ≃ q} {eColG : r₁ ⊕ n₂ ≃ n}
    {G : Matrix q n ℝ} {U₁ : Matrix q q ℝ} {d₁ : r₁ → ℝ} {V₁ : Matrix n n ℝ}
    (hG : Matrix.IsBlockSVD eRowG eColG G U₁ d₁ V₁)
    (Xhat : Matrix p q ℝ) :
    (U₂ᵀ * (F * Xhat * G) * V₁).submatrix eRowF eColG =
      Matrix.fromBlocks
        (Matrix.diagonal d₂ * Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG) *
          Matrix.diagonal d₁)
        0 0 0 := by
  have : Fintype p₂ :=
    Fintype.ofInjective (fun x ↦ eColF (Sum.inr x)) (eColF.injective.comp Sum.inr_injective)
  have : Fintype q₂ :=
    Fintype.ofInjective (fun x ↦ eRowG (Sum.inr x)) (eRowG.injective.comp Sum.inr_injective)
  have hF_eq : U₂ᵀ * F * V₂ =
      Matrix.reindex eRowF eColF (Matrix.fromBlocks (Matrix.diagonal d₂) 0 0 0) := by
    rw [hF.eq_mul]
    calc U₂ᵀ * (U₂ * Matrix.reindex eRowF eColF (Matrix.fromBlocks (Matrix.diagonal d₂) 0 0 0) *
          V₂ᵀ) * V₂
        = (U₂ᵀ * U₂) * Matrix.reindex eRowF eColF (Matrix.fromBlocks (Matrix.diagonal d₂) 0 0 0) *
            (V₂ᵀ * V₂) := by simp only [Matrix.mul_assoc]
      _ = Matrix.reindex eRowF eColF (Matrix.fromBlocks (Matrix.diagonal d₂) 0 0 0) := by
            rw [hF.transpose_mul_left, hF.transpose_mul_right, Matrix.one_mul, Matrix.mul_one]
  have hG_eq : U₁ᵀ * G * V₁ =
      Matrix.reindex eRowG eColG (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 0) := by
    rw [hG.eq_mul]
    calc U₁ᵀ * (U₁ * Matrix.reindex eRowG eColG (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 0) *
          V₁ᵀ) * V₁
        = (U₁ᵀ * U₁) * Matrix.reindex eRowG eColG (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 0) *
            (V₁ᵀ * V₁) := by simp only [Matrix.mul_assoc]
      _ = Matrix.reindex eRowG eColG (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 0) := by
            rw [hG.transpose_mul_left, hG.transpose_mul_right, Matrix.one_mul, Matrix.mul_one]
  have hprod : U₂ᵀ * (F * Xhat * G) * V₁ =
      (U₂ᵀ * F * V₂) * (V₂ᵀ * Xhat * U₁) * (U₁ᵀ * G * V₁) := by
    calc U₂ᵀ * (F * Xhat * G) * V₁
        = U₂ᵀ * F * (V₂ * V₂ᵀ) * Xhat * (U₁ * U₁ᵀ) * G * V₁ := by
            rw [hF.mul_transpose_right, hG.mul_transpose_left, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (U₂ᵀ * F * V₂) * (V₂ᵀ * Xhat * U₁) * (U₁ᵀ * G * V₁) := by
            simp only [Matrix.mul_assoc]
  rw [hprod, hF_eq, hG_eq]
  set Y := (V₂ᵀ * Xhat * U₁).submatrix eColF eRowG
  have hY_re : V₂ᵀ * Xhat * U₁ = Matrix.reindex eColF eRowG Y := by
    ext i j
    simp [Y]
  rw [hY_re]
  have hmul_re :
      Matrix.reindex eRowF eColF (Matrix.fromBlocks (Matrix.diagonal d₂) (0 : Matrix r₂ p₂ ℝ)
          (0 : Matrix m₂ r₂ ℝ) (0 : Matrix m₂ p₂ ℝ)) *
        Matrix.reindex eColF eRowG Y *
        Matrix.reindex eRowG eColG (Matrix.fromBlocks (Matrix.diagonal d₁) (0 : Matrix r₁ n₂ ℝ)
          (0 : Matrix q₂ r₁ ℝ) (0 : Matrix q₂ n₂ ℝ)) =
      Matrix.reindex eRowF eColG
        (Matrix.fromBlocks (Matrix.diagonal d₂) (0 : Matrix r₂ p₂ ℝ)
          (0 : Matrix m₂ r₂ ℝ) (0 : Matrix m₂ p₂ ℝ) * Y *
          Matrix.fromBlocks (Matrix.diagonal d₁) (0 : Matrix r₁ n₂ ℝ)
            (0 : Matrix q₂ r₁ ℝ) (0 : Matrix q₂ n₂ ℝ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← eRowG.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← eColF.sum_comp]
    refine Finset.sum_congr rfl fun l _ ↦ by simp
  rw [hmul_re]
  have hsub_re :
      (Matrix.reindex eRowF eColG
        (Matrix.fromBlocks (Matrix.diagonal d₂) (0 : Matrix r₂ p₂ ℝ)
          (0 : Matrix m₂ r₂ ℝ) (0 : Matrix m₂ p₂ ℝ) * Y *
          Matrix.fromBlocks (Matrix.diagonal d₁) (0 : Matrix r₁ n₂ ℝ)
            (0 : Matrix q₂ r₁ ℝ) (0 : Matrix q₂ n₂ ℝ))).submatrix eRowF eColG =
      Matrix.fromBlocks (Matrix.diagonal d₂) (0 : Matrix r₂ p₂ ℝ)
        (0 : Matrix m₂ r₂ ℝ) (0 : Matrix m₂ p₂ ℝ) * Y *
        Matrix.fromBlocks (Matrix.diagonal d₁) (0 : Matrix r₁ n₂ ℝ)
          (0 : Matrix q₂ r₁ ℝ) (0 : Matrix q₂ n₂ ℝ) := by
    ext a b
    simp
  rw [hsub_re]
  have hY_blocks : Y = Matrix.fromBlocks (Matrix.toBlocks₁₁ Y) (Matrix.toBlocks₁₂ Y)
      (Matrix.toBlocks₂₁ Y) (Matrix.toBlocks₂₂ Y) :=
    (Matrix.fromBlocks_toBlocks Y).symm
  have hD₂_eq : Matrix.fromBlocks (Matrix.diagonal d₂) (0 : Matrix r₂ p₂ ℝ)
      (0 : Matrix m₂ r₂ ℝ) (0 : Matrix m₂ p₂ ℝ) * Y *
      Matrix.fromBlocks (Matrix.diagonal d₁) (0 : Matrix r₁ n₂ ℝ)
        (0 : Matrix q₂ r₁ ℝ) (0 : Matrix q₂ n₂ ℝ) =
      Matrix.fromBlocks
        (Matrix.diagonal d₂ * Matrix.toBlocks₁₁ Y * Matrix.diagonal d₁)
        (0 : Matrix r₂ n₂ ℝ) (0 : Matrix m₂ r₁ ℝ) (0 : Matrix m₂ n₂ ℝ) := by
    rw [hY_blocks]
    ext (i₁ | i₂) (j₁ | j₂) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  exact hD₂_eq

private lemma frobenius_norm_sq_sub_mul_svd {m n p q r₂ m₂ p₂ r₁ q₂ n₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [Fintype r₂] [DecidableEq r₂] [Fintype m₂]
    [Fintype r₁] [DecidableEq r₁] [Fintype n₂]
    {eRowF : r₂ ⊕ m₂ ≃ m} {eColF : r₂ ⊕ p₂ ≃ p}
    {F : Matrix m p ℝ} {U₂ : Matrix m m ℝ} {d₂ : r₂ → ℝ} {V₂ : Matrix p p ℝ}
    (hF : Matrix.IsBlockSVD eRowF eColF F U₂ d₂ V₂)
    {eRowG : r₁ ⊕ q₂ ≃ q} {eColG : r₁ ⊕ n₂ ≃ n}
    {G : Matrix q n ℝ} {U₁ : Matrix q q ℝ} {d₁ : r₁ → ℝ} {V₁ : Matrix n n ℝ}
    (hG : Matrix.IsBlockSVD eRowG eColG G U₁ d₁ V₁)
    (M : Matrix m n ℝ) (Xhat : Matrix p q ℝ) :
    ‖M - F * Xhat * G‖ ^ 2 =
      ‖Matrix.toBlocks₁₁ ((U₂ᵀ * M * V₁).submatrix eRowF eColG) -
        Matrix.diagonal d₂ * Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG) *
          Matrix.diagonal d₁‖ ^ 2 +
      ‖Matrix.toBlocks₁₂ ((U₂ᵀ * M * V₁).submatrix eRowF eColG)‖ ^ 2 +
      ‖Matrix.toBlocks₂₁ ((U₂ᵀ * M * V₁).submatrix eRowF eColG)‖ ^ 2 +
      ‖Matrix.toBlocks₂₂ ((U₂ᵀ * M * V₁).submatrix eRowF eColG)‖ ^ 2 := by
  have hU₂T : U₂ᵀ ∈ Matrix.orthogonalGroup m ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa only [Matrix.transpose_transpose] using
      (Matrix.mem_orthogonalGroup_iff m ℝ).mp hF.mem_orthogonalGroup_left
  have hV₁ : V₁ ∈ Matrix.orthogonalGroup n ℝ := hG.mem_orthogonalGroup_right
  rw [← frobenius_norm_orth_conj hU₂T hV₁ (M - F * Xhat * G),
    ← frobenius_norm_submatrix_equiv eRowF eColG (U₂ᵀ * (M - F * Xhat * G) * V₁)]
  have hsub :
      (U₂ᵀ * (M - F * Xhat * G) * V₁).submatrix eRowF eColG =
        Matrix.fromBlocks
          (Matrix.toBlocks₁₁ ((U₂ᵀ * M * V₁).submatrix eRowF eColG) -
            Matrix.diagonal d₂ * Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG) *
              Matrix.diagonal d₁)
          (Matrix.toBlocks₁₂ ((U₂ᵀ * M * V₁).submatrix eRowF eColG))
          (Matrix.toBlocks₂₁ ((U₂ᵀ * M * V₁).submatrix eRowF eColG))
          (Matrix.toBlocks₂₂ ((U₂ᵀ * M * V₁).submatrix eRowF eColG)) := by
    have h1 : (U₂ᵀ * (M - F * Xhat * G) * V₁).submatrix eRowF eColG =
        (U₂ᵀ * M * V₁).submatrix eRowF eColG -
          (U₂ᵀ * (F * Xhat * G) * V₁).submatrix eRowF eColG := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.mul_sub, Matrix.sub_mul]
    rw [h1, submatrix_orth_mul_blockSVD hF hG Xhat]
    set B := (U₂ᵀ * M * V₁).submatrix eRowF eColG
    have hB : B = Matrix.fromBlocks (Matrix.toBlocks₁₁ B) (Matrix.toBlocks₁₂ B)
        (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B) :=
      (Matrix.fromBlocks_toBlocks B).symm
    nth_rw 1 [hB]
    ext (i₁ | i₂) (j₁ | j₂) <;> simp
  rw [hsub, frobenius_norm_sq_fromBlocks]

/-- Global optimality of `generalizedRankMinimizer` over `{Xhat | Xhat.rank ≤ r}`. -/
theorem isNearnessMinimizer_generalizedRankMinimizer {m n p q : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (r : ℕ) (M : Matrix m n ℝ) (F : Matrix m p ℝ) (G : Matrix q n ℝ) :
    IsNearnessMinimizer (fun M' ↦ ‖M'‖) M F G (rankConstraintSet r)
      (generalizedRankMinimizer r M F G) := by
  set eRowF := blockSVDEquivLeft F
  set eColF := blockSVDEquivRight F
  set U₂ := blockSVDU F
  set d₂ := blockSVDd F
  set V₂ := blockSVDV F
  have hF : Matrix.IsBlockSVD eRowF eColF F U₂ d₂ V₂ := isBlockSVD_canonical F
  set eRowG := blockSVDEquivLeft G
  set eColG := blockSVDEquivRight G
  set U₁ := blockSVDU G
  set d₁ := blockSVDd G
  set V₁ := blockSVDV G
  have hG : Matrix.IsBlockSVD eRowG eColG G U₁ d₁ V₁ := isBlockSVD_canonical G
  set M₁₁ := Matrix.toBlocks₁₁ ((U₂ᵀ * M * V₁).submatrix eRowF eColG)
  set Zstar := truncatedSVDApprox r M₁₁
  set Y₁₁star := Matrix.diagonal d₂⁻¹ * Zstar * Matrix.diagonal d₁⁻¹
  set XhatStar := V₂ * Matrix.reindex eColF eRowG (Matrix.fromBlocks Y₁₁star 0 0 0) * U₁ᵀ
  have hd₂_inv : Matrix.diagonal d₂ * Matrix.diagonal d₂⁻¹ = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hF.pos i).ne'
  have hd₁_inv : Matrix.diagonal d₁⁻¹ * Matrix.diagonal d₁ = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (hG.pos j).ne'
  have hXhatStar_mem : generalizedRankMinimizer r M F G ∈ rankConstraintSet r := by
    change XhatStar.rank ≤ r
    have hV₂ : V₂ ∈ Matrix.orthogonalGroup p ℝ := hF.mem_orthogonalGroup_right
    have hU₁T : U₁ᵀ ∈ Matrix.orthogonalGroup q ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      simpa only [Matrix.transpose_transpose] using
        (Matrix.mem_orthogonalGroup_iff q ℝ).mp hG.mem_orthogonalGroup_left
    dsimp only [XhatStar]
    rw [rank_orth_conj hV₂ hU₁T, Matrix.reindex_apply, rank_submatrix_equiv,
      rank_fromBlocks_tl_zero]
    calc Y₁₁star.rank
        ≤ (Matrix.diagonal d₂⁻¹ * Zstar).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Zstar.rank := Matrix.rank_mul_le_right _ _
      _ ≤ r := rank_truncatedSVDApprox_le r M₁₁
  refine ⟨hXhatStar_mem, fun Xhat hXhat ↦ ?_⟩
  have hZ_rank :
      (Matrix.diagonal d₂ * Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG) *
        Matrix.diagonal d₁).rank ≤ r := by
    have hV₂T : V₂ᵀ ∈ Matrix.orthogonalGroup p ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      simpa only [Matrix.transpose_transpose] using
        (Matrix.mem_orthogonalGroup_iff p ℝ).mp hF.mem_orthogonalGroup_right
    have hU₁ : U₁ ∈ Matrix.orthogonalGroup q ℝ := hG.mem_orthogonalGroup_left
    have hY_rank : (Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG)).rank ≤ r := by
      calc (Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG)).rank
          ≤ (Matrix.fromBlocks
              (Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG))
              (Matrix.toBlocks₁₂ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG))
              (Matrix.toBlocks₂₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG))
              (Matrix.toBlocks₂₂ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG))).rank :=
            rank_fromBlocks_tl_le _ _ _ _
        _ = ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG).rank := by
            rw [Matrix.fromBlocks_toBlocks]
        _ = (V₂ᵀ * Xhat * U₁).rank := rank_submatrix_equiv eColF eRowG _
        _ = Xhat.rank := rank_orth_conj hV₂T hU₁ Xhat
        _ ≤ r := hXhat
    calc (Matrix.diagonal d₂ * Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG) *
          Matrix.diagonal d₁).rank
        ≤ (Matrix.diagonal d₂ *
            Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG)).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG)).rank :=
          Matrix.rank_mul_le_right _ _
      _ ≤ r := hY_rank
  have hstar_block :
      Matrix.diagonal d₂ * Matrix.toBlocks₁₁ ((V₂ᵀ * XhatStar * U₁).submatrix eColF eRowG) *
        Matrix.diagonal d₁ = Zstar := by
    have hmid : (V₂ᵀ * XhatStar * U₁).submatrix eColF eRowG = Matrix.fromBlocks Y₁₁star 0 0 0 := by
      have h1 : V₂ᵀ * XhatStar * U₁ =
          Matrix.reindex eColF eRowG (Matrix.fromBlocks Y₁₁star 0 0 0) := by
        calc V₂ᵀ * (V₂ * Matrix.reindex eColF eRowG (Matrix.fromBlocks Y₁₁star 0 0 0) * U₁ᵀ) * U₁
            = (V₂ᵀ * V₂) * Matrix.reindex eColF eRowG (Matrix.fromBlocks Y₁₁star 0 0 0) *
                (U₁ᵀ * U₁) := by simp only [Matrix.mul_assoc]
          _ = Matrix.reindex eColF eRowG (Matrix.fromBlocks Y₁₁star 0 0 0) := by
                rw [hF.transpose_mul_right, hG.transpose_mul_left, Matrix.one_mul, Matrix.mul_one]
      rw [h1]
      ext a b
      simp
    have htl : Matrix.toBlocks₁₁ (Matrix.fromBlocks Y₁₁star
        (0 : Matrix (Fin F.rank) (Fin (Fintype.card q - G.rank)) ℝ)
        (0 : Matrix (Fin (Fintype.card p - F.rank)) (Fin G.rank) ℝ)
        (0 : Matrix (Fin (Fintype.card p - F.rank)) (Fin (Fintype.card q - G.rank)) ℝ)) =
        Y₁₁star := rfl
    rw [hmid, htl]
    calc Matrix.diagonal d₂ * (Matrix.diagonal d₂⁻¹ * Zstar * Matrix.diagonal d₁⁻¹) *
          Matrix.diagonal d₁
        = (Matrix.diagonal d₂ * Matrix.diagonal d₂⁻¹) * Zstar *
            (Matrix.diagonal d₁⁻¹ * Matrix.diagonal d₁) := by
            simp only [Matrix.mul_assoc]
      _ = Zstar := by rw [hd₂_inv, hd₁_inv, Matrix.one_mul, Matrix.mul_one]
  have hZ_min :
      ‖M₁₁ - Zstar‖ ≤
        ‖M₁₁ - Matrix.diagonal d₂ *
          Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG) * Matrix.diagonal d₁‖ :=
    isMinOn_truncatedSVDApprox r M₁₁ hZ_rank
  have hsq :
      ‖M - F * generalizedRankMinimizer r M F G * G‖ ^ 2 ≤ ‖M - F * Xhat * G‖ ^ 2 := by
    change ‖M - F * XhatStar * G‖ ^ 2 ≤ ‖M - F * Xhat * G‖ ^ 2
    rw [frobenius_norm_sq_sub_mul_svd hF hG M XhatStar,
      frobenius_norm_sq_sub_mul_svd hF hG M Xhat, hstar_block]
    have hZ_sq : ‖M₁₁ - Zstar‖ ^ 2 ≤
        ‖M₁₁ - Matrix.diagonal d₂ *
          Matrix.toBlocks₁₁ ((V₂ᵀ * Xhat * U₁).submatrix eColF eRowG) *
          Matrix.diagonal d₁‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hZ_min
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Algorithm 1 (`alg:Kronecker`)**: closed-form global minimizer
`X_* = R⁻¹(Xhat_*)` of `min_{rank_⊗(X) ≤ r} ‖A - (B₁ ⊗ₖ B₂) X (C₁ ⊗ₖ C₂)‖_F`. -/
@[expose] noncomputable def kroneckerRankAlgApprox {m₁ m₂ p₁ p₂ q₁ q₂ n₁ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂]
    [Fintype q₁] [DecidableEq q₁] [Fintype q₂] [DecidableEq q₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (r : ℕ) (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (B₁ : Matrix m₁ p₁ ℝ) (B₂ : Matrix m₂ p₂ ℝ)
    (C₁ : Matrix q₁ n₁ ℝ) (C₂ : Matrix q₂ n₂ ℝ) :
    Matrix (p₁ × p₂) (q₁ × q₂) ℝ :=
  (Matrix.kroneckerRearrange ℝ p₁ p₂ q₁ q₂).symm
    (generalizedRankMinimizer r (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A)
      (C₂ᵀ ⊗ₖ B₂) (C₁ ⊗ₖ B₁ᵀ))

/-- Definitional expansion of `kroneckerRankAlgApprox`. -/
theorem kroneckerRankAlgApprox_def {m₁ m₂ p₁ p₂ q₁ q₂ n₁ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂]
    [Fintype q₁] [DecidableEq q₁] [Fintype q₂] [DecidableEq q₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (r : ℕ) (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (B₁ : Matrix m₁ p₁ ℝ) (B₂ : Matrix m₂ p₂ ℝ)
    (C₁ : Matrix q₁ n₁ ℝ) (C₂ : Matrix q₂ n₂ ℝ) :
    kroneckerRankAlgApprox r A B₁ B₂ C₁ C₂ =
      (Matrix.kroneckerRearrange ℝ p₁ p₂ q₁ q₂).symm
        (generalizedRankMinimizer r (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A)
          (C₂ᵀ ⊗ₖ B₂) (C₁ ⊗ₖ B₁ᵀ)) := rfl

/-- **Global optimality of Algorithm 1 (`alg:Kronecker`)**: `kroneckerRankAlgApprox` is a
global minimizer of `min_{rank_⊗(X) ≤ r} ‖A - (B₁ ⊗ₖ B₂) X (C₁ ⊗ₖ C₂)‖_F`. -/
theorem isNearnessMinimizer_kroneckerRankAlgApprox {m₁ m₂ p₁ p₂ q₁ q₂ n₁ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂]
    [Fintype q₁] [DecidableEq q₁] [Fintype q₂] [DecidableEq q₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (r : ℕ) (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (B₁ : Matrix m₁ p₁ ℝ) (B₂ : Matrix m₂ p₂ ℝ)
    (C₁ : Matrix q₁ n₁ ℝ) (C₂ : Matrix q₂ n₂ ℝ) :
    IsNearnessMinimizer (fun M ↦ ‖M‖) A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂)
      (kroneckerRankConstraintSet r) (kroneckerRankAlgApprox r A B₁ B₂ C₁ C₂) := by
  rw [isNearnessMinimizer_kroneckerRank_iff]
  simpa only [kroneckerRankAlgApprox_def, LinearEquiv.apply_symm_apply] using
    isNearnessMinimizer_generalizedRankMinimizer r
      (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A) (C₂ᵀ ⊗ₖ B₂) (C₁ ⊗ₖ B₁ᵀ)

end KroneckerRankNearness

/-! ### 4. Nearest Prescribed Partial Trace (Section 3.4) -/

section PartialTraceNearness

/-- **Repaired Proposition 3.5 (`prop:partial-trace`)**: `X_* ∈ ℝ^{(p × p) × (p × p)}` is a
global minimizer of `min_{∃ W ≠ 0, tr_L(X (W ⊗ I)) = λ W} ‖A - (B₁ ⊗ₖ B₂) X (C₁ ⊗ₖ C₂)‖_F`
if and only if `Xhat_* = R(X_*)` minimizes
`‖R(A) - (C₂ᵀ ⊗ₖ B₂) Xhat (C₁ ⊗ₖ B₁ᵀ)‖_F` subject to `λ ∈ λ(Xhat * K_{p,p})`. -/
theorem isNearnessMinimizer_partialTrace_iff {m₁ m₂ n₁ n₂ p : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [Fintype p] [DecidableEq p]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (B₁ : Matrix m₁ p ℝ) (B₂ : Matrix m₂ p ℝ)
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ)
    (lam : ℝ) (Xstar : Matrix (p × p) (p × p) ℝ) :
    IsNearnessMinimizer (fun M ↦ ‖M‖) A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂)
      (partialTraceConstraintSet lam) Xstar ↔
    IsNearnessMinimizer (fun M ↦ ‖M‖)
      (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A)
      (C₂ᵀ ⊗ₖ B₂) (C₁ ⊗ₖ B₁ᵀ)
      {Xhat | Xhat * Matrix.kroneckerComm ℝ p p ∈ eigenvalueConstraintSet lam}
      (Matrix.kroneckerRearrange ℝ p p p p Xstar) := by
  set R₁ := Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
  set R₂ := Matrix.kroneckerRearrange ℝ p p p p
  have hobj : ∀ X : Matrix (p × p) (p × p) ℝ,
      ‖A - (B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)‖ =
        ‖R₁ A - (C₂ᵀ ⊗ₖ B₂) * R₂ X * (C₁ ⊗ₖ B₁ᵀ)‖ := by
    intro X
    rw [← Matrix.frobeniusNorm_kroneckerRearrange (R := ℝ) (A - (B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)),
      map_sub, Matrix.kroneckerRearrange_mul_kronecker]
  have hmem : ∀ X : Matrix (p × p) (p × p) ℝ,
      X ∈ partialTraceConstraintSet lam ↔
        R₂ X * Matrix.kroneckerComm ℝ p p ∈ eigenvalueConstraintSet lam := by
    intro X
    exact Matrix.exists_partialTraceLeft_eigenvector_iff_exists_eigenvector X lam
  simp only [isNearnessMinimizer_iff, hmem, hobj]
  refine and_congr Iff.rfl ⟨fun h Xhat hXhat ↦ ?_, fun h X hX ↦ h (R₂ X) hX⟩
  have hX : R₂ (R₂.symm Xhat) * Matrix.kroneckerComm ℝ p p ∈ eigenvalueConstraintSet lam := by
    rwa [LinearEquiv.apply_symm_apply]
  have hle := h (R₂.symm Xhat) hX
  rwa [LinearEquiv.apply_symm_apply] at hle

/-- **Transposed-`W` counterpart to Proposition 3.5 (`prop:partial-trace`)**: when `W` is
transposed in `tr_L(X (Wᵀ ⊗ I)) = λ W`, the swap matrix `K_{p,p}` cancels and `X_*` is a
global minimizer if and only if `R(X_*)` minimizes `‖R(A) - (C₂ᵀ ⊗ₖ B₂) Xhat (C₁ ⊗ₖ B₁ᵀ)‖_F`
subject to `λ ∈ λ(Xhat)`. -/
theorem isNearnessMinimizer_partialTrace_transpose_iff {m₁ m₂ n₁ n₂ p : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [Fintype p] [DecidableEq p]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (B₁ : Matrix m₁ p ℝ) (B₂ : Matrix m₂ p ℝ)
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ)
    (lam : ℝ) (Xstar : Matrix (p × p) (p × p) ℝ) :
    IsNearnessMinimizer (fun M ↦ ‖M‖) A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂)
      {X | ∃ W : Matrix p p ℝ, W ≠ 0 ∧
        Matrix.partialTraceLeft (X * (Wᵀ ⊗ₖ (1 : Matrix p p ℝ))) = lam • W} Xstar ↔
    IsNearnessMinimizer (fun M ↦ ‖M‖)
      (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A)
      (C₂ᵀ ⊗ₖ B₂) (C₁ ⊗ₖ B₁ᵀ)
      (eigenvalueConstraintSet lam)
      (Matrix.kroneckerRearrange ℝ p p p p Xstar) := by
  set R₁ := Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
  set R₂ := Matrix.kroneckerRearrange ℝ p p p p
  have hobj : ∀ X : Matrix (p × p) (p × p) ℝ,
      ‖A - (B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)‖ =
        ‖R₁ A - (C₂ᵀ ⊗ₖ B₂) * R₂ X * (C₁ ⊗ₖ B₁ᵀ)‖ := by
    intro X
    rw [← Matrix.frobeniusNorm_kroneckerRearrange (R := ℝ) (A - (B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)),
      map_sub, Matrix.kroneckerRearrange_mul_kronecker]
  have hmem : ∀ X : Matrix (p × p) (p × p) ℝ,
      (∃ W : Matrix p p ℝ, W ≠ 0 ∧
        Matrix.partialTraceLeft (X * (Wᵀ ⊗ₖ (1 : Matrix p p ℝ))) = lam • W) ↔
        R₂ X ∈ eigenvalueConstraintSet lam := by
    intro X
    change (∃ W : Matrix p p ℝ, W ≠ 0 ∧
        Matrix.partialTraceLeft (X * (Wᵀ ⊗ₖ (1 : Matrix p p ℝ))) = lam • W) ↔
        ∃ v : p × p → ℝ, v ≠ 0 ∧ R₂ X *ᵥ v = lam • v
    simp only [Matrix.partialTraceLeft_mul_transpose_kronecker_one_eq_smul_iff]
    constructor
    · rintro ⟨W, hW, h⟩
      refine ⟨W.vec, ?_, h⟩
      intro hv
      apply hW
      apply (Matrix.vecLinearEquiv ℝ p p).injective
      rw [Matrix.coe_vecLinearEquiv, Matrix.vec_zero]
      exact hv
    · rintro ⟨v, hv, h⟩
      let W : Matrix p p ℝ := (Matrix.vecLinearEquiv ℝ p p).symm v
      have hWv : W.vec = v := by
        have := LinearEquiv.apply_symm_apply (Matrix.vecLinearEquiv ℝ p p) v
        rwa [Matrix.coe_vecLinearEquiv] at this
      refine ⟨W, ?_, ?_⟩
      · intro hW
        apply hv
        rw [← hWv, hW, Matrix.vec_zero]
      · rwa [hWv]
  simp only [isNearnessMinimizer_iff, hmem, hobj]
  refine and_congr Iff.rfl ⟨fun h Xhat hXhat ↦ ?_, fun h X hX ↦ h (R₂ X) hX⟩
  have hX : R₂ (R₂.symm Xhat) ∈ eigenvalueConstraintSet lam := by
    rwa [LinearEquiv.apply_symm_apply]
  have hle := h (R₂.symm Xhat) hX
  rwa [LinearEquiv.apply_symm_apply] at hle

private lemma mem_eigenvalueConstraintSet_iff_rank_le {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] (M : Matrix α α ℝ) (lam : ℝ) :
    M ∈ eigenvalueConstraintSet lam ↔ (M - lam • 1).rank ≤ Fintype.card α - 1 := by
  have hcard : 1 ≤ Fintype.card α := Fintype.card_pos
  have hrank_le : (M - lam • 1).rank ≤ Fintype.card α := (M - lam • 1).rank_le_card_height
  have hker : (∃ v : α → ℝ, v ≠ 0 ∧ M *ᵥ v = lam • v) ↔
      ¬ Function.Injective (M - lam • 1).mulVec := by
    constructor
    · rintro ⟨v, hv, heig⟩ hinj
      apply hv
      apply hinj
      rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        heig, sub_self]
    · intro hnot
      rw [Function.Injective] at hnot
      push Not at hnot
      rcases hnot with ⟨u, v, huv, hne⟩
      refine ⟨u - v, sub_ne_zero.mpr hne, ?_⟩
      have h0 : (M - lam • 1) *ᵥ (u - v) = 0 := by
        rw [Matrix.mulVec_sub, huv, sub_self]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
      exact h0
  have hrank_iff := Matrix.rank_eq_card_iff_mulVec_injective (M - lam • 1)
  change (∃ v : α → ℝ, v ≠ 0 ∧ M *ᵥ v = lam • v) ↔ (M - lam • 1).rank ≤ Fintype.card α - 1
  rw [hker, ← hrank_iff]
  omega

/-- **Repaired Corollary 3.6 (`cor:partial-trace`)**: for `[Nonempty p]`, `X_*` is a global
minimizer of the prescribed partial-trace nearness problem if and only if
`Y_* = R(X_*) * K_{p,p} - λ I` solves the rank-`(p² - 1)` generalized nearness problem with
target `R(A) - λ (C₂ᵀ ⊗ₖ B₂) K_{p,p} (C₁ ⊗ₖ B₁ᵀ)`. -/
theorem isNearnessMinimizer_partialTrace_rank_iff {m₁ m₂ n₁ n₂ p : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [Fintype p] [DecidableEq p] [Nonempty p]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (B₁ : Matrix m₁ p ℝ) (B₂ : Matrix m₂ p ℝ)
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ)
    (lam : ℝ) (Xstar : Matrix (p × p) (p × p) ℝ) :
    IsNearnessMinimizer (fun M ↦ ‖M‖) A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂)
      (partialTraceConstraintSet lam) Xstar ↔
    IsNearnessMinimizer (fun M ↦ ‖M‖)
      (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A -
        lam • ((C₂ᵀ ⊗ₖ B₂) * Matrix.kroneckerComm ℝ p p * (C₁ ⊗ₖ B₁ᵀ)))
      (C₂ᵀ ⊗ₖ B₂)
      (Matrix.kroneckerComm ℝ p p * (C₁ ⊗ₖ B₁ᵀ))
      (rankConstraintSet (Fintype.card (p × p) - 1))
      (Matrix.kroneckerRearrange ℝ p p p p Xstar * Matrix.kroneckerComm ℝ p p - lam • 1) := by
  rw [isNearnessMinimizer_partialTrace_iff]
  set R₁ := Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
  set R₂ := Matrix.kroneckerRearrange ℝ p p p p
  set K := Matrix.kroneckerComm ℝ p p
  set F := C₂ᵀ ⊗ₖ B₂
  set G := C₁ ⊗ₖ B₁ᵀ
  have hKK : K * K = 1 := Matrix.kroneckerComm_mul_self_swap
  have hshift : ∀ Y : Matrix (p × p) (p × p) ℝ,
      R₁ A - F * ((Y + lam • 1) * K) * G =
        (R₁ A - lam • (F * K * G)) - F * Y * (K * G) := by
    intro Y
    calc R₁ A - F * ((Y + lam • 1) * K) * G
        = R₁ A - (F * (Y * K) * G + F * ((lam • 1) * K) * G) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
      _ = (R₁ A - lam • (F * K * G)) - F * Y * (K * G) := by
            have hlin : F * ((lam • (1 : Matrix (p × p) (p × p) ℝ)) * K) * G =
                lam • (F * K * G) := by
              rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
            rw [hlin, ← Matrix.mul_assoc F Y K, ← Matrix.mul_assoc (F * Y) K G]
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply]
            ring
  have hback : ∀ Xhat : Matrix (p × p) (p × p) ℝ,
      ((Xhat * K - lam • 1) + lam • 1) * K = Xhat := by
    intro Xhat
    rw [sub_add_cancel, Matrix.mul_assoc, hKK, Matrix.mul_one]
  have hmem_rank : ∀ Y : Matrix (p × p) (p × p) ℝ,
      Y ∈ rankConstraintSet (Fintype.card (p × p) - 1) ↔
        Y.rank ≤ Fintype.card (p × p) - 1 := fun _ ↦ Iff.rfl
  simp only [isNearnessMinimizer_iff, hmem_rank, mem_eigenvalueConstraintSet_iff_rank_le]
  refine and_congr Iff.rfl ⟨fun h Y hY ↦ ?_, fun h Xhat hXhat ↦ ?_⟩
  · have hle := h ((Y + lam • 1) * K) (by
      dsimp only [Set.mem_ofPred_eq]
      rw [Matrix.mul_assoc, hKK, Matrix.mul_one, add_sub_cancel_right]
      exact hY)
    rw [← hback (R₂ Xstar), hshift, hshift] at hle
    exact hle
  · have hle := h (Xhat * K - lam • 1) hXhat
    rw [← hshift, ← hshift, hback (R₂ Xstar), hback Xhat] at hle
    exact hle

/-- **Transposed-`W` counterpart to Corollary 3.6 (`cor:partial-trace`)**: for `[Nonempty p]`,
`X_*` solves the transposed partial-trace problem if and only if `Y_* = R(X_*) - λ I` solves
`min_{rank(Y) ≤ p² - 1} ‖(R(A) - λ (C₂ᵀ C₁ ⊗ₖ B₂ B₁ᵀ)) - (C₂ᵀ ⊗ₖ B₂) Y (C₁ ⊗ₖ B₁ᵀ)‖_F`. -/
theorem isNearnessMinimizer_partialTrace_transpose_rank_iff {m₁ m₂ n₁ n₂ p : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [Fintype p] [DecidableEq p] [Nonempty p]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (B₁ : Matrix m₁ p ℝ) (B₂ : Matrix m₂ p ℝ)
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ)
    (lam : ℝ) (Xstar : Matrix (p × p) (p × p) ℝ) :
    IsNearnessMinimizer (fun M ↦ ‖M‖) A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂)
      {X | ∃ W : Matrix p p ℝ, W ≠ 0 ∧
        Matrix.partialTraceLeft (X * (Wᵀ ⊗ₖ (1 : Matrix p p ℝ))) = lam • W} Xstar ↔
    IsNearnessMinimizer (fun M ↦ ‖M‖)
      (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A - lam • ((C₂ᵀ * C₁) ⊗ₖ (B₂ * B₁ᵀ)))
      (C₂ᵀ ⊗ₖ B₂) (C₁ ⊗ₖ B₁ᵀ)
      (rankConstraintSet (Fintype.card (p × p) - 1))
      (Matrix.kroneckerRearrange ℝ p p p p Xstar - lam • 1) := by
  rw [isNearnessMinimizer_partialTrace_transpose_iff]
  set R₁ := Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
  set R₂ := Matrix.kroneckerRearrange ℝ p p p p
  set F := C₂ᵀ ⊗ₖ B₂
  set G := C₁ ⊗ₖ B₁ᵀ
  have hFG : F * G = (C₂ᵀ * C₁) ⊗ₖ (B₂ * B₁ᵀ) := by
    simp only [F, G, Matrix.mul_kronecker_mul]
  have hshift : ∀ Y : Matrix (p × p) (p × p) ℝ,
      R₁ A - F * (Y + lam • 1) * G =
        (R₁ A - lam • ((C₂ᵀ * C₁) ⊗ₖ (B₂ * B₁ᵀ))) - F * Y * G := by
    intro Y
    calc R₁ A - F * (Y + lam • 1) * G
        = R₁ A - (F * Y * G + F * (lam • (1 : Matrix (p × p) (p × p) ℝ)) * G) := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = (R₁ A - lam • ((C₂ᵀ * C₁) ⊗ₖ (B₂ * B₁ᵀ))) - F * Y * G := by
            have hlin : F * (lam • (1 : Matrix (p × p) (p × p) ℝ)) * G =
                lam • ((C₂ᵀ * C₁) ⊗ₖ (B₂ * B₁ᵀ)) := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hFG]
            rw [hlin]
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply]
            ring
  have hmem_rank : ∀ Y : Matrix (p × p) (p × p) ℝ,
      Y ∈ rankConstraintSet (Fintype.card (p × p) - 1) ↔
        Y.rank ≤ Fintype.card (p × p) - 1 := fun _ ↦ Iff.rfl
  simp only [isNearnessMinimizer_iff, hmem_rank, mem_eigenvalueConstraintSet_iff_rank_le]
  refine and_congr Iff.rfl ⟨fun h Y hY ↦ ?_, fun h Xhat hXhat ↦ ?_⟩
  · have hle := h (Y + lam • 1) (by rwa [add_sub_cancel_right])
    rw [← sub_add_cancel (R₂ Xstar) (lam • 1), hshift, hshift] at hle
    exact hle
  · have hle := h (Xhat - lam • 1) hXhat
    rw [← hshift, ← hshift, sub_add_cancel, sub_add_cancel] at hle
    exact hle

end PartialTraceNearness

end Papers.arxiv_2605_30181
