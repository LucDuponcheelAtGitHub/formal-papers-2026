module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Papers.arxiv_2605_08746.KroneckerCore

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Self-Attention Weight-Site Rank Bottlenecks, Transformer Gram Expansions, and Loewner Bounds

This module formalizes the self-attention block, flattened row-stochastic softmax factorization,
width-independent input-rank bottlenecks, single-block Transformer weight-site Gram expansions,
and multi-block Kronecker-core Loewner domination inequalities of `arXiv:2605.08746v2` under
standard Lean axioms:

1. **Canonical self-attention block & softmax mixing**: `flattenBatchTime`, `rowSoftmaxMatrix`
   (`IsSimplexWeightOn`), `attnQuery`, `attnKey`, `attnValue`, `attnScores`, `attnContext`, and
   `attnOutput`.
2. **Flattened block-diagonal factorization & width-independent input-rank bottleneck**:
   `blockDiagBatch`, `flattenBatchTime_attnContext`, $\mathrm{rank}(A_{\mathrm{flat}}) \le
   \mathrm{rank}(X_{\mathrm{flat}}) \le n_{\mathrm{in}}$, `attnOnlyWeightSite`, Gram expansion
   $3 X X^\top + A A^\top$, feature bound $3 n_{\mathrm{in}} + n_{\mathrm{attn}}$, and sharp
   bottleneck $\mathrm{rank}(V_{\mathrm{attn}}) \le 2\,\mathrm{rank}(X_{\mathrm{flat}}) \le
   2 n_{\mathrm{in}}$.
3. **Single-block Transformer (`Self-Attention + L-Layer MLP`) Gram & Loewner bounds**:
   `mlpHidden`, `transformerOutput`, `transformerWeightSite`, Gram/Kronecker expansions
   $3 X X^\top + A A^\top + \sum_\ell H_\ell H_\ell^\top$, feature bound
   $3 n_{\mathrm{in}} + n_{\mathrm{attn}} + \mathrm{numMLPLayers} \cdot n_{\mathrm{mlp}}$,
   `explicitConstraint`, and the multi-block Loewner domination theorems
   `add_sandwich_kroneckerCore_le_coprodCols` and `sum_sandwich_kroneckerCore_le_coprodFamily`.

## Main declarations

- `Papers.arxiv_2605_08746.flattenBatchTime`, `Papers.arxiv_2605_08746.rowSoftmaxMatrix`,
  `Papers.arxiv_2605_08746.attnQuery`, `Papers.arxiv_2605_08746.attnKey`,
  `Papers.arxiv_2605_08746.attnValue`, `Papers.arxiv_2605_08746.attnScores`,
  `Papers.arxiv_2605_08746.attnContext`, `Papers.arxiv_2605_08746.attnOutput`.
- `Papers.arxiv_2605_08746.blockDiagBatch`,
  `Papers.arxiv_2605_08746.flattenBatchTime_attnContext`,
  `Papers.arxiv_2605_08746.rank_flattenBatchTime_attnContext_le_rank`,
  `Papers.arxiv_2605_08746.attnOnlyWeightSite`,
  `Papers.arxiv_2605_08746.attnOnlyWeightSite_mul_transpose_self`,
  `Papers.arxiv_2605_08746.rank_attnOnlyWeightSite_le_feature_dim`,
  `Papers.arxiv_2605_08746.rank_attnOnlyWeightSite_le_two_mul`.
- `Papers.arxiv_2605_08746.mlpHidden`, `Papers.arxiv_2605_08746.transformerOutput`,
  `Papers.arxiv_2605_08746.transformerWeightSite`,
  `Papers.arxiv_2605_08746.transformerWeightSite_mul_transpose_self`,
  `Papers.arxiv_2605_08746.rank_transformerWeightSite_gram_le`,
  `Papers.arxiv_2605_08746.explicitConstraint`,
  `Papers.arxiv_2605_08746.globalNTK_explicitConstraint`,
  `Papers.arxiv_2605_08746.add_sandwich_kroneckerCore_le_coprodCols`,
  `Papers.arxiv_2605_08746.sum_sandwich_kroneckerCore_le_coprodFamily`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`),
Section 5.4 (`\label{subsec:transformer}`, `main_arxiv.tex:698-749`), Appendix A.2.3
(`\label{subsec:transexap}`, `main_arxiv.tex:910-933`), and Appendix A.5.3
(`\label{subsec:aptrans}`, `main_arxiv.tex:1325-1394`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_08746

open InnerProductSpace
open scoped Matrix Kronecker RealInnerProductSpace

/-! ### 1. Canonical Self-Attention Block and Row-Stochastic Softmax Mixing -/

section SelfAttentionBlock

/-- Flattens `X : β → Matrix τ α ℝ` into a single matrix in `Matrix (β × τ) α ℝ`. -/
def flattenBatchTime {β τ α : Type*} (X : β → Matrix τ α ℝ) : Matrix (β × τ) α ℝ :=
  Matrix.of fun bt a ↦ X bt.1 bt.2 a

theorem flattenBatchTime_def {β τ α : Type*} (X : β → Matrix τ α ℝ) :
    flattenBatchTime X = Matrix.of fun bt a ↦ X bt.1 bt.2 a := by rfl

@[simp, grind =]
theorem flattenBatchTime_apply {β τ α : Type*} (X : β → Matrix τ α ℝ) (bt : β × τ) (a : α) :
    flattenBatchTime X bt a = X bt.1 bt.2 a := by rfl

/-- Right-multiplying each batch slice `X b` by `M` commutes with `flattenBatchTime`. -/
theorem flattenBatchTime_mul_right {β τ α γ : Type*} [Fintype α]
    (X : β → Matrix τ α ℝ) (M : Matrix α γ ℝ) :
    flattenBatchTime (fun b ↦ X b * M) = flattenBatchTime X * M := by
  ext ⟨b, t⟩ c; simp only [flattenBatchTime_apply, Matrix.mul_apply]

/-- Row-wise Gibbs–Boltzmann softmax matrix applying `Finset.univ.softmax` to each row `S t`. -/
noncomputable def rowSoftmaxMatrix {τ : Type*} [Fintype τ] (S : Matrix τ τ ℝ) : Matrix τ τ ℝ :=
  Matrix.of fun t s ↦ (Finset.univ : Finset τ).softmax (S t) s

theorem rowSoftmaxMatrix_def {τ : Type*} [Fintype τ] (S : Matrix τ τ ℝ) :
    rowSoftmaxMatrix S = Matrix.of fun t s ↦ (Finset.univ : Finset τ).softmax (S t) s := by rfl

@[simp, grind =]
theorem rowSoftmaxMatrix_apply {τ : Type*} [Fintype τ] (S : Matrix τ τ ℝ) (t s : τ) :
    rowSoftmaxMatrix S t s = (Finset.univ : Finset τ).softmax (S t) s := by rfl

/-- Every entry of `rowSoftmaxMatrix S` is nonnegative. -/
theorem rowSoftmaxMatrix_nonneg {τ : Type*} [Fintype τ] (S : Matrix τ τ ℝ) (t s : τ) :
    0 ≤ rowSoftmaxMatrix S t s := (Finset.univ : Finset τ).softmax_nonneg (S t) s

/-- On a nonempty token type `τ`, every entry of `rowSoftmaxMatrix S` is strictly positive. -/
theorem rowSoftmaxMatrix_pos {τ : Type*} [Fintype τ] [Nonempty τ] (S : Matrix τ τ ℝ) (t s : τ) :
    0 < rowSoftmaxMatrix S t s := Finset.softmax_pos Finset.univ_nonempty (S t) s

/-- Every entry of `rowSoftmaxMatrix S` is bounded above by `1`. -/
theorem rowSoftmaxMatrix_le_one {τ : Type*} [Fintype τ] (S : Matrix τ τ ℝ) (t s : τ) :
    rowSoftmaxMatrix S t s ≤ 1 := Finset.softmax_le_one (S t) (Finset.mem_univ s)

/-- On a nonempty token type `τ`, every row of `rowSoftmaxMatrix S` sums to `1`. -/
theorem sum_rowSoftmaxMatrix {τ : Type*} [Fintype τ] [Nonempty τ] (S : Matrix τ τ ℝ) (t : τ) :
    ∑ s : τ, rowSoftmaxMatrix S t s = 1 := Finset.sum_softmax Finset.univ_nonempty (S t)

/-- On a nonempty token type `τ`, each row `rowSoftmaxMatrix S t` lies in the simplex. -/
theorem isSimplexWeightOn_rowSoftmaxMatrix {τ : Type*} [Fintype τ] [Nonempty τ]
    (S : Matrix τ τ ℝ) (t : τ) :
    (Finset.univ : Finset τ).IsSimplexWeightOn (rowSoftmaxMatrix S t) :=
  Finset.isSimplexWeightOn_softmax Finset.univ_nonempty (S t)

variable {β τ : Type*} {n_in n_attn n_mlp : ℕ} (X : β → Matrix τ (Fin n_in) ℝ)

/-- Per-batch query projection $Q_b = X_b W_Q^\top$. -/
def attnQuery (W_Q : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) : Matrix τ (Fin n_attn) ℝ :=
  X b * W_Qᵀ

theorem attnQuery_def (W_Q : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) :
    attnQuery X W_Q b = X b * W_Qᵀ := by rfl

@[simp, grind =]
theorem attnQuery_apply (W_Q : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) (t : τ)
    (a : Fin n_attn) : attnQuery X W_Q b t a = (X b * W_Qᵀ) t a := by rfl

/-- Per-batch key projection $K_b = X_b W_K^\top$. -/
def attnKey (W_K : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) : Matrix τ (Fin n_attn) ℝ :=
  X b * W_Kᵀ

theorem attnKey_def (W_K : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) :
    attnKey X W_K b = X b * W_Kᵀ := by rfl

@[simp, grind =]
theorem attnKey_apply (W_K : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) (t : τ)
    (a : Fin n_attn) : attnKey X W_K b t a = (X b * W_Kᵀ) t a := by rfl

/-- Per-batch value projection $V_{\mathrm{val}, b} = X_b W_V^\top$. -/
def attnValue (W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) : Matrix τ (Fin n_attn) ℝ :=
  X b * W_Vᵀ

theorem attnValue_def (W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) :
    attnValue X W_V b = X b * W_Vᵀ := by rfl

@[simp, grind =]
theorem attnValue_apply (W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) (t : τ)
    (a : Fin n_attn) : attnValue X W_V b t a = (X b * W_Vᵀ) t a := by rfl

/-- Scaled dot-product score matrix $S_b = n_{\mathrm{attn}}^{-1/2} Q_b K_b^\top$. -/
noncomputable def attnScores (W_Q W_K : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) : Matrix τ τ ℝ :=
  (Real.sqrt (n_attn : ℝ))⁻¹ • (attnQuery X W_Q b * (attnKey X W_K b)ᵀ)

theorem attnScores_def (W_Q W_K : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) :
    attnScores X W_Q W_K b =
      (Real.sqrt (n_attn : ℝ))⁻¹ • (attnQuery X W_Q b * (attnKey X W_K b)ᵀ) := by rfl

@[simp, grind =]
theorem attnScores_apply (W_Q W_K : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) (t s : τ) :
    attnScores X W_Q W_K b t s =
      (attnQuery X W_Q b * (attnKey X W_K b)ᵀ) t s / Real.sqrt (n_attn : ℝ) := by
  rw [attnScores_def, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Self-attention context matrix $A_b = \mathrm{softmax}(S_b) V_{\mathrm{val}, b}$. -/
noncomputable def attnContext [Fintype τ] (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) :
    Matrix τ (Fin n_attn) ℝ := rowSoftmaxMatrix (attnScores X W_Q W_K b) * attnValue X W_V b

theorem attnContext_def [Fintype τ] (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (b : β) :
    attnContext X W_Q W_K W_V b =
      rowSoftmaxMatrix (attnScores X W_Q W_K b) * attnValue X W_V b := by rfl

@[simp, grind =]
theorem attnContext_apply [Fintype τ] (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ)
    (b : β) (t : τ) (a : Fin n_attn) :
    attnContext X W_Q W_K W_V b t a =
      (rowSoftmaxMatrix (attnScores X W_Q W_K b) * attnValue X W_V b) t a := by rfl

/-- Projected self-attention block output $Y_{\mathrm{attn}, b} = A_b W_O^\top$. -/
noncomputable def attnOutput [Fintype τ] (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ)
    (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ) (b : β) : Matrix τ (Fin n_mlp) ℝ :=
  attnContext X W_Q W_K W_V b * W_Oᵀ

theorem attnOutput_def [Fintype τ] (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ)
    (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ) (b : β) :
    attnOutput X W_Q W_K W_V W_O b = attnContext X W_Q W_K W_V b * W_Oᵀ := by rfl

@[simp, grind =]
theorem attnOutput_apply [Fintype τ] (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ)
    (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ) (b : β) (t : τ) (c : Fin n_mlp) :
    attnOutput X W_Q W_K W_V W_O b t c = (attnContext X W_Q W_K W_V b * W_Oᵀ) t c := by rfl

/-- Flattening `attnQuery` across batch and time equals `flattenBatchTime X * W_Qᵀ`. -/
theorem flattenBatchTime_attnQuery (W_Q : Matrix (Fin n_attn) (Fin n_in) ℝ) :
    flattenBatchTime (attnQuery X W_Q) = flattenBatchTime X * W_Qᵀ := flattenBatchTime_mul_right X _

/-- Flattening `attnKey` across batch and time equals `flattenBatchTime X * W_Kᵀ`. -/
theorem flattenBatchTime_attnKey (W_K : Matrix (Fin n_attn) (Fin n_in) ℝ) :
    flattenBatchTime (attnKey X W_K) = flattenBatchTime X * W_Kᵀ := flattenBatchTime_mul_right X _

/-- Flattening `attnValue` across batch and time equals `flattenBatchTime X * W_Vᵀ`. -/
theorem flattenBatchTime_attnValue (W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) :
    flattenBatchTime (attnValue X W_V) = flattenBatchTime X * W_Vᵀ := flattenBatchTime_mul_right X _

/-- Flattening `attnOutput` equals `flattenBatchTime (attnContext X W_Q W_K W_V) * W_Oᵀ`. -/
theorem flattenBatchTime_attnOutput_eq_mul [Fintype τ]
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ) :
    flattenBatchTime (attnOutput X W_Q W_K W_V W_O) =
      flattenBatchTime (attnContext X W_Q W_K W_V) * W_Oᵀ :=
  flattenBatchTime_mul_right (attnContext X W_Q W_K W_V) W_Oᵀ

end SelfAttentionBlock

/-! ### 2. Flattened Block-Diagonal Factorization and Width-Independent Input-Rank Bottleneck -/

section BlockDiagAndRankBottleneck

/-- Lifts `M : β → Matrix τ τ ℝ` to the block-diagonal matrix on `β × τ` acting per batch. -/
def blockDiagBatch {β τ : Type*} [DecidableEq β] (M : β → Matrix τ τ ℝ) :
    Matrix (β × τ) (β × τ) ℝ :=
  Matrix.of fun bt₁ bt₂ ↦ if bt₁.1 = bt₂.1 then M bt₁.1 bt₁.2 bt₂.2 else 0

theorem blockDiagBatch_def {β τ : Type*} [DecidableEq β] (M : β → Matrix τ τ ℝ) :
    blockDiagBatch M =
      Matrix.of fun bt₁ bt₂ ↦ if bt₁.1 = bt₂.1 then M bt₁.1 bt₁.2 bt₂.2 else 0 := by rfl

@[simp, grind =]
theorem blockDiagBatch_apply {β τ : Type*} [DecidableEq β] (M : β → Matrix τ τ ℝ)
    (bt₁ bt₂ : β × τ) :
    blockDiagBatch M bt₁ bt₂ = if bt₁.1 = bt₂.1 then M bt₁.1 bt₁.2 bt₂.2 else 0 := by rfl

/-- `blockDiagBatch M` equals `Matrix.blockDiagonal' M` reindexed along `Equiv.sigmaEquivProd`. -/
theorem blockDiagBatch_eq_reindex_blockDiagonal' {β τ : Type*} [DecidableEq β]
    (M : β → Matrix τ τ ℝ) :
    blockDiagBatch M = Matrix.reindex (Equiv.sigmaEquivProd β τ) (Equiv.sigmaEquivProd β τ)
      (Matrix.blockDiagonal' M) := by
  ext ⟨b₁, t₁⟩ ⟨b₂, t₂⟩
  simp only [blockDiagBatch_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.sigmaEquivProd_symm_apply]
  split_ifs with hb
  · subst hb; exact (Matrix.blockDiagonal'_apply_eq M b₁ t₁ t₂).symm
  · exact (Matrix.blockDiagonal'_apply_ne M t₁ t₂ hb).symm

/-- Left-multiplying `flattenBatchTime Y` by `blockDiagBatch M` acts slice-wise on `Y b`. -/
theorem blockDiagBatch_mul_flattenBatchTime {β τ α : Type*} [Fintype β] [DecidableEq β] [Fintype τ]
    (M : β → Matrix τ τ ℝ) (Y : β → Matrix τ α ℝ) :
    blockDiagBatch M * flattenBatchTime Y = flattenBatchTime (fun b ↦ M b * Y b) := by
  ext ⟨b, t⟩ a; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp [Matrix.mul_apply]
  · intro b' _ hb'; simp [hb'.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

section FlattenedFactorization

variable {β τ : Type*} [Fintype β] [DecidableEq β] [Fintype τ] {n_in n_attn n_mlp : ℕ}
  (X : β → Matrix τ (Fin n_in) ℝ) (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ)

/-- **Flattened Self-Attention Context Factorization**: `flattenBatchTime (attnContext ...)`
factors as `blockDiagBatch (rowSoftmaxMatrix ∘ attnScores) * flattenBatchTime X * W_Vᵀ`. -/
theorem flattenBatchTime_attnContext :
    flattenBatchTime (attnContext X W_Q W_K W_V) =
      blockDiagBatch (fun b ↦ rowSoftmaxMatrix (attnScores X W_Q W_K b)) *
        flattenBatchTime X * W_Vᵀ := by
  have hslice : attnContext X W_Q W_K W_V =
      fun b ↦ (rowSoftmaxMatrix (attnScores X W_Q W_K b) * X b) * W_Vᵀ := by
    funext b; rw [attnContext_def, attnValue_def, Matrix.mul_assoc]
  rw [hslice, flattenBatchTime_mul_right, ← blockDiagBatch_mul_flattenBatchTime]

/-- Flattened self-attention projected output factorization across batch and time. -/
theorem flattenBatchTime_attnOutput (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ) :
    flattenBatchTime (attnOutput X W_Q W_K W_V W_O) =
      blockDiagBatch (fun b ↦ rowSoftmaxMatrix (attnScores X W_Q W_K b)) *
        flattenBatchTime X * W_Vᵀ * W_Oᵀ := by
  rw [flattenBatchTime_attnOutput_eq_mul, flattenBatchTime_attnContext]

end FlattenedFactorization

/-- Universal input-dimension rank bound `(flattenBatchTime X).rank ≤ n_in`. -/
theorem rank_flattenBatchTime_le {β τ : Type*} {n_in : ℕ} (X : β → Matrix τ (Fin n_in) ℝ) :
    (flattenBatchTime X).rank ≤ n_in := by
  simpa using Matrix.rank_le_card_width (flattenBatchTime X)

private lemma fromCols_mul_transpose_self {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (U₁ : Matrix m n₁ ℝ) (U₂ : Matrix m n₂ ℝ) :
    Matrix.fromCols U₁ U₂ * (Matrix.fromCols U₁ U₂)ᵀ = U₁ * U₁ᵀ + U₂ * U₂ᵀ := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

private lemma range_mulVecLin_fromCols {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (U₁ : Matrix m n₁ ℝ) (U₂ : Matrix m n₂ ℝ) :
    LinearMap.range (Matrix.fromCols U₁ U₂).mulVecLin =
      LinearMap.range U₁.mulVecLin ⊔ LinearMap.range U₂.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨v, rfl⟩; change Matrix.fromCols U₁ U₂ *ᵥ v ∈ _; rw [Matrix.fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨v ∘ Sum.inl, rfl⟩ ⟨v ∘ Sum.inr, rfl⟩
  · rintro _ ⟨v₁, rfl⟩; refine ⟨Sum.elim v₁ 0, ?_⟩
    change Matrix.fromCols U₁ U₂ *ᵥ Sum.elim v₁ 0 = U₁ *ᵥ v₁
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]
  · rintro _ ⟨v₂, rfl⟩; refine ⟨Sum.elim 0 v₂, ?_⟩
    change Matrix.fromCols U₁ U₂ *ᵥ Sum.elim 0 v₂ = U₂ *ᵥ v₂
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add]

/-- Column index type `((Fin n_in ⊕ Fin n_in) ⊕ Fin n_in) ⊕ Fin n_attn` of `attnOnlyWeightSite`. -/
abbrev AttnSiteIdx (n_in n_attn : ℕ) : Type := ((Fin n_in ⊕ Fin n_in) ⊕ Fin n_in) ⊕ Fin n_attn

section AttnSiteBounds

variable {β τ : Type*} [Fintype τ] {n_in n_attn n_mlp : ℕ}
  (X : β → Matrix τ (Fin n_in) ℝ) (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ)

/-- **Width-Independent Attention-Context Input-Rank Bound**: the flattened attention context has
rank at most `(flattenBatchTime X).rank`, independent of `n_attn`, batch size, and token count. -/
theorem rank_flattenBatchTime_attnContext_le_rank [Finite β] :
    (flattenBatchTime (attnContext X W_Q W_K W_V)).rank ≤ (flattenBatchTime X).rank := by
  classical
  have := Fintype.ofFinite β; rw [flattenBatchTime_attnContext]
  exact (Matrix.rank_mul_le_left _ W_Vᵀ).trans (Matrix.rank_mul_le_right _ (flattenBatchTime X))

/-- **Width-Independent Attention-Context Feature Bound**: `(flattenBatchTime (attnContext ...))`
has rank at most `n_in` for arbitrary attention width `n_attn`. -/
theorem rank_flattenBatchTime_attnContext_le [Finite β] :
    (flattenBatchTime (attnContext X W_Q W_K W_V)).rank ≤ n_in :=
  (rank_flattenBatchTime_attnContext_le_rank X W_Q W_K W_V).trans (rank_flattenBatchTime_le X)

/-- Projected self-attention output rank is bounded above by `n_in`. -/
theorem rank_flattenBatchTime_attnOutput_le [Finite β] (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ) :
    (flattenBatchTime (attnOutput X W_Q W_K W_V W_O)).rank ≤ n_in := by
  rw [flattenBatchTime_attnOutput_eq_mul]
  exact (Matrix.rank_mul_le_left _ W_Oᵀ).trans (rank_flattenBatchTime_attnContext_le X W_Q W_K W_V)

/-- Pure self-attention weight-site matrix $V_{\mathrm{attn}} = \mathrm{cat}(X, X, X, A)$
collecting the immediate inputs to $(W_Q, W_K, W_V, W_O)$. -/
noncomputable def attnOnlyWeightSite : Matrix (β × τ) (AttnSiteIdx n_in n_attn) ℝ :=
  let X_flat := flattenBatchTime X
  Matrix.fromCols (Matrix.fromCols (Matrix.fromCols X_flat X_flat) X_flat)
    (flattenBatchTime (attnContext X W_Q W_K W_V))

theorem attnOnlyWeightSite_def :
    attnOnlyWeightSite X W_Q W_K W_V =
      Matrix.fromCols (Matrix.fromCols (Matrix.fromCols (flattenBatchTime X) (flattenBatchTime X))
        (flattenBatchTime X)) (flattenBatchTime (attnContext X W_Q W_K W_V)) := by rfl

/-- **Pure Self-Attention Weight-Site Gram Expansion**: $V_{\mathrm{attn}} V_{\mathrm{attn}}^\top =
3 X_{\mathrm{flat}} X_{\mathrm{flat}}^\top + A_{\mathrm{flat}} A_{\mathrm{flat}}^\top$. -/
theorem attnOnlyWeightSite_mul_transpose_self :
    attnOnlyWeightSite X W_Q W_K W_V * (attnOnlyWeightSite X W_Q W_K W_V)ᵀ =
      (3 : ℝ) • (flattenBatchTime X * (flattenBatchTime X)ᵀ) +
        flattenBatchTime (attnContext X W_Q W_K W_V) *
          (flattenBatchTime (attnContext X W_Q W_K W_V))ᵀ := by
  rw [attnOnlyWeightSite_def, fromCols_mul_transpose_self, fromCols_mul_transpose_self,
    fromCols_mul_transpose_self]
  ext bt₁ bt₂; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Column-space identity `range V_attn.mulVecLin = range X_flat.mulVecLin ⊔
range A_flat.mulVecLin`. -/
theorem range_mulVecLin_attnOnlyWeightSite :
    LinearMap.range (attnOnlyWeightSite X W_Q W_K W_V).mulVecLin =
      LinearMap.range (flattenBatchTime X).mulVecLin ⊔
        LinearMap.range (flattenBatchTime (attnContext X W_Q W_K W_V)).mulVecLin := by
  rw [attnOnlyWeightSite_def, range_mulVecLin_fromCols, range_mulVecLin_fromCols,
    range_mulVecLin_fromCols, sup_idem, sup_idem]

/-- Gram rank identity `(V_attn * V_attnᵀ).rank = V_attn.rank` for `attnOnlyWeightSite`. -/
theorem rank_attnOnlyWeightSite_gram_eq [Fintype β] :
    (attnOnlyWeightSite X W_Q W_K W_V * (attnOnlyWeightSite X W_Q W_K W_V)ᵀ).rank =
      (attnOnlyWeightSite X W_Q W_K W_V).rank := Matrix.rank_self_mul_transpose _

/-- Feature-count rank bound `(V_attn * V_attnᵀ).rank ≤ 3 * n_in + n_attn`. -/
theorem rank_attnOnlyWeightSite_le_feature_dim [Fintype β] :
    (attnOnlyWeightSite X W_Q W_K W_V * (attnOnlyWeightSite X W_Q W_K W_V)ᵀ).rank ≤
      3 * n_in + n_attn := by
  rw [rank_attnOnlyWeightSite_gram_eq]; refine (Matrix.rank_le_card_width _).trans_eq ?_
  simp only [AttnSiteIdx, Fintype.card_sum, Fintype.card_fin]; omega

/-- **Sharp Width-Independent Input-Rank Bottleneck (Rank Form)**: `attnOnlyWeightSite` has rank
at most `2 * (flattenBatchTime X).rank` for arbitrary attention width `n_attn`. -/
theorem rank_attnOnlyWeightSite_le_two_mul_rank [Finite β] :
    (attnOnlyWeightSite X W_Q W_K W_V).rank ≤ 2 * (flattenBatchTime X).rank := by
  classical
  have := Fintype.ofFinite β; rw [Matrix.rank, range_mulVecLin_attnOnlyWeightSite]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (flattenBatchTime X).mulVecLin)
    (LinearMap.range (flattenBatchTime (attnContext X W_Q W_K W_V)).mulVecLin)
  have hA := rank_flattenBatchTime_attnContext_le_rank X W_Q W_K W_V
  rw [← Matrix.rank, ← Matrix.rank] at hsup; omega

/-- **Sharp Width-Independent Input-Rank Bottleneck (Dimension Form)**:
`(attnOnlyWeightSite X W_Q W_K W_V).rank ≤ 2 * n_in`, independent of `n_attn`, `β`, and `τ`. -/
theorem rank_attnOnlyWeightSite_le_two_mul [Finite β] :
    (attnOnlyWeightSite X W_Q W_K W_V).rank ≤ 2 * n_in :=
  (rank_attnOnlyWeightSite_le_two_mul_rank X W_Q W_K W_V).trans
    (Nat.mul_le_mul_left 2 (rank_flattenBatchTime_le X))

/-- Gram-matrix form `(V_attn * V_attnᵀ).rank ≤ 2 * n_in` of the pure self-attention bottleneck. -/
theorem rank_attnOnlyWeightSite_gram_le_two_mul [Fintype β] :
    (attnOnlyWeightSite X W_Q W_K W_V * (attnOnlyWeightSite X W_Q W_K W_V)ᵀ).rank ≤ 2 * n_in := by
  rw [rank_attnOnlyWeightSite_gram_eq]; exact rank_attnOnlyWeightSite_le_two_mul X W_Q W_K W_V

end AttnSiteBounds

end BlockDiagAndRankBottleneck

/-! ### 3. Single-Block Transformer Weight-Site Gram Expansion and Multi-Block Loewner Bounds -/

section TransformerMLPAndSites

/-- Post-attention MLP hidden-state trajectory with `H 0 = Y_attn` ($H_1$ in 1-indexed notation)
and `H ℓ.succ = (H ℓ.castSucc * (W_mlp ℓ)ᵀ + replicateRow (b_mlp ℓ)).map σ`. -/
def mlpHidden {β τ : Type*} {n_mlp m_layers : ℕ} (σ : ℝ → ℝ)
    (Y_attn : Matrix (β × τ) (Fin n_mlp) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) : Fin (m_layers + 1) → Matrix (β × τ) (Fin n_mlp) ℝ :=
  Fin.induction Y_attn fun ℓ prev ↦
    (prev * (W_mlp ℓ)ᵀ + Matrix.replicateRow (β × τ) (b_mlp ℓ)).map σ

@[simp, grind =]
theorem mlpHidden_zero {β τ : Type*} {n_mlp m_layers : ℕ} (σ : ℝ → ℝ)
    (Y_attn : Matrix (β × τ) (Fin n_mlp) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) : mlpHidden σ Y_attn W_mlp b_mlp 0 = Y_attn :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem mlpHidden_succ {β τ : Type*} {n_mlp m_layers : ℕ} (σ : ℝ → ℝ)
    (Y_attn : Matrix (β × τ) (Fin n_mlp) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (ℓ : Fin m_layers) :
    mlpHidden σ Y_attn W_mlp b_mlp ℓ.succ =
      (mlpHidden σ Y_attn W_mlp b_mlp ℓ.castSucc * (W_mlp ℓ)ᵀ +
        Matrix.replicateRow (β × τ) (b_mlp ℓ)).map σ := Fin.induction_succ _ _ ℓ

/-- Full single-block Transformer output $Y = H_{m_{\mathrm{layers}}} W_L^\top + b_L$. -/
noncomputable def transformerOutput {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ) :
    Matrix (β × τ) (Fin n_out) ℝ :=
  mlpHidden σ (flattenBatchTime (attnOutput X W_Q W_K W_V W_O)) W_mlp b_mlp
    (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L

theorem transformerOutput_def {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ) :
    transformerOutput σ X W_Q W_K W_V W_O W_mlp b_mlp W_L b_L =
      mlpHidden σ (flattenBatchTime (attnOutput X W_Q W_K W_V W_O)) W_mlp b_mlp
        (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L := by rfl

/-- Horizontal concatenation of `H : ι → Matrix κ α ℝ` into `Matrix κ (ι × α) ℝ`. -/
def concatColsFamily {κ ι α : Type*} (H : ι → Matrix κ α ℝ) : Matrix κ (ι × α) ℝ :=
  Matrix.of fun k ia ↦ H ia.1 k ia.2

theorem concatColsFamily_def {κ ι α : Type*} (H : ι → Matrix κ α ℝ) :
    concatColsFamily H = Matrix.of fun k ia ↦ H ia.1 k ia.2 := by rfl

@[simp, grind =]
theorem concatColsFamily_apply {κ ι α : Type*} (H : ι → Matrix κ α ℝ) (k : κ) (ia : ι × α) :
    concatColsFamily H k ia = H ia.1 k ia.2 := by rfl

/-- Gram identity `concatColsFamily H * (concatColsFamily H)ᵀ = ∑ i, H i * (H i)ᵀ`. -/
theorem concatColsFamily_mul_transpose_self {κ ι α : Type*} [Fintype ι] [Fintype α]
    (H : ι → Matrix κ α ℝ) :
    concatColsFamily H * (concatColsFamily H)ᵀ = ∑ i : ι, H i * (H i)ᵀ := by
  ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, concatColsFamily_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]

/-- Column index type of `transformerWeightSite` (`3 * n_in + n_attn + numMLPLayers * n_mlp`). -/
abbrev TransformerSiteIdx (n_in n_attn n_mlp numMLPLayers : ℕ) : Type :=
  AttnSiteIdx n_in n_attn ⊕ (Fin numMLPLayers × Fin n_mlp)

section TransformerSiteGram

variable {β τ : Type*} [Fintype τ] {n_in n_attn n_mlp numMLPLayers : ℕ}
  (X : β → Matrix τ (Fin n_in) ℝ) (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ)
  (H : Fin numMLPLayers → Matrix (β × τ) (Fin n_mlp) ℝ)

/-- Full single-block Transformer weight-site matrix
$V = \mathrm{cat}(X, X, X, A, H_1, \dots, H_{\mathrm{numMLPLayers}})$. -/
noncomputable def transformerWeightSite :
    Matrix (β × τ) (TransformerSiteIdx n_in n_attn n_mlp numMLPLayers) ℝ :=
  Matrix.fromCols (attnOnlyWeightSite X W_Q W_K W_V) (concatColsFamily H)

theorem transformerWeightSite_def :
    transformerWeightSite X W_Q W_K W_V H =
      Matrix.fromCols (attnOnlyWeightSite X W_Q W_K W_V) (concatColsFamily H) := by rfl

/-- **Single-Block Transformer Weight-Site Gram Expansion**:
$V V^\top = 3 X_{\mathrm{flat}} X_{\mathrm{flat}}^\top + A_{\mathrm{flat}} A_{\mathrm{flat}}^\top
+ \sum_\ell H_\ell H_\ell^\top$. -/
theorem transformerWeightSite_mul_transpose_self :
    transformerWeightSite X W_Q W_K W_V H * (transformerWeightSite X W_Q W_K W_V H)ᵀ =
      (3 : ℝ) • (flattenBatchTime X * (flattenBatchTime X)ᵀ) +
        flattenBatchTime (attnContext X W_Q W_K W_V) *
          (flattenBatchTime (attnContext X W_Q W_K W_V))ᵀ +
        ∑ ℓ : Fin numMLPLayers, H ℓ * (H ℓ)ᵀ := by
  rw [transformerWeightSite_def, fromCols_mul_transpose_self,
    attnOnlyWeightSite_mul_transpose_self, concatColsFamily_mul_transpose_self]

/-- **Single-Block Transformer Kronecker-Core Expansion**: $(V V^\top) \otimes I_\nu =
(3 X X^\top + A A^\top + \sum_\ell H_\ell H_\ell^\top) \otimes I_\nu$. -/
theorem transformerWeightSite_kronecker_one {ν : Type*} [DecidableEq ν] :
    (transformerWeightSite X W_Q W_K W_V H * (transformerWeightSite X W_Q W_K W_V H)ᵀ) ⊗ₖ
        (1 : Matrix ν ν ℝ) =
      ((3 : ℝ) • (flattenBatchTime X * (flattenBatchTime X)ᵀ) +
        flattenBatchTime (attnContext X W_Q W_K W_V) *
          (flattenBatchTime (attnContext X W_Q W_K W_V))ᵀ +
        ∑ ℓ : Fin numMLPLayers, H ℓ * (H ℓ)ᵀ) ⊗ₖ (1 : Matrix ν ν ℝ) := by
  rw [transformerWeightSite_mul_transpose_self]

/-- Spatial-temporal Gram rank equality `(V * Vᵀ).rank = V.rank` for `transformerWeightSite`. -/
theorem rank_transformerWeightSite_gram_eq [Fintype β] :
    (transformerWeightSite X W_Q W_K W_V H * (transformerWeightSite X W_Q W_K W_V H)ᵀ).rank =
      (transformerWeightSite X W_Q W_K W_V H).rank := Matrix.rank_self_mul_transpose _

/-- **Single-Block Transformer Feature-Dimension Rank Bound**:
$\mathrm{rank}(V V^\top) \le 3 n_{\mathrm{in}} + n_{\mathrm{attn}} +
\mathrm{numMLPLayers} \cdot n_{\mathrm{mlp}}$. -/
theorem rank_transformerWeightSite_gram_le [Fintype β] :
    (transformerWeightSite X W_Q W_K W_V H * (transformerWeightSite X W_Q W_K W_V H)ᵀ).rank ≤
      3 * n_in + n_attn + numMLPLayers * n_mlp := by
  rw [rank_transformerWeightSite_gram_eq]; refine (Matrix.rank_le_card_width _).trans_eq ?_
  simp only [TransformerSiteIdx, AttnSiteIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

end TransformerSiteGram

end TransformerMLPAndSites

section ExplicitConstraintAndLoewner

/-- Explicit feedforward model viewed as the implicit constraint `F(Y, x, θ) = Y - f x θ`. -/
def explicitConstraint {S X P : Type*} [Sub S] (f : X → P → S) (Y : S) (x : X) (θ : P) : S :=
  Y - f x θ

theorem explicitConstraint_def {S X P : Type*} [Sub S] (f : X → P → S) :
    explicitConstraint f = fun Y x θ ↦ Y - f x θ := by rfl

@[simp, grind =]
theorem explicitConstraint_apply {S X P : Type*} [Sub S] (f : X → P → S) (Y : S) (x : X) (θ : P) :
    explicitConstraint f Y x θ = Y - f x θ := by rfl

@[simp, grind =]
theorem stateJacobian_explicitConstraint {S X P : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (f : X → P → S) (Y : S) (x : X) (θ : P) :
    stateJacobian (explicitConstraint f) Y x θ = ContinuousLinearMap.id ℝ S := by
  rw [stateJacobian_def]; exact ((hasFDerivAt_id Y).sub_const (f x θ)).fderiv

@[simp, grind =]
theorem propagator_explicitConstraint {S X P : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (f : X → P → S) (Y : S) (x : X) (θ : P) :
    propagator (explicitConstraint f) Y x θ = ContinuousLinearMap.id ℝ S := by
  rw [propagator_def, stateJacobian_explicitConstraint, ContinuousLinearMap.inverse_id]

/-- For differentiable `θ' ↦ f x θ'`, `globalNTK` of `explicitConstraint f` equals `J ∘ J*`. -/
theorem globalNTK_explicitConstraint {S X P : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {f : X → P → S} (Y : S) {x : X} {θ : P} (hf : DifferentiableAt ℝ (f x) θ) :
    globalNTK (explicitConstraint f) Y x θ =
      (fderiv ℝ (f x) θ).comp (ContinuousLinearMap.adjoint (fderiv ℝ (f x) θ)) := by
  have hPJ : paramJacobian (explicitConstraint f) Y x θ = -fderiv ℝ (f x) θ := by
    rw [paramJacobian_def]; exact (hf.hasFDerivAt.const_sub Y).fderiv
  rw [globalNTK_def, propagator_explicitConstraint, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, paramKernel_def, hPJ, map_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg]

/-- Orthogonal block decomposition `J ∘ J* = (J ∘ inlL)(J ∘ inlL)* + (J ∘ inrL)(J ∘ inrL)*`
for a continuous linear map out of an $\ell^2$ Hilbert product `WithLp 2 (A × B)`. -/
theorem comp_adjoint_prodL2 {A B S : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (J : WithLp 2 (A × B) →L[ℝ] S) :
    J.comp (ContinuousLinearMap.adjoint J) =
      (J.comp (WithLp.inlL 2 ℝ A B)).comp
          (ContinuousLinearMap.adjoint (J.comp (WithLp.inlL 2 ℝ A B))) +
        (J.comp (WithLp.inrL 2 ℝ A B)).comp
          (ContinuousLinearMap.adjoint (J.comp (WithLp.inrL 2 ℝ A B))) := by
  calc J.comp (ContinuousLinearMap.adjoint J)
      = J.comp ((ContinuousLinearMap.id ℝ (WithLp 2 (A × B))).comp
          (ContinuousLinearMap.adjoint J)) := by rw [ContinuousLinearMap.id_comp]
    _ = J.comp ((WithLp.inlL 2 ℝ A B ∘L WithLp.fstL 2 ℝ A B +
          WithLp.inrL 2 ℝ A B ∘L WithLp.sndL 2 ℝ A B).comp
            (ContinuousLinearMap.adjoint J)) := by rw [← WithLp.inlL_comp_fstL_add_inrL_comp_sndL]
    _ = _ := by
          simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
            ContinuousLinearMap.adjoint_comp, WithLp.adjoint_inlL, WithLp.adjoint_inrL,
            ContinuousLinearMap.comp_assoc]

/-- Isometric coordinate inclusion `x ↦ PiLp.single 2 i x` into `PiLp 2 (fun _ : ι ↦ E)` defined
as the adjoint of `PiLp.proj 2 _ i`. -/
noncomputable def piSingleCLM {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (i : ι) : E →L[ℝ] PiLp 2 (fun _ : ι ↦ E) :=
  ContinuousLinearMap.adjoint (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) i)

theorem piSingleCLM_def {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (i : ι) :
    piSingleCLM (E := E) i =
      ContinuousLinearMap.adjoint (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) i) := by rfl

@[simp, grind =]
theorem piSingleCLM_apply {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (i : ι) (x : E) : piSingleCLM i x = PiLp.single 2 i x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [piSingleCLM_def, ContinuousLinearMap.adjoint_inner_left, PiLp.proj_apply, PiLp.inner_apply,
    Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hj; rw [PiLp.single_eq_of_ne 2 hj, inner_zero_left]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Orthogonal finite-family decomposition `J ∘ J* = ∑ i, (J ∘ piSingleCLM i)(J ∘ piSingleCLM i)*`
for a continuous linear map out of `PiLp 2 (fun _ : ι ↦ E)`. -/
theorem comp_adjoint_piLp {ι E S : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (J : PiLp 2 (fun _ : ι ↦ E) →L[ℝ] S) :
    J.comp (ContinuousLinearMap.adjoint J) =
      ∑ i : ι, (J.comp (piSingleCLM i)).comp
        (ContinuousLinearMap.adjoint (J.comp (piSingleCLM i))) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  have hcoord (i : ι) (w : S) : (ContinuousLinearMap.adjoint J w) i =
      ContinuousLinearMap.adjoint (J.comp (piSingleCLM i)) w := by
    change PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) i (ContinuousLinearMap.adjoint J w) = _
    rw [ContinuousLinearMap.adjoint_comp, piSingleCLM_def, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
    sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right, hcoord i u,
    hcoord i v]

/-- Underlying linear map `Z ↦ Matrix.of fun k j ↦ Z k (f j)` selecting columns along `f`. -/
def colSliceLM {κ α ν : Type*} (f : ν → α) : Matrix κ α ℝ →ₗ[ℝ] Matrix κ ν ℝ where
  toFun Z := Matrix.of fun k j ↦ Z k (f j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem colSliceLM_apply {κ α ν : Type*} (f : ν → α) (Z : Matrix κ α ℝ) :
    colSliceLM f Z = Matrix.of fun k j ↦ Z k (f j) := by rfl

private lemma sum_comp_le_sum {κ α ν : Type*} [Fintype κ] [Fintype α] [Fintype ν] {f : ν → α}
    (hf : Function.Injective f) {g : κ → α → ℝ} (hg : ∀ k a, 0 ≤ g k a) :
    (∑ k : κ, ∑ j : ν, g k (f j)) ≤ ∑ k : κ, ∑ a : α, g k a := by
  classical
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← Finset.sum_image (f := g k) fun _ _ _ _ h ↦ hf h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦ hg k a

private lemma le_one_mul_of_sq_le_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ 1 * y := by rw [one_mul]; exact (sq_le_sq₀ hx hy).mp h

/-- Norm bound `‖colSliceLM f Z‖ ≤ 1 * ‖Z‖` for an injective column map `f`. -/
theorem colSliceLM_norm_le {κ α ν : Type*} [Fintype κ] [Fintype α] [Fintype ν]
    {f : ν → α} (hf : Function.Injective f) (Z : Matrix κ α ℝ) : ‖colSliceLM f Z‖ ≤ 1 * ‖Z‖ := by
  refine le_one_mul_of_sq_le_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, colSliceLM_apply]
  exact sum_comp_le_sum hf fun _ _ ↦ sq_nonneg _

/-- Continuous linear column-selection operator `Z ↦ Matrix.of fun k j ↦ Z k (f j)`. -/
noncomputable def colSliceCLM {κ α ν : Type*} [Fintype κ] [Fintype α] [Fintype ν]
    (f : ν → α) (hf : Function.Injective f) : Matrix κ α ℝ →L[ℝ] Matrix κ ν ℝ :=
  (colSliceLM f).mkContinuous 1 fun Z ↦ by
    have h := colSliceLM_norm_le hf Z
    simpa only [one_mul] using h

/-- Continuous linear map combining two block propagators on `Matrix κ (ν₁ ⊕ ν₂) ℝ`. -/
noncomputable def coprodColsCLM {κ ν₁ ν₂ S : Type*} [Fintype κ] [Fintype ν₁] [Fintype ν₂]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) : Matrix κ (ν₁ ⊕ ν₂) ℝ →L[ℝ] S :=
  P₁.comp (colSliceCLM Sum.inl Sum.inl_injective) + P₂.comp (colSliceCLM Sum.inr Sum.inr_injective)

theorem coprodColsCLM_def {κ ν₁ ν₂ S : Type*} [Fintype κ] [Fintype ν₁] [Fintype ν₂]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) :
    coprodColsCLM P₁ P₂ = P₁.comp (colSliceCLM Sum.inl Sum.inl_injective) +
      P₂.comp (colSliceCLM Sum.inr Sum.inr_injective) := by rfl

@[simp, grind =]
theorem coprodColsCLM_apply {κ ν₁ ν₂ S : Type*} [Fintype κ] [Fintype ν₁] [Fintype ν₂]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (Z : Matrix κ (ν₁ ⊕ ν₂) ℝ) :
    coprodColsCLM P₁ P₂ Z = P₁ Z.toCols₁ + P₂ Z.toCols₂ := by rfl

private lemma adjoint_coprodColsCLM_apply {κ ν₁ ν₂ S : Type*} [Fintype κ] [Fintype ν₁] [Fintype ν₂]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (u : S) :
    ContinuousLinearMap.adjoint (coprodColsCLM P₁ P₂) u =
      Matrix.fromCols (ContinuousLinearMap.adjoint P₁ u) (ContinuousLinearMap.adjoint P₂ u) := by
  refine ext_inner_left ℝ fun Z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, coprodColsCLM_apply, inner_add_left,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
    frobenius_inner_apply, frobenius_inner_apply, frobenius_inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_sum_type]; rfl

/-- Zero-padding a block propagator on the right preserves its Kronecker-core sandwich. -/
theorem coprodColsCLM_zero_right_sandwich {κ μ ν₁ ν₂ S : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν₁] [Fintype ν₂]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (V : Matrix κ μ ℝ) :
    (coprodColsCLM P₁ (0 : Matrix κ ν₂ ℝ →L[ℝ] S)).comp
        ((kroneckerCoreCLM V).comp
          (ContinuousLinearMap.adjoint (coprodColsCLM P₁ (0 : Matrix κ ν₂ ℝ →L[ℝ] S)))) =
      P₁.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P₁)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, adjoint_coprodColsCLM_apply, map_zero,
    kroneckerCoreCLM_apply, coprodColsCLM_apply, zero_apply, add_zero]
  congr 1

/-- Zero-padding a block propagator on the left preserves its Kronecker-core sandwich. -/
theorem coprodColsCLM_zero_left_sandwich {κ μ ν₁ ν₂ S : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν₁] [Fintype ν₂]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S) (V : Matrix κ μ ℝ) :
    (coprodColsCLM (0 : Matrix κ ν₁ ℝ →L[ℝ] S) P₂).comp
        ((kroneckerCoreCLM V).comp
          (ContinuousLinearMap.adjoint (coprodColsCLM (0 : Matrix κ ν₁ ℝ →L[ℝ] S) P₂))) =
      P₂.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P₂)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, adjoint_coprodColsCLM_apply, map_zero,
    kroneckerCoreCLM_apply, coprodColsCLM_apply, zero_apply, zero_add]
  congr 1

/-- Underlying linear map combining a family of block propagators on `Matrix κ (ι × ν) ℝ`. -/
def coprodFamilyLM {κ ι ν S : Type*} [Fintype κ] [Fintype ι] [Fintype ν]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P_fam : ι → (Matrix κ ν ℝ →L[ℝ] S)) : Matrix κ (ι × ν) ℝ →ₗ[ℝ] S where
  toFun Z := ∑ i : ι, P_fam i (colSliceLM (Prod.mk i) Z)
  map_add' _ _ := by simp only [map_add, ← Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [map_smul, Finset.smul_sum, RingHom.id_apply]

private lemma le_sum_mul_of_le {ι : Type*} [Fintype ι] {x z : ℝ} {a b c : ι → ℝ}
    (h1 : x ≤ ∑ i : ι, a i) (h2 : ∀ i, a i ≤ c i * b i) (h3 : ∀ i, 0 ≤ c i)
    (h4 : ∀ i, b i ≤ 1 * z) : x ≤ (∑ i : ι, c i) * z := by
  rw [Finset.sum_mul]
  exact h1.trans <| Finset.sum_le_sum fun i _ ↦
    (h2 i).trans <| by simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_left (h4 i) (h3 i)

/-- Norm bound `‖coprodFamilyLM P_fam Z‖ ≤ (∑ i, ‖P_fam i‖) * ‖Z‖`. -/
theorem coprodFamilyLM_norm_le {κ ι ν S : Type*} [Fintype κ] [Fintype ι] [Fintype ν]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P_fam : ι → (Matrix κ ν ℝ →L[ℝ] S)) (Z : Matrix κ (ι × ν) ℝ) :
    ‖coprodFamilyLM P_fam Z‖ ≤ (∑ i : ι, ‖P_fam i‖) * ‖Z‖ :=
  le_sum_mul_of_le (norm_sum_le _ _) (fun i ↦ ContinuousLinearMap.le_opNorm (P_fam i) _)
    (fun i ↦ norm_nonneg (P_fam i)) (fun i ↦ colSliceLM_norm_le (Prod.mk_right_injective i) Z)

/-- Continuous linear map combining a family of block propagators on `Matrix κ (ι × ν) ℝ`. -/
noncomputable def coprodFamilyCLM {κ ι ν S : Type*} [Fintype κ] [Fintype ι] [Fintype ν]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P_fam : ι → (Matrix κ ν ℝ →L[ℝ] S)) : Matrix κ (ι × ν) ℝ →L[ℝ] S :=
  (coprodFamilyLM P_fam).mkContinuous (∑ i : ι, ‖P_fam i‖) fun Z ↦ coprodFamilyLM_norm_le P_fam Z

theorem coprodFamilyCLM_def {κ ι ν S : Type*} [Fintype κ] [Fintype ι] [Fintype ν]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P_fam : ι → (Matrix κ ν ℝ →L[ℝ] S)) :
    coprodFamilyCLM P_fam =
      (coprodFamilyLM P_fam).mkContinuous (∑ i : ι, ‖P_fam i‖)
        (fun Z ↦ coprodFamilyLM_norm_le P_fam Z) := by rfl

@[simp, grind =]
theorem coprodFamilyCLM_apply {κ ι ν S : Type*} [Fintype κ] [Fintype ι] [Fintype ν]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P_fam : ι → (Matrix κ ν ℝ →L[ℝ] S)) (Z : Matrix κ (ι × ν) ℝ) :
    coprodFamilyCLM P_fam Z = ∑ i : ι, P_fam i (Matrix.of fun k j ↦ Z k (i, j)) := by rfl

private lemma adjoint_coprodFamilyCLM_apply {κ ι ν S : Type*} [Fintype κ] [Fintype ι] [Fintype ν]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P_fam : ι → (Matrix κ ν ℝ →L[ℝ] S)) (u : S) :
    ContinuousLinearMap.adjoint (coprodFamilyCLM P_fam) u =
      concatColsFamily (fun i ↦ ContinuousLinearMap.adjoint (P_fam i) u) := by
  refine ext_inner_left ℝ fun Z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, coprodFamilyCLM_apply, sum_inner]
  have hterm (i : ι) : ⟪P_fam i (Matrix.of fun k j ↦ Z k (i, j)), u⟫ =
      ∑ k : κ, ∑ j : ν, Z k (i, j) * ContinuousLinearMap.adjoint (P_fam i) u k j := by
    rw [← ContinuousLinearMap.adjoint_inner_right, frobenius_inner_apply]; rfl
  simp only [hterm, frobenius_inner_apply, concatColsFamily_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Fintype.sum_prod_type fun p : ι × ν ↦
    Z k p * ContinuousLinearMap.adjoint (P_fam p.1) u k p.2).symm

/-- Any Kronecker-core sandwich `P ∘ K_V ∘ P*` is self-adjoint. -/
theorem isSelfAdjoint_sandwich_kroneckerCore {κ μ ν S : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P_op : Matrix κ ν ℝ →L[ℝ] S) (V : Matrix κ μ ℝ) :
    IsSelfAdjoint (P_op.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_op))) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    adjoint_kroneckerCoreCLM, ContinuousLinearMap.comp_assoc]

/-- Any Kronecker-core sandwich `P ∘ K_V ∘ P*` is positive-semidefinite. -/
theorem isPositive_sandwich_kroneckerCore {κ μ ν S : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P_op : Matrix κ ν ℝ →L[ℝ] S) (V : Matrix κ μ ℝ) :
    (P_op.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_op))).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  exact ⟨isSelfAdjoint_sandwich_kroneckerCore P_op V, fun u ↦ by
    rw [inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint]; exact sq_nonneg _⟩

private lemma le_of_isSelfAdjoint_and_inner_le {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    {Φ Ψ : S →L[ℝ] S} (hΦ : IsSelfAdjoint Φ) (hΨ : IsSelfAdjoint Ψ)
    (h : ∀ u : S, ⟪Φ u, u⟫ ≤ ⟪Ψ u, u⟫) : Φ ≤ Ψ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨hΨ.sub hΦ, fun u ↦ ?_⟩; rw [sub_apply, inner_sub_left, sub_nonneg]; exact h u

/-- Loewner domination of the sum of two Kronecker-core operators by that of `fromCols V₁ V₂`. -/
theorem add_sandwich_kroneckerCore_le_coprodCols {κ μ₁ μ₂ ν₁ ν₂ S : Type*}
    [Fintype κ] [Fintype μ₁] [Fintype μ₂] [Fintype ν₁] [Fintype ν₂]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P₁ : Matrix κ ν₁ ℝ →L[ℝ] S) (P₂ : Matrix κ ν₂ ℝ →L[ℝ] S)
    (V₁ : Matrix κ μ₁ ℝ) (V₂ : Matrix κ μ₂ ℝ) :
    P₁.comp ((kroneckerCoreCLM V₁).comp (ContinuousLinearMap.adjoint P₁)) +
        P₂.comp ((kroneckerCoreCLM V₂).comp (ContinuousLinearMap.adjoint P₂)) ≤
      (coprodColsCLM P₁ P₂).comp ((kroneckerCoreCLM (Matrix.fromCols V₁ V₂)).comp
        (ContinuousLinearMap.adjoint (coprodColsCLM P₁ P₂))) := by
  refine le_of_isSelfAdjoint_and_inner_le
    ((isSelfAdjoint_sandwich_kroneckerCore P₁ V₁).add (isSelfAdjoint_sandwich_kroneckerCore P₂ V₂))
    (isSelfAdjoint_sandwich_kroneckerCore (coprodColsCLM P₁ P₂) (Matrix.fromCols V₁ V₂)) fun u ↦ ?_
  rw [add_apply, inner_add_left, inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint,
    inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint,
    inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint, coreAdjointState_def P₁,
    coreAdjointState_def P₂, coreAdjointState_def (coprodColsCLM P₁ P₂),
    adjoint_coprodColsCLM_apply, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  set A₁₁ := V₁ᵀ * ContinuousLinearMap.adjoint P₁ u
  set A₁₂ := V₁ᵀ * ContinuousLinearMap.adjoint P₂ u
  set A₂₁ := V₂ᵀ * ContinuousLinearMap.adjoint P₁ u
  set A₂₂ := V₂ᵀ * ContinuousLinearMap.adjoint P₂ u
  have hblk : ‖Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂‖ ^ 2 =
      (‖A₁₁‖ ^ 2 + ‖A₂₂‖ ^ 2) + (‖A₁₂‖ ^ 2 + ‖A₂₁‖ ^ 2) := by
    simp only [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Finset.sum_add_distrib]; ring
  rw [hblk]; linarith [sq_nonneg ‖A₁₂‖, sq_nonneg ‖A₂₁‖]

private lemma frobenius_norm_sq_concatColsFamily_mul {κ ι μ ν : Type*}
    [Fintype κ] [Fintype ι] [Fintype μ] [Fintype ν]
    (H : ι → Matrix κ μ ℝ) (G : ι → Matrix κ ν ℝ) :
    ‖(concatColsFamily H)ᵀ * concatColsFamily G‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖(H i)ᵀ * G j‖ ^ 2 := by
  have hentry (i j : ι) (a : μ) (b : ν) :
      ((concatColsFamily H)ᵀ * concatColsFamily G) (i, a) (j, b) = ((H i)ᵀ * G j) a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, concatColsFamily_apply]
  simp only [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type, hentry]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_diag_le_sum_sum {ι : Type*} [Fintype ι] (a : ι → ι → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) : (∑ i : ι, a i i) ≤ ∑ i : ι, ∑ j : ι, a i j :=
  Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun j _ ↦ ha i j) (Finset.mem_univ i)

/-- Loewner domination of a finite sum of Kronecker-core operators by `concatColsFamily H`. -/
theorem sum_sandwich_kroneckerCore_le_coprodFamily {κ ι μ ν S : Type*}
    [Fintype κ] [Fintype ι] [Fintype μ] [Fintype ν]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P_fam : ι → (Matrix κ ν ℝ →L[ℝ] S)) (H : ι → Matrix κ μ ℝ) :
    (∑ i : ι, (P_fam i).comp ((kroneckerCoreCLM (H i)).comp
        (ContinuousLinearMap.adjoint (P_fam i)))) ≤
      (coprodFamilyCLM P_fam).comp ((kroneckerCoreCLM (concatColsFamily H)).comp
        (ContinuousLinearMap.adjoint (coprodFamilyCLM P_fam))) := by
  have hsa : IsSelfAdjoint (∑ i : ι, (P_fam i).comp ((kroneckerCoreCLM (H i)).comp
      (ContinuousLinearMap.adjoint (P_fam i)))) := by
    rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun i _ ↦
      (isSelfAdjoint_sandwich_kroneckerCore (P_fam i) (H i)).star_eq
  refine le_of_isSelfAdjoint_and_inner_le hsa
    (isSelfAdjoint_sandwich_kroneckerCore (coprodFamilyCLM P_fam) (concatColsFamily H)) fun u ↦ ?_
  have hlhs : ⟪(∑ i : ι, (P_fam i).comp ((kroneckerCoreCLM (H i)).comp
        (ContinuousLinearMap.adjoint (P_fam i)))) u, u⟫ =
      ∑ i : ι, ‖(H i)ᵀ * ContinuousLinearMap.adjoint (P_fam i) u‖ ^ 2 := by
    rw [sum_apply, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint (P_fam i) (H i) u,
        coreAdjointState_def (P_fam i) u]
  have hrhs : ⟪((coprodFamilyCLM P_fam).comp ((kroneckerCoreCLM (concatColsFamily H)).comp
        (ContinuousLinearMap.adjoint (coprodFamilyCLM P_fam)))) u, u⟫ =
      ∑ i : ι, ∑ j : ι, ‖(H i)ᵀ * ContinuousLinearMap.adjoint (P_fam j) u‖ ^ 2 := by
    rw [inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint (coprodFamilyCLM P_fam)
        (concatColsFamily H) u, coreAdjointState_def (coprodFamilyCLM P_fam) u,
      adjoint_coprodFamilyCLM_apply, frobenius_norm_sq_concatColsFamily_mul]
  rw [hlhs, hrhs]
  exact sum_diag_le_sum_sum (fun i j ↦ ‖(H i)ᵀ * ContinuousLinearMap.adjoint (P_fam j) u‖ ^ 2)
    fun _ _ ↦ sq_nonneg _

end ExplicitConstraintAndLoewner

end Papers.arxiv_2605_08746
