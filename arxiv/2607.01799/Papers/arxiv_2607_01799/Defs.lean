module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Expander Sparse
   Autoencoders: Parameter-Efficient Dictionaries for Mechanistic Interpretability",
   arXiv:2607.01799 (v1), https://arxiv.org/abs/2607.01799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Core Definitions for Expander Sparse Autoencoders (`arXiv:2607.01799v1`)

Shared definitions and `@[simp]`/`_def`/`_apply`/`_iff` APIs inside `Papers.arxiv_2607_01799`
for bipartite expander masks, Expander SAE decoder parameterizations and column flatness,
Sparse Autoencoders with signed $\mathrm{TopK}_k$ activations, ideal $\ell_0$ sparse decoding,
cumulative coherence, and Orthogonal Matching Pursuit (OMP) traces.

## Main declarations

- **Expander masks**: `Papers.arxiv_2607_01799.IsBinaryMask`,
  `Papers.arxiv_2607_01799.colNeighbors`, `Papers.arxiv_2607_01799.neighborhood`,
  `Papers.arxiv_2607_01799.IsLeftRegularMask`, `Papers.arxiv_2607_01799.IsExpanderMask`.
- **Expander SAE parameterization & flatness**: `Papers.arxiv_2607_01799.colNorms`,
  `Papers.arxiv_2607_01799.expanderDecoder`, `Papers.arxiv_2607_01799.expanderEncoder`,
  `Papers.arxiv_2607_01799.IsExpanderDecoder`, `Papers.arxiv_2607_01799.decoderFlatness`.
- **SAE forward pass, signed $\mathrm{TopK}_k$, and $\ell_0$ decoding**:
  `Papers.arxiv_2607_01799.SparseAutoencoder`, `Papers.arxiv_2607_01799.expanderSAE`,
  `Papers.arxiv_2607_01799.IsTopSignedSupport`, `Papers.arxiv_2607_01799.topKSupport`,
  `Papers.arxiv_2607_01799.topK`, `Papers.arxiv_2607_01799.sparseObjective`,
  `Papers.arxiv_2607_01799.IsSparseDecoderMinimizer`.
- **Cumulative coherence & OMP**: `Papers.arxiv_2607_01799.cumulativeCoherence`,
  `Papers.arxiv_2607_01799.colSpan`, `Papers.arxiv_2607_01799.ompResidual`,
  `Papers.arxiv_2607_01799.IsOMPSelection`, `Papers.arxiv_2607_01799.IsOMPTrace`.

## Source correspondence

Corresponds to definitions in `paper.tex` (`arXiv:2607.01799v1`):
- Section 2: `SparseAutoencoder`, `sparseObjective`,
  `IsSparseDecoderMinimizer`, `IsBinaryMask`, `colNeighbors`, `neighborhood`, `IsLeftRegularMask`,
  `IsExpanderMask`.
- Section 3: `colNorms`,
  `expanderDecoder`, `expanderEncoder`, `expanderSAE`, `IsExpanderDecoder`, `decoderFlatness`,
  `IsTopSignedSupport`, `topK`, `colSpan`, `ompResidual`, `IsOMPSelection`, `IsOMPTrace`.
- Appendix I.4: `cumulativeCoherence`.

## Formalization Notes

None.
-/

public section

namespace Matrix
export PaperLib.Matrix (vecL1Norm vecL1Norm_def vecL1Norm_zero vecL1Norm_nonneg
  vecL1Norm_eq_zero_iff vecL2NormSq vecL2NormSq_def vecL2NormSq_nonneg
  vecL2NormSq_eq_zero_iff vecL2NormSq_zero vecL2NormSq_eq_dotProduct)
end Matrix

namespace Papers.arxiv_2607_01799

open scoped NNReal InnerProductSpace Matrix

/-! ### 1. Bipartite binary masks, neighborhoods, and $(s, \varepsilon, d)$-expanders -/

section BipartiteExpanders

variable {m n : Type*}

/-- A real matrix $M \in \mathbb{R}^{m \times n}$ is a binary mask if every entry satisfies
$M_{i,j} \in \{0, 1\}$. -/
def IsBinaryMask (M : Matrix m n ℝ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- Definitional unfolding of `IsBinaryMask`. -/
lemma isBinaryMask_def (M : Matrix m n ℝ) :
    IsBinaryMask M = ∀ i j, M i j = 0 ∨ M i j = 1 := by rfl

@[simp, grind =] lemma isBinaryMask_iff {M : Matrix m n ℝ} :
    IsBinaryMask M ↔ ∀ i j, M i j = 0 ∨ M i j = 1 := by exact Iff.rfl

/-- Every entry of a binary mask is nonnegative. -/
lemma IsBinaryMask.entry_nonneg {M : Matrix m n ℝ} (hM : IsBinaryMask M) (i : m) (j : n) :
    0 ≤ M i j := by
  rcases hM i j with h0 | h1 <;> linarith

/-- Every entry of a binary mask is at most $1$. -/
lemma IsBinaryMask.entry_le_one {M : Matrix m n ℝ} (hM : IsBinaryMask M) (i : m) (j : n) :
    M i j ≤ 1 := by
  rcases hM i j with h0 | h1 <;> linarith

/-- Entries of a binary mask are idempotent under squaring: $M_{i,j}^2 = M_{i,j}$. -/
lemma IsBinaryMask.sq_eq_self {M : Matrix m n ℝ} (hM : IsBinaryMask M) (i : m) (j : n) :
    (M i j) ^ 2 = M i j := by
  rcases hM i j with h | h <;> simp [h]

/-- Entries of a binary mask are invariant under absolute value: $|M_{i,j}| = M_{i,j}$. -/
lemma IsBinaryMask.abs_eq_self {M : Matrix m n ℝ} (hM : IsBinaryMask M) (i : m) (j : n) :
    |M i j| = M i j := by
  exact abs_of_nonneg (hM.entry_nonneg i j)

/-- For a binary mask, an entry is nonzero iff it equals $1$. -/
lemma IsBinaryMask.ne_zero_iff_eq_one {M : Matrix m n ℝ} (hM : IsBinaryMask M) (i : m) (j : n) :
    M i j ≠ 0 ↔ M i j = 1 := by
  rcases hM i j with h | h <;> simp [h]

variable [Fintype m]

/-- The column neighborhood $\Gamma(\{j\}) = \{i \in m : M_{i,j} = 1\}$ of feature $j \in n$ in the
bipartite graph defined by $M$. -/
noncomputable def colNeighbors (M : Matrix m n ℝ) (j : n) : Finset m := by
  classical exact Finset.univ.filter fun i ↦ M i j = 1

/-- Definitional unfolding of `colNeighbors`. -/
lemma colNeighbors_def (M : Matrix m n ℝ) (j : n) :
    colNeighbors M j = (by classical exact Finset.univ.filter fun i ↦ M i j = 1) := by rfl

@[simp, grind =] lemma mem_colNeighbors_iff {M : Matrix m n ℝ} {j : n} {i : m} :
    i ∈ colNeighbors M j ↔ M i j = 1 := by
  classical simp [colNeighbors]

/-- The bipartite neighborhood $\Gamma(S) = \{i \in m : \exists j \in S,\, M_{i,j} = 1\}$ of a
column subset $S \subseteq n$. -/
noncomputable def neighborhood (M : Matrix m n ℝ) (S : Finset n) : Finset m := by
  classical exact Finset.univ.filter fun i ↦ ∃ j ∈ S, M i j = 1

/-- Definitional unfolding of `neighborhood`. -/
lemma neighborhood_def (M : Matrix m n ℝ) (S : Finset n) :
    neighborhood M S = (by classical exact Finset.univ.filter fun i ↦ ∃ j ∈ S, M i j = 1) := by
  rfl

@[simp, grind =] lemma mem_neighborhood_iff {M : Matrix m n ℝ} {S : Finset n} {i : m} :
    i ∈ neighborhood M S ↔ ∃ j ∈ S, M i j = 1 := by
  classical simp [neighborhood]

@[simp, grind =] lemma neighborhood_empty (M : Matrix m n ℝ) :
    neighborhood M (∅ : Finset n) = ∅ := by
  ext i; simp

/-- The neighborhood of a singleton $\{j\}$ coincides with `colNeighbors M j`. -/
@[simp, grind =] lemma neighborhood_singleton (M : Matrix m n ℝ) (j : n) :
    neighborhood M {j} = colNeighbors M j := by
  ext i; simp

/-- The neighborhood operator preserves binary unions of column subsets. -/
lemma neighborhood_union [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) (S T : Finset n) :
    neighborhood M (S ∪ T) = neighborhood M S ∪ neighborhood M T := by
  ext i
  simp only [mem_neighborhood_iff, Finset.mem_union]
  aesop

/-- The neighborhood of `insert j S` is the union of `colNeighbors M j` and `neighborhood M S`. -/
lemma neighborhood_insert [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) (j : n)
    (S : Finset n) :
    neighborhood M (insert j S) = colNeighbors M j ∪ neighborhood M S := by
  ext i
  simp [or_and_right, exists_or]

/-- Monotonicity of `neighborhood` with respect to subset inclusion. -/
lemma neighborhood_mono (M : Matrix m n ℝ) {S T : Finset n} (hST : S ⊆ T) :
    neighborhood M S ⊆ neighborhood M T := by
  intro i hi
  rcases mem_neighborhood_iff.mp hi with ⟨j, hjS, hM⟩
  exact mem_neighborhood_iff.mpr ⟨j, hST hjS, hM⟩

/-- The neighborhood of $S$ is the indexed union of `colNeighbors M j` over $j \in S$. -/
lemma neighborhood_eq_biUnion_colNeighbors [DecidableEq m] (M : Matrix m n ℝ) (S : Finset n) :
    neighborhood M S = S.biUnion (colNeighbors M) := by
  ext i; simp

/-- A binary mask $M \in \{0, 1\}^{m \times n}$ is left $d$-regular if every column $j \in n$ has
exactly $d$ unit entries ($|\Gamma(\{j\})| = d$). -/
def IsLeftRegularMask (d : ℕ) (M : Matrix m n ℝ) : Prop :=
  IsBinaryMask M ∧ ∀ j : n, (colNeighbors M j).card = d

/-- Definitional unfolding of `IsLeftRegularMask`. -/
lemma isLeftRegularMask_def (d : ℕ) (M : Matrix m n ℝ) :
    IsLeftRegularMask d M = (IsBinaryMask M ∧ ∀ j : n, (colNeighbors M j).card = d) := by rfl

@[simp, grind =] lemma isLeftRegularMask_iff {d : ℕ} {M : Matrix m n ℝ} :
    IsLeftRegularMask d M ↔ IsBinaryMask M ∧ ∀ j : n, (colNeighbors M j).card = d := by
  exact Iff.rfl

/-- Every left $d$-regular mask is a binary mask. -/
lemma IsLeftRegularMask.isBinaryMask {d : ℕ} {M : Matrix m n ℝ} (hM : IsLeftRegularMask d M) :
    IsBinaryMask M := by
  exact hM.1

/-- Every column of a left $d$-regular mask has exactly $d$ neighbors. -/
lemma IsLeftRegularMask.card_colNeighbors {d : ℕ} {M : Matrix m n ℝ} (hM : IsLeftRegularMask d M)
    (j : n) : (colNeighbors M j).card = d := by
  exact hM.2 j

/-- Outside `colNeighbors M j`, every entry in column $j$ of a left $d$-regular mask is zero. -/
lemma IsLeftRegularMask.entry_eq_zero_of_notMem_colNeighbors {d : ℕ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) {i : m} {j : n} (hi : i ∉ colNeighbors M j) :
    M i j = 0 := by
  rcases hM.isBinaryMask i j with h0 | h1
  · exact h0
  · exact (hi (mem_colNeighbors_iff.mpr h1)).elim

/-- The sum of entries in each column of a left $d$-regular mask equals $d$. -/
lemma IsLeftRegularMask.sum_col_eq_degree {d : ℕ} {M : Matrix m n ℝ} (hM : IsLeftRegularMask d M)
    (j : n) : ∑ i : m, M i j = (d : ℝ) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (colNeighbors M j))
    (fun i _ hi ↦ hM.entry_eq_zero_of_notMem_colNeighbors hi)]
  calc ∑ i ∈ colNeighbors M j, M i j
    _ = ∑ _i ∈ colNeighbors M j, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ mem_colNeighbors_iff.mp hi
    _ = (d : ℝ) := by simp [hM.card_colNeighbors j]

/-- Each column of a left $d$-regular mask has $\ell_1$ norm equal to $d$. -/
lemma IsLeftRegularMask.vecL1Norm_col {d : ℕ} {M : Matrix m n ℝ} (hM : IsLeftRegularMask d M)
    (j : n) : Matrix.vecL1Norm (M.col j) = (d : ℝ) := by
  rw [Matrix.vecL1Norm_def]
  calc ∑ i : m, |M.col j i|
    _ = ∑ i : m, M i j := Finset.sum_congr rfl fun i _ ↦ hM.isBinaryMask.abs_eq_self i j
    _ = (d : ℝ) := hM.sum_col_eq_degree j

/-- Each column of a left $d$-regular mask has squared Euclidean norm equal to $d$. -/
lemma IsLeftRegularMask.vecL2NormSq_col {d : ℕ} {M : Matrix m n ℝ} (hM : IsLeftRegularMask d M)
    (j : n) : Matrix.vecL2NormSq (M.col j) = (d : ℝ) := by
  rw [Matrix.vecL2NormSq_def]
  calc ∑ i : m, (M.col j i) ^ 2
    _ = ∑ i : m, M i j := Finset.sum_congr rfl fun i _ ↦ hM.isBinaryMask.sq_eq_self i j
    _ = (d : ℝ) := hM.sum_col_eq_degree j

/-- A binary mask $M \in \{0, 1\}^{m \times n}$ is an $(s, \varepsilon, d)$-expander if it is left
$d$-regular and every column subset $S \subseteq n$ of cardinality at most $s$ satisfies
$|\Gamma(S)| \ge (1 - \varepsilon) d |S|$. -/
def IsExpanderMask (s : ℕ) (ε : ℝ) (d : ℕ) (M : Matrix m n ℝ) : Prop :=
  IsLeftRegularMask d M ∧
    ∀ S : Finset n, S.card ≤ s → (1 - ε) * (d : ℝ) * (S.card : ℝ) ≤ ((neighborhood M S).card : ℝ)

/-- Definitional unfolding of `IsExpanderMask`. -/
lemma isExpanderMask_def (s : ℕ) (ε : ℝ) (d : ℕ) (M : Matrix m n ℝ) :
    IsExpanderMask s ε d M =
      (IsLeftRegularMask d M ∧
        ∀ S : Finset n, S.card ≤ s →
          (1 - ε) * (d : ℝ) * (S.card : ℝ) ≤ ((neighborhood M S).card : ℝ)) := by rfl

@[simp, grind =] lemma isExpanderMask_iff {s : ℕ} {ε : ℝ} {d : ℕ} {M : Matrix m n ℝ} :
    IsExpanderMask s ε d M ↔
      IsLeftRegularMask d M ∧
        ∀ S : Finset n, S.card ≤ s →
          (1 - ε) * (d : ℝ) * (S.card : ℝ) ≤ ((neighborhood M S).card : ℝ) := by exact Iff.rfl

/-- Every $(s, \varepsilon, d)$-expander mask is left $d$-regular. -/
lemma IsExpanderMask.isLeftRegularMask {s : ℕ} {ε : ℝ} {d : ℕ} {M : Matrix m n ℝ}
    (hM : IsExpanderMask s ε d M) : IsLeftRegularMask d M := by
  exact hM.1

/-- Neighborhood expansion inequality $|\Gamma(S)| \ge (1 - \varepsilon) d |S|$ for any column
subset $S$ with $|S| \le s$. -/
lemma IsExpanderMask.expansion_bound {s : ℕ} {ε : ℝ} {d : ℕ} {M : Matrix m n ℝ}
    (hM : IsExpanderMask s ε d M) {S : Finset n} (hS : S.card ≤ s) :
    (1 - ε) * (d : ℝ) * (S.card : ℝ) ≤ ((neighborhood M S).card : ℝ) := by
  exact hM.2 S hS

/-- Monotonicity of `IsExpanderMask` when decreasing the sparsity order $s$ or increasing the
expansion deficit $\varepsilon$. -/
lemma IsExpanderMask.mono {s₁ s₂ : ℕ} {ε₁ ε₂ : ℝ} {d : ℕ} {M : Matrix m n ℝ}
    (hs : s₁ ≤ s₂) (hε : ε₁ ≤ ε₂) (hM : IsExpanderMask s₂ ε₁ d M) :
    IsExpanderMask s₁ ε₂ d M := by
  refine ⟨hM.isLeftRegularMask, fun S hS ↦ ?_⟩
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hSc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
  have hle : (1 - ε₂) * (d : ℝ) * (S.card : ℝ) ≤ (1 - ε₁) * (d : ℝ) * (S.card : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd) hSc
  exact hle.trans (hM.expansion_bound (hS.trans hs))

end BipartiteExpanders

/-! ### 2. Expander SAE decoder parameterization, column flatness, and SAE architecture -/

section ExpanderDecoderAndSAE

variable {m n : Type*}

/-- Column $\ell_2$ norms $\nu_j = \|(V \odot M)_j\|_2$ of the masked weight matrix $V \odot M$. -/
noncomputable def colNorms [Fintype m] (V M : Matrix m n ℝ) (j : n) : ℝ :=
  Matrix.vecL2Norm ((Matrix.hadamard V M).col j)

/-- Definitional unfolding of `colNorms`. -/
lemma colNorms_def [Fintype m] (V M : Matrix m n ℝ) :
    colNorms V M = fun j ↦ Matrix.vecL2Norm ((Matrix.hadamard V M).col j) := by rfl

@[simp, grind =] lemma colNorms_apply [Fintype m] (V M : Matrix m n ℝ) (j : n) :
    colNorms V M j = Matrix.vecL2Norm ((Matrix.hadamard V M).col j) := by rfl

/-- Expander SAE decoder parameterization $W_{\mathrm{dec}} = (V \odot M)\,\mathrm{diag}(\nu)^{-1}$
with unit-normalized masked columns. -/
noncomputable def expanderDecoder [Fintype m] [Fintype n] [DecidableEq n] (V M : Matrix m n ℝ) :
    Matrix m n ℝ :=
  Matrix.hadamard V M * Matrix.diagonal fun j ↦ (colNorms V M j)⁻¹

/-- Definitional unfolding of `expanderDecoder`. -/
lemma expanderDecoder_def [Fintype m] [Fintype n] [DecidableEq n] (V M : Matrix m n ℝ) :
    expanderDecoder V M =
      Matrix.hadamard V M * Matrix.diagonal fun j ↦ (colNorms V M j)⁻¹ := by rfl

@[simp, grind =] lemma expanderDecoder_apply [Fintype m] [Fintype n] [DecidableEq n]
    (V M : Matrix m n ℝ) (i : m) (j : n) :
    expanderDecoder V M i j =
      V i j * M i j * (Matrix.vecL2Norm ((Matrix.hadamard V M).col j))⁻¹ := by
  simp [expanderDecoder]

/-- Expander SAE tied encoder $W_{\mathrm{enc}} = W_{\mathrm{dec}}^\top$. -/
noncomputable def expanderEncoder [Fintype m] [Fintype n] [DecidableEq n] (V M : Matrix m n ℝ) :
    Matrix n m ℝ :=
  (expanderDecoder V M)ᵀ

/-- Definitional unfolding of `expanderEncoder`. -/
lemma expanderEncoder_def [Fintype m] [Fintype n] [DecidableEq n] (V M : Matrix m n ℝ) :
    expanderEncoder V M = (expanderDecoder V M)ᵀ := by rfl

@[simp, grind =] lemma expanderEncoder_apply [Fintype m] [Fintype n] [DecidableEq n]
    (V M : Matrix m n ℝ) (j : n) (i : m) :
    expanderEncoder V M j i =
      V i j * M i j * (Matrix.vecL2Norm ((Matrix.hadamard V M).col j))⁻¹ := by
  simp [expanderEncoder]

/-- Predicate characterizing an Expander SAE decoder $W \in \mathbb{R}^{m \times n}$ supported on a
left $d$-regular binary mask $M$: $M$ is left $d$-regular, every column of $W$ has unit Euclidean
norm $\|w_j\|_2 = 1$, and $W_{i,j} = 0$ whenever $M_{i,j} = 0$. -/
def IsExpanderDecoder [Fintype m] (d : ℕ) (M W : Matrix m n ℝ) : Prop :=
  IsLeftRegularMask d M ∧ (∀ j : n, Matrix.vecL2Norm (W.col j) = 1) ∧ ∀ i j, M i j = 0 → W i j = 0

/-- Definitional unfolding of `IsExpanderDecoder`. -/
lemma isExpanderDecoder_def [Fintype m] (d : ℕ) (M W : Matrix m n ℝ) :
    IsExpanderDecoder d M W =
      (IsLeftRegularMask d M ∧
        (∀ j : n, Matrix.vecL2Norm (W.col j) = 1) ∧
        ∀ i j, M i j = 0 → W i j = 0) := by rfl

@[simp, grind =] lemma isExpanderDecoder_iff [Fintype m] {d : ℕ} {M W : Matrix m n ℝ} :
    IsExpanderDecoder d M W ↔
      IsLeftRegularMask d M ∧
        (∀ j : n, Matrix.vecL2Norm (W.col j) = 1) ∧
        ∀ i j, M i j = 0 → W i j = 0 := by exact Iff.rfl

/-- The underlying mask of an Expander SAE decoder is left $d$-regular. -/
lemma IsExpanderDecoder.isLeftRegularMask [Fintype m] {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) : IsLeftRegularMask d M := by
  exact hW.1

/-- Every column of an Expander SAE decoder has unit $\ell_2$ norm. -/
lemma IsExpanderDecoder.vecL2Norm_col [Fintype m] {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (j : n) : Matrix.vecL2Norm (W.col j) = 1 := by
  exact hW.2.1 j

/-- Every column of an Expander SAE decoder has unit squared $\ell_2$ norm. -/
lemma IsExpanderDecoder.vecL2NormSq_col [Fintype m] {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (j : n) : Matrix.vecL2NormSq (W.col j) = 1 := by
  rw [← Matrix.sq_vecL2Norm, hW.vecL2Norm_col j, one_pow]

/-- Entries of an Expander SAE decoder vanish wherever the binary mask vanishes. -/
lemma IsExpanderDecoder.zero_of_mask_zero [Fintype m] {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) {i : m} {j : n} (hM : M i j = 0) : W i j = 0 := by
  exact hW.2.2 i j hM

/-- Entries of an Expander SAE decoder vanish outside `colNeighbors M j`. -/
lemma IsExpanderDecoder.zero_of_notMem_colNeighbors [Fintype m] {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) {i : m} {j : n} (hi : i ∉ colNeighbors M j) : W i j = 0 := by
  exact hW.zero_of_mask_zero (hW.isLeftRegularMask.entry_eq_zero_of_notMem_colNeighbors hi)

/-- The decoder column-flatness factor
$\beta(W) = \sqrt{d}\,\max_{(i,j) : M_{i,j} = 1} |W_{i,j}|$. -/
noncomputable def decoderFlatness [Fintype m] [Fintype n] (d : ℕ) (M W : Matrix m n ℝ) : ℝ := by
  classical exact Real.sqrt (d : ℝ) *
    (((Finset.univ.filter fun p : m × n ↦ M p.1 p.2 = 1).sup
      fun p ↦ (⟨|W p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `decoderFlatness`. -/
lemma decoderFlatness_def [Fintype m] [Fintype n] (d : ℕ) (M W : Matrix m n ℝ) :
    decoderFlatness d M W =
      (by classical exact Real.sqrt (d : ℝ) *
        (((Finset.univ.filter fun p : m × n ↦ M p.1 p.2 = 1).sup
          fun p ↦ (⟨|W p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ)) := by rfl

/-- The decoder flatness factor $\beta(W)$ is always nonnegative. -/
lemma decoderFlatness_nonneg [Fintype m] [Fintype n] (d : ℕ) (M W : Matrix m n ℝ) :
    0 ≤ decoderFlatness d M W := by
  rw [decoderFlatness_def]
  exact mul_nonneg (Real.sqrt_nonneg _) (NNReal.coe_nonneg _)

/-- A Sparse Autoencoder (SAE) with activation dimension indexed by `m` and dictionary feature
dimension indexed by `n`, consisting of encoder and decoder weight matrices
`(W_enc, W_dec) ∈ ℝ^{n × m} × ℝ^{m × n}` and biases `(b_enc, b_dec) ∈ ℝ^n × ℝ^m`. -/
@[ext]
structure SparseAutoencoder (m n : Type*) where
  /-- Encoder weight matrix `W_enc ∈ ℝ^{n × m}` mapping centered activations to pre-activations. -/
  encWeight : Matrix n m ℝ
  /-- Decoder dictionary matrix `W_dec ∈ ℝ^{m × n}` mapping sparse feature codes to activations. -/
  decWeight : Matrix m n ℝ
  /-- Encoder bias vector `b_enc ∈ ℝ^n`. -/
  encBias : n → ℝ
  /-- Decoder centering bias vector `b_dec ∈ ℝ^m`. -/
  decBias : m → ℝ

namespace SparseAutoencoder

/-- Pre-activation vector `W_enc (h - b_dec) + b_enc ∈ ℝ^n` of a sparse autoencoder at an input
activation `h ∈ ℝ^m`. -/
def preActivation [Fintype m] (sae : SparseAutoencoder m n) (h : m → ℝ) : n → ℝ :=
  sae.encWeight *ᵥ (h - sae.decBias) + sae.encBias

/-- Definitional expansion of `SparseAutoencoder.preActivation`. -/
theorem preActivation_def [Fintype m] (sae : SparseAutoencoder m n) (h : m → ℝ) :
    sae.preActivation h = sae.encWeight *ᵥ (h - sae.decBias) + sae.encBias := by rfl

@[simp, grind =]
theorem preActivation_apply [Fintype m] (sae : SparseAutoencoder m n) (h : m → ℝ) (j : n) :
    sae.preActivation h j = (sae.encWeight *ᵥ (h - sae.decBias)) j + sae.encBias j := by rfl

/-- Encoded feature-activation vector `x = σ(W_enc (h - b_dec) + b_enc) ∈ ℝ^n` under a
sparsifying nonlinearity `σ : ℝ^n → ℝ^n`. -/
def encode [Fintype m] (sae : SparseAutoencoder m n) (σ : (n → ℝ) → (n → ℝ)) (h : m → ℝ) :
    n → ℝ :=
  σ (sae.preActivation h)

/-- Definitional expansion of `SparseAutoencoder.encode`. -/
theorem encode_def [Fintype m] (sae : SparseAutoencoder m n) (σ : (n → ℝ) → (n → ℝ))
    (h : m → ℝ) : sae.encode σ h = σ (sae.preActivation h) := by rfl

@[simp, grind =]
theorem encode_apply [Fintype m] (sae : SparseAutoencoder m n) (σ : (n → ℝ) → (n → ℝ))
    (h : m → ℝ) (j : n) : sae.encode σ h j = σ (sae.preActivation h) j := by rfl

/-- Decoded activation vector `h_hat = W_dec x + b_dec ∈ ℝ^m` associated with a latent feature code
`x ∈ ℝ^n`. -/
def decode [Fintype n] (sae : SparseAutoencoder m n) (x : n → ℝ) : m → ℝ :=
  sae.decWeight *ᵥ x + sae.decBias

/-- Definitional expansion of `SparseAutoencoder.decode`. -/
theorem decode_def [Fintype n] (sae : SparseAutoencoder m n) (x : n → ℝ) :
    sae.decode x = sae.decWeight *ᵥ x + sae.decBias := by rfl

@[simp, grind =]
theorem decode_apply [Fintype n] (sae : SparseAutoencoder m n) (x : n → ℝ) (i : m) :
    sae.decode x i = (sae.decWeight *ᵥ x) i + sae.decBias i := by rfl

/-- Full sparse-autoencoder reconstruction `h_hat = W_dec σ(W_enc (h - b_dec) + b_enc) + b_dec`. -/
def reconstruct [Fintype m] [Fintype n] (sae : SparseAutoencoder m n)
    (σ : (n → ℝ) → (n → ℝ)) (h : m → ℝ) : m → ℝ :=
  sae.decode (sae.encode σ h)

/-- Definitional expansion of `SparseAutoencoder.reconstruct`. -/
theorem reconstruct_def [Fintype m] [Fintype n] (sae : SparseAutoencoder m n)
    (σ : (n → ℝ) → (n → ℝ)) (h : m → ℝ) :
    sae.reconstruct σ h = sae.decode (sae.encode σ h) := by rfl

@[simp, grind =]
theorem reconstruct_apply [Fintype m] [Fintype n] (sae : SparseAutoencoder m n)
    (σ : (n → ℝ) → (n → ℝ)) (h : m → ℝ) (i : m) :
    sae.reconstruct σ h i = (sae.decWeight *ᵥ sae.encode σ h) i + sae.decBias i := by rfl

end SparseAutoencoder

/-- Tied-weight Expander SAE built from learnable parameters `V`, binary mask `M`, and biases
`(b_enc, b_dec)`, setting `decWeight = expanderDecoder V M` and `encWeight = expanderEncoder V M`.
-/
noncomputable def expanderSAE [Fintype m] [Fintype n] [DecidableEq n]
    (V M : Matrix m n ℝ) (b_enc : n → ℝ) (b_dec : m → ℝ) : SparseAutoencoder m n where
  encWeight := expanderEncoder V M
  decWeight := expanderDecoder V M
  encBias := b_enc
  decBias := b_dec

@[simp, grind =] theorem expanderSAE_encWeight [Fintype m] [Fintype n] [DecidableEq n]
    (V M : Matrix m n ℝ) (b_enc : n → ℝ) (b_dec : m → ℝ) :
    (expanderSAE V M b_enc b_dec).encWeight = expanderEncoder V M := by rfl

@[simp, grind =] theorem expanderSAE_decWeight [Fintype m] [Fintype n] [DecidableEq n]
    (V M : Matrix m n ℝ) (b_enc : n → ℝ) (b_dec : m → ℝ) :
    (expanderSAE V M b_enc b_dec).decWeight = expanderDecoder V M := by rfl

@[simp, grind =] theorem expanderSAE_encBias [Fintype m] [Fintype n] [DecidableEq n]
    (V M : Matrix m n ℝ) (b_enc : n → ℝ) (b_dec : m → ℝ) :
    (expanderSAE V M b_enc b_dec).encBias = b_enc := by rfl

@[simp, grind =] theorem expanderSAE_decBias [Fintype m] [Fintype n] [DecidableEq n]
    (V M : Matrix m n ℝ) (b_enc : n → ℝ) (b_dec : m → ℝ) :
    (expanderSAE V M b_enc b_dec).decBias = b_dec := by rfl

/-- The Expander SAE has tied encoder and decoder weights: `W_enc = W_decᵀ`. -/
theorem expanderSAE_tied [Fintype m] [Fintype n] [DecidableEq n]
    (V M : Matrix m n ℝ) (b_enc : n → ℝ) (b_dec : m → ℝ) :
    (expanderSAE V M b_enc b_dec).encWeight = (expanderSAE V M b_enc b_dec).decWeightᵀ := by
  rfl

end ExpanderDecoderAndSAE

/-! ### 3. Signed $\mathrm{TopK}_k$, ideal $\ell_0$ decoding, cumulative coherence, and OMP -/

section SparseDecodingAndOMP

/-- Predicate asserting that `S ⊆ n` has cardinality `min k |n|` and selects the entries of
`z ∈ ℝ^n` with the largest signed values (`z j' ≤ z j` for all `j ∈ S` and `j' ∉ S`). -/
def IsTopSignedSupport {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) (S : Finset n) : Prop :=
  S.card = min k (Fintype.card n) ∧ ∀ j ∈ S, ∀ j' ∉ S, z j' ≤ z j

/-- Definitional expansion of `IsTopSignedSupport`. -/
theorem isTopSignedSupport_def {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) (S : Finset n) :
    IsTopSignedSupport k z S =
      (S.card = min k (Fintype.card n) ∧ ∀ j ∈ S, ∀ j' ∉ S, z j' ≤ z j) := by rfl

@[simp, grind =]
theorem isTopSignedSupport_iff {n : Type*} [Fintype n] {k : ℕ} {z : n → ℝ} {S : Finset n} :
    IsTopSignedSupport k z S ↔
      S.card = min k (Fintype.card n) ∧ ∀ j ∈ S, ∀ j' ∉ S, z j' ≤ z j := by exact Iff.rfl

/-- Every finite-dimensional vector `z ∈ ℝ^n` admits a top-`min k |n|` signed support. -/
theorem exists_isTopSignedSupport {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) :
    ∃ S : Finset n, IsTopSignedSupport k z S := by
  classical
  let r := min k (Fintype.card n)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image (Finset.univ.powersetCard r)
    (fun T ↦ ∑ j ∈ T, z j)
    (Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; exact min_le_right _ _))
  have hcard : S.card = r := (Finset.mem_powersetCard.mp hS_mem).2
  refine ⟨S, hcard, fun j hj j' hj' ↦ ?_⟩
  have hj'_not : j' ∉ S.erase j := fun hm ↦ hj' (Finset.mem_of_mem_erase hm)
  have hmem : insert j' (S.erase j) ∈ Finset.univ.powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hj'_not, Finset.card_erase_of_mem hj,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hj⟩), hcard]
  have hle := hS_max (insert j' (S.erase j)) hmem
  rw [Finset.sum_insert hj'_not, ← Finset.add_sum_erase S z hj] at hle
  linarith

/-- Chosen top-`k` signed support for `z ∈ ℝ^n`. -/
noncomputable def topKSupport {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) : Finset n :=
  (exists_isTopSignedSupport k z).choose

/-- Definitional unfolding of `topKSupport`. -/
theorem topKSupport_def {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) :
    topKSupport k z = (exists_isTopSignedSupport k z).choose := by rfl

/-- The chosen `topKSupport k z` satisfies `IsTopSignedSupport k z`. -/
theorem isTopSignedSupport_topKSupport {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) :
    IsTopSignedSupport k z (topKSupport k z) := by
  exact (exists_isTopSignedSupport k z).choose_spec

/-- Signed $\mathrm{TopK}_k$ operator retaining the `min k |n|` entries of `z ∈ ℝ^n` with the
largest signed values and zeroing all remaining entries. -/
noncomputable def topK {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) : n → ℝ := by
  classical exact Matrix.vecRestrict (topKSupport k z) z

/-- Definitional expansion of `topK`. -/
theorem topK_def {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) :
    topK k z = (by classical exact Matrix.vecRestrict (topKSupport k z) z) := by rfl

@[simp, grind =]
theorem topK_apply {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) (j : n) :
    topK k z j = by classical exact if j ∈ topKSupport k z then z j else 0 := by
  classical simp [topK_def, Matrix.vecRestrict_apply]

/-- Squared Euclidean reconstruction objective `‖(h - b_dec) - W_dec x‖_2^2` of the sparse decoding
problem for dictionary `W_dec`, decoder bias `b_dec`, and activation `h`. -/
noncomputable def sparseObjective {m n : Type*} [Fintype m] [Fintype n]
    (W_dec : Matrix m n ℝ) (b_dec h : m → ℝ) (x : n → ℝ) : ℝ :=
  Matrix.vecL2NormSq ((h - b_dec) - W_dec *ᵥ x)

/-- Definitional expansion of `sparseObjective`. -/
theorem sparseObjective_def {m n : Type*} [Fintype m] [Fintype n]
    (W_dec : Matrix m n ℝ) (b_dec h : m → ℝ) (x : n → ℝ) :
    sparseObjective W_dec b_dec h x = Matrix.vecL2NormSq ((h - b_dec) - W_dec *ᵥ x) := by rfl

/-- Predicate asserting that `x ∈ ℝ^n` is a global minimizer of the $\ell_0$-constrained sparse
decoding problem $\min_{\|z\|_0 \le k} \|(h - b_{\mathrm{dec}}) - W_{\mathrm{dec}} z\|_2^2$. -/
def IsSparseDecoderMinimizer {m n : Type*} [Fintype m] [Fintype n]
    (W_dec : Matrix m n ℝ) (b_dec h : m → ℝ) (k : ℕ) (x : n → ℝ) : Prop :=
  Matrix.IsSparseVec k x ∧
    ∀ z : n → ℝ, Matrix.IsSparseVec k z →
      sparseObjective W_dec b_dec h x ≤ sparseObjective W_dec b_dec h z

/-- Definitional expansion of `IsSparseDecoderMinimizer`. -/
theorem isSparseDecoderMinimizer_def {m n : Type*} [Fintype m] [Fintype n]
    (W_dec : Matrix m n ℝ) (b_dec h : m → ℝ) (k : ℕ) (x : n → ℝ) :
    IsSparseDecoderMinimizer W_dec b_dec h k x =
      (Matrix.IsSparseVec k x ∧
        ∀ z : n → ℝ, Matrix.IsSparseVec k z →
          sparseObjective W_dec b_dec h x ≤ sparseObjective W_dec b_dec h z) := by rfl

@[simp, grind =]
theorem isSparseDecoderMinimizer_iff {m n : Type*} [Fintype m] [Fintype n]
    {W_dec : Matrix m n ℝ} {b_dec h : m → ℝ} {k : ℕ} {x : n → ℝ} :
    IsSparseDecoderMinimizer W_dec b_dec h k x ↔
      Matrix.IsSparseVec k x ∧
        ∀ z : n → ℝ, Matrix.IsSparseVec k z →
          sparseObjective W_dec b_dec h x ≤ sparseObjective W_dec b_dec h z := by exact Iff.rfl

/-- Cumulative coherence (Babel function) $\mu_1(s; W)$ of order $s$ for a dictionary matrix
$W \in \mathbb{R}^{m \times n}$, defined as the maximum of
$\sum_{\ell \in T} |\langle w_j, w_\ell \rangle|$ over columns $j \in n$ and subsets
$T \subseteq n \setminus \{j\}$ of cardinality at most $s$. -/
noncomputable def cumulativeCoherence {m n : Type*} [Fintype m] [Fintype n]
    (s : ℕ) (W : Matrix m n ℝ) : ℝ := by
  classical exact
    (((Finset.univ.biUnion fun j : n ↦
      ((Finset.univ.erase j).powerset.filter fun T ↦ T.card ≤ s).image fun T ↦
        (⟨∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)|,
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩ : NNReal)).sup id : NNReal) : ℝ)

/-- Definitional expansion of `cumulativeCoherence`. -/
theorem cumulativeCoherence_def {m n : Type*} [Fintype m] [Fintype n]
    (s : ℕ) (W : Matrix m n ℝ) :
    cumulativeCoherence s W =
      (by classical exact
        (((Finset.univ.biUnion fun j : n ↦
          ((Finset.univ.erase j).powerset.filter fun T ↦ T.card ≤ s).image fun T ↦
            (⟨∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)|,
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩ : NNReal)).sup id : NNReal) : ℝ)) := by
  rfl

/-- Euclidean subspace of `EuclideanSpace ℝ m` spanned by the dictionary columns `{w_j : j ∈ S}`
for an active support `S : Finset n`. -/
noncomputable def colSpan {m n : Type*} (W : Matrix m n ℝ) (S : Finset n) :
    Submodule ℝ (EuclideanSpace ℝ m) :=
  Submodule.span ℝ ((fun j ↦ (WithLp.toLp 2 (W.col j) : EuclideanSpace ℝ m)) '' (S : Set n))

/-- Definitional expansion of `colSpan`. -/
theorem colSpan_def {m n : Type*} (W : Matrix m n ℝ) (S : Finset n) :
    colSpan W S = Submodule.span ℝ
      ((fun j ↦ (WithLp.toLp 2 (W.col j) : EuclideanSpace ℝ m)) '' (S : Set n)) := by rfl

/-- Orthogonal Matching Pursuit (OMP) residual `r = (y - b) - P_{colSpan(W, S)}(y - b)` obtained
by orthogonally projecting the centered measurement `y - b` onto `colSpan W S`. -/
noncomputable def ompResidual {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (y b : m → ℝ)
    (S : Finset n) : m → ℝ :=
  WithLp.ofLp ((WithLp.toLp 2 (y - b) : EuclideanSpace ℝ m) -
    (colSpan W S).starProjection (WithLp.toLp 2 (y - b)))

/-- Definitional expansion of `ompResidual`. -/
theorem ompResidual_def {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (y b : m → ℝ)
    (S : Finset n) :
    ompResidual W y b S =
      WithLp.ofLp ((WithLp.toLp 2 (y - b) : EuclideanSpace ℝ m) -
        (colSpan W S).starProjection (WithLp.toLp 2 (y - b))) := by rfl

/-- Greedy OMP column-selection rule: `j_star ∉ S` maximizes the absolute correlation
`|⟨w_j, r⟩|` over all unselected columns `j ∉ S`. -/
def IsOMPSelection {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (r : m → ℝ) (S : Finset n)
    (j_star : n) : Prop :=
  j_star ∉ S ∧ ∀ j ∉ S, |dotProduct (W.col j) r| ≤ |dotProduct (W.col j_star) r|

/-- Definitional expansion of `IsOMPSelection`. -/
theorem isOMPSelection_def {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (r : m → ℝ)
    (S : Finset n) (j_star : n) :
    IsOMPSelection W r S j_star =
      (j_star ∉ S ∧ ∀ j ∉ S, |dotProduct (W.col j) r| ≤ |dotProduct (W.col j_star) r|) := by rfl

@[simp, grind =]
theorem isOMPSelection_iff {m n : Type*} [Fintype m] {W : Matrix m n ℝ} {r : m → ℝ}
    {S : Finset n} {j_star : n} :
    IsOMPSelection W r S j_star ↔
      j_star ∉ S ∧ ∀ j ∉ S, |dotProduct (W.col j) r| ≤ |dotProduct (W.col j_star) r| := by
  exact Iff.rfl

/-- Execution trace of $t$ iterations of Orthogonal Matching Pursuit: starting from
$S_0 = \emptyset$, at each step $q < t$ the algorithm picks a column $j^*$ satisfying
`IsOMPSelection` against `ompResidual W y b (S q)` and updates $S_{q+1} = S_q \cup \{j^*\}$. -/
def IsOMPTrace {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (y b : m → ℝ) (t : ℕ)
    (S : ℕ → Finset n) : Prop :=
  S 0 = ∅ ∧
    ∀ q < t, ∃ j_star : n,
      IsOMPSelection W (ompResidual W y b (S q)) (S q) j_star ∧
        S (q + 1) = by classical exact insert j_star (S q)

/-- Definitional expansion of `IsOMPTrace`. -/
theorem isOMPTrace_def {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (y b : m → ℝ) (t : ℕ)
    (S : ℕ → Finset n) :
    IsOMPTrace W y b t S =
      (S 0 = ∅ ∧
        ∀ q < t, ∃ j_star : n,
          IsOMPSelection W (ompResidual W y b (S q)) (S q) j_star ∧
            S (q + 1) = by classical exact insert j_star (S q)) := by rfl

@[simp, grind =]
theorem isOMPTrace_iff {m n : Type*} [Fintype m] {W : Matrix m n ℝ} {y b : m → ℝ} {t : ℕ}
    {S : ℕ → Finset n} :
    IsOMPTrace W y b t S ↔
      S 0 = ∅ ∧
        ∀ q < t, ∃ j_star : n,
          IsOMPSelection W (ompResidual W y b (S q)) (S q) j_star ∧
            S (q + 1) = by classical exact insert j_star (S q) := by exact Iff.rfl

end SparseDecodingAndOMP

end Papers.arxiv_2607_01799
