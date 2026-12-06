module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Expander Sparse
   Autoencoders: Parameter-Efficient Dictionaries for Mechanistic Interpretability",
   arXiv:2607.01799 (v1), https://arxiv.org/abs/2607.01799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_01799.Defs
public import PaperLib.Order.Extension.TopK

/-!
# Expander Decoder Geometry, Signed Top-$k$, RIP-2 Decoding, and Diagnostics

This module formalizes the geometric properties of column-normalized Expander SAE decoders,
signed $\mathrm{TopK}_k$ with its canonical `Order.topKFinset` / `Order.topKIndicator` bridge,
ideal $\ell_0$ sparse decoding under RIP-2, training/evaluation diagnostics,
dead-feature resampling, and asymptotic parameter feasibility for `arXiv:2607.01799v1`:

1. **Decoder normalization and column flatness**: `IsExpanderDecoder.degree_pos`,
   `isExpanderDecoder_expanderDecoder`, `isExpanderDecoder_expanderSAE`, flatness bounds
   $1 \le \beta(W) \le \sqrt{d}$, and the column $\ell_1$ lower bound
   $\|w_j\|_1 \ge \sqrt{d} / \beta(W)$.
2. **Signed $\mathrm{TopK}_k$ and canonical `Order.topKFinset` bridge**:
   `isSparseVec_topK`, `isSparseVec_encode_topK`, `isTopSignedSupport_topKFinset`, and
   `topK_eq_topKFinset_vecRestrict_of_strict_margin`.
3. **Ideal $\ell_0$ sparse decoding and RIP-2 uniqueness**: `sparseObjective_nonneg`,
   `sparseObjective_eq_zero_iff`, `isSparseDecoderMinimizer_noiseless_iff`,
   `unique_sparse_decoder_of_isRestrictedIsometry`, and `expanderSAE` wiring.
4. **Diagnostics, training formulas, and feasibility**: `relReconstructionError`,
   `ceLossRecovered`, `identifiabilityRatio`, `ompCertificateRatio`, `batchMSELoss`,
   `cosineLR`, `resampleColumn`, and `exists_expansion_param_of_two_mul_sq_lt`.

## Main declarations

- `Papers.arxiv_2607_01799.isExpanderDecoder_expanderDecoder`,
  `Papers.arxiv_2607_01799.isExpanderDecoder_expanderSAE`,
  `Papers.arxiv_2607_01799.IsExpanderDecoder.one_le_decoderFlatness`,
  `Papers.arxiv_2607_01799.IsExpanderDecoder.decoderFlatness_le_sqrt`,
  `Papers.arxiv_2607_01799.IsExpanderDecoder.sqrt_div_decoderFlatness_le_vecL1Norm_col`.
- `Papers.arxiv_2607_01799.isSparseVec_topK`,
  `Papers.arxiv_2607_01799.isSparseVec_encode_topK`,
  `Papers.arxiv_2607_01799.isTopSignedSupport_topKFinset`,
  `Papers.arxiv_2607_01799.topK_eq_topKFinset_vecRestrict_of_strict_margin`.
- `Papers.arxiv_2607_01799.unique_sparse_decoder_of_isRestrictedIsometry`.
- `Papers.arxiv_2607_01799.relReconstructionError`,
  `Papers.arxiv_2607_01799.ceLossRecovered`,
  `Papers.arxiv_2607_01799.identifiabilityRatio`,
  `Papers.arxiv_2607_01799.ompCertificateRatio`,
  `Papers.arxiv_2607_01799.batchMSELoss`, `Papers.arxiv_2607_01799.cosineLR`,
  `Papers.arxiv_2607_01799.resampleColumn`,
  `Papers.arxiv_2607_01799.exists_expansion_param_of_two_mul_sq_lt`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.01799v1`):
- Section 2: `sparseObjective_eq_zero_iff`,
  `isSparseDecoderMinimizer_noiseless_iff`, `unique_sparse_decoder_of_isRestrictedIsometry`.
- Section 3 (`\label{eq:esae}`, lines 330, 464):
  `isExpanderDecoder_expanderSAE`, `IsExpanderDecoder.one_le_decoderFlatness`,
  `IsExpanderDecoder.decoderFlatness_le_sqrt`, `isTopSignedSupport_topKFinset`,
  `exists_expansion_param_of_two_mul_sq_lt`.
- Section 4 and Appendices A, B, F:
  `relReconstructionError`, `ceLossRecovered`, `identifiabilityRatio`, `ompCertificateRatio`,
  `batchMSELoss`, `cosineLR`, `resampleColumn`.
- Appendix I.2:
  `IsExpanderDecoder.sqrt_div_decoderFlatness_le_vecL1Norm_col`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01799

open scoped NNReal Matrix

/-! ### 1. Expander decoder normalization and column flatness -/

section DecoderFlatness

variable {m n : Type*} [Fintype m]

/-- An Expander SAE decoder over a nonempty feature index set $n$ has strictly positive column
degree $d > 0$. -/
lemma IsExpanderDecoder.degree_pos [Nonempty n] {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) : 0 < d := by
  obtain ⟨j⟩ := ‹Nonempty n›
  by_contra hd
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
  have hcol0 : W.col j = 0 := by
    ext i
    apply hW.zero_of_notMem_colNeighbors
    have hcard : (colNeighbors M j).card = 0 :=
      (hW.isLeftRegularMask.card_colNeighbors j).trans hd0
    rw [Finset.card_eq_zero.mp hcard]
    exact Finset.notMem_empty i
  have hnorm := hW.vecL2Norm_col j
  rw [hcol0, Matrix.vecL2Norm_zero] at hnorm
  norm_num at hnorm

/-- Every column of an Expander SAE decoder has sparse support cardinality at most $d$. -/
theorem card_sparseSupport_col_le_of_isExpanderDecoder {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (j : n) :
    (Matrix.sparseSupport (W.col j)).card ≤ d := by
  have hsub : Matrix.sparseSupport (W.col j) ⊆ colNeighbors M j := by
    intro i hi
    by_contra hi_not
    exact (Matrix.mem_sparseSupport_iff.mp hi) (hW.zero_of_notMem_colNeighbors hi_not)
  exact (Finset.card_le_card hsub).trans_eq (hW.isLeftRegularMask.card_colNeighbors j)

/-- Whenever $M$ is a left $d$-regular mask and every masked column of $V \odot M$ has nonzero
Euclidean norm, `expanderDecoder V M` satisfies `IsExpanderDecoder d M`. -/
theorem isExpanderDecoder_expanderDecoder [Fintype n] [DecidableEq n] {d : ℕ}
    {V M : Matrix m n ℝ} (hM : IsLeftRegularMask d M) (hcol : ∀ j : n, colNorms V M j ≠ 0) :
    IsExpanderDecoder d M (expanderDecoder V M) := by
  refine isExpanderDecoder_iff.mpr ⟨hM, fun j ↦ ?_, fun i j hM0 ↦ by simp [hM0]⟩
  have hcol_eq : (expanderDecoder V M).col j =
      (colNorms V M j)⁻¹ • (Matrix.hadamard V M).col j := by
    ext i; simp [mul_comm]
  have hne : Matrix.vecL2Norm ((Matrix.hadamard V M).col j) ≠ 0 := by
    simpa [colNorms_apply] using hcol j
  have hpos : 0 ≤ Matrix.vecL2Norm ((Matrix.hadamard V M).col j) := Matrix.vecL2Norm_nonneg _
  rw [hcol_eq, Matrix.vecL2Norm_smul, colNorms_apply, abs_inv, abs_of_nonneg hpos,
    inv_mul_cancel₀ hne]

/-- The decoder weight matrix of `expanderSAE V M b_enc b_dec` satisfies `IsExpanderDecoder d M`
whenever `M` is left $d$-regular and every masked column of `V ⊙ M` has nonzero norm. -/
theorem isExpanderDecoder_expanderSAE [Fintype n] [DecidableEq n] {d : ℕ}
    {V M : Matrix m n ℝ} (hM : IsLeftRegularMask d M) (hcol : ∀ j : n, colNorms V M j ≠ 0)
    (b_enc : n → ℝ) (b_dec : m → ℝ) :
    IsExpanderDecoder d M (expanderSAE V M b_enc b_dec).decWeight := by
  rw [expanderSAE_decWeight]
  exact isExpanderDecoder_expanderDecoder hM hcol

variable [Fintype n]

/-- Every entry on the active mask ($M_{i,j} = 1$) satisfies $|W_{i,j}| \le \beta(W) / \sqrt{d}$
whenever $d > 0$. -/
lemma abs_entry_le_decoderFlatness_div_sqrt {d : ℕ} {M W : Matrix m n ℝ} {i : m} {j : n}
    (hd : 0 < d) (hM : M i j = 1) :
    |W i j| ≤ decoderFlatness d M W / Real.sqrt (d : ℝ) := by
  classical
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [decoderFlatness_def, mul_div_cancel_left₀ _ hsqrt_pos.ne']
  have hmem : (i, j) ∈ Finset.univ.filter (fun p : m × n ↦ M p.1 p.2 = 1) := by
    simp [hM]
  have hsup : (⟨|W i j|, abs_nonneg _⟩ : ℝ≥0) ≤
      (Finset.univ.filter fun p : m × n ↦ M p.1 p.2 = 1).sup
        fun p ↦ (⟨|W p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) :=
    Finset.le_sup (f := fun p : m × n ↦ (⟨|W p.1 p.2|, abs_nonneg _⟩ : ℝ≥0)) hmem
  exact_mod_cast hsup

/-- Every entry of an Expander SAE decoder satisfies $|W_{i,j}| \le \beta(W) / \sqrt{d}$. -/
lemma IsExpanderDecoder.abs_entry_le {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (i : m) (j : n) :
    |W i j| ≤ decoderFlatness d M W / Real.sqrt (d : ℝ) := by
  have : Nonempty n := ⟨j⟩
  rcases isBinaryMask_iff.mp hW.isLeftRegularMask.isBinaryMask i j with h0 | h1
  · rw [hW.zero_of_mask_zero h0, abs_zero]
    exact div_nonneg (decoderFlatness_nonneg d M W) (Real.sqrt_nonneg _)
  · exact abs_entry_le_decoderFlatness_div_sqrt hW.degree_pos h1

/-- Lower bound $1 \le \beta(W)$ for any Expander SAE decoder over a nonempty feature set $n$. -/
theorem IsExpanderDecoder.one_le_decoderFlatness [Nonempty n] {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) : 1 ≤ decoderFlatness d M W := by
  classical
  obtain ⟨j⟩ := ‹Nonempty n›
  have hd : 0 < d := hW.degree_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsum_col : (1 : ℝ) = ∑ i ∈ colNeighbors M j, (W i j) ^ 2 := by
    rw [← hW.vecL2NormSq_col j, Matrix.vecL2NormSq_def]
    refine (Finset.sum_subset (Finset.subset_univ (colNeighbors M j)) ?_).symm
    intro i _ hi
    simp [hW.zero_of_notMem_colNeighbors hi]
  have hterm_le : ∀ i ∈ colNeighbors M j,
      (W i j) ^ 2 ≤ (decoderFlatness d M W / Real.sqrt (d : ℝ)) ^ 2 := by
    intro i _
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _)
      (div_nonneg (decoderFlatness_nonneg d M W) hsqrt_pos.le)).mpr (hW.abs_entry_le i j)
  have hsq : (1 : ℝ) ≤ (decoderFlatness d M W) ^ 2 := by
    calc (1 : ℝ)
      _ = ∑ i ∈ colNeighbors M j, (W i j) ^ 2 := hsum_col
      _ ≤ ∑ _i ∈ colNeighbors M j, (decoderFlatness d M W / Real.sqrt (d : ℝ)) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = (d : ℝ) * (decoderFlatness d M W / Real.sqrt (d : ℝ)) ^ 2 := by
          simp [hW.isLeftRegularMask.card_colNeighbors j]
      _ = (decoderFlatness d M W) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
  have h1 : (1 : ℝ) ^ 2 ≤ (decoderFlatness d M W) ^ 2 := by linarith
  exact (sq_le_sq₀ zero_le_one (decoderFlatness_nonneg d M W)).mp h1

/-- Upper bound $\beta(W) \le \sqrt{d}$ for any Expander SAE decoder. -/
theorem IsExpanderDecoder.decoderFlatness_le_sqrt {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) : decoderFlatness d M W ≤ Real.sqrt (d : ℝ) := by
  classical
  rw [decoderFlatness_def]
  have hsup : (((Finset.univ.filter fun p : m × n ↦ M p.1 p.2 = 1).sup
      fun p ↦ (⟨|W p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ) ≤ 1 := by
    exact_mod_cast Finset.sup_le fun p _ ↦ by
      change |W p.1 p.2| ≤ 1
      have hle : (W p.1 p.2) ^ 2 ≤ Matrix.vecL2NormSq (W.col p.2) := by
        rw [Matrix.vecL2NormSq_def]
        exact Finset.single_le_sum (f := fun i : m ↦ (W i p.2) ^ 2)
          (fun i _ ↦ sq_nonneg (W i p.2)) (Finset.mem_univ p.1)
      rw [hW.vecL2NormSq_col p.2, ← sq_abs] at hle
      have h1 : |W p.1 p.2| ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp h1
  calc Real.sqrt (d : ℝ) *
        (((Finset.univ.filter fun p : m × n ↦ M p.1 p.2 = 1).sup
          fun p ↦ (⟨|W p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ)
    _ ≤ Real.sqrt (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
    _ = Real.sqrt (d : ℝ) := mul_one _

/-- Strict positivity $0 < \beta(W)$ for any Expander SAE decoder over a nonempty feature set $n$.
-/
lemma IsExpanderDecoder.decoderFlatness_pos [Nonempty n] {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) : 0 < decoderFlatness d M W :=
  lt_of_lt_of_le zero_lt_one hW.one_le_decoderFlatness

/-- Column $\ell_1$ lower bound $\|w_j\|_1 \ge \sqrt{d} / \beta(W)$ for every column $j$ of an
Expander SAE decoder. -/
theorem IsExpanderDecoder.sqrt_div_decoderFlatness_le_vecL1Norm_col {d : ℕ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (j : n) :
    Real.sqrt (d : ℝ) / decoderFlatness d M W ≤ Matrix.vecL1Norm (W.col j) := by
  have : Nonempty n := ⟨j⟩
  have hd_pos : 0 < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hW.degree_pos)
  have hβ_pos : 0 < decoderFlatness d M W := hW.decoderFlatness_pos
  have h1 : (1 : ℝ) ≤ (decoderFlatness d M W / Real.sqrt (d : ℝ)) * Matrix.vecL1Norm (W.col j) := by
    calc (1 : ℝ)
      _ = Matrix.vecL2NormSq (W.col j) := (hW.vecL2NormSq_col j).symm
      _ = ∑ i : m, |W i j| * |W i j| := by
          rw [Matrix.vecL2NormSq_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.col_apply, ← sq_abs, sq]
      _ ≤ ∑ i : m, (decoderFlatness d M W / Real.sqrt (d : ℝ)) * |W i j| :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hW.abs_entry_le i j) (abs_nonneg _)
      _ = (decoderFlatness d M W / Real.sqrt (d : ℝ)) * Matrix.vecL1Norm (W.col j) := by
          rw [← Finset.mul_sum, Matrix.vecL1Norm_def]
          rfl
  rw [div_le_iff₀ hβ_pos]
  have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
  rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hd_pos.ne', mul_comm] at h2
  exact h2

end DecoderFlatness

/-! ### 2. Signed $\mathrm{TopK}_k$ sparsity and canonical `Order.topKFinset` bridge -/

section TopKBridge

/-- The signed $\mathrm{TopK}_k$ operator always produces a $k$-sparse vector. -/
theorem isSparseVec_topK {n : Type*} [Fintype n] (k : ℕ) (z : n → ℝ) :
    Matrix.IsSparseVec k (topK k z) := by
  classical
  have hS := isTopSignedSupport_iff.mp (isTopSignedSupport_topKSupport k z)
  rw [topK_def]
  exact (Matrix.isSparseVec_vecRestrict _ z).mono (hS.1.le.trans (min_le_left k (Fintype.card n)))

/-- Encoding any activation `h ∈ ℝ^m` through a sparse autoencoder with `topK k` yields a
$k$-sparse feature vector. -/
theorem isSparseVec_encode_topK {m n : Type*} [Fintype m] [Fintype n]
    (sae : SparseAutoencoder m n) (k : ℕ) (h : m → ℝ) :
    Matrix.IsSparseVec k (sae.encode (topK k) h) := by
  rw [sae.encode_def]
  exact isSparseVec_topK k (sae.preActivation h)

/-- Canonical `Order.topKFinset k z` (`PaperLib.Order.Extension.TopK`) satisfies
`IsTopSignedSupport k z` for every $k \in \mathbb{N}$ and $z \in \mathbb{R}^n$. -/
theorem isTopSignedSupport_topKFinset {n : ℕ} (k : ℕ) (z : Fin n → ℝ) :
    IsTopSignedSupport k z (Order.topKFinset k z) := by
  rw [isTopSignedSupport_iff, Fintype.card_fin]
  refine ⟨?_, fun j hj j' hj' ↦ Order.le_of_mem_topKFinset_of_notMem hj hj'⟩
  have hnodup : (((Finset.univ : Finset (Fin n)).sort (Order.topKRel z)).take k).Nodup :=
    (Finset.univ.sort_nodup (Order.topKRel z)).sublist (List.take_sublist _ _)
  rw [Order.topKFinset_def, List.toFinset_card_of_nodup hnodup, List.length_take,
    Finset.length_sort, Finset.card_univ, Fintype.card_fin]

/-- Under a strict cut separating two `IsTopSignedSupport` sets, the top-$k$ signed support is
unique. -/
theorem IsTopSignedSupport.eq_of_strict_margin {n : Type*} [Fintype n] {k : ℕ} {z : n → ℝ}
    {S T : Finset n} (hS : IsTopSignedSupport k z S) (hT : IsTopSignedSupport k z T)
    (hstrict : ∀ j ∈ S, ∀ j' ∉ S, z j' < z j) : T = S := by
  have hS' := isTopSignedSupport_iff.mp hS
  have hT' := isTopSignedSupport_iff.mp hT
  have hcard : T.card = S.card := hT'.1.trans hS'.1.symm
  refine Finset.eq_of_subset_of_card_le (fun j hjT ↦ ?_) hcard.ge
  by_contra hjS
  have hnsub : ¬ (S ⊆ T) := fun hST ↦
    hjS (Finset.eq_of_subset_of_card_le hST hcard.le ▸ hjT)
  obtain ⟨j₀, hj₀S, hj₀T⟩ := Finset.not_subset.mp hnsub
  have hlt := hstrict j₀ hj₀S j hjS
  have hle := hT'.2 j hjT j₀ hj₀T
  linarith

/-- Whenever `Order.topKFinset k z` has a strict threshold margin against outside coordinates,
`topK k z` coincides with `Matrix.vecRestrict (Order.topKFinset k z) z`, i.e. coordinatewise
multiplication by `Order.topKIndicator k z`. -/
theorem topK_eq_topKFinset_vecRestrict_of_strict_margin {n : ℕ} (k : ℕ) (z : Fin n → ℝ)
    (hstrict : ∀ j ∈ Order.topKFinset k z, ∀ j' ∉ Order.topKFinset k z, z j' < z j) :
    topK k z = Matrix.vecRestrict (Order.topKFinset k z) z ∧
      ∀ i : Fin n, topK k z i = z i * Order.topKIndicator k z i := by
  have heq : topKSupport k z = Order.topKFinset k z :=
    (isTopSignedSupport_topKFinset k z).eq_of_strict_margin (isTopSignedSupport_topKSupport k z)
      hstrict
  have hvec : topK k z = Matrix.vecRestrict (Order.topKFinset k z) z := by
    ext i
    simp [topK_apply, heq, Matrix.vecRestrict_apply]
  refine ⟨hvec, fun i ↦ ?_⟩
  rw [hvec, Matrix.vecRestrict_apply, Order.topKIndicator_apply]
  split_ifs <;> simp

end TopKBridge

/-! ### 3. Ideal $\ell_0$ sparse decoding and RIP-2 uniqueness -/

section SparseDecodingRIP2

private lemma isSparseVec_sub {n : Type*} {s₁ s₂ : ℕ} {u v : n → ℝ}
    (hu : Matrix.IsSparseVec s₁ u) (hv : Matrix.IsSparseVec s₂ v) :
    Matrix.IsSparseVec (s₁ + s₂) (u - v) := by
  classical
  rcases hu with ⟨Su, hSu, hu0⟩
  rcases hv with ⟨Sv, hSv, hv0⟩
  refine ⟨Su ∪ Sv, (Finset.card_union_le Su Sv).trans (add_le_add hSu hSv), fun j hj ↦ ?_⟩
  rw [Finset.mem_union, not_or] at hj
  simp [hu0 j hj.1, hv0 j hj.2]

/-- The sparse decoding objective `sparseObjective` is nonnegative. -/
theorem sparseObjective_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (W_dec : Matrix m n ℝ) (b_dec h : m → ℝ) (x : n → ℝ) :
    0 ≤ sparseObjective W_dec b_dec h x := by
  rw [sparseObjective_def]
  exact Matrix.vecL2NormSq_nonneg _

/-- The sparse decoding objective vanishes if and only if `W_dec *ᵥ x = h - b_dec`. -/
theorem sparseObjective_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {W_dec : Matrix m n ℝ} {b_dec h : m → ℝ} {x : n → ℝ} :
    sparseObjective W_dec b_dec h x = 0 ↔ W_dec *ᵥ x = h - b_dec := by
  rw [sparseObjective_def, Matrix.vecL2NormSq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- In the noiseless model `h = b_dec + W_dec *ᵥ x_star`, every $k$-sparse latent vector
`x_star` minimizes the $\ell_0$-constrained sparse decoding problem. -/
theorem isSparseDecoderMinimizer_noiseless_of_isSparseVec {m n : Type*} [Fintype m] [Fintype n]
    (W_dec : Matrix m n ℝ) (b_dec : m → ℝ) {k : ℕ} {x_star : n → ℝ}
    (hx : Matrix.IsSparseVec k x_star) :
    IsSparseDecoderMinimizer W_dec b_dec (b_dec + W_dec *ᵥ x_star) k x_star := by
  have h0 : sparseObjective W_dec b_dec (b_dec + W_dec *ᵥ x_star) x_star = 0 := by
    rw [sparseObjective_eq_zero_iff, add_sub_cancel_left]
  exact isSparseDecoderMinimizer_iff.mpr
    ⟨hx, fun z _ ↦ h0 ▸ sparseObjective_nonneg W_dec b_dec (b_dec + W_dec *ᵥ x_star) z⟩

/-- In the noiseless model `h = b_dec + W_dec *ᵥ x_star` with $k$-sparse `x_star`, a candidate
vector `z` minimizes the $\ell_0$ sparse decoding problem iff `z` is $k$-sparse and
`W_dec *ᵥ z = W_dec *ᵥ x_star`. -/
theorem isSparseDecoderMinimizer_noiseless_iff {m n : Type*} [Fintype m] [Fintype n]
    {W_dec : Matrix m n ℝ} {b_dec : m → ℝ} {k : ℕ} {x_star z : n → ℝ}
    (hx : Matrix.IsSparseVec k x_star) :
    IsSparseDecoderMinimizer W_dec b_dec (b_dec + W_dec *ᵥ x_star) k z ↔
      Matrix.IsSparseVec k z ∧ W_dec *ᵥ z = W_dec *ᵥ x_star := by
  have h0 : sparseObjective W_dec b_dec (b_dec + W_dec *ᵥ x_star) x_star = 0 := by
    rw [sparseObjective_eq_zero_iff, add_sub_cancel_left]
  rw [isSparseDecoderMinimizer_iff]
  refine ⟨fun ⟨hz, hmin⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hWz⟩ ↦ ⟨hz, fun w _ ↦ ?_⟩⟩
  · have hle := hmin x_star hx
    rw [h0] at hle
    have heq : sparseObjective W_dec b_dec (b_dec + W_dec *ᵥ x_star) z = 0 :=
      le_antisymm hle (sparseObjective_nonneg _ _ _ _)
    rw [sparseObjective_eq_zero_iff, add_sub_cancel_left] at heq
    exact heq
  · have hz0 : sparseObjective W_dec b_dec (b_dec + W_dec *ᵥ x_star) z = 0 := by
      rw [sparseObjective_eq_zero_iff, add_sub_cancel_left, hWz]
    rw [hz0]
    exact sparseObjective_nonneg _ _ _ _

/-- Under the Restricted Isometry Property (RIP-2) of order $2k$ with $\delta_{2k} < 1$, every
$k$-sparse vector `x_star` is the unique minimizer of the noiseless $\ell_0$ sparse decoding
problem for `h = b_dec + W_dec x_star`. -/
theorem unique_sparse_decoder_of_isRestrictedIsometry {m n : Type*} [Fintype m] [Fintype n]
    {W_dec : Matrix m n ℝ} {k : ℕ} {δ : ℝ} (hrip : W_dec.IsRestrictedIsometry (2 * k) δ)
    (hδ : δ < 1) (b_dec : m → ℝ) {x_star z : n → ℝ} (hx : Matrix.IsSparseVec k x_star) :
    IsSparseDecoderMinimizer W_dec b_dec (b_dec + W_dec *ᵥ x_star) k z ↔ z = x_star := by
  rw [isSparseDecoderMinimizer_noiseless_iff hx]
  refine ⟨fun ⟨hz, hWz⟩ ↦ ?_, ?_⟩
  · have hdiff_sp : Matrix.IsSparseVec (2 * k) (z - x_star) := by
      rw [two_mul]
      exact isSparseVec_sub hz hx
    have hlow := hrip.lower_bound hdiff_sp
    have hWdiff : W_dec *ᵥ (z - x_star) = 0 := by
      rw [Matrix.mulVec_sub, hWz, sub_self]
    rw [hWdiff, Matrix.vecL2NormSq_zero] at hlow
    have h1 : 0 < 1 - δ := sub_pos.mpr hδ
    have hnorm0 : Matrix.vecL2NormSq (z - x_star) = 0 :=
      le_antisymm (by nlinarith [Matrix.vecL2NormSq_nonneg (z - x_star)])
        (Matrix.vecL2NormSq_nonneg (z - x_star))
    exact sub_eq_zero.mp (Matrix.vecL2NormSq_eq_zero_iff.mp hnorm0)
  · rintro rfl
    exact ⟨hx, rfl⟩

/-- RIP-2 uniqueness phrased directly for `sae : SparseAutoencoder m n` decoding
`sae.decode x_star`. -/
theorem unique_sparse_decoder_sae_of_isRestrictedIsometry {m n : Type*} [Fintype m] [Fintype n]
    (sae : SparseAutoencoder m n) {k : ℕ} {δ : ℝ}
    (hrip : sae.decWeight.IsRestrictedIsometry (2 * k) δ) (hδ : δ < 1)
    {x_star z : n → ℝ} (hx : Matrix.IsSparseVec k x_star) :
    IsSparseDecoderMinimizer sae.decWeight sae.decBias (sae.decode x_star) k z ↔ z = x_star := by
  rw [sae.decode_def, add_comm]
  exact unique_sparse_decoder_of_isRestrictedIsometry hrip hδ sae.decBias hx

end SparseDecodingRIP2

/-! ### 4. Evaluation diagnostics, training rules, and asymptotic feasibility -/

section DiagnosticsAndFeasibility

/-- Relative $\ell_2$ reconstruction error $\mathrm{err}(h) = \|h - \hat{h}\|_2 / \|h\|_2$. -/
noncomputable def relReconstructionError {m : Type*} [Fintype m] (h h_hat : m → ℝ) : ℝ :=
  Matrix.vecL2Norm (h - h_hat) / Matrix.vecL2Norm h

/-- Definitional expansion of `relReconstructionError`. -/
theorem relReconstructionError_def {m : Type*} [Fintype m] (h h_hat : m → ℝ) :
    relReconstructionError h h_hat = Matrix.vecL2Norm (h - h_hat) / Matrix.vecL2Norm h := by rfl

/-- The relative reconstruction error `relReconstructionError` is nonnegative. -/
theorem relReconstructionError_nonneg {m : Type*} [Fintype m] (h h_hat : m → ℝ) :
    0 ≤ relReconstructionError h h_hat := by
  rw [relReconstructionError_def]
  exact div_nonneg (Matrix.vecL2Norm_nonneg _) (Matrix.vecL2Norm_nonneg _)

@[simp, grind =]
theorem relReconstructionError_self {m : Type*} [Fintype m] (h : m → ℝ) :
    relReconstructionError h h = 0 := by
  rw [relReconstructionError_def, sub_self, Matrix.vecL2Norm_zero, zero_div]

/-- For a nonzero target vector $h \ne 0$, relative reconstruction error vanishes iff
$\hat{h} = h$. -/
theorem relReconstructionError_eq_zero_iff {m : Type*} [Fintype m] {h h_hat : m → ℝ}
    (hh : h ≠ 0) : relReconstructionError h h_hat = 0 ↔ h_hat = h := by
  have hnorm_ne : Matrix.vecL2Norm h ≠ 0 := mt Matrix.vecL2Norm_eq_zero_iff.mp hh
  rw [relReconstructionError_def, div_eq_zero_iff, Matrix.vecL2Norm_eq_zero_iff, sub_eq_zero]
  exact ⟨fun hres ↦ (hres.resolve_right hnorm_ne).symm, fun heq ↦ Or.inl heq.symm⟩

/-- Zero-ablation-normalized cross-entropy loss recovered
$(\mathrm{CE}_{\mathrm{zero}} - \mathrm{CE}_{\mathrm{recon}}) /
(\mathrm{CE}_{\mathrm{zero}} - \mathrm{CE}_{\mathrm{clean}})$. -/
noncomputable def ceLossRecovered (ce_zero ce_recon ce_clean : ℝ) : ℝ :=
  (ce_zero - ce_recon) / (ce_zero - ce_clean)

/-- Definitional expansion of `ceLossRecovered`. -/
theorem ceLossRecovered_def (ce_zero ce_recon ce_clean : ℝ) :
    ceLossRecovered ce_zero ce_recon ce_clean = (ce_zero - ce_recon) / (ce_zero - ce_clean) := by
  rfl

@[simp, grind =]
theorem ceLossRecovered_zero_ablation (ce_zero ce_clean : ℝ) :
    ceLossRecovered ce_zero ce_zero ce_clean = 0 := by
  rw [ceLossRecovered_def, sub_self, zero_div]

/-- When `ce_zero ≠ ce_clean`, `ceLossRecovered ce_zero ce_recon ce_clean = 1` iff
`ce_recon = ce_clean`. -/
theorem ceLossRecovered_eq_one_iff {ce_zero ce_recon ce_clean : ℝ} (h : ce_zero ≠ ce_clean) :
    ceLossRecovered ce_zero ce_recon ce_clean = 1 ↔ ce_recon = ce_clean := by
  have hden : ce_zero - ce_clean ≠ 0 := sub_ne_zero.mpr h
  rw [ceLossRecovered_def, div_eq_one_iff_eq hden]
  constructor <;> intro heq <;> linarith

/-- When `ce_recon = ce_clean` and `ce_zero ≠ ce_clean`, the CE-loss recovered equals $1$. -/
theorem ceLossRecovered_clean {ce_zero ce_clean : ℝ} (h : ce_zero ≠ ce_clean) :
    ceLossRecovered ce_zero ce_clean ce_clean = 1 :=
  (ceLossRecovered_eq_one_iff h).mpr rfl

/-- When `ce_clean < ce_zero` and `ce_clean ≤ ce_recon ≤ ce_zero`, CE recovery lies in $[0, 1]$. -/
theorem ceLossRecovered_mem_Icc {ce_zero ce_recon ce_clean : ℝ}
    (hlt : ce_clean < ce_zero) (hlo : ce_clean ≤ ce_recon) (hhi : ce_recon ≤ ce_zero) :
    ceLossRecovered ce_zero ce_recon ce_clean ∈ Set.Icc 0 1 := by
  have hden : 0 < ce_zero - ce_clean := sub_pos.mpr hlt
  rw [Set.mem_Icc, ceLossRecovered_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hhi) hden.le,
    (div_le_one hden).mpr (by linarith)⟩

/-- Ideal-decoder identifiability certificate ratio
$R_{\mathrm{id}}(k) = 2 \beta^2 \varepsilon_{2k}$. -/
noncomputable def identifiabilityRatio (β ε_two_k : ℝ) : ℝ :=
  2 * β ^ 2 * ε_two_k

/-- Definitional expansion of `identifiabilityRatio`. -/
theorem identifiabilityRatio_def (β ε_two_k : ℝ) :
    identifiabilityRatio β ε_two_k = 2 * β ^ 2 * ε_two_k := by rfl

@[simp, grind =]
theorem identifiabilityRatio_lt_one_iff {β ε_two_k : ℝ} :
    identifiabilityRatio β ε_two_k < 1 ↔ 2 * β ^ 2 * ε_two_k < 1 := by exact Iff.rfl

/-- OMP cumulative-coherence certificate ratio
$R_{\mathrm{OMP}}(k) = \beta^2 \varepsilon_{k+1} (2k + 1)$. -/
noncomputable def ompCertificateRatio (β ε_k_plus_one : ℝ) (k : ℕ) : ℝ :=
  β ^ 2 * ε_k_plus_one * (2 * (k : ℝ) + 1)

/-- Definitional expansion of `ompCertificateRatio`. -/
theorem ompCertificateRatio_def (β ε_k_plus_one : ℝ) (k : ℕ) :
    ompCertificateRatio β ε_k_plus_one k = β ^ 2 * ε_k_plus_one * (2 * (k : ℝ) + 1) := by rfl

@[simp, grind =]
theorem ompCertificateRatio_lt_one_iff {β ε_k_plus_one : ℝ} {k : ℕ} :
    ompCertificateRatio β ε_k_plus_one k < 1 ↔
      β ^ 2 * ε_k_plus_one * (2 * (k : ℝ) + 1) < 1 := by exact Iff.rfl

/-- Per-batch mean squared reconstruction loss
$\mathcal{L} = \frac{1}{|B|} \sum_{b \in B} \|h_b - \hat{h}_b\|_2^2$. -/
noncomputable def batchMSELoss {m B : Type*} [Fintype m] [Fintype B]
    (h h_hat : B → m → ℝ) : ℝ :=
  (∑ b : B, Matrix.vecL2NormSq (h b - h_hat b)) / (Fintype.card B : ℝ)

/-- Definitional unfolding of `batchMSELoss`. -/
lemma batchMSELoss_def {m B : Type*} [Fintype m] [Fintype B] (h h_hat : B → m → ℝ) :
    batchMSELoss h h_hat =
      (∑ b : B, Matrix.vecL2NormSq (h b - h_hat b)) / (Fintype.card B : ℝ) := by rfl

/-- The batch MSE loss is nonnegative. -/
theorem batchMSELoss_nonneg {m B : Type*} [Fintype m] [Fintype B] (h h_hat : B → m → ℝ) :
    0 ≤ batchMSELoss h h_hat := by
  rw [batchMSELoss_def]
  exact div_nonneg (Finset.sum_nonneg fun b _ ↦ Matrix.vecL2NormSq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty batch, `batchMSELoss h h_hat = 0` iff every sample is exactly reconstructed. -/
theorem batchMSELoss_eq_zero_iff {m B : Type*} [Fintype m] [Fintype B] [Nonempty B]
    (h h_hat : B → m → ℝ) : batchMSELoss h h_hat = 0 ↔ ∀ b : B, h_hat b = h b := by
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [batchMSELoss_def, div_eq_zero_iff, or_iff_left hB,
    Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Matrix.vecL2NormSq_nonneg _]
  refine ⟨fun h0 b ↦ ?_, fun h0 b _ ↦ ?_⟩
  · have hb := Matrix.vecL2NormSq_eq_zero_iff.mp (h0 b (Finset.mem_univ b))
    exact (sub_eq_zero.mp hb).symm
  · rw [h0 b, sub_self, Matrix.vecL2NormSq_zero]

/-- Single-period cosine learning-rate schedule
$\eta_t = \eta_{\min} + \frac{1}{2}(\eta_{\max} - \eta_{\min})(1 + \cos(\pi t / T))$. -/
noncomputable def cosineLR (η_min η_max : ℝ) (T t : ℕ) : ℝ :=
  η_min + (1 / 2 : ℝ) * (η_max - η_min) * (1 + Real.cos (Real.pi * (t : ℝ) / (T : ℝ)))

/-- Definitional unfolding of `cosineLR`. -/
lemma cosineLR_def (η_min η_max : ℝ) (T t : ℕ) :
    cosineLR η_min η_max T t =
      η_min + (1 / 2 : ℝ) * (η_max - η_min) * (1 + Real.cos (Real.pi * (t : ℝ) / (T : ℝ))) := by
  rfl

/-- At `t = 0`, `cosineLR` evaluates to `η_max`. -/
theorem cosineLR_zero (η_min η_max : ℝ) (T : ℕ) : cosineLR η_min η_max T 0 = η_max := by
  rw [cosineLR_def, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
  ring

/-- At `t = T` with `T ≠ 0`, `cosineLR` evaluates to `η_min`. -/
theorem cosineLR_end (η_min η_max : ℝ) {T : ℕ} (hT : T ≠ 0) :
    cosineLR η_min η_max T T = η_min := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  rw [cosineLR_def, mul_div_cancel_right₀ _ hT_ne, Real.cos_pi]
  ring

/-- For `η_min ≤ η_max`, every step of `cosineLR` lies in `[η_min, η_max]`. -/
theorem cosineLR_mem_Icc {η_min η_max : ℝ} (hη : η_min ≤ η_max) (T t : ℕ) :
    cosineLR η_min η_max T t ∈ Set.Icc η_min η_max := by
  rw [Set.mem_Icc, cosineLR_def]
  have hcos1 := Real.neg_one_le_cos (Real.pi * (t : ℝ) / (T : ℝ))
  have hcos2 := Real.cos_le_one (Real.pi * (t : ℝ) / (T : ℝ))
  constructor <;> nlinarith

/-- Dead-feature resampling projection replacing column `j₀` of `V` by the masked residual
direction normalized by `√d`, so its post-mask normalization yields a unit decoder column. -/
noncomputable def resampleColumn {m n : Type*} [Fintype m] [DecidableEq n] (d : ℕ)
    (V M : Matrix m n ℝ) (r : m → ℝ) (j₀ : n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦
    if j = j₀ then
      (Real.sqrt (d : ℝ))⁻¹ *
        (Matrix.vecL2Norm (fun i' ↦ M i' j₀ * r i'))⁻¹ * (M i j₀ * r i)
    else V i j

/-- Definitional unfolding of `resampleColumn`. -/
lemma resampleColumn_def {m n : Type*} [Fintype m] [DecidableEq n] (d : ℕ)
    (V M : Matrix m n ℝ) (r : m → ℝ) (j₀ : n) :
    resampleColumn d V M r j₀ = Matrix.of (fun i j ↦
      if j = j₀ then
        (Real.sqrt (d : ℝ))⁻¹ *
          (Matrix.vecL2Norm (fun i' ↦ M i' j₀ * r i'))⁻¹ * (M i j₀ * r i)
      else V i j) := by rfl

/-- When the masked residual `(M_{·, j₀} ⊙ r)` is nonzero and `M` is left $d$-regular (`d > 0`),
the resampled column `j₀` of `Matrix.hadamard (resampleColumn d V M r j₀) M` has norm
`1 / √d ≠ 0`. -/
theorem colNorms_resampleColumn_eq {m n : Type*} [Fintype m] [DecidableEq n] {d : ℕ}
    (hd : 0 < d) (V : Matrix m n ℝ) {M : Matrix m n ℝ} (hM : IsLeftRegularMask d M)
    (r : m → ℝ) (j₀ : n) (hr : (fun i ↦ M i j₀ * r i) ≠ 0) :
    colNorms (resampleColumn d V M r j₀) M j₀ = (Real.sqrt (d : ℝ))⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hrnorm_pos : 0 < Matrix.vecL2Norm (fun i ↦ M i j₀ * r i) :=
    lt_of_le_of_ne (Matrix.vecL2Norm_nonneg _) (fun h ↦ hr (Matrix.vecL2Norm_eq_zero_iff.mp h.symm))
  have hcol : (Matrix.hadamard (resampleColumn d V M r j₀) M).col j₀ =
      ((Real.sqrt (d : ℝ))⁻¹ * (Matrix.vecL2Norm (fun i ↦ M i j₀ * r i))⁻¹) •
        (fun i ↦ M i j₀ * r i) := by
    ext i
    simp only [Matrix.col_apply, Matrix.hadamard_apply, resampleColumn_def, Matrix.of_apply,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have hsq : M i j₀ * M i j₀ = M i j₀ := by
      rw [← sq, hM.isBinaryMask.sq_eq_self i j₀]
    calc (Real.sqrt (d : ℝ))⁻¹ * (Matrix.vecL2Norm (fun i' ↦ M i' j₀ * r i'))⁻¹ *
          (M i j₀ * r i) * M i j₀
      _ = (Real.sqrt (d : ℝ))⁻¹ * (Matrix.vecL2Norm (fun i' ↦ M i' j₀ * r i'))⁻¹ *
            ((M i j₀ * M i j₀) * r i) := by ring
      _ = (Real.sqrt (d : ℝ))⁻¹ * (Matrix.vecL2Norm (fun i' ↦ M i' j₀ * r i'))⁻¹ *
            (M i j₀ * r i) := by rw [hsq]
  rw [colNorms_apply, hcol, Matrix.vecL2Norm_smul,
    abs_of_pos (mul_pos (inv_pos.mpr hsqrt_pos) (inv_pos.mpr hrnorm_pos)), mul_assoc,
    inv_mul_cancel₀ hrnorm_pos.ne', mul_one]

/-- Asymptotic non-vacuity of the weighted-expander identifiability threshold: for any flatness
target $\beta_0 \ge 1$ and column degree $d > 2 \beta_0^2$, there exists an expansion parameter
$\varepsilon \in (1/d, 1/(2\beta_0^2))$ such that $2 \beta^2 \varepsilon < 1$ for all
$0 \le \beta \le \beta_0$. -/
theorem exists_expansion_param_of_two_mul_sq_lt {d : ℕ} {β₀ : ℝ}
    (hβ₀ : 1 ≤ β₀) (hd : 2 * β₀ ^ 2 < (d : ℝ)) :
    ∃ ε : ℝ, 1 / (d : ℝ) < ε ∧ ε < 1 / (2 * β₀ ^ 2) ∧
      ∀ β : ℝ, 0 ≤ β → β ≤ β₀ → 2 * β ^ 2 * ε < 1 := by
  have h2β_pos : 0 < 2 * β₀ ^ 2 := by positivity
  have hd_pos : 0 < (d : ℝ) := h2β_pos.trans hd
  have hlt : 1 / (d : ℝ) < 1 / (2 * β₀ ^ 2) := one_div_lt_one_div_of_lt h2β_pos hd
  obtain ⟨ε, hεL, hεU⟩ := exists_between hlt
  refine ⟨ε, hεL, hεU, fun β hβ0 hβ ↦ ?_⟩
  have hε0 : 0 ≤ ε := le_trans (by positivity) hεL.le
  have hsq : β ^ 2 ≤ β₀ ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  calc 2 * β ^ 2 * ε
    _ ≤ 2 * β₀ ^ 2 * ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) hε0
    _ < 2 * β₀ ^ 2 * (1 / (2 * β₀ ^ 2)) := mul_lt_mul_of_pos_left hεU h2β_pos
    _ = 1 := mul_one_div_cancel h2β_pos.ne'

end DiagnosticsAndFeasibility

end Papers.arxiv_2607_01799
