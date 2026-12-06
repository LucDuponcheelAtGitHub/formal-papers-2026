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
public import PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection
public import PaperLib.Statistics.HighDimensional.BasisPursuit

/-!
# Cumulative Coherence, Moore–Penrose OMP Projections, and Tropp's Support Recovery

This module develops the cumulative-coherence (Babel function) API, connects the Algorithm 1
Orthogonal Matching Pursuit (OMP) residual directly to canonical Moore–Penrose least squares
(`Matrix.pinv`, `Matrix.pinvLsCoeffs`, `Matrix.colSubspace`, `Matrix.colRangeProj`), and proves
Tropp's cumulative-coherence exact support recovery theorem under standard Lean axioms for
`arXiv:2607.01799v1`:

1. **Cumulative coherence API**: nonnegativity, upper-bound criterion, monotonicity, zero order,
   and agreement with exact-cardinality `powersetCard s` maxima for `s < |n|`.
2. **Moore–Penrose residual representations (Algorithm 1, lines 5–6)**:
   `colSpan W S = Matrix.colSubspace (W.submatrix id (Subtype.val : S → n))`,
   `ompResidual W y b S = (y - b) - W_S *ᵥ W_S.pinvLsCoeffs (y - b)`, and
   `ompResidual W y b S = (y - b) - Matrix.colRangeProj W_S *ᵥ (y - b)`.
3. **OMP trace existence and Tropp's exact support recovery**:
   `exists_isOMPTrace`, `isOMPSelection_mem_sparseSupport`,
   `omp_exact_support_recovery_of_cumulativeCoherence`, `omp_exact_support_recovery_card_eq`,
   and `omp_exact_support_subset_of_isSparseVec`.

## Main declarations

- `Papers.arxiv_2607_01799.cumulativeCoherence_nonneg`,
  `Papers.arxiv_2607_01799.sum_abs_dotProduct_col_le_cumulativeCoherence`,
  `Papers.arxiv_2607_01799.cumulativeCoherence_le_of_forall`,
  `Papers.arxiv_2607_01799.cumulativeCoherence_mono`,
  `Papers.arxiv_2607_01799.cumulativeCoherence_eq_sup_powersetCard`.
- `Papers.arxiv_2607_01799.colSpan_eq_colSubspace_submatrix`,
  `Papers.arxiv_2607_01799.ompResidual_eq_sub_mulVec_pinvLsCoeffs`,
  `Papers.arxiv_2607_01799.ompResidual_eq_sub_mulVec_pinv`,
  `Papers.arxiv_2607_01799.ompResidual_eq_sub_colRangeProj`,
  `Papers.arxiv_2607_01799.exists_supported_sub_mulVec_eq_ompResidual`,
  `Papers.arxiv_2607_01799.exists_isOMPTrace`.
- `Papers.arxiv_2607_01799.isOMPSelection_mem_sparseSupport`,
  `Papers.arxiv_2607_01799.omp_exact_support_recovery_of_cumulativeCoherence`,
  `Papers.arxiv_2607_01799.omp_exact_support_recovery_card_eq`,
  `Papers.arxiv_2607_01799.omp_exact_support_subset_of_isSparseVec`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.01799v1`):
- Section 3: `ompResidual_eq_sub_mulVec_pinvLsCoeffs`,
  `ompResidual_eq_sub_mulVec_pinv`, `ompResidual_eq_sub_colRangeProj`,
  `exists_supported_sub_mulVec_eq_ompResidual`, `exists_isOMPTrace`.
- Appendix I.4: `cumulativeCoherence_eq_sup_powersetCard`,
  `isOMPSelection_mem_sparseSupport`, `omp_exact_support_recovery_of_cumulativeCoherence`,
  `omp_exact_support_recovery_card_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01799

open scoped NNReal InnerProductSpace Matrix

/-! ### 1. Cumulative coherence (Babel function) API -/

section CumulativeCoherenceAPI

/-- Cumulative coherence `cumulativeCoherence` is nonnegative. -/
theorem cumulativeCoherence_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (s : ℕ) (W : Matrix m n ℝ) : 0 ≤ cumulativeCoherence s W := by
  rw [cumulativeCoherence_def]
  exact NNReal.coe_nonneg _

/-- For any column $j$ and subset $T \subseteq n \setminus \{j\}$ with $|T| \le s$,
$\sum_{\ell \in T} |\langle w_j, w_\ell \rangle| \le \mu_1(s; W)$. -/
theorem sum_abs_dotProduct_col_le_cumulativeCoherence {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} (W : Matrix m n ℝ) (j : n) {T : Finset n} (hj : j ∉ T) (hT : T.card ≤ s) :
    ∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)| ≤ cumulativeCoherence s W := by
  classical
  let : DecidableEq NNReal := Subtype.instDecidableEq
  rw [cumulativeCoherence_def]
  let x : NNReal := ⟨∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  change (x : ℝ) ≤ _
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨j,
    Finset.mem_univ j, Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun ℓ hℓ ↦
        Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hℓ hj, Finset.mem_univ ℓ⟩, hT⟩, rfl⟩⟩))

/-- Upper bound criterion for `cumulativeCoherence`: if `0 ≤ B` and every column $j$ and subset
$T \subseteq n \setminus \{j\}$ with $|T| \le s$ satisfies
$\sum_{\ell \in T} |\langle w_j, w_\ell \rangle| \le B$, then `cumulativeCoherence s W ≤ B`. -/
theorem cumulativeCoherence_le_of_forall {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} {W : Matrix m n ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (j : n) (T : Finset n), j ∉ T → T.card ≤ s →
      ∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)| ≤ B) :
    cumulativeCoherence s W ≤ B := by
  classical
  let : DecidableEq NNReal := Subtype.instDecidableEq
  rw [cumulativeCoherence_def]
  let B_nn : NNReal := ⟨B, hB⟩
  change _ ≤ (B_nn : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x hx ↦ ?_)
  rcases Finset.mem_biUnion.mp hx with ⟨j, _, hx_img⟩
  rcases Finset.mem_image.mp hx_img with ⟨T, hT_filt, rfl⟩
  rcases Finset.mem_filter.mp hT_filt with ⟨hT_pow, hT_card⟩
  have hj : j ∉ T := fun hjT ↦
    (Finset.mem_erase.mp (Finset.mem_powerset.mp hT_pow hjT)).1 rfl
  exact NNReal.coe_le_coe.mp (h j T hj hT_card)

@[simp, grind =]
theorem cumulativeCoherence_zero {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    cumulativeCoherence 0 W = 0 := by
  refine le_antisymm (cumulativeCoherence_le_of_forall le_rfl fun j T _ hT ↦ ?_)
    (cumulativeCoherence_nonneg 0 W)
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT), Finset.sum_empty]

/-- Monotonicity of `cumulativeCoherence` in the order parameter $s$. -/
theorem cumulativeCoherence_mono {m n : Type*} [Fintype m] [Fintype n] {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) (W : Matrix m n ℝ) :
    cumulativeCoherence s₁ W ≤ cumulativeCoherence s₂ W :=
  cumulativeCoherence_le_of_forall (cumulativeCoherence_nonneg s₂ W) fun j _ hj hT ↦
    sum_abs_dotProduct_col_le_cumulativeCoherence W j hj (hT.trans hs)

/-- When `s < Fintype.card n`, `cumulativeCoherence s W` coincides with the maximum over subsets
$T \subseteq n \setminus \{j\}$ of exact cardinality $|T| = s$. -/
theorem cumulativeCoherence_eq_sup_powersetCard {m n : Type*} [Fintype m] [Fintype n]
    {s : ℕ} (hs : s < Fintype.card n) (W : Matrix m n ℝ) :
    cumulativeCoherence s W = by
      classical exact
        (((Finset.univ.biUnion fun j : n ↦
          ((Finset.univ.erase j).powersetCard s).image fun T ↦
            (⟨∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)|,
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩ : NNReal)).sup id : NNReal) : ℝ) := by
  classical
  let : DecidableEq NNReal := Subtype.instDecidableEq
  set S_eq : Finset NNReal := Finset.univ.biUnion fun j : n ↦
    ((Finset.univ.erase j).powersetCard s).image fun T ↦
      (⟨∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)|,
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩ : NNReal)
  refine le_antisymm ?_ ?_
  · refine cumulativeCoherence_le_of_forall (NNReal.coe_nonneg _) fun j T hj hT ↦ ?_
    have hsub : T ⊆ Finset.univ.erase j := fun ℓ hℓ ↦
      Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hℓ hj, Finset.mem_univ ℓ⟩
    have hcard_erase : s ≤ (Finset.univ.erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
      omega
    obtain ⟨T', hTT', hT'sub, hT's⟩ := Finset.exists_subsuperset_card_eq hsub hT hcard_erase
    have hle : ∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)| ≤
        ∑ ℓ ∈ T', |dotProduct (W.col j) (W.col ℓ)| :=
      Finset.sum_le_sum_of_subset_of_nonneg hTT' fun _ _ _ ↦ abs_nonneg _
    let x' : NNReal := ⟨∑ ℓ ∈ T', |dotProduct (W.col j) (W.col ℓ)|,
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
    have hx' : x' ∈ S_eq := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_image.mpr ⟨T', Finset.mem_powersetCard.mpr ⟨hT'sub, hT's⟩, rfl⟩⟩
    exact hle.trans (NNReal.coe_le_coe.mpr (Finset.le_sup (f := id) hx'))
  · rw [cumulativeCoherence_def]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x hx ↦ ?_)
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hx_img⟩
    rcases Finset.mem_image.mp hx_img with ⟨T, hT_pow, rfl⟩
    rcases Finset.mem_powersetCard.mp hT_pow with ⟨hT_sub, hT_card⟩
    have hj : j ∉ T := fun hjT ↦ (Finset.mem_erase.mp (hT_sub hjT)).1 rfl
    have hle := sum_abs_dotProduct_col_le_cumulativeCoherence W j hj hT_card.le
    rw [cumulativeCoherence_def] at hle
    exact NNReal.coe_le_coe.mp hle

end CumulativeCoherenceAPI

/-! ### 2. Moore–Penrose least-squares representation of OMP residuals -/

section MoorePenroseOMP

private lemma mulVec_submatrix_eq_sum {m n : Type*} (W : Matrix m n ℝ) (S : Finset n)
    (x_S : S → ℝ) :
    (W.submatrix id (Subtype.val : S → n)) *ᵥ x_S = ∑ j : S, x_S j • W.col j.1 := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- `colSpan W S` equals `Matrix.colSubspace (W.submatrix id Subtype.val)`
(`PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection`). -/
theorem colSpan_eq_colSubspace_submatrix {m n : Type*} (W : Matrix m n ℝ) (S : Finset n) :
    colSpan W S = Matrix.colSubspace (W.submatrix id (Subtype.val : S → n)) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [colSpan_def, Submodule.span_le]
    rintro v ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Matrix.mem_colSubspace_iff]
    refine ⟨fun p : S ↦ if p.1 = j then 1 else 0, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun p _ hp ↦ by simp [show p.1 ≠ j from fun h ↦ hp (Subtype.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  · intro v hv
    obtain ⟨x_S, rfl⟩ := (Matrix.mem_colSubspace_iff _ v).mp hv
    rw [mulVec_submatrix_eq_sum]
    have htoLp : ∀ T : Finset S,
        (WithLp.toLp 2 (∑ j ∈ T, x_S j • W.col j.1) : EuclideanSpace ℝ m) =
          ∑ j ∈ T, x_S j • (WithLp.toLp 2 (W.col j.1) : EuclideanSpace ℝ m) := by
      intro T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert j T hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, WithLp.toLp_add, WithLp.toLp_smul, ih]
    rw [htoLp Finset.univ, colSpan_def]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, j.2, rfl⟩)

/-- Canonical Moore–Penrose pseudoinverse formula for the OMP residual:
`ompResidual W y b S = (y - b) - W_S *ᵥ W_S.pinvLsCoeffs (y - b)`. -/
theorem ompResidual_eq_sub_mulVec_pinvLsCoeffs {m n : Type*} [Fintype m]
    (W : Matrix m n ℝ) (y b : m → ℝ) (S : Finset n) :
    ompResidual W y b S =
      (y - b) -
        (W.submatrix id (Subtype.val : S → n)) *ᵥ
          (W.submatrix id (Subtype.val : S → n)).pinvLsCoeffs (y - b) := by
  rw [ompResidual_def, colSpan_eq_colSubspace_submatrix, Matrix.starProjection_colSubspace_eq,
    Matrix.orthColProjMatrix_mulVec_eq]
  rfl

/-- Literal Moore–Penrose formula matching Algorithm 1 lines 5–6:
`ompResidual W y b S = (y - b) - W_S *ᵥ (W_S.pinv *ᵥ (y - b))`. -/
theorem ompResidual_eq_sub_mulVec_pinv {m n : Type*} [Fintype m]
    (W : Matrix m n ℝ) (y b : m → ℝ) (S : Finset n) :
    ompResidual W y b S =
      (y - b) -
        (W.submatrix id (Subtype.val : S → n)) *ᵥ
          ((W.submatrix id (Subtype.val : S → n)).pinv *ᵥ (y - b)) := by
  rw [ompResidual_eq_sub_mulVec_pinvLsCoeffs, Matrix.pinvLsCoeffs_def]

/-- Orthogonal column-range projector formula (`BasisPursuit.colRangeProj`) for the OMP residual:
`ompResidual W y b S = (y - b) - Matrix.colRangeProj W_S *ᵥ (y - b)`. -/
theorem ompResidual_eq_sub_colRangeProj {m n : Type*} [Fintype m]
    (W : Matrix m n ℝ) (y b : m → ℝ) (S : Finset n) :
    ompResidual W y b S =
      (y - b) - Matrix.colRangeProj (W.submatrix id (Subtype.val : S → n)) *ᵥ (y - b) := by
  rw [ompResidual_eq_sub_mulVec_pinv, Matrix.colRangeProj_def, Matrix.mulVec_mulVec]

@[simp, grind =]
theorem ompResidual_empty {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (y b : m → ℝ) :
    ompResidual W y b ∅ = y - b := by
  have hbot : colSpan W (∅ : Finset n) = ⊥ := by
    rw [colSpan_def, Finset.coe_empty, Set.image_empty, Submodule.span_empty]
  simp [ompResidual_def, hbot]

private lemma dotProduct_eq_euclidean_inner {m : Type*} [Fintype m] (u v : m → ℝ) :
    dotProduct u v =
      @inner ℝ (EuclideanSpace ℝ m) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- The OMP residual `ompResidual W y b S` is orthogonal to every active dictionary column
`W.col j` with `j ∈ S`. -/
theorem dotProduct_col_ompResidual_eq_zero {m n : Type*} [Fintype m] (W : Matrix m n ℝ)
    (y b : m → ℝ) {S : Finset n} {j : n} (hj : j ∈ S) :
    dotProduct (W.col j) (ompResidual W y b S) = 0 := by
  rw [dotProduct_eq_euclidean_inner, real_inner_comm]
  have hmem : (WithLp.toLp 2 (W.col j) : EuclideanSpace ℝ m) ∈ colSpan W S := by
    rw [colSpan_def]
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  rw [ompResidual_def]
  exact Submodule.starProjection_inner_eq_zero (WithLp.toLp 2 (y - b)) _ hmem

private lemma mem_colSpan_iff_exists_supported_mulVec {m n : Type*} [Fintype n]
    (W : Matrix m n ℝ) (S : Finset n) (v : EuclideanSpace ℝ m) :
    v ∈ colSpan W S ↔
      ∃ x : n → ℝ, (∀ j ∉ S, x j = 0) ∧ v = WithLp.toLp 2 (W *ᵥ x) := by
  classical
  refine ⟨fun hv ↦ ?_, ?_⟩
  · rw [colSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
        rcases h with ⟨j₀, hj₀, rfl⟩
        refine ⟨fun j ↦ if j = j₀ then 1 else 0, fun j hj ↦ ?_, ?_⟩
        · have hne : j ≠ j₀ := fun h : j = j₀ ↦ hj (h ▸ hj₀)
          simp [hne]
        · ext i
          simp [Matrix.mulVec, dotProduct]
    | zero => exact ⟨0, fun _ _ ↦ rfl, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
        rcases h₁ with ⟨x₁, hx₁, rfl⟩
        rcases h₂ with ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, fun j hj ↦ by simp [hx₁ j hj, hx₂ j hj],
          by rw [Matrix.mulVec_add, WithLp.toLp_add]⟩
    | smul c _ _ h₁ =>
        rcases h₁ with ⟨x₁, hx₁, rfl⟩
        exact ⟨c • x₁, fun j hj ↦ by simp [hx₁ j hj],
          by rw [Matrix.mulVec_smul, WithLp.toLp_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    have hmul : W *ᵥ x = ∑ j ∈ S, x j • W.col j := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.col_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · intro j _ hj; rw [hx j hj, MulZeroClass.mul_zero]
    have htoLp : ∀ T : Finset n,
        (WithLp.toLp 2 (∑ j ∈ T, x j • W.col j) : EuclideanSpace ℝ m) =
          ∑ j ∈ T, x j • (WithLp.toLp 2 (W.col j) : EuclideanSpace ℝ m) := by
      intro T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert j T hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, WithLp.toLp_add,
            WithLp.toLp_smul, ih]
    rw [hmul, htoLp S, colSpan_def]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Least-squares representation of `ompResidual`: for every active support `S`, there exists
`x_hat ∈ ℝ^n` vanishing outside `S` such that `ompResidual W y b S = (y - b) - W *ᵥ x_hat` and
`x_hat` minimizes `‖(y - b) - W *ᵥ z‖_2` over all `z` supported on `S`. -/
theorem exists_supported_sub_mulVec_eq_ompResidual {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (y b : m → ℝ) (S : Finset n) :
    ∃ x_hat : n → ℝ, (∀ j ∉ S, x_hat j = 0) ∧
      ompResidual W y b S = (y - b) - W *ᵥ x_hat ∧
      ∀ z : n → ℝ, (∀ j ∉ S, z j = 0) →
        Matrix.vecL2Norm ((y - b) - W *ᵥ x_hat) ≤ Matrix.vecL2Norm ((y - b) - W *ᵥ z) := by
  set u : EuclideanSpace ℝ m := WithLp.toLp 2 (y - b)
  set p : EuclideanSpace ℝ m := (colSpan W S).starProjection u
  have hp_mem : p ∈ colSpan W S := Submodule.starProjection_apply_mem (colSpan W S) u
  obtain ⟨x_hat, hx_hat_supp, hp_eq⟩ :=
    (mem_colSpan_iff_exists_supported_mulVec W S p).mp hp_mem
  refine ⟨x_hat, hx_hat_supp, ?_, fun z hz ↦ ?_⟩
  · rw [ompResidual_def]
    change WithLp.ofLp (u - p) = (y - b) - W *ᵥ x_hat
    rw [hp_eq]; rfl
  · have hw_mem : (WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ m) ∈ colSpan W S :=
      (mem_colSpan_iff_exists_supported_mulVec W S _).mpr ⟨z, hz, rfl⟩
    set w : EuclideanSpace ℝ m := WithLp.toLp 2 (W *ᵥ z)
    have hnorm_p : Matrix.vecL2Norm ((y - b) - W *ᵥ x_hat) = ‖u - p‖ := by
      rw [Matrix.vecL2Norm_eq_norm_toLp, WithLp.toLp_sub, ← hp_eq]
    have hnorm_w : Matrix.vecL2Norm ((y - b) - W *ᵥ z) = ‖u - w‖ := by
      rw [Matrix.vecL2Norm_eq_norm_toLp, WithLp.toLp_sub]
    rw [hnorm_p, hnorm_w]
    have horth : ⟪u - p, p - w⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero u (p - w) ((colSpan W S).sub_mem hp_mem hw_mem)
    have hpyth : ‖u - w‖ ^ 2 = ‖u - p‖ ^ 2 + ‖p - w‖ ^ 2 := by
      have hsplit : u - w = (u - p) + (p - w) := by abel
      rw [hsplit, norm_add_sq_real, horth]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖p - w‖])

/-- In the noiseless model `y = b + W *ᵥ x_star`, whenever `S` contains `sparseSupport x_star`,
the OMP residual vanishes. -/
theorem ompResidual_noiseless_eq_zero_of_sparseSupport_subset {m n : Type*} [Fintype m]
    [Fintype n] (W : Matrix m n ℝ) (b : m → ℝ) {x_star : n → ℝ} {S : Finset n}
    (hsub : Matrix.sparseSupport x_star ⊆ S) :
    ompResidual W (b + W *ᵥ x_star) b S = 0 := by
  have hsupp : ∀ j ∉ S, x_star j = 0 := fun j hj ↦
    not_not.mp fun hne ↦ hj (hsub (Matrix.mem_sparseSupport_iff.mpr hne))
  have hmem : (WithLp.toLp 2 (W *ᵥ x_star) : EuclideanSpace ℝ m) ∈ colSpan W S :=
    (mem_colSpan_iff_exists_supported_mulVec W S _).mpr ⟨x_star, hsupp, rfl⟩
  rw [ompResidual_def, add_sub_cancel_left, Submodule.starProjection_eq_self_iff.mpr hmem,
    sub_self, WithLp.ofLp_zero]

end MoorePenroseOMP

/-! ### 3. OMP trace existence and Tropp's exact support recovery theorem -/

section TroppOMPRecovery

private lemma exists_isOMPSelection {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (r : m → ℝ) {S : Finset n} (hS : S.card < Fintype.card n) :
    ∃ j_star : n, IsOMPSelection W r S j_star := by
  classical
  have hne : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  obtain ⟨j_star, hj_mem, hj_max⟩ :=
    Finset.exists_max_image Sᶜ (fun j ↦ |dotProduct (W.col j) r|) hne
  exact ⟨j_star, isOMPSelection_iff.mpr
    ⟨Finset.mem_compl.mp hj_mem, fun j hj ↦ hj_max j (Finset.mem_compl.mpr hj)⟩⟩

private lemma isOMPTrace_card_eq {m n : Type*} [Fintype m] {W : Matrix m n ℝ} {y b : m → ℝ}
    {t : ℕ} {S : ℕ → Finset n} (h : IsOMPTrace W y b t S) :
    ∀ q ≤ t, (S q).card = q := by
  classical
  rw [isOMPTrace_iff] at h
  intro q
  induction q with
  | zero => intro _; rw [h.1, Finset.card_empty]
  | succ q ih =>
      intro hq
      obtain ⟨j_star, hsel, hSnext⟩ := h.2 q (Nat.lt_of_succ_le hq)
      rw [hSnext, Finset.card_insert_of_notMem (isOMPSelection_iff.mp hsel).1,
        ih (Nat.le_of_succ_le hq)]

private lemma isOMPTrace_mono {m n : Type*} [Fintype m] {W : Matrix m n ℝ} {y b : m → ℝ}
    {t : ℕ} {S : ℕ → Finset n} (h : IsOMPTrace W y b t S) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ≤ q₂) (hq₂ : q₂ ≤ t) : S q₁ ⊆ S q₂ := by
  classical
  rw [isOMPTrace_iff] at h
  induction q₂ with
  | zero =>
      have h0 : q₁ = 0 := Nat.eq_zero_of_le_zero hq₁
      subst h0
      exact Finset.Subset.rfl
  | succ q₂ ih =>
      rcases Nat.lt_or_eq_of_le hq₁ with hlt | rfl
      · have hsub := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hq₂)
        obtain ⟨j_star, _, hSnext⟩ := h.2 q₂ (Nat.lt_of_succ_le hq₂)
        rw [hSnext]
        exact hsub.trans (Finset.subset_insert _ _)
      · exact Finset.Subset.rfl

/-- For any horizon $t \le |n|$, there exists a valid $t$-step OMP execution trace. -/
theorem exists_isOMPTrace {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (y b : m → ℝ) {t : ℕ} (ht : t ≤ Fintype.card n) :
    ∃ S : ℕ → Finset n, IsOMPTrace W y b t S := by
  classical
  induction t with
  | zero =>
      exact ⟨fun _ ↦ ∅, isOMPTrace_iff.mpr ⟨rfl, fun _ hq ↦ (Nat.not_lt_zero _ hq).elim⟩⟩
  | succ t ih =>
      obtain ⟨S, hS⟩ := ih (Nat.le_of_succ_le ht)
      have hcard : (S t).card < Fintype.card n := by
        rw [isOMPTrace_card_eq hS t le_rfl]; exact Nat.lt_of_succ_le ht
      obtain ⟨j_star, hsel⟩ := exists_isOMPSelection W (ompResidual W y b (S t)) hcard
      let S' : ℕ → Finset n := fun q ↦ if q = t + 1 then insert j_star (S t) else S q
      rw [isOMPTrace_iff] at hS
      refine ⟨S', isOMPTrace_iff.mpr ⟨by simp [S', hS.1], fun q hq ↦ ?_⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
      · obtain ⟨j_q, hsel_q, hnext_q⟩ := hS.2 q hlt
        have h1 : q ≠ t + 1 := by omega
        have h2 : q ≠ t := by omega
        exact ⟨j_q, by simpa [S', h1] using hsel_q, by simpa [S', h1, h2] using hnext_q⟩
      · have h1 : q ≠ q + 1 := by omega
        exact ⟨j_star, by simpa [S', h1] using hsel, by simp [S']⟩

private lemma dotProduct_col_mulVec_of_support_subset {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) (j : n) {T : Finset n} {u : n → ℝ} (hu : ∀ ℓ ∉ T, u ℓ = 0) :
    dotProduct (W.col j) (W *ᵥ u) = ∑ ℓ ∈ T, u ℓ * dotProduct (W.col j) (W.col ℓ) := by
  classical
  have hcol : W *ᵥ u = fun i ↦ ∑ ℓ ∈ T, u ℓ * W i ℓ := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _
    · intro ℓ _ hℓ; rw [hu ℓ hℓ, MulZeroClass.mul_zero]
  rw [hcol, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.col_apply]; ring

/-- Tropp's cumulative-coherence greedy selection step: if $W$ has unit-$\ell_2$ columns and
$\mu_1(k; W) + \mu_1(k - 1; W) < 1$, then for every $k$-sparse vector `x_star` and every strict
subset $S \subsetneq \mathrm{supp}(x_\star)$, any greedy OMP pick `j_star` against
`ompResidual W (b + W *ᵥ x_star) b S` belongs to `Matrix.sparseSupport x_star`. -/
theorem isOMPSelection_mem_sparseSupport {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix m n ℝ} (hunit : ∀ j : n, Matrix.vecL2Norm (W.col j) = 1) {k : ℕ}
    (hcoh : cumulativeCoherence k W + cumulativeCoherence (k - 1) W < 1)
    (b : m → ℝ) {x_star : n → ℝ} (hx : Matrix.IsSparseVec k x_star)
    {S : Finset n} (hsub : S ⊆ Matrix.sparseSupport x_star)
    (hne : S ≠ Matrix.sparseSupport x_star)
    {j_star : n} (hsel : IsOMPSelection W (ompResidual W (b + W *ᵥ x_star) b S) S j_star) :
    j_star ∈ Matrix.sparseSupport x_star := by
  classical
  set T : Finset n := Matrix.sparseSupport x_star
  have hT_card : T.card ≤ k := Matrix.isSparseVec_iff_card_sparseSupport_le.mp hx
  obtain ⟨x_hat, hx_hat_supp, hr_eq, _⟩ :=
    exists_supported_sub_mulVec_eq_ompResidual W (b + W *ᵥ x_star) b S
  set r : m → ℝ := ompResidual W (b + W *ᵥ x_star) b S
  rw [add_sub_cancel_left, ← Matrix.mulVec_sub] at hr_eq
  set u : n → ℝ := x_star - x_hat
  change r = W *ᵥ u at hr_eq
  have hu_supp : ∀ ℓ ∉ T, u ℓ = 0 := fun ℓ hℓ ↦ by
    have hx0 : x_star ℓ = 0 := not_not.mp fun h ↦ hℓ (Matrix.mem_sparseSupport_iff.mpr h)
    have hxh0 : x_hat ℓ = 0 := hx_hat_supp ℓ fun hS ↦ hℓ (hsub hS)
    simp [u, hx0, hxh0]
  have hdiff_ne : (T \ S).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
  obtain ⟨j₁, hj₁⟩ := hdiff_ne
  rcases Finset.mem_sdiff.mp hj₁ with ⟨hj₁T, hj₁S⟩
  have hu_j₁_pos : 0 < |u j₁| := by
    have hxh0 : x_hat j₁ = 0 := hx_hat_supp j₁ hj₁S
    have hxs : x_star j₁ ≠ 0 := Matrix.mem_sparseSupport_iff.mp hj₁T
    simp [u, hxh0, hxs]
  obtain ⟨j₀, hj₀T, hj₀_max⟩ :=
    Finset.exists_max_image T (fun ℓ ↦ |u ℓ|) ⟨j₁, hj₁T⟩
  have hu_j₀_pos : 0 < |u j₀| := hu_j₁_pos.trans_le (hj₀_max j₁ hj₁T)
  have hcol_self : dotProduct (W.col j₀) (W.col j₀) = 1 := by
    rw [← Matrix.vecL2NormSq_eq_dotProduct, ← Matrix.sq_vecL2Norm, hunit j₀, one_pow]
  have herase_card : (T.erase j₀).card ≤ k - 1 := by
    have := Finset.card_erase_of_mem hj₀T; omega
  have hj₀_not_erase : j₀ ∉ T.erase j₀ := Finset.notMem_erase j₀ T
  have hcorr_j₀_split : dotProduct (W.col j₀) r =
      u j₀ + ∑ ℓ ∈ T.erase j₀, u ℓ * dotProduct (W.col j₀) (W.col ℓ) := by
    rw [hr_eq, dotProduct_col_mulVec_of_support_subset W j₀ hu_supp,
      ← Finset.add_sum_erase T _ hj₀T, hcol_self, mul_one]
  have hrem_bound : |∑ ℓ ∈ T.erase j₀, u ℓ * dotProduct (W.col j₀) (W.col ℓ)| ≤
      |u j₀| * cumulativeCoherence (k - 1) W := by
    calc |∑ ℓ ∈ T.erase j₀, u ℓ * dotProduct (W.col j₀) (W.col ℓ)|
      _ ≤ ∑ ℓ ∈ T.erase j₀, |u ℓ * dotProduct (W.col j₀) (W.col ℓ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ℓ ∈ T.erase j₀, |u ℓ| * |dotProduct (W.col j₀) (W.col ℓ)| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ ℓ ∈ T.erase j₀, |u j₀| * |dotProduct (W.col j₀) (W.col ℓ)| :=
          Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_right
            (hj₀_max ℓ (Finset.mem_of_mem_erase hℓ)) (abs_nonneg _)
      _ = |u j₀| * ∑ ℓ ∈ T.erase j₀, |dotProduct (W.col j₀) (W.col ℓ)| := by
          rw [← Finset.mul_sum]
      _ ≤ |u j₀| * cumulativeCoherence (k - 1) W :=
          mul_le_mul_of_nonneg_left
            (sum_abs_dotProduct_col_le_cumulativeCoherence W j₀ hj₀_not_erase herase_card)
            hu_j₀_pos.le
  have hcorr_j₀_lower : |u j₀| * (1 - cumulativeCoherence (k - 1) W) ≤
      |dotProduct (W.col j₀) r| := by
    have htri := abs_add_le (dotProduct (W.col j₀) r)
      (-(∑ ℓ ∈ T.erase j₀, u ℓ * dotProduct (W.col j₀) (W.col ℓ)))
    rw [hcorr_j₀_split, add_neg_cancel_right, abs_neg, ← hcorr_j₀_split] at htri
    linarith
  have hj₀_not_S : j₀ ∉ S := fun hj₀S ↦ by
    have hzero : dotProduct (W.col j₀) r = 0 :=
      dotProduct_col_ompResidual_eq_zero W (b + W *ᵥ x_star) b hj₀S
    rw [hzero, abs_zero] at hcorr_j₀_lower
    have hpos : 0 < 1 - cumulativeCoherence (k - 1) W := by
      linarith [cumulativeCoherence_nonneg k W]
    nlinarith [mul_pos hu_j₀_pos hpos]
  by_contra hj_star_not_T
  have hcorr_jstar_upper : |dotProduct (W.col j_star) r| ≤
      |u j₀| * cumulativeCoherence k W := by
    rw [hr_eq, dotProduct_col_mulVec_of_support_subset W j_star hu_supp]
    calc |∑ ℓ ∈ T, u ℓ * dotProduct (W.col j_star) (W.col ℓ)|
      _ ≤ ∑ ℓ ∈ T, |u ℓ * dotProduct (W.col j_star) (W.col ℓ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ℓ ∈ T, |u ℓ| * |dotProduct (W.col j_star) (W.col ℓ)| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ ℓ ∈ T, |u j₀| * |dotProduct (W.col j_star) (W.col ℓ)| :=
          Finset.sum_le_sum fun ℓ hℓ ↦
            mul_le_mul_of_nonneg_right (hj₀_max ℓ hℓ) (abs_nonneg _)
      _ = |u j₀| * ∑ ℓ ∈ T, |dotProduct (W.col j_star) (W.col ℓ)| := by
          rw [← Finset.mul_sum]
      _ ≤ |u j₀| * cumulativeCoherence k W :=
          mul_le_mul_of_nonneg_left
            (sum_abs_dotProduct_col_le_cumulativeCoherence W j_star hj_star_not_T hT_card)
            hu_j₀_pos.le
  have hsel_le : |dotProduct (W.col j₀) r| ≤ |dotProduct (W.col j_star) r| :=
    (isOMPSelection_iff.mp hsel).2 j₀ hj₀_not_S
  have hcomb : |u j₀| * (1 - cumulativeCoherence (k - 1) W) ≤
      |u j₀| * cumulativeCoherence k W :=
    (hcorr_j₀_lower.trans hsel_le).trans hcorr_jstar_upper
  have hle_coh : 1 - cumulativeCoherence (k - 1) W ≤ cumulativeCoherence k W :=
    le_of_mul_le_mul_left hcomb hu_j₀_pos
  linarith

/-- Tropp's cumulative-coherence exact support recovery theorem for OMP: if $W$ has unit-$\ell_2$
columns and $\mu_1(k; W) + \mu_1(k - 1; W) < 1$, then for every $k$-sparse vector `x_star` in the
noiseless model `y = b + W *ᵥ x_star`, any OMP trace recovers
`S (Matrix.sparseSupport x_star).card = Matrix.sparseSupport x_star` with zero residual in
`|\mathrm{supp}(x_\star)|` steps. -/
theorem omp_exact_support_recovery_of_cumulativeCoherence {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix m n ℝ} (hunit : ∀ j : n, Matrix.vecL2Norm (W.col j) = 1) {k : ℕ}
    (hcoh : cumulativeCoherence k W + cumulativeCoherence (k - 1) W < 1)
    (b : m → ℝ) {x_star : n → ℝ} (hx : Matrix.IsSparseVec k x_star)
    {S : ℕ → Finset n}
    (htrace : IsOMPTrace W (b + W *ᵥ x_star) b (Matrix.sparseSupport x_star).card S) :
    S (Matrix.sparseSupport x_star).card = Matrix.sparseSupport x_star ∧
      ompResidual W (b + W *ᵥ x_star) b (S (Matrix.sparseSupport x_star).card) = 0 := by
  classical
  set T : Finset n := Matrix.sparseSupport x_star
  have hsub_all : ∀ q ≤ T.card, S q ⊆ T := by
    intro q
    induction q with
    | zero => intro _; rw [(isOMPTrace_iff.mp htrace).1]; exact Finset.empty_subset T
    | succ q ih =>
        intro hq
        have hlt : q < T.card := Nat.lt_of_succ_le hq
        have hsub_q : S q ⊆ T := ih (Nat.le_of_succ_le hq)
        have hcard_q : (S q).card = q := isOMPTrace_card_eq htrace q (Nat.le_of_succ_le hq)
        have hne_q : S q ≠ T := fun heq ↦ hlt.ne (hcard_q.symm.trans (congrArg Finset.card heq))
        obtain ⟨j_star, hsel, hSnext⟩ := (isOMPTrace_iff.mp htrace).2 q hlt
        have hj_mem : j_star ∈ T :=
          isOMPSelection_mem_sparseSupport hunit hcoh b hx hsub_q hne_q hsel
        rw [hSnext]
        exact Finset.insert_subset_iff.mpr ⟨hj_mem, hsub_q⟩
  have hST : S T.card = T :=
    Finset.eq_of_subset_of_card_le (hsub_all T.card le_rfl)
      (isOMPTrace_card_eq htrace T.card le_rfl).ge
  exact ⟨hST, ompResidual_noiseless_eq_zero_of_sparseSupport_subset W b hST.symm.subset⟩

/-- Exact $k$-step OMP support recovery for vectors `x_star` of exact support cardinality
`|\mathrm{supp}(x_\star)| = k` under $\mu_1(k; W) + \mu_1(k - 1; W) < 1$. -/
theorem omp_exact_support_recovery_card_eq {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix m n ℝ} (hunit : ∀ j : n, Matrix.vecL2Norm (W.col j) = 1) {k : ℕ}
    (hcoh : cumulativeCoherence k W + cumulativeCoherence (k - 1) W < 1)
    (b : m → ℝ) {x_star : n → ℝ} (hx : (Matrix.sparseSupport x_star).card = k)
    {S : ℕ → Finset n} (htrace : IsOMPTrace W (b + W *ᵥ x_star) b k S) :
    S k = Matrix.sparseSupport x_star ∧
      ompResidual W (b + W *ᵥ x_star) b (S k) = 0 := by
  have hsp : Matrix.IsSparseVec k x_star :=
    Matrix.isSparseVec_iff_card_sparseSupport_le.mpr hx.le
  rw [← hx] at htrace ⊢
  exact omp_exact_support_recovery_of_cumulativeCoherence hunit hcoh b hsp htrace

/-- Exact $k$-step residual vanishing for any $k$-sparse vector `x_star` (with
$|\mathrm{supp}(x_\star)| \le k$): any $k$-step OMP trace contains `sparseSupport x_star` inside
`S k` and has zero residual at step `k`. -/
theorem omp_exact_support_subset_of_isSparseVec {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix m n ℝ} (hunit : ∀ j : n, Matrix.vecL2Norm (W.col j) = 1) {k : ℕ}
    (hcoh : cumulativeCoherence k W + cumulativeCoherence (k - 1) W < 1)
    (b : m → ℝ) {x_star : n → ℝ} (hx : Matrix.IsSparseVec k x_star)
    {S : ℕ → Finset n} (htrace : IsOMPTrace W (b + W *ᵥ x_star) b k S) :
    Matrix.sparseSupport x_star ⊆ S k ∧ ompResidual W (b + W *ᵥ x_star) b (S k) = 0 := by
  have hcard : (Matrix.sparseSupport x_star).card ≤ k :=
    Matrix.isSparseVec_iff_card_sparseSupport_le.mp hx
  have htrace_sub : IsOMPTrace W (b + W *ᵥ x_star) b (Matrix.sparseSupport x_star).card S := by
    rw [isOMPTrace_iff] at htrace ⊢
    exact ⟨htrace.1, fun q hq ↦ htrace.2 q (lt_of_lt_of_le hq hcard)⟩
  obtain ⟨hrec, _⟩ :=
    omp_exact_support_recovery_of_cumulativeCoherence hunit hcoh b hx htrace_sub
  have hsub : Matrix.sparseSupport x_star ⊆ S k := by
    rw [← hrec]
    exact isOMPTrace_mono htrace hcard le_rfl
  exact ⟨hsub, ompResidual_noiseless_eq_zero_of_sparseSupport_subset W b hsub⟩

end TroppOMPRecovery

end Papers.arxiv_2607_01799
