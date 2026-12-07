module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26459.FullDenseValidation
import Papers.arxiv_2609_26459.C4SymmetryCount
import Papers.arxiv_2609_26459.CircularCutoutSpectrum

/-!
# Repeated-Eigenvalue Truncation Ambiguity and $C_4$-Symmetric Domains

Formalizes the truncation-ambiguity phenomenon and $C_4$-symmetry mechanism from Section 3 of
`arXiv:2609.26459` (`lines 427--440`):

1. **Truncation ambiguity for repeated eigenvalues**:
   `IsSubspaceSplittingAmbiguity`, `IsTopMSplittingAmbiguity`,
   `orthogonal_eigenvectors_truncation_ambiguity`, and
   `repeated_eigenvalue_truncation_ambiguity` prove that whenever `λ_m = λ_{m+1}` straddles
   truncation rank `m` (or an eigenspace has multiplicity `≥ 2`), two distinct `m`-dimensional
   top-`m` eigensubspaces `U₁, U₂` achieve the optimal top-`m` Rayleigh trace and
   `normalizedResidualNorm = 0` while attaining `U₁.maxPrincipalAngle U₂ = π / 2`.
   `exists_straddling_rank_of_finrank_eigenspace_ge_two` and
   `eigenspace_ge_two_truncation_ambiguity` bridge any multiplicity `≥ 2` eigenspace directly to a
   straddling truncation rank `0 < m < |I|`.
2. **$C_4$-symmetry multiplicity & straddling-rank count**: building on `C4SymmetryCount.lean` and
   `CircularCutoutSpectrum.lean`, `TensorGrid.rot90Idx`, `TensorGrid.rot90Idx_sq_fixedPointFree`,
   `TensorGrid.grid48x48_c4_multiplicity_ge_two`,
   `TensorGrid.circularCutoutMask_c4_multiplicity_ge_two`,
   `TensorGrid.grid48x48_exists_truncation_ambiguity`,
   `TensorGrid.circularCutoutMask_exists_truncation_ambiguity`,
   `TensorGrid.grid48x48_straddling_count_ge_576`,
   `TensorGrid.circularCutoutMask_straddling_count_ge_464`, and
   `TensorGrid.circularCutoutMask_rank6_truncation_ambiguity` prove multiplicity `≥ 2`, `≥ 576`
   straddling ranks on `grid48x48` (`2304` cells), `≥ 464` straddling ranks on
   `circularCutoutMask` (`1856` cells, `ℓ = 0.15`), and the certified rank-`6` straddling
   degeneracy `λ_6 = λ_7` (`126 ≤ λ_5`, `100 ≤ λ_7 = λ_6 ≤ 117`) on `circularCutoutMask`,
   realizing `IsTopMSplittingAmbiguity` at `m = 6`.
3. **Closed-form straddling & Full-Dense validation witnesses**:
   `TensorGrid.grid2x2_squaredExpKernel_ambiguity` (`m = 2`,
   `λ₁ = (1+p)^2 > λ₂ = λ₃ = 1 - p^2 > λ₄ = (1-p)^2`),
   `TensorGrid.grid2x2_squaredExpKernel_table1_validation_witness`,
   `TensorGrid.grid2x2_squaredExpKernel_fullDense_validation_witness`, and
   `finThree_toeplitz_repeated_eigenvalue_ambiguity` (`T = ![![2,1,1],[1,2,1],[1,1,2]]`).

## Main declarations

- `IsSubspaceSplittingAmbiguity`, `IsTopMSplittingAmbiguity`,
  `orthogonal_eigenvectors_truncation_ambiguity`, `repeated_eigenvalue_truncation_ambiguity`,
  `exists_straddling_rank_of_finrank_eigenspace_ge_two`,
  `eigenspace_ge_two_truncation_ambiguity`.
- `TensorGrid.rot90Idx`, `TensorGrid.rot90Idx_sq_fixedPointFree`,
  `TensorGrid.stationaryCovMatrix_rot90Idx_of_radial`,
  `TensorGrid.grid48x48_c4_multiplicity_ge_two`,
  `TensorGrid.circularCutoutMask_c4_multiplicity_ge_two`,
  `TensorGrid.grid48x48_exists_truncation_ambiguity`,
  `TensorGrid.circularCutoutMask_exists_truncation_ambiguity`,
  `TensorGrid.grid48x48_straddling_count_ge_576`,
  `TensorGrid.circularCutoutMask_straddling_count_ge_464`,
  `TensorGrid.circularCutoutMask_rank6_truncation_ambiguity`.
- `TensorGrid.grid2x2_squaredExpKernel_ambiguity`,
  `TensorGrid.grid2x2_squaredExpKernel_table1_validation_witness`,
  `TensorGrid.grid2x2_squaredExpKernel_fullDense_validation_witness`,
  `finThree_toeplitz_repeated_eigenvalue_ambiguity`.

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 3 (lines 427--440, and Table 1 `---` principal
  angles).

## Formalization Notes

For the concrete `1856 × 1856` `circularCutoutMask` matrix, exact $C_4$ representation theory proves
unconditionally that `circularCutoutMask` has at least `464 = 1856 / 4` distinct straddling
truncation ranks `0 < m < 1856` (`circularCutoutMask_straddling_count_ge_464`), and
`circularCutoutMask_rank6_truncation_ambiguity` (via `CircularCutoutSpectrum.lean`) certifies
unconditionally under standard Lean axioms that the `1856 × 1856` Gaussian covariance matrix
(`ℓ = 0.15`) satisfies `126 ≤ λ₅` and `100 ≤ λ₇ = λ₆ ≤ 117`, so `λ₆ = λ₇` straddles truncation
rank `m = 6` and realizes `IsTopMSplittingAmbiguity` (`maxPrincipalAngle = π / 2`), matching
Section 3 (`lines 431--434`). Closed-form straddling ambiguity at `m = 2` is also certified directly
on `grid2x2` and on the `3 × 3` symmetric Toeplitz matrix.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

/-! ### 1. Repeated-Eigenvalue Truncation Ambiguity -/

section TruncationAmbiguity

/-- Two `m`-dimensional `K`-invariant subspaces `U₁ = span (range b ∪ {u₁})` and
`U₂ = span (range b ∪ {u₂})` split a repeated eigenspace at eigenvalue `μ` with positive
normalization `0 < lam₁`: `u₁, u₂` are orthogonal unit eigenvectors of `K` at `μ` (`‖u₁‖ = 1`,
`‖u₂‖ = 1`, `⟪u₁, u₂⟫_ℝ = 0`, `K *ᵥ u₁ = μ • u₁`, `K *ᵥ u₂ = μ • u₂`), both have zero
`normalizedResidualNorm` against `lam₁`, `U₁ ≠ U₂`, and `U₁.maxPrincipalAngle U₂ = π / 2`. -/
@[expose] def IsSubspaceSplittingAmbiguity {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (m : ℕ) (b : Fin (m - 1) → EuclideanSpace ℝ I)
    (u₁ u₂ : EuclideanSpace ℝ I) (μ lam₁ : ℝ) : Prop :=
  let U₁ := Submodule.span ℝ (Set.range b ∪ {u₁})
  let U₂ := Submodule.span ℝ (Set.range b ∪ {u₂})
  0 < lam₁ ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫_ℝ = 0 ∧
    K *ᵥ u₁.ofLp = μ • u₁.ofLp ∧ K *ᵥ u₂.ofLp = μ • u₂.ofLp ∧
    Module.finrank ℝ U₁ = m ∧ Module.finrank ℝ U₂ = m ∧
    (∀ x ∈ U₁, K.toEuclideanLin x ∈ U₁) ∧ (∀ x ∈ U₂, K.toEuclideanLin x ∈ U₂) ∧
    normalizedResidualNorm K lam₁ μ u₁ = 0 ∧ normalizedResidualNorm K lam₁ μ u₂ = 0 ∧
    U₁ ≠ U₂ ∧ U₁.maxPrincipalAngle U₂ = Real.pi / 2

theorem isSubspaceSplittingAmbiguity_def {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (m : ℕ) (b : Fin (m - 1) → EuclideanSpace ℝ I)
    (u₁ u₂ : EuclideanSpace ℝ I) (μ lam₁ : ℝ) :
    IsSubspaceSplittingAmbiguity K m b u₁ u₂ μ lam₁ ↔
      let U₁ := Submodule.span ℝ (Set.range b ∪ {u₁})
      let U₂ := Submodule.span ℝ (Set.range b ∪ {u₂})
      0 < lam₁ ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫_ℝ = 0 ∧
        K *ᵥ u₁.ofLp = μ • u₁.ofLp ∧ K *ᵥ u₂.ofLp = μ • u₂.ofLp ∧
        Module.finrank ℝ U₁ = m ∧ Module.finrank ℝ U₂ = m ∧
        (∀ x ∈ U₁, K.toEuclideanLin x ∈ U₁) ∧ (∀ x ∈ U₂, K.toEuclideanLin x ∈ U₂) ∧
        normalizedResidualNorm K lam₁ μ u₁ = 0 ∧ normalizedResidualNorm K lam₁ μ u₂ = 0 ∧
        U₁ ≠ U₂ ∧ U₁.maxPrincipalAngle U₂ = Real.pi / 2 := Iff.rfl

theorem isSubspaceSplittingAmbiguity_iff {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (m : ℕ) (b : Fin (m - 1) → EuclideanSpace ℝ I)
    (u₁ u₂ : EuclideanSpace ℝ I) (μ lam₁ : ℝ) :
    IsSubspaceSplittingAmbiguity K m b u₁ u₂ μ lam₁ ↔
      let U₁ := Submodule.span ℝ (Set.range b ∪ {u₁})
      let U₂ := Submodule.span ℝ (Set.range b ∪ {u₂})
      0 < lam₁ ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫_ℝ = 0 ∧
        K *ᵥ u₁.ofLp = μ • u₁.ofLp ∧ K *ᵥ u₂.ofLp = μ • u₂.ofLp ∧
        Module.finrank ℝ U₁ = m ∧ Module.finrank ℝ U₂ = m ∧
        (∀ x ∈ U₁, K.toEuclideanLin x ∈ U₁) ∧ (∀ x ∈ U₂, K.toEuclideanLin x ∈ U₂) ∧
        normalizedResidualNorm K lam₁ μ u₁ = 0 ∧ normalizedResidualNorm K lam₁ μ u₂ = 0 ∧
        U₁ ≠ U₂ ∧ U₁.maxPrincipalAngle U₂ = Real.pi / 2 := Iff.rfl

/-- Top-`m` spectral straddling ambiguity for `K` (`hH : K.IsHermitian`) at eigenvalue `μ` and
truncation rank `0 < m < |I|`: the sorted eigenvalues at indices `m - 1` and `m` both equal `μ`,
swapping the `m`-th and `(m + 1)`-st basis eigenvectors realizes `IsSubspaceSplittingAmbiguity`,
and both bases achieve the optimal top-`m` Rayleigh trace `∑ k : Fin m, λ_k`. -/
@[expose] def IsTopMSplittingAmbiguity {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hH : K.IsHermitian) (m : ℕ) (hmN : m < Fintype.card I)
    (μ lam₁ : ℝ) : Prop :=
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let u₁ := hH.eigenvectorBasis (e ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩)
  let u₂ := hH.eigenvectorBasis (e ⟨m, hmN⟩)
  let b : Fin (m - 1) → EuclideanSpace ℝ I :=
    fun j ↦ hH.eigenvectorBasis (e ⟨j.1, j.isLt.trans_le ((Nat.sub_le m 1).trans hmN.le)⟩)
  0 < m ∧
    hH.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩ = μ ∧
    hH.eigenvalues₀ ⟨m, hmN⟩ = μ ∧
    IsSubspaceSplittingAmbiguity K m b u₁ u₂ μ lam₁ ∧
    ((∑ j : Fin (m - 1), ⟪b j, K.toEuclideanLin (b j)⟫_ℝ) + ⟪u₁, K.toEuclideanLin u₁⟫_ℝ =
      ∑ k : Fin m, hH.eigenvalues₀ ⟨k, k.isLt.trans hmN⟩) ∧
    ((∑ j : Fin (m - 1), ⟪b j, K.toEuclideanLin (b j)⟫_ℝ) + ⟪u₂, K.toEuclideanLin u₂⟫_ℝ =
      ∑ k : Fin m, hH.eigenvalues₀ ⟨k, k.isLt.trans hmN⟩)

theorem isTopMSplittingAmbiguity_def {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hH : K.IsHermitian) (m : ℕ) (hmN : m < Fintype.card I)
    (μ lam₁ : ℝ) :
    IsTopMSplittingAmbiguity K hH m hmN μ lam₁ ↔
      let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
      let u₁ := hH.eigenvectorBasis (e ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩)
      let u₂ := hH.eigenvectorBasis (e ⟨m, hmN⟩)
      let b : Fin (m - 1) → EuclideanSpace ℝ I :=
        fun j ↦ hH.eigenvectorBasis (e ⟨j.1, j.isLt.trans_le ((Nat.sub_le m 1).trans hmN.le)⟩)
      0 < m ∧
        hH.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩ = μ ∧
        hH.eigenvalues₀ ⟨m, hmN⟩ = μ ∧
        IsSubspaceSplittingAmbiguity K m b u₁ u₂ μ lam₁ ∧
        ((∑ j : Fin (m - 1), ⟪b j, K.toEuclideanLin (b j)⟫_ℝ) + ⟪u₁, K.toEuclideanLin u₁⟫_ℝ =
          ∑ k : Fin m, hH.eigenvalues₀ ⟨k, k.isLt.trans hmN⟩) ∧
        ((∑ j : Fin (m - 1), ⟪b j, K.toEuclideanLin (b j)⟫_ℝ) + ⟪u₂, K.toEuclideanLin u₂⟫_ℝ =
          ∑ k : Fin m, hH.eigenvalues₀ ⟨k, k.isLt.trans hmN⟩) := Iff.rfl

theorem isTopMSplittingAmbiguity_iff {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hH : K.IsHermitian) (m : ℕ) (hmN : m < Fintype.card I)
    (μ lam₁ : ℝ) :
    IsTopMSplittingAmbiguity K hH m hmN μ lam₁ ↔
      let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
      let u₁ := hH.eigenvectorBasis (e ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩)
      let u₂ := hH.eigenvectorBasis (e ⟨m, hmN⟩)
      let b : Fin (m - 1) → EuclideanSpace ℝ I :=
        fun j ↦ hH.eigenvectorBasis (e ⟨j.1, j.isLt.trans_le ((Nat.sub_le m 1).trans hmN.le)⟩)
      0 < m ∧
        hH.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩ = μ ∧
        hH.eigenvalues₀ ⟨m, hmN⟩ = μ ∧
        IsSubspaceSplittingAmbiguity K m b u₁ u₂ μ lam₁ ∧
        ((∑ j : Fin (m - 1), ⟪b j, K.toEuclideanLin (b j)⟫_ℝ) + ⟪u₁, K.toEuclideanLin u₁⟫_ℝ =
          ∑ k : Fin m, hH.eigenvalues₀ ⟨k, k.isLt.trans hmN⟩) ∧
        ((∑ j : Fin (m - 1), ⟪b j, K.toEuclideanLin (b j)⟫_ℝ) + ⟪u₂, K.toEuclideanLin u₂⟫_ℝ =
          ∑ k : Fin m, hH.eigenvalues₀ ⟨k, k.isLt.trans hmN⟩) := Iff.rfl

/-- **Orthogonal-eigenvector truncation ambiguity**: given `0 < lam₁`, an orthonormal set `b` of
`m - 1` eigenvectors of `K`, and two orthogonal unit eigenvectors `u₁, u₂` orthogonal to `b`
sharing eigenvalue `μ`, `U₁ = span (range b ∪ {u₁})` and `U₂ = span (range b ∪ {u₂})` satisfy
`IsSubspaceSplittingAmbiguity K m b u₁ u₂ μ lam₁`. -/
theorem orthogonal_eigenvectors_truncation_ambiguity {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} {m : ℕ} (hm : 0 < m) (b : Fin (m - 1) → EuclideanSpace ℝ I)
    (hb : Orthonormal ℝ b) {ν : Fin (m - 1) → ℝ}
    (hb_eig : ∀ j, K.toEuclideanLin (b j) = ν j • b j)
    {u₁ u₂ : EuclideanSpace ℝ I} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (horth : ⟪u₁, u₂⟫_ℝ = 0)
    (hb₁ : ∀ j, ⟪b j, u₁⟫_ℝ = 0) (hb₂ : ∀ j, ⟪b j, u₂⟫_ℝ = 0)
    {μ : ℝ} (hKu₁ : K *ᵥ u₁.ofLp = μ • u₁.ofLp) (hKu₂ : K *ᵥ u₂.ofLp = μ • u₂.ofLp)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) :
    IsSubspaceSplittingAmbiguity K m b u₁ u₂ μ lam₁ := by
  dsimp only [IsSubspaceSplittingAmbiguity]
  set U₁ := Submodule.span ℝ (Set.range b ∪ {u₁})
  set U₂ := Submodule.span ℝ (Set.range b ∪ {u₂})
  have hdim_of_orth : ∀ (u : EuclideanSpace ℝ I), ‖u‖ = 1 → (∀ j, ⟪b j, u⟫_ℝ = 0) →
      Module.finrank ℝ (Submodule.span ℝ (Set.range b ∪ {u})) = m := fun u hu hbu ↦ by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    let g : Fin (m' + 1) → EuclideanSpace ℝ I := Fin.snoc b u
    have hg_orth : Orthonormal ℝ g := orthonormal_iff_ite.mpr fun i j ↦ by
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [g, hu]
      · simp only [g, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
        exact (real_inner_comm (b j') u).trans (hbu j')
      · simp only [g, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last i', ↓reduceIte]
        exact hbu i'
      · have hij : i'.castSucc = j'.castSucc ↔ i' = j' := (Fin.castSucc_injective _).eq_iff
        simpa [g, hij] using orthonormal_iff_ite.mp hb i' j'
    have hrange : Set.range g = Set.range b ∪ {u} := by
      rw [Fin.range_snoc]; ext x; simp
    rw [← hrange, finrank_span_eq_card hg_orth.linearIndependent, Fintype.card_fin]
  have hinv_of : ∀ (u : EuclideanSpace ℝ I), K *ᵥ u.ofLp = μ • u.ofLp →
      ∀ x ∈ Submodule.span ℝ (Set.range b ∪ {u}),
        K.toEuclideanLin x ∈ Submodule.span ℝ (Set.range b ∪ {u}) := by
    intro u hu_eig x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩ | hy_eq
      · rw [hb_eig j]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨j, rfl⟩))
      · have hKu : K.toEuclideanLin u = μ • u := WithLp.ofLp_injective 2 hu_eig
        rw [Set.mem_singleton_iff.mp hy_eq, hKu]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
    | zero => simp
    | add _ _ _ _ hx1 hx2 => rw [map_add]; exact Submodule.add_mem _ hx1 hx2
    | smul c _ _ hx1 => rw [map_smul]; exact Submodule.smul_mem _ c hx1
  have hu₁_U₁ : u₁ ∈ U₁ := Submodule.subset_span (Or.inr rfl)
  have hu₁_perp : u₁ ∈ U₂ᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩ | rfl
      · exact hb₁ j
      · rw [real_inner_comm]; exact horth
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hgap : U₁.projectionGap U₂ = 1 := by
    refine le_antisymm (U₁.projectionGap_le_one U₂) ?_
    have h1 : ‖U₂ᗮ.starProjection u₁‖ ≤ U₁.directedProjectionGap U₂ * ‖u₁‖ :=
      (Submodule.directedProjectionGap_le_iff U₁ U₂ (U₁.directedProjectionGap_nonneg U₂)).1
        le_rfl u₁ hu₁_U₁
    rw [Submodule.starProjection_eq_self_iff.mpr hu₁_perp, hu₁, mul_one] at h1
    exact h1.trans (U₁.directedProjectionGap_le_projectionGap U₂)
  have hne : U₁ ≠ U₂ := fun heq ↦ by
    have h0 := inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal U₂ u₁).mp hu₁_perp u₁ (heq ▸ hu₁_U₁))
    rw [h0, norm_zero] at hu₁; exact zero_ne_one hu₁
  refine ⟨hlam₁, hu₁, hu₂, horth, hKu₁, hKu₂, hdim_of_orth u₁ hu₁ hb₁,
    hdim_of_orth u₂ hu₂ hb₂, hinv_of u₁ hKu₁, hinv_of u₂ hKu₂,
    normalizedResidualNorm_eigenvector hlam₁ hKu₁,
    normalizedResidualNorm_eigenvector hlam₁ hKu₂, hne, ?_⟩
  rw [Submodule.maxPrincipalAngle_def, hgap, Real.arcsin_one]

/-- **Repeated-eigenvalue truncation ambiguity (`arXiv:2609.26459`, lines 427--440)**: whenever
`0 < lam₁` and a symmetric matrix `K` has `λ_m = λ_{m+1}`
(`hH.eigenvalues₀ ⟨m-1, _⟩ = hH.eigenvalues₀ ⟨m, _⟩`), `K` satisfies
`IsTopMSplittingAmbiguity K hH m hmN μ lam₁` (realizing `IsSubspaceSplittingAmbiguity` and the
optimal top-`m` Rayleigh trace). -/
theorem repeated_eigenvalue_truncation_ambiguity {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsSymm) {m : ℕ} (hm : 0 < m) (hmN : m < Fintype.card I)
    (hH : K.IsHermitian := isHermitian_iff_isSymm.mpr hK)
    (hstraddle : hH.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩ =
      hH.eigenvalues₀ ⟨m, hmN⟩) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) :
    IsTopMSplittingAmbiguity K hH m hmN
      (hH.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩) lam₁ := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let u₁ : EuclideanSpace ℝ I := hH.eigenvectorBasis (e ⟨m - 1, by omega⟩)
  let u₂ : EuclideanSpace ℝ I := hH.eigenvectorBasis (e ⟨m, hmN⟩)
  let b : Fin (m - 1) → EuclideanSpace ℝ I := fun j ↦ hH.eigenvectorBasis (e ⟨j, by omega⟩)
  let μ := hH.eigenvalues₀ ⟨m - 1, by omega⟩
  have hb_orth : Orthonormal ℝ b :=
    hH.eigenvectorBasis.orthonormal.comp _ fun j₁ j₂ h ↦
      Fin.ext (by simpa using congrArg Fin.val (e.injective h))
  have heig_val : ∀ k : Fin (Fintype.card I),
      K *ᵥ (hH.eigenvectorBasis (e k)).ofLp =
        hH.eigenvalues₀ k • (hH.eigenvectorBasis (e k)).ofLp := fun k ↦ by
    simpa [Matrix.IsHermitian.eigenvalues, e] using hH.mulVec_eigenvectorBasis (e k)
  have heig_lin : ∀ k : Fin (Fintype.card I),
      K.toEuclideanLin (hH.eigenvectorBasis (e k)) =
        hH.eigenvalues₀ k • hH.eigenvectorBasis (e k) := fun k ↦
    WithLp.ofLp_injective 2 (heig_val k)
  have horth_12 : ⟪u₁, u₂⟫_ℝ = 0 := hH.eigenvectorBasis.orthonormal.2 fun h ↦ by
    have := congrArg Fin.val (e.injective h); simp at this; omega
  have hb₁ : ∀ j, ⟪b j, u₁⟫_ℝ = 0 := fun j ↦ hH.eigenvectorBasis.orthonormal.2 fun h ↦ by
    have := congrArg Fin.val (e.injective h); simp at this; omega
  have hb₂ : ∀ j, ⟪b j, u₂⟫_ℝ = 0 := fun j ↦ hH.eigenvectorBasis.orthonormal.2 fun h ↦ by
    have := congrArg Fin.val (e.injective h); simp at this; omega
  have hKu₁ : K *ᵥ u₁.ofLp = μ • u₁.ofLp := heig_val ⟨m - 1, by omega⟩
  have hKu₂ : K *ᵥ u₂.ofLp = μ • u₂.ofLp := by
    have h := heig_val ⟨m, hmN⟩; rw [← hstraddle] at h; exact h
  have hamb := orthogonal_eigenvectors_truncation_ambiguity hm b hb_orth
    (fun j ↦ heig_lin ⟨j, by omega⟩) (hH.eigenvectorBasis.orthonormal.1 _)
    (hH.eigenvectorBasis.orthonormal.1 _) horth_12 hb₁ hb₂ hKu₁ hKu₂ hlam₁
  have hray_sum : ∀ u : EuclideanSpace ℝ I, ‖u‖ = 1 → K *ᵥ u.ofLp = μ • u.ofLp →
      (∑ j : Fin (m - 1), ⟪b j, K.toEuclideanLin (b j)⟫_ℝ) + ⟪u, K.toEuclideanLin u⟫_ℝ =
        ∑ k : Fin m, hH.eigenvalues₀ ⟨k, k.isLt.trans hmN⟩ := fun u hu hKu ↦ by
    have hb_term : ∀ j : Fin (m - 1), ⟪b j, K.toEuclideanLin (b j)⟫_ℝ =
        hH.eigenvalues₀ ⟨j, by omega⟩ := fun j ↦ by
      rw [heig_lin ⟨j, by omega⟩, inner_smul_right, real_inner_self_eq_norm_sq, hb_orth.1 j,
        one_pow, mul_one]
    have hu_term : ⟪u, K.toEuclideanLin u⟫_ℝ = μ := by
      rw [show K.toEuclideanLin u = μ • u from WithLp.ofLp_injective 2 hKu, inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    simp_rw [hb_term, hu_term]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Fin.sum_univ_castSucc]; simp [μ]
  exact ⟨hm, rfl, hstraddle.symm, hamb,
    hray_sum u₁ (hH.eigenvectorBasis.orthonormal.1 _) hKu₁,
    hray_sum u₂ (hH.eigenvectorBasis.orthonormal.1 _) hKu₂⟩

/-- **Multiplicity-to-straddling bridge**: whenever a symmetric matrix `K : Matrix I I ℝ` has an
eigenvalue `μ` with `2 ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ)`, there
exists a truncation rank `0 < m < Fintype.card I` where the sorted spectrum repeats `μ` across
`m - 1` and `m` (`hH.eigenvalues₀ ⟨m - 1, _⟩ = μ ∧ hH.eigenvalues₀ ⟨m, _⟩ = μ`). -/
theorem exists_straddling_rank_of_finrank_eigenspace_ge_two {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsSymm) {μ : ℝ}
    (hmult : 2 ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ)) :
    ∃ (hH : K.IsHermitian) (m : ℕ) (_ : 0 < m) (hmN : m < Fintype.card I),
      hH.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmN⟩ = μ ∧
        hH.eigenvalues₀ ⟨m, hmN⟩ = μ := by
  let hH : K.IsHermitian := isHermitian_iff_isSymm.mpr hK
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let b : Fin (Fintype.card I) → EuclideanSpace ℝ I := fun k ↦ hH.eigenvectorBasis (e k)
  let S : Finset (Fin (Fintype.card I)) := Finset.univ.filter fun k ↦ hH.eigenvalues₀ k = μ
  have heig_lin : ∀ k, K.toEuclideanLin (b k) = hH.eigenvalues₀ k • b k := fun k ↦ by
    refine WithLp.ofLp_injective 2 ?_
    simpa [b, Matrix.IsHermitian.eigenvalues, e] using hH.mulVec_eigenvectorBasis (e k)
  have hle : Module.End.eigenspace K.toEuclideanLin μ ≤
      Submodule.span ℝ (Set.range fun k : S ↦ b k.1) := by
    intro x hx
    have hKx : K.toEuclideanLin x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    have hzero : ∀ k ∉ S, ⟪b k, x⟫_ℝ = 0 := fun k hk ↦ by
      have hne : hH.eigenvalues₀ k ≠ μ := by
        simpa [S, Finset.mem_filter, Finset.mem_univ, true_and] using hk
      have hsym : ⟪K.toEuclideanLin (b k), x⟫_ℝ = ⟪b k, K.toEuclideanLin x⟫_ℝ :=
        (isSymmetric_toEuclideanLin_iff.mpr hH) (b k) x
      rw [heig_lin k, hKx, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
      have hmul : (hH.eigenvalues₀ k - μ) * ⟪b k, x⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    have hrepr : x = ∑ k : Fin (Fintype.card I), ⟪b k, x⟫_ℝ • b k := by
      have hs := (hH.eigenvectorBasis.sum_repr' x).symm
      exact hs.trans (Fintype.sum_equiv e
        (fun k ↦ ⟪b k, x⟫_ℝ • b k)
        (fun r ↦ ⟪hH.eigenvectorBasis r, x⟫_ℝ • hH.eigenvectorBasis r) fun _ ↦ rfl).symm
    have hsum_eq : ∑ k : Fin (Fintype.card I), ⟪b k, x⟫_ℝ • b k =
        ∑ k ∈ S, ⟪b k, x⟫_ℝ • b k := by
      rw [← Finset.sum_add_sum_compl S]
      have hc : ∑ k ∈ Sᶜ, ⟪b k, x⟫_ℝ • b k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        rw [hzero k (Finset.mem_compl.mp hk), zero_smul]
      rw [hc, add_zero]
    rw [hrepr, hsum_eq]
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
  have hdim_le :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : S ↦ b k.1)) ≤ S.card := by
    change Set.finrank ℝ (Set.range fun k : S ↦ b k.1) ≤ S.card
    simpa only [Fintype.card_coe] using
      (finrank_range_le_card (b := fun k : S ↦ b k.1))
  have hS_ge2 : 1 < S.card := by
    have := (hmult.trans (Submodule.finrank_mono hle)).trans hdim_le
    omega
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp hS_ge2
  have hpair : ∃ p q : Fin (Fintype.card I), p ∈ S ∧ q ∈ S ∧ p < q := by
    rcases lt_trichotomy a c with hlt | heq | hgt
    · exact ⟨a, c, ha, hc, hlt⟩
    · exact False.elim (hac heq)
    · exact ⟨c, a, hc, ha, hgt⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := hpair
  have hp_eq : hH.eigenvalues₀ p = μ := (Finset.mem_filter.mp hp).2
  have hq_eq : hH.eigenvalues₀ q = μ := (Finset.mem_filter.mp hq).2
  have hmN : p.1 + 1 < Fintype.card I := lt_of_le_of_lt (Nat.succ_le_of_lt hpq) q.isLt
  have hm_pos : 0 < p.1 + 1 := Nat.succ_pos p.1
  let idx : Fin (Fintype.card I) := ⟨p.1 + 1, hmN⟩
  have hle_p : hH.eigenvalues₀ idx ≤ hH.eigenvalues₀ p :=
    hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_succ p.1))
  have hge_q : hH.eigenvalues₀ q ≤ hH.eigenvalues₀ idx :=
    hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hpq))
  have hidx_eq : hH.eigenvalues₀ idx = μ := le_antisymm (hle_p.trans_eq hp_eq) (hq_eq ▸ hge_q)
  have hp_idx : (⟨(p.1 + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hmN⟩ :
      Fin (Fintype.card I)) = p := Fin.ext (by simp)
  exact ⟨hH, p.1 + 1, hm_pos, hmN, hp_idx.symm ▸ hp_eq, hidx_eq⟩

/-- **Multiplicity-induced truncation ambiguity**: given `0 < lam₁`, any symmetric matrix `K`
having an eigenvalue `μ` of multiplicity `≥ 2` admits a straddling truncation rank `0 < m < |I|`
satisfying `IsTopMSplittingAmbiguity K hH m hmN μ lam₁`. -/
theorem eigenspace_ge_two_truncation_ambiguity {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsSymm) {μ : ℝ}
    (hmult : 2 ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ))
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) :
    ∃ (hH : K.IsHermitian) (m : ℕ) (_ : 0 < m) (hmN : m < Fintype.card I),
      IsTopMSplittingAmbiguity K hH m hmN μ lam₁ := by
  obtain ⟨hH, m, hm, hmN, hm1, hm2⟩ :=
    exists_straddling_rank_of_finrank_eigenspace_ge_two hK hmult
  have hamb := repeated_eigenvalue_truncation_ambiguity hK hm hmN hH (hm1.trans hm2.symm) hlam₁
  rw [hm1] at hamb
  exact ⟨hH, m, hm, hmN, hamb⟩

end TruncationAmbiguity

/-! ### 2. $C_4$-Symmetry Mechanism on Square and Masked Grids -/

section C4Symmetry

namespace TensorGrid

/-- Counterclockwise $90^\circ$ grid rotation `(i₀, i₁) ↦ (n - 1 - i₁, i₀)` on a square 2D
tensor grid (`grid.shape 0 = grid.shape 1`). -/
@[expose] def rot90Idx {grid : TensorGrid 2} (hshape : grid.shape 0 = grid.shape 1) :
    GridIdx grid ≃ GridIdx grid where
  toFun i k := match k with
    | ⟨0, _⟩ => Fin.cast hshape.symm (Fin.rev (i 1))
    | ⟨1, _⟩ => Fin.cast hshape (i 0)
  invFun i k := match k with
    | ⟨0, _⟩ => Fin.cast hshape.symm (i 1)
    | ⟨1, _⟩ => Fin.rev (Fin.cast hshape (i 0))
  left_inv i := funext fun k ↦ by fin_cases k <;> simp
  right_inv i := funext fun k ↦ by fin_cases k <;> simp

@[simp, grind =]
theorem rot90Idx_apply_zero {grid : TensorGrid 2} (hshape : grid.shape 0 = grid.shape 1)
    (i : GridIdx grid) : (rot90Idx hshape i 0 : ℕ) = grid.shape 1 - 1 - (i 1 : ℕ) := by
  simp only [rot90Idx, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_rev]; omega

@[simp, grind =]
theorem rot90Idx_apply_one {grid : TensorGrid 2} (hshape : grid.shape 0 = grid.shape 1)
    (i : GridIdx grid) : (rot90Idx hshape i 1 : ℕ) = (i 0 : ℕ) := rfl

/-- `rot90Idx` has order dividing `4`: `rot90Idx^[4] = id`. -/
theorem rot90Idx_pow_four {grid : TensorGrid 2} (hshape : grid.shape 0 = grid.shape 1)
    (i : GridIdx grid) :
    rot90Idx hshape (rot90Idx hshape (rot90Idx hshape (rot90Idx hshape i))) = i := by
  ext k; fin_cases k <;> simp [rot90Idx]

/-- Whenever `2 ≤ grid.shape 0`, `rot90Idx^2 ≠ id`. -/
theorem rot90Idx_sq_ne_id {grid : TensorGrid 2} (hshape : grid.shape 0 = grid.shape 1)
    (h2 : 2 ≤ grid.shape 0) :
    ∃ i : GridIdx grid, rot90Idx hshape (rot90Idx hshape i) ≠ i := by
  let i₀ : GridIdx grid := fun k ↦ ⟨0, grid.shape_pos k⟩
  refine ⟨i₀, fun h ↦ ?_⟩
  have hval := congrArg (fun x : GridIdx grid ↦ (x 0 : ℕ)) h
  simp only [rot90Idx_apply_zero, rot90Idx_apply_one, i₀, Nat.sub_zero] at hval; omega

/-- `rot90Idx` preserves Euclidean displacement norms on any square equispaced tensor grid. -/
theorem norm_cellPoint_sub_rot90Idx {grid : TensorGrid 2} (hshape : grid.shape 0 = grid.shape 1)
    (hsp : grid.spacing 0 = grid.spacing 1) (i j : GridIdx grid) :
    ‖WithLp.toLp 2 (grid.cellPoint (rot90Idx hshape i) - grid.cellPoint (rot90Idx hshape j))‖ =
      ‖WithLp.toLp 2 (grid.cellPoint i - grid.cellPoint j)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Pi.sub_apply, cellPoint_apply]
  have hcast : ∀ a : GridIdx grid,
      ((rot90Idx hshape a 0 : ℕ) : ℝ) = (grid.shape 1 - 1 : ℕ) - (a 1 : ℝ) := fun a ↦ by
    rw [rot90Idx_apply_zero, Nat.cast_sub (Nat.le_sub_one_of_lt (a 1).isLt)]
  rw [hcast i, hcast j, rot90Idx_apply_one, rot90Idx_apply_one, hsp]; ring

/-- Any radial stationary covariance matrix on a square equispaced tensor grid commutes with
`rot90Idx`. -/
theorem stationaryCovMatrix_rot90Idx_of_radial {grid : TensorGrid 2}
    (hshape : grid.shape 0 = grid.shape 1) (hsp : grid.spacing 0 = grid.spacing 1)
    {c : (Fin 2 → ℝ) → ℝ}
    (hc : ∀ x y : Fin 2 → ℝ, ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 y‖ → c x = c y)
    (i j : GridIdx grid) :
    grid.stationaryCovMatrix c (rot90Idx hshape i) (rot90Idx hshape j) =
      grid.stationaryCovMatrix c i j :=
  hc _ _ (norm_cellPoint_sub_rot90Idx hshape hsp i j)

/-- Specialization of `rot90Idx` invariance to `squaredExpKernel ℓ`. -/
theorem stationaryCovMatrix_rot90Idx_squaredExpKernel {grid : TensorGrid 2}
    (hshape : grid.shape 0 = grid.shape 1) (hsp : grid.spacing 0 = grid.spacing 1) (ℓ : ℝ)
    (i j : GridIdx grid) :
    grid.stationaryCovMatrix (squaredExpKernel ℓ) (rot90Idx hshape i) (rot90Idx hshape j) =
      grid.stationaryCovMatrix (squaredExpKernel ℓ) i j :=
  stationaryCovMatrix_rot90Idx_of_radial hshape hsp
    (fun x y hxy ↦ by simp only [squaredExpKernel_def, hxy]) i j

/-- `grid48x48` with `squaredExpKernel 0.15` (bounding box of Section 3 in `arXiv:2609.26459`)
necessarily possesses a repeated eigenvalue of multiplicity at least `2` by $C_4$ symmetry. -/
theorem grid48x48_c4_multiplicity_ge_two :
    let K := grid48x48.stationaryCovMatrix (squaredExpKernel 0.15)
    K.PosDef ∧ ∃ (μ : ℝ) (u : EuclideanSpace ℝ (GridIdx grid48x48)),
      let v : EuclideanSpace ℝ (GridIdx grid48x48) :=
        WithLp.toLp 2 (fun i ↦ u ((rot90Idx rfl).symm i))
      ‖u‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ K.toEuclideanLin u = μ • u ∧
      K.toEuclideanLin v = μ • v ∧
      2 ≤ Module.finrank ℝ (Module.End.eigenspace K.toEuclideanLin μ) := by
  intro K
  have h2 : 2 ≤ grid48x48.shape 0 := by rw [grid48x48_shape 0]; norm_num
  exact ⟨squaredExpKernel_posDef_stationaryCovMatrix grid48x48 (by norm_num),
    c4_exists_multiplicity_ge_two
      (stationaryCovMatrix_isSymm_of_even grid48x48 (squaredExpKernel_neg 0.15))
      (stationaryCovMatrix_rot90Idx_squaredExpKernel rfl rfl 0.15)
      (rot90Idx_pow_four rfl) (rot90Idx_sq_ne_id rfl h2)⟩

/-- On `grid48x48`, `circularCutoutMask` (`1856` cells) excludes the center `(23, 23)`, has a
strictly positive-definite masked covariance matrix `K_{ΩΩ}` for `squaredExpKernel 0.15`, and
admits a repeated eigenvalue of multiplicity at least `2` by restricted $C_4$ symmetry. -/
theorem circularCutoutMask_c4_multiplicity_ge_two :
    let i0 : GridIdx grid48x48 := fun k ↦ ⟨0, grid48x48.shape_pos k⟩
    let i23 : GridIdx grid48x48 :=
      fun k ↦ ⟨23, by rw [grid48x48_shape k]; decide⟩
    i0 ∈ circularCutoutMask ∧ i23 ∉ circularCutoutMask ∧
      let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
      K_mask.PosDef ∧ ∃ (μ : ℝ) (u : EuclideanSpace ℝ circularCutoutMask),
        K_mask.toEuclideanLin u = μ • u ∧ ‖u‖ = 1 ∧
        2 ≤ Module.finrank ℝ (Module.End.eigenspace K_mask.toEuclideanLin μ) := by
  classical
  let i0 : GridIdx grid48x48 := fun k ↦ ⟨0, grid48x48.shape_pos k⟩
  let i23 : GridIdx grid48x48 :=
    fun k ↦ ⟨23, by rw [grid48x48_shape k]; decide⟩
  have h00 : i0 ∈ circularCutoutMask := by rw [mem_circularCutoutMask]; simp [i0]
  have h23 : i23 ∉ circularCutoutMask := by rw [mem_circularCutoutMask]; simp [i23]
  let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
  have hpd : K_mask.PosDef := paper_table1_grids_posDef.2.2.2.2.2.2.1
  have hsymm : K_mask.IsSymm :=
    grid48x48.maskedCovMatrix_isSymm_of_even circularCutoutMask (squaredExpKernel_neg 0.15)
  have hKσ : ∀ i j : circularCutoutMask,
      K_mask (rot90CircularCutout i) (rot90CircularCutout j) = K_mask i j := fun i j ↦ by
    have hi1 : (i.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (i.1 1).isLt
    have hj1 : (j.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (j.1 1).isLt
    simp only [K_mask, maskedCovMatrix_apply, squaredExpKernel_def]
    have hnsq :
        ‖WithLp.toLp 2 (grid48x48.cellPoint (rot90CircularCutout i).1 -
            grid48x48.cellPoint (rot90CircularCutout j).1)‖ ^ 2 =
          ‖WithLp.toLp 2 (grid48x48.cellPoint i.1 - grid48x48.cellPoint j.1)‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Pi.sub_apply, cellPoint_apply,
        rot90CircularCutout_zero_val, rot90CircularCutout_one_val, grid48x48_spacing]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hnsq]
  have h4 : ∀ p : circularCutoutMask,
      rot90CircularCutout (rot90CircularCutout (rot90CircularCutout (rot90CircularCutout p))) =
        p := fun p ↦ by
    apply Subtype.ext; ext k
    have hi0 : (p.1 0).val < 48 := by rw [← grid48x48_shape 0]; exact (p.1 0).isLt
    have hi1 : (p.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (p.1 1).isLt
    fin_cases k <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, rot90CircularCutout_zero_val,
        rot90CircularCutout_one_val] <;> omega
  have h2 : ∃ p : circularCutoutMask, rot90CircularCutout (rot90CircularCutout p) ≠ p :=
    ⟨⟨i0, h00⟩, fun heq ↦ by
      have hv := congrArg (fun q : circularCutoutMask ↦ (q.1 0).val) heq
      simp [i0] at hv⟩
  obtain ⟨μ, u, hu_norm, _, hu_eig, _, hdim⟩ :=
    c4_exists_multiplicity_ge_two hsymm hKσ h4 h2
  exact ⟨h00, h23, hpd, μ, u, hu_eig, hu_norm, hdim⟩

private lemma posDef_eigenvalues₀_pos {I : Type*} [Fintype I] [DecidableEq I] {K : Matrix I I ℝ}
    (hpd : K.PosDef) (hH : K.IsHermitian) (j : Fin (Fintype.card I)) :
    0 < hH.eigenvalues₀ j := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heq : hH.eigenvalues₀ j = hpd.isHermitian.eigenvalues (e j) := by
    change hH.eigenvalues₀ j = hpd.isHermitian.eigenvalues₀ (e.symm (e j))
    rw [Equiv.symm_apply_apply]
  rw [heq]
  exact hpd.eigenvalues_pos (e j)

/-- **Straddling truncation ambiguity on `grid48x48`**: by $C_4$ symmetry, `grid48x48` with
`squaredExpKernel 0.15` admits a truncation rank `0 < m < 2304` satisfying
`IsTopMSplittingAmbiguity` normalized by its strictly positive leading eigenvalue `λ₁ > 0`. -/
theorem grid48x48_exists_truncation_ambiguity :
    let K := grid48x48.stationaryCovMatrix (squaredExpKernel 0.15)
    K.PosDef ∧ ∃ (μ : ℝ) (hH : K.IsHermitian) (m : ℕ) (hm : 0 < m)
      (hmN : m < Fintype.card (GridIdx grid48x48)),
      0 < hH.eigenvalues₀ ⟨0, hm.trans hmN⟩ ∧
        IsTopMSplittingAmbiguity K hH m hmN μ (hH.eigenvalues₀ ⟨0, hm.trans hmN⟩) := by
  classical
  obtain ⟨hpd, μ, -, -, -, -, -, hmult⟩ := grid48x48_c4_multiplicity_ge_two
  obtain ⟨hH, m, hm, hmN, hm1, hm2⟩ := exists_straddling_rank_of_finrank_eigenspace_ge_two
    (grid48x48.stationaryCovMatrix_isSymm_of_even (squaredExpKernel_neg 0.15)) hmult
  have hlam₁ : 0 < hH.eigenvalues₀ ⟨0, hm.trans hmN⟩ :=
    posDef_eigenvalues₀_pos hpd hH ⟨0, hm.trans hmN⟩
  have hamb := repeated_eigenvalue_truncation_ambiguity
    (grid48x48.stationaryCovMatrix_isSymm_of_even (squaredExpKernel_neg 0.15))
    hm hmN hH (hm1.trans hm2.symm) hlam₁
  rw [hm1] at hamb
  exact ⟨hpd, μ, hH, m, hm, hmN, hlam₁, hamb⟩

/-- **Straddling truncation ambiguity on `circularCutoutMask` (`arXiv:2609.26459`, lines
427--440)**: the `1856`-cell circular-cutout covariance matrix `K_mask` with `squaredExpKernel 0.15`
is positive definite and admits a truncation rank `0 < m < 1856` satisfying
`IsTopMSplittingAmbiguity` normalized by its strictly positive leading eigenvalue `λ₁ > 0`. -/
theorem circularCutoutMask_exists_truncation_ambiguity :
    let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
    K_mask.PosDef ∧ ∃ (μ : ℝ) (hH : K_mask.IsHermitian) (m : ℕ) (hm : 0 < m)
      (hmN : m < Fintype.card circularCutoutMask),
      0 < hH.eigenvalues₀ ⟨0, hm.trans hmN⟩ ∧
        IsTopMSplittingAmbiguity K_mask hH m hmN μ (hH.eigenvalues₀ ⟨0, hm.trans hmN⟩) := by
  classical
  obtain ⟨-, -, hpd, μ, -, -, -, hmult⟩ := circularCutoutMask_c4_multiplicity_ge_two
  obtain ⟨hH, m, hm, hmN, hm1, hm2⟩ := exists_straddling_rank_of_finrank_eigenspace_ge_two
    (grid48x48.maskedCovMatrix_isSymm_of_even circularCutoutMask (squaredExpKernel_neg 0.15))
    hmult
  have hlam₁ : 0 < hH.eigenvalues₀ ⟨0, hm.trans hmN⟩ :=
    posDef_eigenvalues₀_pos hpd hH ⟨0, hm.trans hmN⟩
  have hamb := repeated_eigenvalue_truncation_ambiguity
    (grid48x48.maskedCovMatrix_isSymm_of_even circularCutoutMask (squaredExpKernel_neg 0.15))
    hm hmN hH (hm1.trans hm2.symm) hlam₁
  rw [hm1] at hamb
  exact ⟨hpd, μ, hH, m, hm, hmN, hlam₁, hamb⟩

/-- On any even square 2D tensor grid (`Even (grid.shape 0)`), `rot90Idx^2` is fixed-point-free. -/
theorem rot90Idx_sq_fixedPointFree {grid : TensorGrid 2} (hshape : grid.shape 0 = grid.shape 1)
    (heven : Even (grid.shape 0)) (i : GridIdx grid) :
    rot90Idx hshape (rot90Idx hshape i) ≠ i := by
  intro h
  have hval := congrArg (fun x : GridIdx grid ↦ (x 0 : ℕ)) h
  simp only [rot90Idx_apply_zero, rot90Idx_apply_one] at hval
  obtain ⟨k, hk⟩ := heven
  have hi : (i 0 : ℕ) < grid.shape 0 := (i 0).isLt
  omega

private lemma rot90CircularCutout_sq_fixedPointFree (p : circularCutoutMask) :
    rot90CircularCutout (rot90CircularCutout p) ≠ p := by
  intro h
  have hv := congrArg (fun q : circularCutoutMask ↦ (q.1 0).val) h
  have hi0 : (p.1 0).val < 48 := by rw [← grid48x48_shape 0]; exact (p.1 0).isLt
  simp only [rot90CircularCutout_zero_val, rot90CircularCutout_one_val] at hv
  omega

/-- **Quantitative straddling count on `grid48x48`**: the `2304 × 2304` `grid48x48` covariance
matrix for `squaredExpKernel 0.15` is positive definite and possesses at least `576 = 2304 / 4`
distinct straddling truncation ranks `0 < m < 2304`, every one of which realizes
`IsTopMSplittingAmbiguity` normalized by `λ₁ > 0`. -/
theorem grid48x48_straddling_count_ge_576 :
    let K := grid48x48.stationaryCovMatrix (squaredExpKernel 0.15)
    K.PosDef ∧ ∃ (hH : K.IsHermitian),
      576 ≤ (Finset.univ.filter fun m : Fin (Fintype.card (GridIdx grid48x48)) ↦
        if h0 : 0 < m.1 then
          hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans m.isLt⟩ =
            hH.eigenvalues₀ m
        else False).card ∧
      ∀ m : Fin (Fintype.card (GridIdx grid48x48)), (h0 : 0 < m.1) →
        hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans m.isLt⟩ =
          hH.eigenvalues₀ m →
        IsTopMSplittingAmbiguity K hH m.1 m.isLt (hH.eigenvalues₀ m)
          (hH.eigenvalues₀ ⟨0, h0.trans m.isLt⟩) := by
  intro K
  have hpd := squaredExpKernel_posDef_stationaryCovMatrix grid48x48 (ℓ := (0.15 : ℝ)) (by norm_num)
  have hsymm := grid48x48.stationaryCovMatrix_isSymm_of_even (squaredExpKernel_neg 0.15)
  let hH : K.IsHermitian := isHermitian_iff_isSymm.mpr hsymm
  have heven : Even (grid48x48.shape 0) := ⟨24, by rw [grid48x48_shape 0]⟩
  have hcnt := c4_fixedPointFree_straddling_count hsymm hH
    (stationaryCovMatrix_rot90Idx_squaredExpKernel rfl rfl 0.15)
    (rot90Idx_pow_four rfl) (rot90Idx_sq_fixedPointFree rfl heven)
  have h576 : 576 ≤ Fintype.card (GridIdx grid48x48) / 4 := by
    rw [card_gridIdx, grid48x48_cellCount]
  refine ⟨hpd, hH, h576.trans hcnt, fun m h0 hstr ↦ ?_⟩
  have hlam₁ : 0 < hH.eigenvalues₀ ⟨0, h0.trans m.isLt⟩ :=
    posDef_eigenvalues₀_pos hpd hH ⟨0, h0.trans m.isLt⟩
  have hamb := repeated_eigenvalue_truncation_ambiguity hsymm h0 m.isLt hH hstr hlam₁
  rwa [hstr] at hamb

/-- **Quantitative straddling count on `circularCutoutMask` (`arXiv:2609.26459`, lines
427--440)**: the `1856`-cell circular-cutout covariance matrix `K_mask` with `squaredExpKernel 0.15`
is positive definite and possesses at least `464 = 1856 / 4` distinct straddling truncation ranks
`0 < m < 1856`, every one of which realizes `IsTopMSplittingAmbiguity` normalized by `λ₁ > 0`. -/
theorem circularCutoutMask_straddling_count_ge_464 :
    let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
    K_mask.PosDef ∧ ∃ (hH : K_mask.IsHermitian),
      464 ≤ (Finset.univ.filter fun m : Fin (Fintype.card circularCutoutMask) ↦
        if h0 : 0 < m.1 then
          hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans m.isLt⟩ =
            hH.eigenvalues₀ m
        else False).card ∧
      ∀ m : Fin (Fintype.card circularCutoutMask), (h0 : 0 < m.1) →
        hH.eigenvalues₀ ⟨m.1 - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans m.isLt⟩ =
          hH.eigenvalues₀ m →
        IsTopMSplittingAmbiguity K_mask hH m.1 m.isLt (hH.eigenvalues₀ m)
          (hH.eigenvalues₀ ⟨0, h0.trans m.isLt⟩) := by
  classical
  intro K_mask
  have hpd : K_mask.PosDef := paper_table1_grids_posDef.2.2.2.2.2.2.1
  have hsymm : K_mask.IsSymm :=
    grid48x48.maskedCovMatrix_isSymm_of_even circularCutoutMask (squaredExpKernel_neg 0.15)
  let hH : K_mask.IsHermitian := isHermitian_iff_isSymm.mpr hsymm
  have hKσ : ∀ i j : circularCutoutMask,
      K_mask (rot90CircularCutout i) (rot90CircularCutout j) = K_mask i j := fun i j ↦ by
    have hi1 : (i.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (i.1 1).isLt
    have hj1 : (j.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (j.1 1).isLt
    simp only [K_mask, maskedCovMatrix_apply, squaredExpKernel_def]
    have hnsq :
        ‖WithLp.toLp 2 (grid48x48.cellPoint (rot90CircularCutout i).1 -
            grid48x48.cellPoint (rot90CircularCutout j).1)‖ ^ 2 =
          ‖WithLp.toLp 2 (grid48x48.cellPoint i.1 - grid48x48.cellPoint j.1)‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Pi.sub_apply, cellPoint_apply,
        rot90CircularCutout_zero_val, rot90CircularCutout_one_val, grid48x48_spacing]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hnsq]
  have h4 : ∀ p : circularCutoutMask,
      rot90CircularCutout (rot90CircularCutout (rot90CircularCutout (rot90CircularCutout p))) =
        p := fun p ↦ by
    apply Subtype.ext; ext k
    have hi0 : (p.1 0).val < 48 := by rw [← grid48x48_shape 0]; exact (p.1 0).isLt
    have hi1 : (p.1 1).val < 48 := by rw [← grid48x48_shape 1]; exact (p.1 1).isLt
    fin_cases k <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, rot90CircularCutout_zero_val,
        rot90CircularCutout_one_val] <;> omega
  have hcnt := c4_fixedPointFree_straddling_count hsymm hH hKσ h4
    rot90CircularCutout_sq_fixedPointFree
  have h464 : 464 ≤ Fintype.card circularCutoutMask / 4 := by
    rw [Fintype.card_coe, card_circularCutoutMask]
  refine ⟨hpd, hH, h464.trans hcnt, fun m h0 hstr ↦ ?_⟩
  have hlam₁ : 0 < hH.eigenvalues₀ ⟨0, h0.trans m.isLt⟩ :=
    posDef_eigenvalues₀_pos hpd hH ⟨0, h0.trans m.isLt⟩
  have hamb := repeated_eigenvalue_truncation_ambiguity hsymm h0 m.isLt hH hstr hlam₁
  rwa [hstr] at hamb

/-- **Certified rank-6 truncation ambiguity on `circularCutoutMask` (`arXiv:2609.26459`,
lines 431--434)**: on the `1856`-cell circular-cutout covariance matrix `K_mask` with
`squaredExpKernel 0.15`, the eigenvalues satisfy `126 ≤ λ₅` and `100 ≤ λ₇ = λ₆ ≤ 117`, so
`λ₆ = λ₇` straddles truncation rank `m = 6` and realizes `IsTopMSplittingAmbiguity`
(`maxPrincipalAngle = π / 2`, zero normalized residual). -/
theorem circularCutoutMask_rank6_truncation_ambiguity :
    let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
    K_mask.PosDef ∧ ∃ (hH : K_mask.IsHermitian) (hmN : 6 < Fintype.card circularCutoutMask),
      126 ≤ hH.eigenvalues₀ ⟨4, by omega⟩ ∧
      hH.eigenvalues₀ ⟨5, by omega⟩ ≤ 117 ∧
      100 ≤ hH.eigenvalues₀ ⟨6, hmN⟩ ∧
      hH.eigenvalues₀ ⟨5, by omega⟩ = hH.eigenvalues₀ ⟨6, hmN⟩ ∧
      IsTopMSplittingAmbiguity K_mask hH 6 hmN (hH.eigenvalues₀ ⟨6, hmN⟩)
        (hH.eigenvalues₀ ⟨0, (Nat.zero_lt_succ 5).trans hmN⟩) := by
  intro K_mask
  obtain ⟨hpd, hH, hmN, h4, h5, h6, h56⟩ := circularCutoutMask_lambda6_eq_lambda7
  have hsymm : K_mask.IsSymm :=
    grid48x48.maskedCovMatrix_isSymm_of_even circularCutoutMask (squaredExpKernel_neg 0.15)
  have hlam₁ : 0 < hH.eigenvalues₀ ⟨0, (Nat.zero_lt_succ 5).trans hmN⟩ :=
    posDef_eigenvalues₀_pos hpd hH ⟨0, (Nat.zero_lt_succ 5).trans hmN⟩
  have hamb := repeated_eigenvalue_truncation_ambiguity hsymm (by decide : 0 < 6) hmN hH h56 hlam₁
  rw [h56] at hamb
  exact ⟨hpd, hH, hmN, h4, h5, h6, h56, hamb⟩

end TensorGrid
end C4Symmetry

/-! ### 3. Concrete Straddling-Truncation Witnesses -/

namespace TensorGrid

private def grid2x2IdxEquiv : GridIdx grid2x2 ≃ Fin 4 where
  toFun i := ⟨2 * (i 0 : ℕ) + (i 1 : ℕ), by
    have h0 : (i 0 : ℕ) < 2 := by simpa only [grid2x2_shape] using (i 0).isLt
    have h1 : (i 1 : ℕ) < 2 := by simpa only [grid2x2_shape] using (i 1).isLt
    omega⟩
  invFun k := fun a ↦ match a with
    | ⟨0, _⟩ => ⟨(k : ℕ) / 2, by change (k : ℕ) / 2 < grid2x2.shape 0; rw [grid2x2_shape]; omega⟩
    | ⟨1, _⟩ => ⟨(k : ℕ) % 2, by change (k : ℕ) % 2 < grid2x2.shape 1; rw [grid2x2_shape]; omega⟩
  left_inv i := funext fun a ↦ by
    have h0 : (i 0 : ℕ) < 2 := by simpa only [grid2x2_shape] using (i 0).isLt
    have h1 : (i 1 : ℕ) < 2 := by simpa only [grid2x2_shape] using (i 1).isLt
    fin_cases a <;> ext <;> dsimp <;> omega
  right_inv k := Fin.ext (by dsimp; omega)

private lemma grid2x2_cov_entry (ℓ : ℝ) (a b : Fin 4) :
    let p : ℝ := Real.exp (-1 / (2 * ℓ ^ 2))
    grid2x2.stationaryCovMatrix (squaredExpKernel ℓ)
        (grid2x2IdxEquiv.symm a) (grid2x2IdxEquiv.symm b) =
      (Matrix.of ![![1, p, p, p ^ 2], ![p, 1, p ^ 2, p],
        ![p, p ^ 2, 1, p], ![p ^ 2, p, p, 1]]) a b := by
  intro p
  have hnorm_sq : ∀ x y : GridIdx grid2x2,
      ‖WithLp.toLp 2 (grid2x2.cellPoint x - grid2x2.cellPoint y)‖ ^ 2 =
        ((x 0 : ℝ) - (y 0 : ℝ)) ^ 2 + ((x 1 : ℝ) - (y 1 : ℝ)) ^ 2 := fun x y ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, cellPoint_apply]
  have hp2 : Real.exp ((-1 + -1) / (2 * ℓ ^ 2)) = p ^ 2 := by
    rw [show (-1 + -1 : ℝ) / (2 * ℓ ^ 2) = ((2 : ℕ) : ℝ) * (-1 / (2 * ℓ ^ 2)) by norm_num; ring,
      Real.exp_nat_mul]
  have hp1 : Real.exp (-(1 : ℝ) / (2 * ℓ ^ 2)) = p := rfl
  have hpm1 : Real.exp (-((-1 : ℝ) ^ 2) / (2 * ℓ ^ 2)) = p := by norm_num [p]
  have hp2' : Real.exp (-((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / (2 * ℓ ^ 2)) = p ^ 2 := by
    simpa [one_pow] using hp2
  rw [stationaryCovMatrix_apply, squaredExpKernel_def, hnorm_sq]
  fin_cases a <;> fin_cases b <;>
    simp [grid2x2IdxEquiv, hp1, hp2]

private noncomputable def grid2x2Lift :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (GridIdx grid2x2) where
  toFun v := WithLp.toLp 2 (fun i ↦ v (grid2x2IdxEquiv i))
  invFun v := WithLp.toLp 2 (fun a ↦ v (grid2x2IdxEquiv.symm a))
  left_inv v := by ext a; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv grid2x2IdxEquiv _ _ fun _ ↦ rfl)

private noncomputable def grid2x2EigVecs : Fin 4 → EuclideanSpace ℝ (GridIdx grid2x2) :=
  fun k ↦ grid2x2Lift ((![
    (2⁻¹ : ℝ) • WithLp.toLp 2 ![1, 1, 1, 1],
    (√2)⁻¹ • WithLp.toLp 2 ![1, 0, 0, -1],
    (√2)⁻¹ • WithLp.toLp 2 ![0, 1, -1, 0],
    (2⁻¹ : ℝ) • WithLp.toLp 2 ![1, -1, -1, 1]] : Fin 4 → EuclideanSpace ℝ (Fin 4)) k)

private lemma grid2x2_squaredExpKernel_spectral {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let K := grid2x2.stationaryCovMatrix (squaredExpKernel ℓ)
    let hH := (squaredExpKernel_posDef_stationaryCovMatrix grid2x2 hℓ).isHermitian
    let p : ℝ := Real.exp (-1 / (2 * ℓ ^ 2))
    let μs : Fin 4 → ℝ := ![(1 + p) ^ 2, 1 - p ^ 2, 1 - p ^ 2, (1 - p) ^ 2]
    Orthonormal ℝ grid2x2EigVecs ∧
      (∀ k : Fin 4, K.toEuclideanLin (grid2x2EigVecs k) = μs k • grid2x2EigVecs k) ∧
      (∀ k : Fin 4, hH.eigenvalues₀
        ⟨k.1, by rw [card_gridIdx, grid2x2_cellCount]; exact k.2⟩ = μs k) ∧
      0 < p ∧ p < 1 := by
  intro K hH p μs
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_lt : p < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  let K4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, p, p, p ^ 2], ![p, 1, p ^ 2, p], ![p, p ^ 2, 1, p], ![p ^ 2, p, p, 1]]
  have hK_conj : ∀ v : EuclideanSpace ℝ (Fin 4),
      K.toEuclideanLin (grid2x2Lift v) = grid2x2Lift (K4.toEuclideanLin v) := fun v ↦ by
    ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, grid2x2Lift,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
    calc ∑ j : GridIdx grid2x2, K i j * v (grid2x2IdxEquiv j)
        = ∑ b : Fin 4, K (grid2x2IdxEquiv.symm (grid2x2IdxEquiv i))
            (grid2x2IdxEquiv.symm b) * v b :=
          Fintype.sum_equiv grid2x2IdxEquiv (fun j ↦ K i j * v (grid2x2IdxEquiv j))
            (fun b ↦ K (grid2x2IdxEquiv.symm (grid2x2IdxEquiv i))
              (grid2x2IdxEquiv.symm b) * v b) fun j ↦ by simp
      _ = ∑ b : Fin 4, K4 (grid2x2IdxEquiv i) b * v b :=
          Finset.sum_congr rfl fun b _ ↦ congrArg (· * v b)
            (grid2x2_cov_entry ℓ (grid2x2IdxEquiv i) b)
  let f0 : EuclideanSpace ℝ (Fin 4) := (2⁻¹ : ℝ) • WithLp.toLp 2 ![1, 1, 1, 1]
  let f1 : EuclideanSpace ℝ (Fin 4) := (√2)⁻¹ • WithLp.toLp 2 ![1, 0, 0, -1]
  let f2 : EuclideanSpace ℝ (Fin 4) := (√2)⁻¹ • WithLp.toLp 2 ![0, 1, -1, 0]
  let f3 : EuclideanSpace ℝ (Fin 4) := (2⁻¹ : ℝ) • WithLp.toLp 2 ![1, -1, -1, 1]
  let vecs4 : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![f0, f1, f2, f3]
  have hsq2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
  have horth4 : Orthonormal ℝ vecs4 := by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [← real_inner_self_eq_norm_sq, one_pow]
      fin_cases a <;>
        simp only [vecs4, f0, f1, f2, f3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_four] <;>
        simp [hsq2] <;> norm_num
    · fin_cases a <;> fin_cases b <;>
        simp [vecs4, f0, f1, f2, f3, PiLp.inner_apply, RCLike.inner_apply,
          Fin.sum_univ_four] at hab ⊢
  have heig4 : K4.toEuclideanLin f0 = ((1 + p) ^ 2) • f0 ∧
      K4.toEuclideanLin f1 = (1 - p ^ 2) • f1 ∧ K4.toEuclideanLin f2 = (1 - p ^ 2) • f2 ∧
      K4.toEuclideanLin f3 = ((1 - p) ^ 2) • f3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [K4, f0, f1, f2, f3, Matrix.toLpLin_apply] <;> ring
  have horth : Orthonormal ℝ grid2x2EigVecs := horth4.comp_linearIsometryEquiv grid2x2Lift
  have heig_lin : ∀ k : Fin 4, K.toEuclideanLin (grid2x2EigVecs k) = μs k • grid2x2EigVecs k := by
    have hk0 : grid2x2EigVecs 0 = grid2x2Lift f0 := rfl
    have hk1 : grid2x2EigVecs 1 = grid2x2Lift f1 := rfl
    have hk2 : grid2x2EigVecs 2 = grid2x2Lift f2 := rfl
    have hk3 : grid2x2EigVecs 3 = grid2x2Lift f3 := rfl
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · rw [hk0, hK_conj, heig4.1, map_smul]; rfl
    · rw [hk1, hK_conj, heig4.2.1, map_smul]; rfl
    · rw [hk2, hK_conj, heig4.2.2.1, map_smul]; rfl
    · rw [hk3, hK_conj, heig4.2.2.2, map_smul]; rfl
  have hcard4 : Fintype.card (GridIdx grid2x2) = 4 := by
    rw [card_gridIdx, grid2x2_cellCount]
  have hdim : Fintype.card (Fin 4) = Module.finrank ℝ (EuclideanSpace ℝ (GridIdx grid2x2)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace, hcard4]
  let onb : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (GridIdx grid2x2)) :=
    OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank hdim).ge
  have hanti : Antitone μs := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [μs] at hab ⊢ <;> nlinarith
  have heig_onb : ∀ k : Fin 4, K.toEuclideanLin (onb k) = μs k • onb k := fun k ↦ by
    simpa [onb] using heig_lin k
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (GridIdx grid2x2)) = 4 := by
    rw [finrank_euclideanSpace, hcard4]
  have heig0 : ∀ k : Fin 4, hH.eigenvalues₀ ⟨k.1, by rw [hcard4]; exact k.2⟩ = μs k := fun k ↦ by
    have heq := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues_eq_of_eigenbasis hfr onb hanti
      heig_onb
    have hcast := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues_cast finrank_euclideanSpace
      hfr hcard4.symm ⟨k.1, by rw [hcard4]; exact k.2⟩
    exact hcast.trans (congrFun heq k)
  exact ⟨horth, heig_lin, heig0, hp_pos, hp_lt⟩

/-- **Concrete square-grid straddling-truncation witness (`grid2x2`)**: for every correlation
length `ℓ > 0`, `K := grid2x2.stationaryCovMatrix (squaredExpKernel ℓ)` is strictly positive
definite and has sorted eigenvalues `(1 + p)^2 > 1 - p^2 = 1 - p^2 > (1 - p)^2`
(`p = exp(-1/(2ℓ²))`), so at truncation rank `m = 2`, `λ₂ = λ₃ = 1 - p^2` straddles the truncation
and satisfies `IsTopMSplittingAmbiguity` normalized by `λ₁ = (1 + p)^2 > 0`. -/
theorem grid2x2_squaredExpKernel_ambiguity {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let K := grid2x2.stationaryCovMatrix (squaredExpKernel ℓ)
    let p : ℝ := Real.exp (-1 / (2 * ℓ ^ 2))
    K.PosDef ∧ ∃ (hH : K.IsHermitian) (hmN : 2 < Fintype.card (GridIdx grid2x2)),
      hH.eigenvalues₀ ⟨0, by omega⟩ = (1 + p) ^ 2 ∧
      hH.eigenvalues₀ ⟨1, by omega⟩ = 1 - p ^ 2 ∧
      hH.eigenvalues₀ ⟨2, hmN⟩ = 1 - p ^ 2 ∧
      hH.eigenvalues₀ ⟨3, by rw [card_gridIdx, grid2x2_cellCount]; decide⟩ = (1 - p) ^ 2 ∧
      0 < hH.eigenvalues₀ ⟨0, by omega⟩ ∧
      IsTopMSplittingAmbiguity K hH 2 hmN (1 - p ^ 2) (hH.eigenvalues₀ ⟨0, by omega⟩) := by
  intro K p
  have hpd := squaredExpKernel_posDef_stationaryCovMatrix grid2x2 hℓ
  let hH : K.IsHermitian := hpd.isHermitian
  obtain ⟨-, -, heig0, hp_pos, -⟩ := grid2x2_squaredExpKernel_spectral hℓ
  have hmN : 2 < Fintype.card (GridIdx grid2x2) := by
    rw [card_gridIdx, grid2x2_cellCount]; decide
  have h0 : hH.eigenvalues₀ ⟨0, by omega⟩ = (1 + p) ^ 2 := by simpa using heig0 0
  have h1 : hH.eigenvalues₀ ⟨1, by omega⟩ = 1 - p ^ 2 := by simpa using heig0 1
  have h2 : hH.eigenvalues₀ ⟨2, hmN⟩ = 1 - p ^ 2 := by simpa using heig0 2
  have h3 : hH.eigenvalues₀ ⟨3, by rw [card_gridIdx, grid2x2_cellCount]; decide⟩ = (1 - p) ^ 2 := by
    simpa using heig0 3
  have hlam₁ : 0 < hH.eigenvalues₀ ⟨0, by omega⟩ := by rw [h0]; positivity
  have hamb := repeated_eigenvalue_truncation_ambiguity hH.isSymm (by decide) hmN hH
    (h1.trans h2.symm) hlam₁
  rw [h1] at hamb
  exact ⟨hpd, hH, hmN, h0, h1, h2, h3, hlam₁, hamb⟩

/-- **Non-vacuous `grid2x2` joint-hypotheses witness (`k = 3, m = 2`)**: for `grid2x2` and
`squaredExpKernel ℓ` (`ℓ > 0`), the closed-form distinct eigenvalues `(1 + p)^2 > 1 - p^2 >
(1 - p)^2` (`p = exp(-1/(2ℓ²))`) yield a concrete seed `v₀` via
`arnoldiSubdiag_ne_zero_of_distinct_eigenvalues` instantiating `bttb_lanczos_table1_validation`
at `(k = 3, m = 2)`. -/
theorem grid2x2_squaredExpKernel_table1_validation_witness {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let K := grid2x2.stationaryCovMatrix (squaredExpKernel ℓ)
    K.PosDef ∧ ∃ v₀ : EuclideanSpace ℝ (GridIdx grid2x2), v₀ ≠ 0 ∧
      (∀ j, j + 1 < 3 → arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0) ∧
      Table1ExactStepAgreement K
        (grid2x2.bttbRealMatvec grid2x2.minPaddedShape (squaredExpKernel ℓ))
        v₀ 3 2 (by decide) (by decide) := by
  intro K
  have hpd := squaredExpKernel_posDef_stationaryCovMatrix grid2x2 hℓ
  let hH := hpd.isHermitian
  obtain ⟨-, -, heig0, hp_pos, hp_lt⟩ := grid2x2_squaredExpKernel_spectral hℓ
  let p : ℝ := Real.exp (-1 / (2 * ℓ ^ 2))
  let μs : Fin 4 → ℝ := ![(1 + p) ^ 2, 1 - p ^ 2, 1 - p ^ 2, (1 - p) ^ 2]
  have hcard4 : Fintype.card (GridIdx grid2x2) = 4 := by rw [card_gridIdx, grid2x2_cellCount]
  let eIdx : Fin 4 ≃ GridIdx grid2x2 :=
    (finCongr hcard4.symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let idx : Fin 3 → GridIdx grid2x2 := ![eIdx 0, eIdx 1, eIdx 3]
  have hidx_inj : Function.Injective (fun r : Fin 3 ↦ hH.eigenvalues (idx r)) := by
    have heig_val : ∀ k : Fin 4, hH.eigenvalues (eIdx k) = μs k := fun k ↦ by
      change hH.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm (eIdx k)) = μs k
      rw [show (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (eIdx k) =
          ⟨k.1, by rw [hcard4]; exact k.2⟩ from Fin.ext (by simp [eIdx])]
      exact heig0 k
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [idx] at hab <;>
      simp [heig_val, μs] at hab <;>
      first | rfl | exfalso; nlinarith
  obtain ⟨hw_ne, hw_nd⟩ := arnoldiSubdiag_ne_zero_of_distinct_eigenvalues hH (by decide) hidx_inj
  refine ⟨hpd, _, hw_ne, hw_nd, grid2x2.bttb_lanczos_table1_validation
    grid2x2.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel_neg ℓ) hpd hw_ne
    (by decide) (by decide) hw_nd⟩

/-- **Non-vacuous `grid2x2` Full-Dense validation witness (`k = 2`, `m = 1` & `m = 2`)**: for
`grid2x2` and `squaredExpKernel ℓ` (`ℓ > 0`), the closed-form eigenvalues `(1 + p)^2 > 1 - p^2`
(`p = exp(-1/(2ℓ²))`) yield a concrete seed `v₀ ≠ 0` such that `2`-step BTTB Lanczos achieves:
1. full `Table1FullDenseAgreement` (zero eigenvalue, principal-angle, and residual errors against
   Full Dense) at truncation rank `m = 1` (`λ₁ = (1+p)^2 > λ₂ = 1-p^2`), and
2. `Table1FullDenseSpectralAgreement` (zero eigenvalue and residual errors against Full Dense) at
   truncation rank `m = 2`, where `λ₂ = λ₃ = 1 - p^2` simultaneously triggers
   `IsTopMSplittingAmbiguity` with orthogonal eigensubspaces (`maxPrincipalAngle = π / 2`),
   explaining why Table 1 omits principal angles (`---`) on repeated-eigenvalue cutoffs. -/
theorem grid2x2_squaredExpKernel_fullDense_validation_witness {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let K := grid2x2.stationaryCovMatrix (squaredExpKernel ℓ)
    K.PosDef ∧ ∃ (hH : K.IsHermitian) (v₀ : EuclideanSpace ℝ (GridIdx grid2x2)), v₀ ≠ 0 ∧
      Table1FullDenseAgreement K hH (grid2x2.bttbRealMatvec grid2x2.minPaddedShape
        (squaredExpKernel ℓ)) v₀ 2 1 (by decide)
        (by rw [card_gridIdx, grid2x2_cellCount]; decide) (by decide) ∧
      Table1FullDenseSpectralAgreement K hH (grid2x2.bttbRealMatvec grid2x2.minPaddedShape
        (squaredExpKernel ℓ)) v₀ 2 2 (by decide)
        (by rw [card_gridIdx, grid2x2_cellCount]; decide) (by decide) ∧
      ∃ hmN : 2 < Fintype.card (GridIdx grid2x2),
        IsTopMSplittingAmbiguity K hH 2 hmN (1 - Real.exp (-1 / (2 * ℓ ^ 2)) ^ 2)
          (hH.eigenvalues₀ ⟨0, by rw [card_gridIdx, grid2x2_cellCount]; decide⟩) := by
  intro K
  have hpd := squaredExpKernel_posDef_stationaryCovMatrix grid2x2 hℓ
  obtain ⟨-, -, heig0, hp_pos, hp_lt⟩ := grid2x2_squaredExpKernel_spectral hℓ
  let p : ℝ := Real.exp (-1 / (2 * ℓ ^ 2))
  have hcard4 : Fintype.card (GridIdx grid2x2) = 4 := by rw [card_gridIdx, grid2x2_cellCount]
  have hdist : Function.Injective
      (fun r : Fin 2 ↦ hpd.isHermitian.eigenvalues₀ ⟨r.1, r.2.trans_le (by rw [hcard4]; decide)⟩) :=
    fun a b hab ↦ by
      have ha : hpd.isHermitian.eigenvalues₀ ⟨a.1, a.2.trans_le (by rw [hcard4]; decide)⟩ =
          ![(1 + p) ^ 2, 1 - p ^ 2, 1 - p ^ 2, (1 - p) ^ 2] ⟨a.1, by omega⟩ := heig0 ⟨a.1, by omega⟩
      have hb : hpd.isHermitian.eigenvalues₀ ⟨b.1, b.2.trans_le (by rw [hcard4]; decide)⟩ =
          ![(1 + p) ^ 2, 1 - p ^ 2, 1 - p ^ 2, (1 - p) ^ 2] ⟨b.1, by omega⟩ := heig0 ⟨b.1, by omega⟩
      dsimp only at hab
      rw [ha, hb] at hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> nlinarith
  have hm1 := distinct_top_eigenvalues_krylov_vs_fullDense hpd
    (fun v ↦ (grid2x2.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even
      grid2x2.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel_neg ℓ) v).symm)
    (m := 1) (k := 2) (by decide) (by decide) (by rw [hcard4]; decide) hdist
  have hm2 := distinct_top_eigenvalues_krylov_vs_fullDense hpd
    (fun v ↦ (grid2x2.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even
      grid2x2.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel_neg ℓ) v).symm)
    (m := 2) (k := 2) (by decide) (by decide) (by rw [hcard4]; decide) hdist
  have hgap1 : ∀ h : 1 < Fintype.card (GridIdx grid2x2),
      hpd.isHermitian.eigenvalues₀ ⟨1, h⟩ <
        hpd.isHermitian.eigenvalues₀ ⟨0, Nat.lt_of_le_of_lt (Nat.sub_le 1 1) h⟩ := fun h ↦ by
    have h1 := heig0 1
    have h0 := heig0 0
    simp only [Fin.val_one, Fin.val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h0
    rw [show (⟨1, h⟩ : Fin (Fintype.card (GridIdx grid2x2))) = ⟨1, by rw [hcard4]; decide⟩ from rfl,
      show (⟨0, Nat.lt_of_le_of_lt (Nat.sub_le 1 1) h⟩ : Fin (Fintype.card (GridIdx grid2x2))) =
        ⟨0, by rw [hcard4]; decide⟩ from rfl, h1, h0]
    nlinarith
  obtain ⟨-, hH_amb, hmN, -, -, -, -, -, hamb⟩ := grid2x2_squaredExpKernel_ambiguity hℓ
  have hsub_amb : IsTopMSplittingAmbiguity K hpd.isHermitian 2 hmN (1 - p ^ 2)
      (hpd.isHermitian.eigenvalues₀ ⟨0, by rw [hcard4]; decide⟩) := by
    convert hamb
  exact ⟨hpd, hpd.isHermitian, _, hm1.1, hm1.2.2 hgap1, hm2.2.1, hmN, hsub_amb⟩

end TensorGrid

/-- **Concrete `3 × 3` symmetric Toeplitz straddling-truncation witness**:
`T = ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]]` is positive definite with eigenvalues `4 > 1 = 1 > 0`,
so at truncation rank `m = 2`, `λ₂ = λ₃ = 1` straddles the truncation and satisfies
`IsTopMSplittingAmbiguity` normalized by `λ₁ = 4 > 0` (`IsSubspaceSplittingAmbiguity` with unit
orthogonal eigenvectors, `normalizedResidualNorm = 0`, `maxPrincipalAngle = π / 2`, and optimal
top-`2` Rayleigh trace `5`). -/
theorem finThree_toeplitz_repeated_eigenvalue_ambiguity :
    let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]]
    T = TauCeti.toeplitzMatrix 3 (fun k : ℤ ↦ if k = 0 then 2 else 1) ∧
      T.PosDef ∧ ∃ (hH : T.IsHermitian),
        hH.eigenvalues₀ ⟨0, by decide⟩ = 4 ∧
        hH.eigenvalues₀ ⟨1, by decide⟩ = 1 ∧
        hH.eigenvalues₀ ⟨2, by decide⟩ = 1 ∧
        IsTopMSplittingAmbiguity T hH 2 (by decide) 1 (hH.eigenvalues₀ ⟨0, by decide⟩) := by
  intro T
  have htoep : T = TauCeti.toeplitzMatrix 3 (fun k : ℤ ↦ if k = 0 then 2 else 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, TauCeti.toeplitzMatrix_apply]
  have hpd : T.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [T]
    · have hq : star x ⬝ᵥ T *ᵥ x =
          (x 0 + x 1 + x 2) ^ 2 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        simp [T, dotProduct, mulVec, Fin.sum_univ_three]; ring
      rw [hq]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        have h0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
        have h1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
        fin_cases i
        · linarith [sq_pos_of_ne_zero (by simpa using hi : x 0 ≠ 0)]
        · linarith [sq_pos_of_ne_zero (by simpa using hi : x 1 ≠ 0)]
        · linarith [sq_pos_of_ne_zero (by simpa using hi : x 2 ≠ 0)]
      linarith [sq_nonneg (x 0 + x 1 + x 2)]
  let hH : T.IsHermitian := hpd.isHermitian
  let e0 : EuclideanSpace ℝ (Fin 3) := (√3)⁻¹ • WithLp.toLp 2 ![1, 1, 1]
  let e1 : EuclideanSpace ℝ (Fin 3) := (√2)⁻¹ • WithLp.toLp 2 ![1, 0, -1]
  let e2 : EuclideanSpace ℝ (Fin 3) := (√6)⁻¹ • WithLp.toLp 2 ![1, -2, 1]
  let vecs : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e0, e1, e2]
  have hsq3 : (√3)⁻¹ * (√3)⁻¹ = (3 : ℝ)⁻¹ := by rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
  have hsq2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
  have hsq6 : (√6)⁻¹ * (√6)⁻¹ = (6 : ℝ)⁻¹ := by rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
  have horth : Orthonormal ℝ vecs := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [← real_inner_self_eq_norm_sq, one_pow]
      fin_cases i <;>
        simp only [vecs, e0, e1, e2, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three]
      · simp [hsq3]; norm_num
      · simp [hsq2]; norm_num
      · have hsq6' : (√6)⁻¹ * 2 * ((√6)⁻¹ * 2) = 2 / 3 := by
          rw [show (√6)⁻¹ * 2 * ((√6)⁻¹ * 2) = 4 * ((√6)⁻¹ * (√6)⁻¹) by ring, hsq6]; norm_num
        simp [hsq6, hsq6']; norm_num
    · fin_cases i <;> fin_cases j <;>
        simp [vecs, e0, e1, e2, PiLp.inner_apply, RCLike.inner_apply,
          Fin.sum_univ_three] at hij ⊢ <;>
        ring
  let onb : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin])).ge
  let μs : Fin 3 → ℝ := ![4, 1, 1]
  have hanti : Antitone μs := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [μs] at hij ⊢
  have heig_calc : T.toEuclideanLin e0 = (4 : ℝ) • e0 ∧ T.toEuclideanLin e1 = (1 : ℝ) • e1 ∧
      T.toEuclideanLin e2 = (1 : ℝ) • e2 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [T, e0, e1, e2, Matrix.toLpLin_apply] <;> ring
  have heig0 : ∀ k : Fin 3, hH.eigenvalues₀ ⟨k.1, by rw [Fintype.card_fin]; exact k.2⟩ = μs k := by
    have heq := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace_fin onb hanti
      fun k ↦ by fin_cases k <;> simp [onb, vecs, μs, heig_calc]
    intro k
    have hcast := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues_cast finrank_euclideanSpace
      finrank_euclideanSpace_fin (Fintype.card_fin 3)
      ⟨k.1, by rw [Fintype.card_fin]; exact k.2⟩
    exact hcast.trans (congrFun heq k)
  have h0 : hH.eigenvalues₀ ⟨0, by decide⟩ = 4 := by simpa [μs] using heig0 0
  have h1 : hH.eigenvalues₀ ⟨1, by decide⟩ = 1 := by simpa [μs] using heig0 1
  have h2 : hH.eigenvalues₀ ⟨2, by decide⟩ = 1 := by simpa [μs] using heig0 2
  have hlam₁ : 0 < hH.eigenvalues₀ ⟨0, by decide⟩ := by rw [h0]; norm_num
  have hamb := repeated_eigenvalue_truncation_ambiguity (m := 2) hH.isSymm (by decide) (by decide)
    hH (h1.trans h2.symm) hlam₁
  rw [h1] at hamb
  exact ⟨htoep, hpd, hH, h0, h1, h2, hamb⟩

end Papers.arxiv_2609_26459
