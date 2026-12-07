module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yizhe Ji, Xiaopan Lian, Kun
   Yang, "Effect of edge-stretching on Steklov eigenvalues and sharp Steklov eigenvalue bounds
   on leaf--boundary trees", arXiv:2603.26251v1, https://arxiv.org/abs/2603.26251. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SpectralGraph.Steklov

import PaperLib.Combinatorics.SpectralGraph.SteklovPenalized
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Harmonic Extension, Dirichlet-to-Neumann Schur Complement, and Tree Bound `λ_k ≤ 1`

This module connects the variational Steklov eigenvalues `SimpleGraph.steklovEigenvalue`
(`PaperLib.Combinatorics.SpectralGraph.Steklov`) to the block-Laplacian Schur complement
(Dirichlet-to-Neumann operator / Kron reduction) on finite connected simple graphs with
nonempty boundary, and establishes the preliminary results in Section 2.1 (`final2.tex:361-420`)
of `arXiv:2603.26251v1`.

## Main declarations

- `Papers.arxiv_2603_26251.lapBlocks`, `lapBB`, `lapBI`, `lapIB`, `lapII`:
  `(δΩ, Ω)` block decomposition of `G.lapMatrix ℝ`.
- `Papers.arxiv_2603_26251.posDef_lapII`, `isUnit_lapII`:
  invertibility and positive definiteness of `L_{ΩΩ}` when `G` is connected and `δΩ.Nonempty`.
- `Papers.arxiv_2603_26251.harmonicExt`, `harmonicExt_apply_mem`,
  `harmonicExt_discreteLaplacian_notMem`, `harmonicExt_unique`:
  existence and uniqueness of the harmonic extension on `Ω`.
- `Papers.arxiv_2603_26251.edgeDirichletEnergy_harmonicExt_le`,
  `edgeDirichletEnergy_eq_harmonicExt_iff`:
  harmonic extension uniquely minimizes Dirichlet energy among extensions with fixed boundary data.
- `Papers.arxiv_2603_26251.dtnMatrix`, `isHermitian_dtnMatrix`, `posSemidef_dtnMatrix`,
  `dtnMatrix_mulVec_eq_normalDerivative`, `dotProduct_dtnMatrix_mulVec`,
  `isSteklovEigenfunction_iff_dtnMatrix`, `eigenvaluesInc_dtnMatrix_eq_steklovEigenvalue`:
  Dirichlet-to-Neumann Schur complement formula and spectral equivalence.
- `Papers.arxiv_2603_26251.dtnMatrix_le_one_of_isTree`,
  `dtnMatrix_le_one_of_isTree_of_isIndepSet`, `steklovEigenvalue_le_one_of_isTree`,
  `steklovEigenvalue_le_one_of_isTree_of_isIndepSet`:
  `0 ⪯ Λ ⪯ I` and `λ_k(T, δΩ) ≤ 1` for finite trees `T` with `3 ≤ Fintype.card V` (or
  equivalently independent leaf boundary `δΩ = T.leafFinset`).

## Source correspondence

- Lemma 2.1 (`final2.tex:370-377`): `edgeDirichletEnergy_harmonicExt_le`,
  `edgeDirichletEnergy_eq_harmonicExt_iff`.
- Proposition 2.2, Eq. (12) (`final2.tex:398-409`): `posDef_lapII`, `isUnit_lapII`, `dtnMatrix`,
  `isHermitian_dtnMatrix`, `isSteklovEigenfunction_iff_dtnMatrix`,
  `eigenvaluesInc_dtnMatrix_eq_steklovEigenvalue`.
- Corollary 2.3 (`final2.tex:362, 411-420`): `dtnMatrix_le_one_of_isTree`,
  `dtnMatrix_le_one_of_isTree_of_isIndepSet`, `steklovEigenvalue_le_one_of_isTree`,
  `steklovEigenvalue_le_one_of_isTree_of_isIndepSet`.

## Formalization Notes

- For a tree `T` with leaf boundary `δΩ = T.leafFinset`, Corollary 2.3 requires
  `3 ≤ Fintype.card V` (equivalently, no two leaves are adjacent); on `K_2`
  (`Fintype.card V = 2`), both vertices are adjacent leaves and `λ_2(K_2, δΩ) = 2 > 1`.
-/

public section

namespace Papers.arxiv_2603_26251

open Finset Matrix SimpleGraph

section BndIntrEquiv

variable {V : Type*} [DecidableEq V]

/-- Equivalence partitioning `V` into boundary subtype `{x : V // x ∈ δΩ}` and interior
subtype `{x : V // x ∉ δΩ}`. -/
@[expose, nolint defsWithUnderscore]
def bndIntrEquiv (δΩ : Finset V) : {x : V // x ∈ δΩ} ⊕ {x : V // x ∉ δΩ} ≃ V :=
  Equiv.sumCompl (· ∈ δΩ)

@[simp]
theorem bndIntrEquiv_inl (δΩ : Finset V) (x : {x : V // x ∈ δΩ}) :
    bndIntrEquiv δΩ (.inl x) = x.1 := rfl

@[simp]
theorem bndIntrEquiv_inr (δΩ : Finset V) (x : {x : V // x ∉ δΩ}) :
    bndIntrEquiv δΩ (.inr x) = x.1 := rfl

@[simp]
theorem bndIntrEquiv_symm_of_mem {δΩ : Finset V} {x : V} (hx : x ∈ δΩ) :
    (bndIntrEquiv δΩ).symm x = .inl ⟨x, hx⟩ := by
  simp [bndIntrEquiv, Equiv.sumCompl, hx]

@[simp]
theorem bndIntrEquiv_symm_of_notMem {δΩ : Finset V} {x : V} (hx : x ∉ δΩ) :
    (bndIntrEquiv δΩ).symm x = .inr ⟨x, hx⟩ := by
  simp [bndIntrEquiv, Equiv.sumCompl, hx]

end BndIntrEquiv

section BlockLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reindexed `(δΩ ⊕ Ω) × (δΩ ⊕ Ω)` block form of `G.lapMatrix ℝ`. -/
@[expose, nolint defsWithUnderscore]
def lapBlocks (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    Matrix ({x : V // x ∈ δΩ} ⊕ {x : V // x ∉ δΩ})
      ({x : V // x ∈ δΩ} ⊕ {x : V // x ∉ δΩ}) ℝ :=
  (G.lapMatrix ℝ).submatrix (bndIntrEquiv δΩ) (bndIntrEquiv δΩ)

theorem lapBlocks_def (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    lapBlocks G δΩ = (G.lapMatrix ℝ).submatrix (bndIntrEquiv δΩ) (bndIntrEquiv δΩ) := rfl

/-- Boundary-boundary block `L_{δΩ, δΩ}` of the graph Laplacian. -/
@[expose, nolint defsWithUnderscore]
def lapBB (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    Matrix {x : V // x ∈ δΩ} {x : V // x ∈ δΩ} ℝ :=
  (lapBlocks G δΩ).toBlocks₁₁

/-- Boundary-interior block `L_{δΩ, Ω}` of the graph Laplacian. -/
@[expose, nolint defsWithUnderscore]
def lapBI (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    Matrix {x : V // x ∈ δΩ} {x : V // x ∉ δΩ} ℝ :=
  (lapBlocks G δΩ).toBlocks₁₂

/-- Interior-boundary block `L_{Ω, δΩ}` of the graph Laplacian. -/
@[expose, nolint defsWithUnderscore]
def lapIB (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    Matrix {x : V // x ∉ δΩ} {x : V // x ∈ δΩ} ℝ :=
  (lapBlocks G δΩ).toBlocks₂₁

/-- Interior-interior block `L_{Ω, Ω}` of the graph Laplacian. -/
@[expose, nolint defsWithUnderscore]
def lapII (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    Matrix {x : V // x ∉ δΩ} {x : V // x ∉ δΩ} ℝ :=
  (lapBlocks G δΩ).toBlocks₂₂

@[simp]
theorem lapBB_apply (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (x y : {x : V // x ∈ δΩ}) :
    lapBB G δΩ x y = G.lapMatrix ℝ x.1 y.1 := rfl

@[simp]
theorem lapBI_apply (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (x : {x : V // x ∈ δΩ}) (y : {x : V // x ∉ δΩ}) :
    lapBI G δΩ x y = G.lapMatrix ℝ x.1 y.1 := rfl

@[simp]
theorem lapIB_apply (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (x : {x : V // x ∉ δΩ}) (y : {x : V // x ∈ δΩ}) :
    lapIB G δΩ x y = G.lapMatrix ℝ x.1 y.1 := rfl

@[simp]
theorem lapII_apply (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (x y : {x : V // x ∉ δΩ}) :
    lapII G δΩ x y = G.lapMatrix ℝ x.1 y.1 := rfl

theorem lapIB_eq_conjTranspose_lapBI (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    lapIB G δΩ = (lapBI G δΩ)ᴴ := by
  ext x y
  have h := congrFun (congrFun (G.isHermitian_lapMatrix ℝ).eq x.1) y.1
  simpa [Matrix.conjTranspose_apply, lapIB_apply, lapBI_apply] using h.symm

theorem lapBlocks_eq_fromBlocks (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    lapBlocks G δΩ =
      Matrix.fromBlocks (lapBB G δΩ) (lapBI G δΩ) (lapBI G δΩ)ᴴ (lapII G δΩ) := by
  rw [← lapIB_eq_conjTranspose_lapBI]
  exact (Matrix.fromBlocks_toBlocks (lapBlocks G δΩ)).symm

theorem isHermitian_lapBB (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    (lapBB G δΩ).IsHermitian :=
  (G.isHermitian_lapMatrix ℝ).submatrix Subtype.val

theorem isHermitian_lapII (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    (lapII G δΩ).IsHermitian :=
  (G.isHermitian_lapMatrix ℝ).submatrix Subtype.val

theorem posSemidef_lapII (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    (lapII G δΩ).PosSemidef :=
  (G.posSemidef_lapMatrix ℝ).submatrix Subtype.val

theorem dotProduct_lapBlocks_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (g : {x : V // x ∈ δΩ} → ℝ) (y : {x : V // x ∉ δΩ} → ℝ) :
    (Sum.elim g y) ⬝ᵥ (lapBlocks G δΩ *ᵥ Sum.elim g y) =
      G.edgeDirichletEnergy (Sum.elim g y ∘ (bndIntrEquiv δΩ).symm) := by
  let f : V → ℝ := Sum.elim g y ∘ (bndIntrEquiv δΩ).symm
  change (Sum.elim g y) ⬝ᵥ (lapBlocks G δΩ *ᵥ Sum.elim g y) = G.edgeDirichletEnergy f
  have hf : Sum.elim g y = f ∘ bndIntrEquiv δΩ := by
    ext z; simp [f]
  rw [G.edgeDirichletEnergy_eq_dotProduct_lapMatrix, hf, lapBlocks_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  refine Fintype.sum_equiv (bndIntrEquiv δΩ) _
    (fun x ↦ f x * ∑ z : V, G.lapMatrix ℝ x z * f z) fun i ↦ congrArg (f (bndIntrEquiv δΩ i) * ·) ?_
  exact Fintype.sum_equiv (bndIntrEquiv δΩ) _ _ fun j ↦ rfl

theorem dotProduct_lapII_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (y : {x : V // x ∉ δΩ} → ℝ) :
    y ⬝ᵥ (lapII G δΩ *ᵥ y) =
      G.edgeDirichletEnergy (Sum.elim (0 : {x : V // x ∈ δΩ} → ℝ) y ∘ (bndIntrEquiv δΩ).symm) := by
  have h := dotProduct_lapBlocks_mulVec G δΩ 0 y
  have hzero : (Sum.elim (0 : {x : V // x ∈ δΩ} → ℝ) y) ⬝ᵥ
      (lapBlocks G δΩ *ᵥ Sum.elim (0 : {x : V // x ∈ δΩ} → ℝ) y) = y ⬝ᵥ (lapII G δΩ *ᵥ y) := by
    rw [lapBlocks_eq_fromBlocks]
    simp [Matrix.fromBlocks_mulVec, dotProduct]
  exact hzero.symm.trans h

/-- If `G` is connected and `δΩ` is nonempty, then the interior Laplacian block `L_{Ω, Ω}`
is positive definite. -/
theorem posDef_lapII {G : SimpleGraph V} [DecidableRel G.Adj] {δΩ : Finset V}
    (hconn : G.Connected) (hne : δΩ.Nonempty) :
    (lapII G δΩ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_lapII G δΩ) fun y hy ↦ ?_
  rw [star_trivial, dotProduct_lapII_mulVec]
  refine lt_of_le_of_ne (G.edgeDirichletEnergy_nonneg _) (Ne.symm fun heq ↦ ?_)
  rw [G.edgeDirichletEnergy_eq_zero_iff_forall_reachable] at heq
  obtain ⟨b₀, hb₀⟩ := hne
  have hy0 : y = 0 := by
    ext ⟨x, hx⟩
    have hreach : G.Reachable x b₀ := hconn x b₀
    have heqx := heq x b₀ hreach
    simp only [Function.comp_apply, bndIntrEquiv_symm_of_notMem hx, Sum.elim_inr,
      bndIntrEquiv_symm_of_mem hb₀, Sum.elim_inl, Pi.zero_apply] at heqx
    exact heqx
  exact hy hy0

/-- If `G` is connected and `δΩ` is nonempty, then `L_{Ω, Ω}` is invertible. -/
theorem isUnit_lapII {G : SimpleGraph V} [DecidableRel G.Adj] {δΩ : Finset V}
    (hconn : G.Connected) (hne : δΩ.Nonempty) :
    IsUnit (lapII G δΩ) :=
  (posDef_lapII hconn hne).isUnit

end BlockLaplacian

section HarmonicAndDtN

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Harmonic extension of boundary values `g : {x : V // x ∈ δΩ} → ℝ` to all of `V`:
`g` on `δΩ` and `-(L_{Ω,Ω}⁻¹ * L_{Ω,δΩ} *ᵥ g)` on `Ω`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def harmonicExt (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (g : {x : V // x ∈ δΩ} → ℝ) : V → ℝ :=
  Sum.elim g (-((lapII G δΩ)⁻¹ *ᵥ (lapIB G δΩ *ᵥ g))) ∘ (bndIntrEquiv δΩ).symm

theorem harmonicExt_def (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (g : {x : V // x ∈ δΩ} → ℝ) :
    harmonicExt G δΩ g =
      Sum.elim g (-((lapII G δΩ)⁻¹ *ᵥ (lapIB G δΩ *ᵥ g))) ∘ (bndIntrEquiv δΩ).symm := rfl

@[simp]
theorem harmonicExt_apply_mem (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (g : {x : V // x ∈ δΩ} → ℝ) {x : V} (hx : x ∈ δΩ) :
    harmonicExt G δΩ g x = g ⟨x, hx⟩ := by
  simp [harmonicExt_def, hx]

theorem harmonicExt_apply_notMem (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (g : {x : V // x ∈ δΩ} → ℝ) {x : V} (hx : x ∉ δΩ) :
    harmonicExt G δΩ g x = (-((lapII G δΩ)⁻¹ *ᵥ (lapIB G δΩ *ᵥ g))) ⟨x, hx⟩ := by
  simp [harmonicExt_def, hx]

/-- Harmonic extension as a linear map `(↥δΩ → ℝ) →ₗ[ℝ] (V → ℝ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def harmonicExtLin (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    ({x : V // x ∈ δΩ} → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := harmonicExt G δΩ
  map_add' g₁ g₂ := by
    ext x
    by_cases hx : x ∈ δΩ
    · simp [hx]
    · simp only [harmonicExt_apply_notMem _ _ _ hx, Pi.add_apply, Pi.neg_apply,
        Matrix.mulVec_add, neg_add]
  map_smul' c g := by
    ext x
    by_cases hx : x ∈ δΩ
    · simp [hx]
    · simp [harmonicExt_apply_notMem, hx, mulVec_smul]

theorem harmonicExtLin_apply (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V)
    (g : {x : V // x ∈ δΩ} → ℝ) :
    harmonicExtLin G δΩ g = harmonicExt G δΩ g := rfl

theorem harmonicExtLin_injective (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    Function.Injective (harmonicExtLin G δΩ) := by
  intro g₁ g₂ h
  ext ⟨x, hx⟩
  simpa [harmonicExtLin_apply, hx] using congrFun h x

/-- The harmonic extension satisfies `(Δ f)(x) = 0` at every interior vertex `x ∉ δΩ`. -/
theorem harmonicExt_discreteLaplacian_notMem {G : SimpleGraph V} [DecidableRel G.Adj]
    {δΩ : Finset V} (hconn : G.Connected) (hne : δΩ.Nonempty)
    (g : {x : V // x ∈ δΩ} → ℝ) {x : V} (hx : x ∉ δΩ) :
    G.discreteLaplacian (harmonicExt G δΩ g) x = 0 := by
  let y : {z : V // z ∉ δΩ} → ℝ := -((lapII G δΩ)⁻¹ *ᵥ (lapIB G δΩ *ᵥ g))
  have hiim : lapII G δΩ * (lapII G δΩ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lapII hconn hne))
  have hblocks : (lapBlocks G δΩ *ᵥ Sum.elim g y) (.inr ⟨x, hx⟩) = 0 := by
    rw [lapBlocks_eq_fromBlocks, ← lapIB_eq_conjTranspose_lapBI, Matrix.fromBlocks_mulVec]
    have hcomp1 : (Sum.elim g y) ∘ Sum.inl = g := by ext _; rfl
    have hcomp2 : (Sum.elim g y) ∘ Sum.inr = y := by ext _; rfl
    rw [hcomp1, hcomp2]
    simp only [Sum.elim_inr, y, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      hiim, Matrix.one_mul, add_neg_cancel, Pi.zero_apply]
  have hsum : (G.discreteLaplacian (harmonicExt G δΩ g)) x =
      (lapBlocks G δΩ *ᵥ Sum.elim g y) (.inr ⟨x, hx⟩) := by
    rw [discreteLaplacian_apply, lapBlocks_def, Matrix.mulVec]
    change ∑ v : V, G.lapMatrix ℝ x v * harmonicExt G δΩ g v =
      ∑ z : {x : V // x ∈ δΩ} ⊕ {x : V // x ∉ δΩ},
        G.lapMatrix ℝ x (bndIntrEquiv δΩ z) * Sum.elim g y z
    rw [← Equiv.sum_comp (bndIntrEquiv δΩ) fun v ↦
      G.lapMatrix ℝ x v * harmonicExt G δΩ g v]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    cases z with
    | inl b => simp [b.2]
    | inr i => simp [harmonicExt_apply_notMem _ _ _ i.2, y]
  exact hsum.trans hblocks

/-- Uniqueness of harmonic extensions: any function harmonic on `Ω` is the harmonic extension
of its boundary trace. -/
theorem harmonicExt_unique {G : SimpleGraph V} [DecidableRel G.Adj] {δΩ : Finset V}
    (hconn : G.Connected) (hne : δΩ.Nonempty) (f : V → ℝ)
    (hharm : ∀ x, x ∉ δΩ → G.discreteLaplacian f x = 0) :
    f = harmonicExt G δΩ (fun x : {x : V // x ∈ δΩ} ↦ f x.1) := by
  let g : {x : V // x ∈ δΩ} → ℝ := fun x ↦ f x.1
  let d : V → ℝ := f - harmonicExt G δΩ g
  have hd_bnd : ∀ x ∈ δΩ, d x = 0 := fun x hx ↦ by simp [d, g, hx]
  have hd_harm : ∀ x, x ∉ δΩ → G.discreteLaplacian d x = 0 := fun x hx ↦ by
    have hf := hharm x hx
    have he := harmonicExt_discreteLaplacian_notMem hconn hne g hx
    simp only [d, discreteLaplacian_apply, Matrix.mulVec_sub, Pi.sub_apply] at hf he ⊢
    linarith
  have hd_energy : G.edgeDirichletEnergy d = 0 := by
    rw [← G.sum_mul_discreteLaplacian_eq_edgeDirichletEnergy d]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ δΩ
    · rw [hd_bnd x hx, zero_mul]
    · rw [hd_harm x hx, mul_zero]
  rw [G.edgeDirichletEnergy_eq_zero_iff_forall_reachable] at hd_energy
  obtain ⟨b₀, hb₀⟩ := hne
  ext x
  have hdx : d x = 0 := (hd_energy x b₀ (hconn x b₀)).trans (hd_bnd b₀ hb₀)
  exact sub_eq_zero.mp hdx

/-- The Dirichlet-to-Neumann (DtN) matrix `Λ = L_{δΩ,δΩ} - L_{δΩ,Ω} L_{Ω,Ω}⁻¹ L_{Ω,δΩ}`
via Kron reduction / Schur complement. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dtnMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    Matrix {x : V // x ∈ δΩ} {x : V // x ∈ δΩ} ℝ :=
  lapBB G δΩ - lapBI G δΩ * (lapII G δΩ)⁻¹ * lapIB G δΩ

theorem dtnMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    dtnMatrix G δΩ = lapBB G δΩ - lapBI G δΩ * (lapII G δΩ)⁻¹ * lapIB G δΩ := rfl

theorem isHermitian_dtnMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ : Finset V) :
    (dtnMatrix G δΩ).IsHermitian := by
  rw [dtnMatrix_def, lapIB_eq_conjTranspose_lapBI]
  exact ((Matrix.IsHermitian.fromBlocks₂₂ (lapBB G δΩ) (lapBI G δΩ)
    (isHermitian_lapII G δΩ)).mp (lapBlocks_eq_fromBlocks G δΩ ▸
      (G.isHermitian_lapMatrix ℝ).submatrix (bndIntrEquiv δΩ)))

/-- Schur complement energy decomposition: for any function `f : V → ℝ` with boundary trace `g`,
`ℰ_G(f) = (f - harmonicExt g)_Ω ⬝ᵥ L_{Ω,Ω} *ᵥ (f - harmonicExt g)_Ω + g ⬝ᵥ Λ *ᵥ g`. -/
theorem edgeDirichletEnergy_eq_intr_add_dtn {G : SimpleGraph V} [DecidableRel G.Adj]
    {δΩ : Finset V} (hconn : G.Connected) (hne : δΩ.Nonempty) (f : V → ℝ) :
    G.edgeDirichletEnergy f =
      ((fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ (fun b ↦ f b.1) x.1) ⬝ᵥ
        (lapII G δΩ *ᵥ
          fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ (fun b ↦ f b.1) x.1)) +
      ((fun b : {x : V // x ∈ δΩ} ↦ f b.1) ⬝ᵥ
        (dtnMatrix G δΩ *ᵥ fun b : {x : V // x ∈ δΩ} ↦ f b.1)) := by
  let g : {x : V // x ∈ δΩ} → ℝ := fun b ↦ f b.1
  let y : {x : V // x ∉ δΩ} → ℝ := fun i ↦ f i.1
  have hf : f = Sum.elim g y ∘ (bndIntrEquiv δΩ).symm := by
    ext x
    by_cases hx : x ∈ δΩ <;> simp [hx, g, y]
  have hunit := isUnit_lapII hconn hne
  let : Invertible (lapII G δΩ) := hunit.invertible
  have hschur := Matrix.schur_complement_eq₂₂ (lapBB G δΩ) (lapBI G δΩ) g y
    (isHermitian_lapII G δΩ)
  have hleft : (star (g ⊕ᵥ y)) ᵥ* (Matrix.fromBlocks (lapBB G δΩ) (lapBI G δΩ)
      (lapBI G δΩ)ᴴ (lapII G δΩ)) ⬝ᵥ (g ⊕ᵥ y) = G.edgeDirichletEnergy f := by
    rw [← lapBlocks_eq_fromBlocks, star_trivial, ← Matrix.dotProduct_mulVec,
      dotProduct_lapBlocks_mulVec, ← hf]
  have hshift : ((lapII G δΩ)⁻¹ * (lapBI G δΩ)ᴴ) *ᵥ g + y =
      fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ g x.1 := by
    ext x
    rw [Pi.add_apply, harmonicExt_apply_notMem _ _ _ x.2, lapIB_eq_conjTranspose_lapBI,
      Matrix.mulVec_mulVec]
    simp only [y, g, Pi.neg_apply, sub_neg_eq_add]
    ring
  have hright1 : (star (((lapII G δΩ)⁻¹ * (lapBI G δΩ)ᴴ) *ᵥ g + y)) ᵥ* lapII G δΩ ⬝ᵥ
      (((lapII G δΩ)⁻¹ * (lapBI G δΩ)ᴴ) *ᵥ g + y) =
      (fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ g x.1) ⬝ᵥ
        (lapII G δΩ *ᵥ fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ g x.1) := by
    rw [hshift, star_trivial, ← Matrix.dotProduct_mulVec]
  have hright2 : (star g) ᵥ* (lapBB G δΩ - lapBI G δΩ * (lapII G δΩ)⁻¹ * (lapBI G δΩ)ᴴ) ⬝ᵥ g =
      g ⬝ᵥ (dtnMatrix G δΩ *ᵥ g) := by
    rw [star_trivial, ← Matrix.dotProduct_mulVec, dtnMatrix_def, lapIB_eq_conjTranspose_lapBI]
  rw [hleft, hright1, hright2] at hschur
  exact hschur

theorem dotProduct_dtnMatrix_mulVec {G : SimpleGraph V} [DecidableRel G.Adj] {δΩ : Finset V}
    (hconn : G.Connected) (hne : δΩ.Nonempty) (g : {x : V // x ∈ δΩ} → ℝ) :
    g ⬝ᵥ (dtnMatrix G δΩ *ᵥ g) = G.edgeDirichletEnergy (harmonicExt G δΩ g) := by
  have h := edgeDirichletEnergy_eq_intr_add_dtn hconn hne (harmonicExt G δΩ g)
  have htrace : (fun b : {x : V // x ∈ δΩ} ↦ harmonicExt G δΩ g b.1) = g := by
    ext b; exact harmonicExt_apply_mem G δΩ g b.2
  rw [htrace] at h
  have hzero : (fun x : {x : V // x ∉ δΩ} ↦
      harmonicExt G δΩ g x.1 - harmonicExt G δΩ g x.1) = 0 := by
    ext x; simp
  rw [hzero, mulVec_zero, dotProduct_zero, zero_add] at h
  exact h.symm

theorem posSemidef_dtnMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {δΩ : Finset V}
    (hconn : G.Connected) (hne : δΩ.Nonempty) :
    (dtnMatrix G δΩ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_dtnMatrix G δΩ) fun g ↦ ?_
  rw [star_trivial, dotProduct_dtnMatrix_mulVec hconn hne]
  exact G.edgeDirichletEnergy_nonneg _

/-- **Harmonic extension minimizes energy (`lem:harmmin`)**: among all functions `f : V → ℝ`
agreeing with `g` on `δΩ`, the harmonic extension `harmonicExt G δΩ g` minimizes Dirichlet
energy. -/
theorem edgeDirichletEnergy_harmonicExt_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {δΩ : Finset V} (hconn : G.Connected) (hne : δΩ.Nonempty)
    (g : {x : V // x ∈ δΩ} → ℝ) (f : V → ℝ)
    (hbnd : ∀ x (hx : x ∈ δΩ), f x = g ⟨x, hx⟩) :
    G.edgeDirichletEnergy (harmonicExt G δΩ g) ≤ G.edgeDirichletEnergy f := by
  have htrace : (fun b : {x : V // x ∈ δΩ} ↦ f b.1) = g := by
    ext b; exact hbnd b.1 b.2
  have h := edgeDirichletEnergy_eq_intr_add_dtn hconn hne f
  rw [htrace, dotProduct_dtnMatrix_mulVec hconn hne g] at h
  have hpsd := (posSemidef_lapII G δΩ).dotProduct_mulVec_nonneg
    (fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ g x.1)
  rw [star_trivial] at hpsd
  linarith

/-- Energy equality in `edgeDirichletEnergy_harmonicExt_le` holds if and only if `f` equals
the harmonic extension `harmonicExt G δΩ g`. -/
theorem edgeDirichletEnergy_eq_harmonicExt_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {δΩ : Finset V} (hconn : G.Connected) (hne : δΩ.Nonempty)
    (g : {x : V // x ∈ δΩ} → ℝ) (f : V → ℝ)
    (hbnd : ∀ x (hx : x ∈ δΩ), f x = g ⟨x, hx⟩) :
    G.edgeDirichletEnergy f = G.edgeDirichletEnergy (harmonicExt G δΩ g) ↔
      f = harmonicExt G δΩ g := by
  constructor
  · intro heq
    have htrace : (fun b : {x : V // x ∈ δΩ} ↦ f b.1) = g := by
      ext b; exact hbnd b.1 b.2
    have h := edgeDirichletEnergy_eq_intr_add_dtn hconn hne f
    rw [htrace, dotProduct_dtnMatrix_mulVec hconn hne g, heq] at h
    have hzero : (fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ g x.1) ⬝ᵥ
        (lapII G δΩ *ᵥ fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ g x.1) = 0 := by
      linarith
    have hintr : (fun x : {x : V // x ∉ δΩ} ↦ f x.1 - harmonicExt G δΩ g x.1) = 0 := by
      by_contra hne0
      have hpos := (posDef_lapII hconn hne).dotProduct_mulVec_pos hne0
      rw [star_trivial, hzero] at hpos
      exact lt_irrefl 0 hpos
    ext x
    by_cases hx : x ∈ δΩ
    · rw [hbnd x hx, harmonicExt_apply_mem G δΩ g hx]
    · have hx0 := congrFun hintr ⟨x, hx⟩
      exact sub_eq_zero.mp hx0
  · rintro rfl; rfl

/-- The action of `dtnMatrix G δΩ` equals the outward normal derivative of `harmonicExt G δΩ`. -/
theorem dtnMatrix_mulVec_eq_normalDerivative {G : SimpleGraph V} [DecidableRel G.Adj]
    (δΩ : Finset V) (g : {x : V // x ∈ δΩ} → ℝ) (x : {x : V // x ∈ δΩ}) :
    (dtnMatrix G δΩ *ᵥ g) x = G.normalDerivative (harmonicExt G δΩ g) x.1 := by
  let y : {z : V // z ∉ δΩ} → ℝ := -((lapII G δΩ)⁻¹ *ᵥ (lapIB G δΩ *ᵥ g))
  have hblocks : (lapBlocks G δΩ *ᵥ Sum.elim g y) (.inl x) = (dtnMatrix G δΩ *ᵥ g) x := by
    rw [lapBlocks_eq_fromBlocks, ← lapIB_eq_conjTranspose_lapBI, Matrix.fromBlocks_mulVec]
    have hcomp1 : (Sum.elim g y) ∘ Sum.inl = g := by ext _; rfl
    have hcomp2 : (Sum.elim g y) ∘ Sum.inr = y := by ext _; rfl
    rw [hcomp1, hcomp2]
    simp only [Sum.elim_inl, Pi.add_apply, dtnMatrix_def, y, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [Matrix.sub_mulVec, Pi.sub_apply, sub_eq_add_neg]; rfl
  have hsum : G.normalDerivative (harmonicExt G δΩ g) x.1 =
      (lapBlocks G δΩ *ᵥ Sum.elim g y) (.inl x) := by
    rw [normalDerivative_apply, discreteLaplacian_apply, lapBlocks_def, Matrix.mulVec]
    change ∑ v : V, G.lapMatrix ℝ x.1 v * harmonicExt G δΩ g v =
      ∑ z : {x : V // x ∈ δΩ} ⊕ {x : V // x ∉ δΩ},
        G.lapMatrix ℝ x.1 (bndIntrEquiv δΩ z) * Sum.elim g y z
    rw [← Equiv.sum_comp (bndIntrEquiv δΩ) fun v ↦
      G.lapMatrix ℝ x.1 v * harmonicExt G δΩ g v]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    cases z with
    | inl b => simp [b.2]
    | inr i => simp [harmonicExt_apply_notMem _ _ _ i.2, y]
  exact hblocks.symm.trans hsum.symm

/-- Constant boundary vector `1` lies in the kernel of `dtnMatrix G δΩ`. -/
theorem dtnMatrix_mulVec_one {G : SimpleGraph V} [DecidableRel G.Adj] {δΩ : Finset V}
    (hconn : G.Connected) (hne : δΩ.Nonempty) :
    dtnMatrix G δΩ *ᵥ (1 : {x : V // x ∈ δΩ} → ℝ) = 0 := by
  have hext : harmonicExt G δΩ (1 : {x : V // x ∈ δΩ} → ℝ) = 1 := by
    symm
    refine harmonicExt_unique hconn hne 1 fun x _ ↦ ?_
    change G.discreteLaplacian (fun _ ↦ (1 : ℝ)) x = 0
    rw [discreteLaplacian_const]
    rfl
  ext x
  rw [dtnMatrix_mulVec_eq_normalDerivative δΩ, hext, normalDerivative_apply]
  change G.discreteLaplacian (fun _ ↦ (1 : ℝ)) x.1 = 0
  rw [discreteLaplacian_const]
  rfl

/-- Characterization of Steklov eigenfunctions via harmonic extension and eigenvectors of the
Dirichlet-to-Neumann matrix `dtnMatrix G δΩ` (`prop:schur`). -/
theorem isSteklovEigenfunction_iff_dtnMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    {δΩ : Finset V} (hconn : G.Connected) (hne : δΩ.Nonempty) (σ : ℝ) (f : V → ℝ) :
    G.IsSteklovEigenfunction δΩ σ f ↔
      (fun b : {x : V // x ∈ δΩ} ↦ f b.1) ≠ 0 ∧
        f = harmonicExt G δΩ (fun b : {x : V // x ∈ δΩ} ↦ f b.1) ∧
          dtnMatrix G δΩ *ᵥ (fun b : {x : V // x ∈ δΩ} ↦ f b.1) =
            σ • (fun b : {x : V // x ∈ δΩ} ↦ f b.1) := by
  let g : {x : V // x ∈ δΩ} → ℝ := fun b ↦ f b.1
  constructor
  · rintro ⟨⟨x₀, hx₀, hfx₀⟩, hharm, hbd⟩
    have hfext : f = harmonicExt G δΩ g := harmonicExt_unique hconn hne f hharm
    refine ⟨fun hg ↦ hfx₀ (congrFun hg ⟨x₀, hx₀⟩), hfext, ?_⟩
    ext b
    rw [dtnMatrix_mulVec_eq_normalDerivative δΩ g b, ← hfext, normalDerivative_apply,
      hbd b.1 b.2]
    rfl
  · rintro ⟨hg0, hfext, heig⟩
    have hne_bnd : ∃ x ∈ δΩ, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hg0 (funext fun b ↦ h b.1 b.2)
    refine ⟨hne_bnd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hfext]
      exact harmonicExt_discreteLaplacian_notMem hconn hne g hx
    · have hb := congrFun heig ⟨x, hx⟩
      rw [dtnMatrix_mulVec_eq_normalDerivative δΩ g ⟨x, hx⟩, ← hfext,
        normalDerivative_apply] at hb
      exact hb

/-- Spectral equivalence (`prop:schur`): for connected `G` and nonempty `δΩ`, the ascending
eigenvalues of `dtnMatrix G δΩ` coincide with `G.steklovEigenvalue δΩ (k + 1)`. -/
theorem eigenvaluesInc_dtnMatrix_eq_steklovEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj]
    {δΩ : Finset V} (hconn : G.Connected) (hne : δΩ.Nonempty)
    (k : Fin (Fintype.card {x : V // x ∈ δΩ})) :
    (isHermitian_dtnMatrix G δΩ).eigenvaluesInc k = G.steklovEigenvalue δΩ (k.1 + 1) := by
  let Λ := dtnMatrix G δΩ
  have hΛ := isHermitian_dtnMatrix G δΩ
  have hkB : k.1 + 1 ≤ #δΩ := by
    have hk : k.1 < #δΩ := Fintype.card_coe δΩ ▸ k.2
    omega
  rw [hΛ.eigenvaluesInc_eq_minMaxFunctional k, Matrix.minMaxFunctional_def, steklovEigenvalue_def]
  set S_cf := {r : ℝ | ∃ F : Submodule ℝ ({x : V // x ∈ δΩ} → ℝ),
    Module.finrank ℝ F = k.1 + 1 ∧
      Matrix.subspaceSupNonZero (Matrix.rayleighQuotient Λ) F = r}
  have hS_cf_bdd : BddBelow S_cf := by
    obtain ⟨c, hc⟩ := hΛ.bddBelow_rayleighQuotient ⊤
    refine ⟨min c 0, fun _ ⟨F, hFk, hr⟩ ↦ hr ▸ ?_⟩
    obtain ⟨g, hgF, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F = ⊥) ↦ by
      rw [h, finrank_bot] at hFk; omega
    have hbdd := hΛ.bddAbove_rayleighQuotient F
    exact (min_le_left c 0).trans
      ((hc ⟨g, trivial, hg0, rfl⟩).trans (le_csSup hbdd ⟨g, hgF, hg0, rfl⟩))
  have hS_cf_ne : S_cf.Nonempty := by
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
      (by simpa [Module.finrank_pi] using k.2 : k.1 + 1 ≤ Module.finrank ℝ ({x : V // x ∈ δΩ} → ℝ))
    exact ⟨_, Submodule.span ℝ (Set.range v),
      by rw [finrank_span_eq_card hv, Fintype.card_fin], rfl⟩
  let resB : (V → ℝ) →ₗ[ℝ] ({x : V // x ∈ δΩ} → ℝ) :=
    { toFun f b := f b.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hnorm_res : ∀ f : V → ℝ, boundaryNormSq δΩ f = resB f ⬝ᵥ resB f := fun f ↦ by
    rw [boundaryNormSq_def, dotProduct, ← Finset.sum_coe_sort δΩ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [resB, sq]
  refine le_antisymm ?_ ?_
  · refine le_csInf (G.steklovUpperBounds_nonempty hkB) fun r ⟨W, hWdim, hWinj, hWbd⟩ ↦ ?_
    have hker : LinearMap.ker (resB.comp W.subtype) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro ⟨f, hfW⟩ h0
      exact Subtype.ext (hWinj f hfW fun x hx ↦ congrFun h0 ⟨x, hx⟩)
    let F := W.map resB
    have hFdim : Module.finrank ℝ F = k.1 + 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (resB.comp W.subtype)
      rw [hker, finrank_bot, add_zero, hWdim, show LinearMap.range (resB.comp W.subtype) = F by
        ext g; simp [F, LinearMap.mem_range, Submodule.mem_map]] at h
      exact h
    obtain ⟨g₀, hg₀F, hg₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F = ⊥) ↦ by
      rw [h, finrank_bot] at hFdim; omega
    refine (csInf_le hS_cf_bdd ⟨F, hFdim, rfl⟩).trans ?_
    rw [Matrix.subspaceSupNonZero_def]
    refine csSup_le ⟨_, g₀, hg₀F, hg₀0, rfl⟩ fun _ ⟨g, hgF, hg0, hgr⟩ ↦ ?_
    rw [← hgr]
    obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hgF
    have hden_pos : 0 < resB f ⬝ᵥ resB f := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm fun h0 ↦ ?_)
      apply hg0
      ext b
      dsimp only [dotProduct] at h0
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_self_nonneg _).mp h0 b (Finset.mem_univ b))
    rw [Matrix.rayleighQuotient_def, div_le_iff₀ hden_pos]
    calc
      resB f ⬝ᵥ (Λ *ᵥ resB f)
          = G.edgeDirichletEnergy (harmonicExt G δΩ (resB f)) :=
            dotProduct_dtnMatrix_mulVec hconn hne (resB f)
      _ ≤ G.edgeDirichletEnergy f :=
            edgeDirichletEnergy_harmonicExt_le hconn hne (resB f) f fun _ _ ↦ rfl
      _ ≤ r * boundaryNormSq δΩ f := hWbd f hfW
      _ = r * (resB f ⬝ᵥ resB f) := by rw [hnorm_res]
  · refine le_csInf hS_cf_ne fun r ⟨F, hFdim, hFr⟩ ↦ ?_
    let W := F.map (harmonicExtLin G δΩ)
    have hWdim : Module.finrank ℝ W = k.1 + 1 := by
      rw [← (Submodule.equivMapOfInjective (harmonicExtLin G δΩ)
        (harmonicExtLin_injective G δΩ) F).finrank_eq, hFdim]
    refine csInf_le (G.bddBelow_steklovUpperBounds δΩ (Nat.succ_pos k.1))
      ⟨W, hWdim, fun f hf h0 ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨g, _, rfl⟩ := Submodule.mem_map.mp hf
      have hg0 : g = 0 := by
        ext ⟨x, hx⟩
        simpa [harmonicExtLin_apply, hx] using h0 x hx
      simp [hg0]
    · obtain ⟨g, hgF, rfl⟩ := Submodule.mem_map.mp hf
      rw [harmonicExtLin_apply]
      by_cases hg0 : g = 0
      · subst hg0
        have he0 : harmonicExt G δΩ 0 = 0 := map_zero (harmonicExtLin G δΩ)
        rw [he0, edgeDirichletEnergy_zero, boundaryNormSq_zero, mul_zero]
      · have hden_pos : 0 < g ⬝ᵥ g := by
          refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
            (Ne.symm fun h0 ↦ ?_)
          apply hg0; ext b
          dsimp only [dotProduct] at h0
          exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            mul_self_nonneg _).mp h0 b (Finset.mem_univ b))
        have hray_le : Matrix.rayleighQuotient Λ g ≤ r := by
          rw [← hFr, Matrix.subspaceSupNonZero_def]
          exact le_csSup (hΛ.bddAbove_rayleighQuotient F) ⟨g, hgF, hg0, rfl⟩
        rw [Matrix.rayleighQuotient_def, div_le_iff₀ hden_pos,
          dotProduct_dtnMatrix_mulVec hconn hne g] at hray_le
        have hbn : boundaryNormSq δΩ (harmonicExt G δΩ g) = g ⬝ᵥ g := by
          rw [hnorm_res]
          congr 1 <;> [ext b; ext b] <;> simp [resB, b.2]
        rw [hbn]
        exact hray_le

/-- Rayleigh quotient of `dtnMatrix` equals `steklovRayleigh` of the harmonic extension. -/
theorem rayleighQuotient_dtnMatrix_eq_steklovRayleigh {G : SimpleGraph V} [DecidableRel G.Adj]
    {δΩ : Finset V} (hconn : G.Connected) (hne : δΩ.Nonempty)
    (g : {x : V // x ∈ δΩ} → ℝ) :
    Matrix.rayleighQuotient (dtnMatrix G δΩ) g = G.steklovRayleigh δΩ (harmonicExt G δΩ g) := by
  rw [Matrix.rayleighQuotient_def, steklovRayleigh_def, dotProduct_dtnMatrix_mulVec hconn hne g]
  congr 1
  rw [boundaryNormSq_def, dotProduct, ← Finset.sum_coe_sort δΩ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [harmonicExt_apply_mem _ _ _ b.2, sq]

/-- `1 - dtnMatrix T T.leafFinset` is positive semidefinite for any tree `T` with
`3 ≤ Fintype.card V` (`cor:leq1`). -/
theorem dtnMatrix_le_one_of_isTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    (1 - dtnMatrix T T.leafFinset).PosSemidef := by
  have hB_diag : lapBB T T.leafFinset = 1 := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    rw [lapBB_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hu_deg : T.degree u = 1 :=
      (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp hu)
    by_cases huv : u = v
    · subst huv
      simp [hu_deg]
    · have hne : (⟨u, hu⟩ : {x : V // x ∈ T.leafFinset}) ≠ ⟨v, hv⟩ := fun h ↦
        huv (congrArg Subtype.val h)
      have hnadj : ¬ T.Adj u v :=
        hT.connected.not_adj_of_isLeaf_of_isLeaf (by simpa using hcard)
          ((T.mem_leafFinset).mp hu) ((T.mem_leafFinset).mp hv)
      simp [huv, hne, hnadj]
  have hne : T.leafFinset.Nonempty := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, _, _, hu, _⟩ := hT.exists_ne_and_degree_eq_one
    exact ⟨u, (T.mem_leafFinset).mpr ((T.isLeaf_iff_degree_eq_one).mpr hu)⟩
  have hII_pos : (lapII T T.leafFinset).PosDef := posDef_lapII hT.connected hne
  have hII_inv_psd : (lapII T T.leafFinset)⁻¹.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_lapII T T.leafFinset).inv
      fun y ↦ ?_
    have hiim : lapII T T.leafFinset * (lapII T T.leafFinset)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lapII hT.connected hne))
    let z := (lapII T T.leafFinset)⁻¹ *ᵥ y
    have hzy : lapII T T.leafFinset *ᵥ z = y := by
      simp only [z, Matrix.mulVec_mulVec, hiim, Matrix.one_mulVec]
    have hpsd := hII_pos.posSemidef.dotProduct_mulVec_nonneg z
    rw [star_trivial] at hpsd ⊢
    calc
      0 ≤ z ⬝ᵥ (lapII T T.leafFinset *ᵥ z) := hpsd
      _ = z ⬝ᵥ y := by rw [hzy]
      _ = y ⬝ᵥ z := dotProduct_comm z y
  have hsub_eq : 1 - dtnMatrix T T.leafFinset =
      (lapBI T T.leafFinset) * (lapII T T.leafFinset)⁻¹ * (lapBI T T.leafFinset)ᴴ := by
    rw [dtnMatrix_def, hB_diag, lapIB_eq_conjTranspose_lapBI]
    abel
  rw [hsub_eq]
  exact hII_inv_psd.mul_mul_conjTranspose_same (lapBI T T.leafFinset)

/-- `1 - dtnMatrix T T.leafFinset` is positive semidefinite for any finite tree `T` whose leaves
form an independent set (the standing assumption `final2.tex:362` of Corollary 2.3). -/
theorem dtnMatrix_le_one_of_isTree_of_isIndepSet {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hindep : T.IsIndepSet (T.leafFinset : Set V)) :
    (1 - dtnMatrix T T.leafFinset).PosSemidef := by
  by_cases hne : T.leafFinset.Nonempty
  · have hB_diag : lapBB T T.leafFinset = 1 := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      rw [lapBB_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      have hu_deg : T.degree u = 1 :=
        (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp hu)
      by_cases huv : u = v
      · subst huv; simp [hu_deg]
      · have hne' : (⟨u, hu⟩ : {x : V // x ∈ T.leafFinset}) ≠ ⟨v, hv⟩ := fun h ↦
          huv (congrArg Subtype.val h)
        have hnadj : ¬ T.Adj u v := hindep hu hv huv
        simp [huv, hne', hnadj]
    have hII_pos : (lapII T T.leafFinset).PosDef := posDef_lapII hT.connected hne
    have hII_inv_psd : (lapII T T.leafFinset)⁻¹.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_lapII T T.leafFinset).inv
        fun y ↦ ?_
      have hiim : lapII T T.leafFinset * (lapII T T.leafFinset)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lapII hT.connected hne))
      let z := (lapII T T.leafFinset)⁻¹ *ᵥ y
      have hzy : lapII T T.leafFinset *ᵥ z = y := by
        simp only [z, Matrix.mulVec_mulVec, hiim, Matrix.one_mulVec]
      have hpsd := hII_pos.posSemidef.dotProduct_mulVec_nonneg z
      rw [star_trivial] at hpsd ⊢
      calc 0 ≤ z ⬝ᵥ (lapII T T.leafFinset *ᵥ z) := hpsd
        _ = z ⬝ᵥ y := by rw [hzy]
        _ = y ⬝ᵥ z := dotProduct_comm z y
    have hsub_eq : 1 - dtnMatrix T T.leafFinset =
        (lapBI T T.leafFinset) * (lapII T T.leafFinset)⁻¹ * (lapBI T T.leafFinset)ᴴ := by
      rw [dtnMatrix_def, hB_diag, lapIB_eq_conjTranspose_lapBI]; abel
    rw [hsub_eq]
    exact hII_inv_psd.mul_mul_conjTranspose_same (lapBI T T.leafFinset)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hempty : (Finset.univ : Finset {x : V // x ∈ T.leafFinset}) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x _ ↦ by have := x.2; simp [hne] at this
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · exact (Matrix.isHermitian_one).sub (isHermitian_dtnMatrix T T.leafFinset)
    · simp [dotProduct, hempty]

end HarmonicAndDtN

/-- **Corollary `cor:leq1`** (`final2.tex:411-420`): for any finite tree `T` with
`3 ≤ Fintype.card V` and leaf boundary `δΩ = T.leafFinset`, every Steklov eigenvalue satisfies
`λ_k(T, δΩ) ≤ 1`. -/
theorem steklovEigenvalue_le_one_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.leafFinset.card) :
    T.steklovEigenvalue T.leafFinset k ≤ 1 := by
  classical
  have hindep : T.IsIndepSet (T.leafFinset : Set V) := by
    rw [T.coe_leafFinset]
    exact hT.connected.isIndepSet_leafSet (by simpa using hcard)
  let e : Fin T.leafFinset.card ≃ T.leafFinset := T.leafFinset.equivFin.symm
  have hmono : Monotone fun i : Fin T.leafFinset.card ↦ T.degree (e i).1 := by
    intro i j _
    have hi : T.degree (e i).1 = 1 :=
      (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp (e i).2)
    have hj : T.degree (e j).1 = 1 :=
      (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp (e j).2)
    dsimp only
    rw [hi, hj]
  let idx : Fin T.leafFinset.card := ⟨k - 1, by omega⟩
  have hle := T.steklovEigenvalue_le_degree_of_isIndepSet hindep e hmono idx
  have hidx : idx.1 + 1 = k := by simp [idx]; omega
  have hdeg : T.degree (e idx).1 = 1 :=
    (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp (e idx).2)
  rw [hidx, hdeg] at hle
  simpa using hle

/-- **Corollary 2.3 under the standing non-adjacency assumption** (`final2.tex:362, 411-420`):
for any finite graph `T` whose leaf set `T.leafFinset` is independent, every Steklov eigenvalue
satisfies `λ_k(T, T.leafFinset) ≤ 1`. -/
theorem steklovEigenvalue_le_one_of_isTree_of_isIndepSet {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hindep : T.IsIndepSet (T.leafFinset : Set V)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.leafFinset.card) :
    T.steklovEigenvalue T.leafFinset k ≤ 1 := by
  classical
  let e : Fin T.leafFinset.card ≃ T.leafFinset := T.leafFinset.equivFin.symm
  have hmono : Monotone fun i : Fin T.leafFinset.card ↦ T.degree (e i).1 := by
    intro i j _
    have hi : T.degree (e i).1 = 1 :=
      (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp (e i).2)
    have hj : T.degree (e j).1 = 1 :=
      (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp (e j).2)
    dsimp only
    rw [hi, hj]
  let idx : Fin T.leafFinset.card := ⟨k - 1, by omega⟩
  have hle := T.steklovEigenvalue_le_degree_of_isIndepSet hindep e hmono idx
  have hidx : idx.1 + 1 = k := by simp [idx]; omega
  have hdeg : T.degree (e idx).1 = 1 :=
    (T.isLeaf_iff_degree_eq_one).mp ((T.mem_leafFinset).mp (e idx).2)
  rw [hidx, hdeg] at hle
  simpa using hle

end Papers.arxiv_2603_26251
