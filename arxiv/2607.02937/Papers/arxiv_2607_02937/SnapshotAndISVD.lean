module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirpasha Hedayat, Laura Balzano, Karthik
   Duraisamy, "In-context learning from self-generated trajectories for adaptive model
   reduction", arXiv:2607.02937 (v3), https://arxiv.org/abs/2607.02937. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Snapshot Channels, Truncated iSVD with Forgetting, and Weighted Snapshot History

This module formalizes the snapshot channel decomposition, the truncated incremental singular
value decomposition (iSVD) update with forgetting, and the exponentially weighted snapshot-history
second-moment recursion for adaptive reduced-order models.

## Main declarations

* `Papers.«arxiv-2607.02937».projCoeff`, `Papers.«arxiv-2607.02937».orthoResidual`,
  `Papers.«arxiv-2607.02937».orthoResidualNorm`: projection coefficients `w = Φᵀ y`,
  orthogonal residual `r_y = y - Φ w`, and Euclidean residual norm `ρ = ‖r_y‖₂`.
* `Papers.«arxiv-2607.02937».IsInSpanSnapshot`,
  `Papers.«arxiv-2607.02937».IsOutOfSpanSnapshot`: characterization of in-span (`ρ = 0`,
  equivalently `y ∈ span(Φ)`) and out-of-span (`ρ > 0`) snapshots.
* `Papers.«arxiv-2607.02937».isvdCoreMatrix`,
  `Papers.«arxiv-2607.02937».isvdReducedCoreMatrix`: the `(r + 1) × (r + 1)` core matrix `K`
  and `r × (r + 1)` reduced in-span core matrix `K_in`, with exact covariance factorizations
  `K * Kᵀ` and `K_in * K_inᵀ`.
* `Papers.«arxiv-2607.02937».augmentedBasis`,
  `Papers.«arxiv-2607.02937».isvd_ambient_second_moment_eq`,
  `Papers.«arxiv-2607.02937».IsOutOfSpanISVDUpdate`,
  `Papers.«arxiv-2607.02937».isvdOutUpdatePhi`: augmented basis `[Φ | r̂]`, ambient
  second-moment identity, truncated rank-`r` out-of-span iSVD update, and column-orthonormality
  preservation.
* `Papers.«arxiv-2607.02937».weightedHistoryMatrix`,
  `Papers.«arxiv-2607.02937».weightedSecondMoment`: exponentially weighted snapshot-history
  matrix `Y_k` and second-moment recursion `M_{k+1} = γ² M_k + y yᵀ`.

## Source correspondence

This module corresponds to `draft.tex` (`arXiv:2607.02937v3`):
* Definition `\label{def:out_in_span_snapshots}` and
  Eq. `\label{eq:methods_snapshot_decomposition}`:
  `projCoeff`, `orthoResidual`, `orthoResidualNorm`, `IsInSpanSnapshot`, `IsOutOfSpanSnapshot`,
  `isInSpanSnapshot_iff_mem_range`, `isInSpanSnapshot_mulVec`.
* Definition `\label{def:truncated_isvd}` and
  Eqs. `\label{eq:isvd_core}`–`\label{eq:isvd_update}`:
  `isvdCoreMatrix`, `isvdCoreCov_eq`, `isvdCoreCov_eq_svd`, `isvdReducedCoreMatrix`,
  `isvdReducedCoreCov_eq`, `isvdCoreCov_zero`, `isvd_inSpan_ambient_second_moment_eq`,
  `augmentedBasis`, `isvd_ambient_second_moment_eq`, `IsOutOfSpanISVDUpdate`,
  `isvdOutUpdatePhi`, `isvdOutUpdateSigma`, `isOrthonormalCols_isvdOutUpdatePhi`.
* Weighted snapshot history Eq. `\label{eq:weighted_covariance_full}`:
  `weightedHistoryMatrix`, `weightedSecondMoment`, `weightedSecondMoment_snoc`,
  `weightedSecondMoment_eq_sum`.
-/

public section

namespace Papers.arxiv_2607_02937

open scoped Matrix

/-! ### 1. Out-of-Span and In-Span Snapshot Decomposition -/

section SnapshotChannels

/-- Projection coordinates `w := Φᵀ *ᵥ y` of a snapshot `y` onto the columns of `Φ`. -/
def projCoeff {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) : Fin r → ℝ :=
  Phiᵀ *ᵥ y

theorem projCoeff_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    projCoeff Phi y = Phiᵀ *ᵥ y := by rfl

@[simp, grind =]
theorem projCoeff_apply {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) (i : Fin r) :
    projCoeff Phi y i = ∑ j : Fin N, Phi j i * y j := by
  simp only [projCoeff_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Orthogonal residual `r_y := y - Φ *ᵥ (Φᵀ *ᵥ y)` of `y` relative to `span(Φ)`. -/
def orthoResidual {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) : Fin N → ℝ :=
  y - Phi *ᵥ projCoeff Phi y

theorem orthoResidual_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    orthoResidual Phi y = y - Phi *ᵥ projCoeff Phi y := by rfl

@[simp, grind =]
theorem orthoResidual_apply {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ)
    (i : Fin N) :
    orthoResidual Phi y i = y i - (Phi *ᵥ projCoeff Phi y) i := by rfl

/-- Euclidean residual norm `ρ := ‖r_y‖₂`. -/
noncomputable def orthoResidualNorm {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    ℝ :=
  Real.sqrt (orthoResidual Phi y ⬝ᵥ orthoResidual Phi y)

theorem orthoResidualNorm_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    orthoResidualNorm Phi y = Real.sqrt (orthoResidual Phi y ⬝ᵥ orthoResidual Phi y) := by rfl

theorem orthoResidualNorm_nonneg {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    0 ≤ orthoResidualNorm Phi y := by
  rw [orthoResidualNorm_def]
  exact Real.sqrt_nonneg _

theorem sq_orthoResidualNorm {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    orthoResidualNorm Phi y ^ 2 = orthoResidual Phi y ⬝ᵥ orthoResidual Phi y := by
  rw [orthoResidualNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

theorem orthoResidualNorm_eq_norm_toLp {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (y : Fin N → ℝ) :
    orthoResidualNorm Phi y = ‖WithLp.toLp 2 (orthoResidual Phi y)‖ := by
  rw [orthoResidualNorm_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- A snapshot `y` is *in-span* with respect to `Φ` if its orthogonal residual norm is zero. -/
def IsInSpanSnapshot {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) : Prop :=
  orthoResidualNorm Phi y = 0

theorem isInSpanSnapshot_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    IsInSpanSnapshot Phi y ↔ orthoResidualNorm Phi y = 0 := by exact Iff.rfl

@[simp, grind =]
theorem isInSpanSnapshot_iff {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    IsInSpanSnapshot Phi y ↔ orthoResidualNorm Phi y = 0 := by exact Iff.rfl

/-- A snapshot `y` is *out-of-span* with respect to `Φ` if its orthogonal residual norm is
strictly positive. -/
def IsOutOfSpanSnapshot {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) : Prop :=
  0 < orthoResidualNorm Phi y

theorem isOutOfSpanSnapshot_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    IsOutOfSpanSnapshot Phi y ↔ 0 < orthoResidualNorm Phi y := by exact Iff.rfl

@[simp, grind =]
theorem isOutOfSpanSnapshot_iff {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    IsOutOfSpanSnapshot Phi y ↔ 0 < orthoResidualNorm Phi y := by exact Iff.rfl

/-- For an orthonormal basis `Φ`, `projCoeff Phi (Φ *ᵥ a) = a`. -/
theorem projCoeff_mulVec {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (a : Fin r → ℝ) :
    projCoeff Phi (Phi *ᵥ a) = a := by
  rw [projCoeff_def, Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hPhi,
    Matrix.one_mulVec]

/-- For an orthonormal basis `Φ`, every in-span vector `Φ *ᵥ a` has zero orthogonal residual. -/
theorem orthoResidual_mulVec {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (a : Fin r → ℝ) :
    orthoResidual Phi (Phi *ᵥ a) = 0 := by
  rw [orthoResidual_def, projCoeff_mulVec hPhi, sub_self]

/-- For an orthonormal basis `Φ`, every vector `Φ *ᵥ a` has zero residual norm. -/
theorem orthoResidualNorm_mulVec {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (a : Fin r → ℝ) :
    orthoResidualNorm Phi (Phi *ᵥ a) = 0 := by
  rw [orthoResidualNorm_def, orthoResidual_mulVec hPhi, dotProduct_zero, Real.sqrt_zero]

/-- Every vector `Φ *ᵥ a` with `Φ` orthonormal-column is an in-span snapshot. -/
theorem isInSpanSnapshot_mulVec {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (a : Fin r → ℝ) :
    IsInSpanSnapshot Phi (Phi *ᵥ a) := by
  rw [isInSpanSnapshot_iff]
  exact orthoResidualNorm_mulVec hPhi a

/-- No vector `Φ *ᵥ a` is out-of-span when `Φ` has orthonormal columns. -/
theorem not_isOutOfSpanSnapshot_mulVec {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (a : Fin r → ℝ) :
    ¬ IsOutOfSpanSnapshot Phi (Phi *ᵥ a) := by
  rw [isOutOfSpanSnapshot_iff, orthoResidualNorm_mulVec hPhi]
  exact lt_irrefl 0

/-- An orthonormal-column matrix annihilates the orthogonal residual: `Φᵀ *ᵥ r_y = 0`. -/
theorem transpose_mulVec_orthoResidual {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (y : Fin N → ℝ) :
    Phiᵀ *ᵥ orthoResidual Phi y = 0 := by
  rw [orthoResidual_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.isOrthonormalCols_iff.mp hPhi, Matrix.one_mulVec, projCoeff_def, sub_self]

/-- The orthogonal residual `r_y` is orthogonal to every vector `Φ *ᵥ a` in `span(Φ)`. -/
theorem dotProduct_mulVec_orthoResidual {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (a : Fin r → ℝ) (y : Fin N → ℝ) :
    (Phi *ᵥ a) ⬝ᵥ orthoResidual Phi y = 0 := by
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    transpose_mulVec_orthoResidual hPhi y, dotProduct_zero]

/-- Symmetry of orthogonality: `r_y ⬝ᵥ (Φ *ᵥ a) = 0`. -/
theorem dotProduct_orthoResidual_mulVec {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (y : Fin N → ℝ) (a : Fin r → ℝ) :
    orthoResidual Phi y ⬝ᵥ (Phi *ᵥ a) = 0 := by
  rw [dotProduct_comm, dotProduct_mulVec_orthoResidual hPhi a y]

/-- Pythagorean decomposition `‖y‖₂² = ‖w‖₂² + ρ²` for an orthonormal basis `Φ`. -/
theorem dotProduct_self_eq_add_orthoResidual {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (y : Fin N → ℝ) :
    y ⬝ᵥ y = projCoeff Phi y ⬝ᵥ projCoeff Phi y + orthoResidualNorm Phi y ^ 2 := by
  have hy : y = Phi *ᵥ projCoeff Phi y + orthoResidual Phi y := by
    rw [orthoResidual_def, add_sub_cancel]
  have hPhi_norm : (Phi *ᵥ projCoeff Phi y) ⬝ᵥ (Phi *ᵥ projCoeff Phi y) =
      projCoeff Phi y ⬝ᵥ projCoeff Phi y := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      Matrix.isOrthonormalCols_iff.mp hPhi, Matrix.one_mulVec]
  calc
    y ⬝ᵥ y = (Phi *ᵥ projCoeff Phi y + orthoResidual Phi y) ⬝ᵥ
        (Phi *ᵥ projCoeff Phi y + orthoResidual Phi y) := by
          conv_lhs => rw [hy]
    _ = (Phi *ᵥ projCoeff Phi y) ⬝ᵥ (Phi *ᵥ projCoeff Phi y) +
          (Phi *ᵥ projCoeff Phi y) ⬝ᵥ orthoResidual Phi y +
          (orthoResidual Phi y ⬝ᵥ (Phi *ᵥ projCoeff Phi y) +
            orthoResidual Phi y ⬝ᵥ orthoResidual Phi y) := by
          simp only [dotProduct_add, add_dotProduct]
          ring
    _ = projCoeff Phi y ⬝ᵥ projCoeff Phi y + orthoResidualNorm Phi y ^ 2 := by
          rw [hPhi_norm, dotProduct_mulVec_orthoResidual hPhi,
            dotProduct_orthoResidual_mulVec hPhi, sq_orthoResidualNorm]
          ring

/-- Vanishing of `orthoResidualNorm Phi y` is equivalent to `orthoResidual Phi y = 0`. -/
theorem orthoResidualNorm_eq_zero_iff {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    orthoResidualNorm Phi y = 0 ↔ orthoResidual Phi y = 0 := by
  rw [orthoResidualNorm_eq_norm_toLp, norm_eq_zero]
  constructor
  · intro h
    simpa using h
  · intro h
    simp [h]

/-- Equivalence `ρ = 0 ↔ y ∈ span(Φ)` for an orthonormal-column matrix `Φ`. -/
theorem isInSpanSnapshot_iff_mem_range {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (y : Fin N → ℝ) :
    IsInSpanSnapshot Phi y ↔ y ∈ LinearMap.range Phi.mulVecLin := by
  rw [isInSpanSnapshot_iff, orthoResidualNorm_eq_zero_iff, orthoResidual_def, sub_eq_zero]
  constructor
  · intro hy
    exact ⟨projCoeff Phi y, by simpa [Matrix.mulVecLin_apply] using hy.symm⟩
  · rintro ⟨a, ha⟩
    have hy : y = Phi *ᵥ a := by simpa [Matrix.mulVecLin_apply] using ha.symm
    rw [hy, projCoeff_mulVec hPhi]

/-- Equivalence `ρ > 0 ↔ y ∉ span(Φ)` for an orthonormal-column matrix `Φ`. -/
theorem isOutOfSpanSnapshot_iff_not_mem_range {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (y : Fin N → ℝ) :
    IsOutOfSpanSnapshot Phi y ↔ y ∉ LinearMap.range Phi.mulVecLin := by
  rw [isOutOfSpanSnapshot_iff, ← isInSpanSnapshot_iff_mem_range hPhi y, isInSpanSnapshot_iff]
  exact lt_iff_le_and_ne.trans
    ⟨fun ⟨_, hne⟩ ↦ hne.symm, fun hne ↦ ⟨orthoResidualNorm_nonneg Phi y, Ne.symm hne⟩⟩

/-- Unit normalized residual direction `r̂ := ρ⁻¹ • r_y`. -/
noncomputable def unitResidualDir {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (y : Fin N → ℝ) : Fin N → ℝ :=
  (orthoResidualNorm Phi y)⁻¹ • orthoResidual Phi y

theorem unitResidualDir_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    unitResidualDir Phi y = (orthoResidualNorm Phi y)⁻¹ • orthoResidual Phi y := by rfl

@[simp, grind =]
theorem unitResidualDir_apply {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ)
    (i : Fin N) :
    unitResidualDir Phi y i = (orthoResidualNorm Phi y)⁻¹ * orthoResidual Phi y i := by rfl

/-- When `ρ > 0`, `unitResidualDir Phi y` has unit Euclidean norm (`r̂ ⬝ᵥ r̂ = 1`). -/
theorem dotProduct_unitResidualDir_self {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {y : Fin N → ℝ} (hpos : 0 < orthoResidualNorm Phi y) :
    unitResidualDir Phi y ⬝ᵥ unitResidualDir Phi y = 1 := by
  rw [unitResidualDir_def, dotProduct_smul, smul_dotProduct, ← sq_orthoResidualNorm,
    smul_eq_mul, smul_eq_mul]
  have hne : orthoResidualNorm Phi y ≠ 0 := hpos.ne'
  field_simp [hne]

/-- For an orthonormal basis `Φ`, the normalized residual `r̂` is orthogonal to `Φ`:
`Φᵀ *ᵥ r̂ = 0`. -/
theorem transpose_mulVec_unitResidualDir {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (y : Fin N → ℝ) :
    Phiᵀ *ᵥ unitResidualDir Phi y = 0 := by
  rw [unitResidualDir_def, Matrix.mulVec_smul, transpose_mulVec_orthoResidual hPhi, smul_zero]

/-- When `ρ > 0`, the snapshot decomposes as `y = Φ w + ρ r̂`. -/
theorem mulVec_projCoeff_add_smul_unitResidualDir {N r : ℕ}
    (Phi : Matrix (Fin N) (Fin r) ℝ) {y : Fin N → ℝ} (hpos : 0 < orthoResidualNorm Phi y) :
    Phi *ᵥ projCoeff Phi y + orthoResidualNorm Phi y • unitResidualDir Phi y = y := by
  rw [unitResidualDir_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, orthoResidual_def,
    add_sub_cancel]

end SnapshotChannels

/-! ### 2. iSVD Core Matrix, Reduced Core Matrix, and Augmented Basis -/

section ISVDCore

/-- The `(r + 1) × (r + 1)` iSVD core matrix `K = [[γ Σ, w], [0ᵀ, ρ]]`. -/
def isvdCoreMatrix {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (w : Fin r → ℝ) (ρ : ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (γ • Matrix.diagonal σ) (Matrix.replicateCol (Fin 1) w) 0
      (Matrix.diagonal fun _ ↦ ρ))

theorem isvdCoreMatrix_def {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (w : Fin r → ℝ) (ρ : ℝ) :
    isvdCoreMatrix σ γ w ρ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (γ • Matrix.diagonal σ) (Matrix.replicateCol (Fin 1) w) 0
          (Matrix.diagonal fun _ ↦ ρ)) := by rfl

@[simp, grind =]
theorem isvdCoreMatrix_apply_castSucc_castSucc {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ)
    (w : Fin r → ℝ) (ρ : ℝ) (i j : Fin r) :
    isvdCoreMatrix σ γ w ρ i.castSucc j.castSucc =
      if i = j then γ * σ i else 0 := by
  simp only [isvdCoreMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castSucc, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =]
theorem isvdCoreMatrix_apply_castSucc_last {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ)
    (w : Fin r → ℝ) (ρ : ℝ) (i : Fin r) :
    isvdCoreMatrix σ γ w ρ i.castSucc (Fin.last r) = w i := by
  simp only [isvdCoreMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last,
    Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply]

@[simp, grind =]
theorem isvdCoreMatrix_apply_last_castSucc {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ)
    (w : Fin r → ℝ) (ρ : ℝ) (j : Fin r) :
    isvdCoreMatrix σ γ w ρ (Fin.last r) j.castSucc = 0 := by
  simp only [isvdCoreMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_last, finSumFinEquiv_symm_apply_castSucc,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

@[simp, grind =]
theorem isvdCoreMatrix_apply_last_last {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ)
    (w : Fin r → ℝ) (ρ : ℝ) :
    isvdCoreMatrix σ γ w ρ (Fin.last r) (Fin.last r) = ρ := by
  simp only [isvdCoreMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_last, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
    ↓reduceIte]

/-- Block covariance matrix `[[γ² Σ² + w wᵀ, ρ w], [ρ wᵀ, ρ²]]` matching `K * Kᵀ`. -/
def isvdCoreCov {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (w : Fin r → ℝ) (ρ : ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      (γ ^ 2 • Matrix.diagonal (fun i ↦ σ i ^ 2) + Matrix.vecMulVec w w)
      (Matrix.replicateCol (Fin 1) (ρ • w))
      (Matrix.replicateRow (Fin 1) (ρ • w))
      (Matrix.diagonal fun _ ↦ ρ ^ 2))

theorem isvdCoreCov_def {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (w : Fin r → ℝ) (ρ : ℝ) :
    isvdCoreCov σ γ w ρ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (γ ^ 2 • Matrix.diagonal (fun i ↦ σ i ^ 2) + Matrix.vecMulVec w w)
          (Matrix.replicateCol (Fin 1) (ρ • w))
          (Matrix.replicateRow (Fin 1) (ρ • w))
          (Matrix.diagonal fun _ ↦ ρ ^ 2)) := by rfl

private lemma replicateCol_mul_replicateCol_transpose {r : ℕ} (u v : Fin r → ℝ) :
    Matrix.replicateCol (Fin 1) u * (Matrix.replicateCol (Fin 1) v)ᵀ = Matrix.vecMulVec u v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma reindex_mul {l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    (e₁ : l ≃ l') (e₂ : m ≃ m') (e₃ : n ≃ n') (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Exact block formula `K * Kᵀ = [[γ² Σ² + w wᵀ, ρ w], [ρ wᵀ, ρ²]]`. -/
theorem isvdCoreCov_eq {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (w : Fin r → ℝ) (ρ : ℝ) :
    isvdCoreMatrix σ γ w ρ * (isvdCoreMatrix σ γ w ρ)ᵀ = isvdCoreCov σ γ w ρ := by
  rw [isvdCoreMatrix_def, isvdCoreCov_def, Matrix.transpose_reindex, reindex_mul,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_smul, Matrix.diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, Matrix.diagonal_mul_diagonal, replicateCol_mul_replicateCol_transpose]
    refine congrArg (· + _) (congrArg (γ ^ 2 • ·) ?_)
    ext i j
    simp [Matrix.diagonal_apply, sq]
  · ext i j
    simp [Matrix.mul_apply, Fin.eq_zero j, mul_comm]
  · ext i j
    simp [Matrix.mul_apply, Fin.eq_zero i]
  · ext i j
    simp [Fin.eq_zero i, Fin.eq_zero j, sq]

/-- The `r × (r + 1)` reduced core matrix `K_in = [γ Σ | a]` for in-span updates. -/
def isvdReducedCoreMatrix {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ) :
    Matrix (Fin r) (Fin (r + 1)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin r)) finSumFinEquiv
    (Matrix.fromCols (γ • Matrix.diagonal σ) (Matrix.replicateCol (Fin 1) a))

theorem isvdReducedCoreMatrix_def {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ) :
    isvdReducedCoreMatrix σ γ a =
      Matrix.reindex (Equiv.refl (Fin r)) finSumFinEquiv
        (Matrix.fromCols (γ • Matrix.diagonal σ) (Matrix.replicateCol (Fin 1) a)) := by rfl

@[simp, grind =]
theorem isvdReducedCoreMatrix_apply_castSucc {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ)
    (i j : Fin r) :
    isvdReducedCoreMatrix σ γ a i j.castSucc = if i = j then γ * σ i else 0 := by
  simp only [isvdReducedCoreMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq, finSumFinEquiv_symm_apply_castSucc,
    Matrix.fromCols_apply_inl, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =]
theorem isvdReducedCoreMatrix_apply_last {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ)
    (i : Fin r) :
    isvdReducedCoreMatrix σ γ a i (Fin.last r) = a i := by
  simp only [isvdReducedCoreMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq, finSumFinEquiv_symm_last,
    Matrix.fromCols_apply_inr, Matrix.replicateCol_apply]

/-- Exact reduced core covariance `K_in * K_inᵀ = γ² Σ² + a aᵀ`. -/
theorem isvdReducedCoreCov_eq {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ) :
    isvdReducedCoreMatrix σ γ a * (isvdReducedCoreMatrix σ γ a)ᵀ =
      γ ^ 2 • Matrix.diagonal (fun i ↦ σ i ^ 2) + Matrix.vecMulVec a a := by
  rw [isvdReducedCoreMatrix_def, Matrix.transpose_reindex, reindex_mul,
    Matrix.reindex_refl_refl, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_smul, Matrix.diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, Matrix.diagonal_mul_diagonal, replicateCol_mul_replicateCol_transpose]
  refine congrArg (· + _) (congrArg (γ ^ 2 • ·) ?_)
  ext i j
  simp [Matrix.diagonal_apply, sq]

/-- When `ρ = 0`, `isvdCoreMatrix` has `isvdReducedCoreMatrix` in its top `r` rows and `0` in row
`r`. -/
theorem isvdCoreMatrix_zero_eq_fromRows {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ) :
    isvdCoreMatrix σ γ a 0 =
      Matrix.reindex finSumFinEquiv (Equiv.refl (Fin (r + 1)))
        (Matrix.fromRows (isvdReducedCoreMatrix σ γ a)
          (0 : Matrix (Fin 1) (Fin (r + 1)) ℝ)) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [finSumFinEquiv_symm_last]
    | cast j => simp [finSumFinEquiv_symm_last]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- When `ρ = 0`, the `(r + 1) × (r + 1)` core covariance is block-diagonal with top-left
block `K_in * K_inᵀ`. -/
theorem isvdCoreCov_zero {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ) :
    isvdCoreCov σ γ a 0 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (isvdReducedCoreMatrix σ γ a * (isvdReducedCoreMatrix σ γ a)ᵀ)
          0 0 0) := by
  rw [isvdCoreCov_def, isvdReducedCoreCov_eq]
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> ext i j <;> simp

/-- When `ρ = 0`, `Kᵀ * K = K_inᵀ * K_in`. -/
theorem isvdCoreMatrix_zero_transpose_mul {r : ℕ} (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ) :
    (isvdCoreMatrix σ γ a 0)ᵀ * isvdCoreMatrix σ γ a 0 =
      (isvdReducedCoreMatrix σ γ a)ᵀ * isvdReducedCoreMatrix σ γ a := by
  rw [isvdCoreMatrix_zero_eq_fromRows, Matrix.transpose_reindex, reindex_mul,
    Matrix.reindex_refl_refl, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_zero, Matrix.mul_zero, add_zero]

/-- Left-multiplying the reduced core matrix by `Φ` gives `[γ Φ Σ | Φ a]`. -/
theorem mul_isvdReducedCoreMatrix {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ) :
    Phi * isvdReducedCoreMatrix σ γ a =
      Matrix.reindex (Equiv.refl (Fin N)) finSumFinEquiv
        (Matrix.fromCols (γ • (Phi * Matrix.diagonal σ))
          (Matrix.replicateCol (Fin 1) (Phi *ᵥ a))) := by
  rw [isvdReducedCoreMatrix_def, ← Matrix.reindex_refl_refl Phi, reindex_mul,
    Matrix.reindex_refl_refl, Matrix.mul_fromCols, Matrix.mul_smul, ← Matrix.replicateCol_mulVec]

/-- Ambient second-moment identity for in-span updates (`y = Φ a`, `ρ = 0`):
`Φ (K_in K_inᵀ) Φᵀ = γ² Φ Σ² Φᵀ + (Φ a)(Φ a)ᵀ`. -/
theorem isvd_inSpan_ambient_second_moment_eq {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) (γ : ℝ) (a : Fin r → ℝ) :
    Phi * (isvdReducedCoreMatrix σ γ a * (isvdReducedCoreMatrix σ γ a)ᵀ) * Phiᵀ =
      γ ^ 2 • (Phi * Matrix.diagonal (fun i ↦ σ i ^ 2) * Phiᵀ) +
        Matrix.vecMulVec (Phi *ᵥ a) (Phi *ᵥ a) := by
  rw [isvdReducedCoreCov_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

private lemma fullSVD_mul_transpose_self {m n : ℕ} {D : Matrix.FullSVD m n}
    {K : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD K) :
    K * Kᵀ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by
  rcases (D.isFullSVD_iff K).mp hD with ⟨_, hV, _, _, rfl⟩
  have hVV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  rw [Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.Vᵀ, hVV, Matrix.one_mul]

/-- The core covariance `K * Kᵀ` equals `U_K * Σ_K² * U_Kᵀ` for any full SVD `D` of `K`. -/
theorem isvdCoreCov_eq_svd {r : ℕ} {σ : Fin r → ℝ} {γ : ℝ} {w : Fin r → ℝ} {ρ : ℝ}
    {D : Matrix.FullSVD (r + 1) (r + 1)} (hD : D.IsFullSVD (isvdCoreMatrix σ γ w ρ)) :
    isvdCoreCov σ γ w ρ =
      D.U * Matrix.diagonal (fun i : Fin (r + 1) ↦
        D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ ^ 2) * D.Uᵀ := by
  rw [← isvdCoreCov_eq, fullSVD_mul_transpose_self hD]
  congr 2
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.FullSVD.sigmaMatrix_apply, sq]
    · intro k _ hk
      have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 = k.1
    · have hjk : j.1 ≠ k.1 := fun h ↦ hij (Fin.ext (hik.trans h.symm))
      simp [Matrix.FullSVD.sigmaMatrix_apply, hjk]
    · simp [Matrix.FullSVD.sigmaMatrix_apply, hik]

/-- Augmented `(N × (r + 1))` basis `[Φ | r̂]`. -/
def augmentedBasis {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ) :
    Matrix (Fin N) (Fin (r + 1)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin N)) finSumFinEquiv
    (Matrix.fromCols Phi (Matrix.replicateCol (Fin 1) rHat))

theorem augmentedBasis_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ) :
    augmentedBasis Phi rHat =
      Matrix.reindex (Equiv.refl (Fin N)) finSumFinEquiv
        (Matrix.fromCols Phi (Matrix.replicateCol (Fin 1) rHat)) := by rfl

@[simp, grind =]
theorem augmentedBasis_apply_castSucc {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (rHat : Fin N → ℝ) (i : Fin N) (j : Fin r) :
    augmentedBasis Phi rHat i j.castSucc = Phi i j := by
  simp [augmentedBasis_def]

@[simp, grind =]
theorem augmentedBasis_apply_last {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ)
    (i : Fin N) :
    augmentedBasis Phi rHat i (Fin.last r) = rHat i := by
  simp [augmentedBasis_def, finSumFinEquiv_symm_last]

/-- If `Φ` has orthonormal columns and `r̂` is a unit vector orthogonal to all columns of `Φ`,
then `[Φ | r̂]` has orthonormal columns. -/
theorem isOrthonormalCols_augmentedBasis {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {rHat : Fin N → ℝ} (hPhi : Phi.IsOrthonormalCols) (hOrtho : Phiᵀ *ᵥ rHat = 0)
    (hUnit : rHat ⬝ᵥ rHat = 1) :
    (augmentedBasis Phi rHat).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, augmentedBasis_def, Matrix.transpose_reindex, reindex_mul,
    Matrix.transpose_fromCols]
  have hmul : Matrix.fromRows Phiᵀ (Matrix.replicateCol (Fin 1) rHat)ᵀ *
      Matrix.fromCols Phi (Matrix.replicateCol (Fin 1) rHat) =
      (1 : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ) := by
    rw [Matrix.fromRows_mul_fromCols]
    ext (i | i) (j | j)
    · simpa only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Sum.inl.injEq] using
        congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) i) j
    · have hi := congrFun hOrtho i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
    · have hj := congrFun hOrtho j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hj
    · have hij : i = j := Subsingleton.elim i j
      subst hij
      simpa [Matrix.mul_apply, dotProduct] using hUnit
  rw [hmul]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- When `ρ > 0`, `[Φ | r̂] * K = [γ Φ Σ | y]`. -/
theorem augmentedBasis_mul_isvdCoreMatrix {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) {y : Fin N → ℝ} (hpos : 0 < orthoResidualNorm Phi y) (γ : ℝ) :
    augmentedBasis Phi (unitResidualDir Phi y) *
        isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y) =
      Matrix.reindex (Equiv.refl (Fin N)) finSumFinEquiv
        (Matrix.fromCols (γ • (Phi * Matrix.diagonal σ))
          (Matrix.replicateCol (Fin 1) y)) := by
  rw [augmentedBasis_def, isvdCoreMatrix_def, reindex_mul, Matrix.fromCols_mul_fromBlocks,
    Matrix.mul_zero, add_zero, Matrix.mul_smul, ← Matrix.replicateCol_mulVec]
  congr 2
  conv_rhs => rw [← mulVec_projCoeff_add_smul_unitResidualDir Phi hpos]
  ext i j
  simp only [Matrix.add_apply, Matrix.replicateCol_apply, Matrix.mul_diagonal, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Ambient second-moment factorization for out-of-span updates (`ρ > 0`):
`[Φ | r̂] (K Kᵀ) [Φ | r̂]ᵀ = γ² Φ Σ² Φᵀ + y yᵀ`. -/
theorem isvd_ambient_second_moment_eq {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) {y : Fin N → ℝ} (hpos : 0 < orthoResidualNorm Phi y) (γ : ℝ) :
    augmentedBasis Phi (unitResidualDir Phi y) *
        isvdCoreCov σ γ (projCoeff Phi y) (orthoResidualNorm Phi y) *
        (augmentedBasis Phi (unitResidualDir Phi y))ᵀ =
      γ ^ 2 • (Phi * Matrix.diagonal (fun i ↦ σ i ^ 2) * Phiᵀ) + Matrix.vecMulVec y y := by
  have hmul :
      (augmentedBasis Phi (unitResidualDir Phi y) *
          isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y)) *
        (augmentedBasis Phi (unitResidualDir Phi y) *
          isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y))ᵀ =
      augmentedBasis Phi (unitResidualDir Phi y) *
        isvdCoreCov σ γ (projCoeff Phi y) (orthoResidualNorm Phi y) *
        (augmentedBasis Phi (unitResidualDir Phi y))ᵀ := by
    rw [← isvdCoreCov_eq, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hmul, augmentedBasis_mul_isvdCoreMatrix Phi σ hpos γ, Matrix.transpose_reindex,
    reindex_mul, Matrix.reindex_refl_refl, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
    replicateCol_mul_replicateCol_transpose]
  refine congrArg (· + _) (congrArg (γ ^ 2 • ·) ?_)
  rw [Matrix.mul_assoc Phi, ← Matrix.mul_assoc (Matrix.diagonal σ), Matrix.diagonal_mul_diagonal,
    ← Matrix.mul_assoc]
  refine congrArg (Phi * · * Phiᵀ) ?_
  ext i j
  simp [Matrix.diagonal_apply, sq]

/-- Ambient second-moment spectral factorization for any full SVD `D` of the out-of-span core
matrix `K`: `([Φ | r̂] U_K) Σ_K² ([Φ | r̂] U_K)ᵀ = γ² Φ Σ² Φᵀ + y yᵀ`. -/
theorem isvd_ambient_second_moment_eq_svd {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) {y : Fin N → ℝ} (hpos : 0 < orthoResidualNorm Phi y) (γ : ℝ)
    {D : Matrix.FullSVD (r + 1) (r + 1)}
    (hD : D.IsFullSVD (isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y))) :
    (augmentedBasis Phi (unitResidualDir Phi y) * D.U) *
        Matrix.diagonal (fun i : Fin (r + 1) ↦
          D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ ^ 2) *
        (augmentedBasis Phi (unitResidualDir Phi y) * D.U)ᵀ =
      γ ^ 2 • (Phi * Matrix.diagonal (fun i ↦ σ i ^ 2) * Phiᵀ) + Matrix.vecMulVec y y := by
  calc
    (augmentedBasis Phi (unitResidualDir Phi y) * D.U) *
          Matrix.diagonal (fun i : Fin (r + 1) ↦
            D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ ^ 2) *
          (augmentedBasis Phi (unitResidualDir Phi y) * D.U)ᵀ
        = augmentedBasis Phi (unitResidualDir Phi y) *
            (D.U * Matrix.diagonal (fun i : Fin (r + 1) ↦
              D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ ^ 2) * D.Uᵀ) *
            (augmentedBasis Phi (unitResidualDir Phi y))ᵀ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = augmentedBasis Phi (unitResidualDir Phi y) *
          isvdCoreCov σ γ (projCoeff Phi y) (orthoResidualNorm Phi y) *
          (augmentedBasis Phi (unitResidualDir Phi y))ᵀ := by
          rw [← isvdCoreCov_eq_svd hD]
    _ = γ ^ 2 • (Phi * Matrix.diagonal (fun i ↦ σ i ^ 2) * Phiᵀ) + Matrix.vecMulVec y y :=
          isvd_ambient_second_moment_eq Phi σ hpos γ

/-- Leading `r` columns `U(:, 1:r)` of an `(r + 1) × (r + 1)` matrix `U`. -/
def leftTruncCols {m r : ℕ} (U : Matrix (Fin m) (Fin (r + 1)) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  U.submatrix id Fin.castSucc

theorem leftTruncCols_def {m r : ℕ} (U : Matrix (Fin m) (Fin (r + 1)) ℝ) :
    leftTruncCols U = U.submatrix id Fin.castSucc := by rfl

@[simp, grind =]
theorem leftTruncCols_apply {m r : ℕ} (U : Matrix (Fin m) (Fin (r + 1)) ℝ)
    (i : Fin m) (j : Fin r) :
    leftTruncCols U i j = U i j.castSucc := by rfl

/-- Leading `r` singular values `Σ_K(1:r, 1:r)` extracted from a `FullSVD (r + 1) (r + 1)`. -/
def truncSingularValues {r : ℕ} (D : Matrix.FullSVD (r + 1) (r + 1)) : Fin r → ℝ :=
  fun i ↦ D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_succ_of_lt i.2, Nat.lt_succ_of_lt i.2⟩⟩

theorem truncSingularValues_def {r : ℕ} (D : Matrix.FullSVD (r + 1) (r + 1)) :
    truncSingularValues D =
      fun i ↦ D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_succ_of_lt i.2, Nat.lt_succ_of_lt i.2⟩⟩ := by rfl

@[simp, grind =]
theorem truncSingularValues_apply {r : ℕ} (D : Matrix.FullSVD (r + 1) (r + 1)) (i : Fin r) :
    truncSingularValues D i =
      D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_succ_of_lt i.2, Nat.lt_succ_of_lt i.2⟩⟩ := by rfl

/-- The leading `r` columns of an orthogonal `(r + 1) × (r + 1)` matrix have orthonormal
columns. -/
theorem isOrthonormalCols_leftTruncCols {r : ℕ} {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ) :
    (leftTruncCols U).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (r + 1)) ℝ).mp hU
  ext i j
  have hij := congrFun (congrFun hgram i.castSucc) j.castSucc
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, leftTruncCols_apply, Matrix.one_apply,
    Fin.castSucc_inj] using hij

/-- Truncated out-of-span iSVD update relation for any full SVD `D` of the core matrix `K`. -/
def IsOutOfSpanISVDUpdate {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (y : Fin N → ℝ) (γ : ℝ) (PhiPlus : Matrix (Fin N) (Fin r) ℝ) (σPlus : Fin r → ℝ) : Prop :=
  0 < orthoResidualNorm Phi y ∧
    ∃ D : Matrix.FullSVD (r + 1) (r + 1),
      D.IsFullSVD (isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y)) ∧
      PhiPlus = augmentedBasis Phi (unitResidualDir Phi y) * leftTruncCols D.U ∧
      σPlus = truncSingularValues D

theorem isOutOfSpanISVDUpdate_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (y : Fin N → ℝ) (γ : ℝ) (PhiPlus : Matrix (Fin N) (Fin r) ℝ) (σPlus : Fin r → ℝ) :
    IsOutOfSpanISVDUpdate Phi σ y γ PhiPlus σPlus ↔
      0 < orthoResidualNorm Phi y ∧
        ∃ D : Matrix.FullSVD (r + 1) (r + 1),
          D.IsFullSVD (isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y)) ∧
          PhiPlus = augmentedBasis Phi (unitResidualDir Phi y) * leftTruncCols D.U ∧
          σPlus = truncSingularValues D := by exact Iff.rfl

/-- Canonical truncated out-of-span iSVD basis update `[Φ | r̂] U_K(:, 1:r)`. -/
noncomputable def isvdOutUpdatePhi {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (y : Fin N → ℝ) (γ : ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  let D := Matrix.canonicalFullSVD
    (isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y))
  augmentedBasis Phi (unitResidualDir Phi y) * leftTruncCols D.U

/-- Canonical truncated out-of-span iSVD singular-value update `Σ_K(1:r, 1:r)`. -/
noncomputable def isvdOutUpdateSigma {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (y : Fin N → ℝ) (γ : ℝ) : Fin r → ℝ :=
  let D := Matrix.canonicalFullSVD
    (isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y))
  truncSingularValues D

theorem isvdOutUpdatePhi_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (y : Fin N → ℝ) (γ : ℝ) :
    isvdOutUpdatePhi Phi σ y γ =
      augmentedBasis Phi (unitResidualDir Phi y) *
        leftTruncCols
          (Matrix.canonicalFullSVD
            (isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y))).U := by rfl

theorem isvdOutUpdateSigma_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (y : Fin N → ℝ) (γ : ℝ) :
    isvdOutUpdateSigma Phi σ y γ =
      truncSingularValues
        (Matrix.canonicalFullSVD
          (isvdCoreMatrix σ γ (projCoeff Phi y) (orthoResidualNorm Phi y))) := by rfl

/-- When `ρ > 0`, the canonical out-of-span iSVD update satisfies `IsOutOfSpanISVDUpdate`. -/
theorem isOutOfSpanISVDUpdate_canonical {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) (y : Fin N → ℝ) (γ : ℝ) (hpos : 0 < orthoResidualNorm Phi y) :
    IsOutOfSpanISVDUpdate Phi σ y γ (isvdOutUpdatePhi Phi σ y γ)
      (isvdOutUpdateSigma Phi σ y γ) := by
  exact ⟨hpos, _, Matrix.isFullSVD_canonicalFullSVD _, rfl, rfl⟩

/-- Any valid out-of-span iSVD update preserves column orthonormality, nonnegativity, and
nonincreasing ordering of the singular values. -/
theorem IsOutOfSpanISVDUpdate.properties {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {σ : Fin r → ℝ} {y : Fin N → ℝ} {γ : ℝ} {PhiPlus : Matrix (Fin N) (Fin r) ℝ}
    {σPlus : Fin r → ℝ} (hPhi : Phi.IsOrthonormalCols)
    (hUpd : IsOutOfSpanISVDUpdate Phi σ y γ PhiPlus σPlus) :
    PhiPlus.IsOrthonormalCols ∧ (∀ i, 0 ≤ σPlus i) ∧ Antitone σPlus := by
  rcases hUpd with ⟨hpos, D, hD, rfl, rfl⟩
  rcases (D.isFullSVD_iff _).mp hD with ⟨hU, _, hs_nonneg, hs_anti, _⟩
  have hAug := isOrthonormalCols_augmentedBasis hPhi (transpose_mulVec_unitResidualDir hPhi y)
    (dotProduct_unitResidualDir_self hpos)
  refine ⟨hAug.mul (isOrthonormalCols_leftTruncCols hU), fun i ↦ hs_nonneg _, fun i j hij ↦ ?_⟩
  exact hs_anti (show (⟨i.1, _⟩ : Fin (min (r + 1) (r + 1))) ≤ ⟨j.1, _⟩ from hij)

/-- The canonical out-of-span iSVD update preserves `IsOrthonormalCols` whenever `ρ > 0`. -/
theorem isOrthonormalCols_isvdOutUpdatePhi {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (σ : Fin r → ℝ) {y : Fin N → ℝ}
    (hpos : 0 < orthoResidualNorm Phi y) (γ : ℝ) :
    (isvdOutUpdatePhi Phi σ y γ).IsOrthonormalCols :=
  (isOutOfSpanISVDUpdate_canonical Phi σ y γ hpos |>.properties hPhi).1

end ISVDCore

/-! ### 3. Exponentially Weighted Snapshot History and Second-Moment Matrix -/

section WeightedHistory

/-- Exponentially weighted snapshot-history matrix
`Y_k = [γ^{k-1} y_0 | γ^{k-2} y_1 | ... | y_{k-1}]`. -/
def weightedHistoryMatrix {N : ℕ} (γ : ℝ) : {k : ℕ} → (Fin k → Fin N → ℝ) →
    Matrix (Fin N) (Fin k) ℝ
  | k, y => Matrix.of fun i j ↦ γ ^ (k - 1 - j.1) * y j i

theorem weightedHistoryMatrix_def {N k : ℕ} (γ : ℝ) (y : Fin k → Fin N → ℝ) :
    weightedHistoryMatrix γ y = Matrix.of fun i j ↦ γ ^ (k - 1 - j.1) * y j i := by rfl

@[simp, grind =]
theorem weightedHistoryMatrix_apply {N k : ℕ} (γ : ℝ) (y : Fin k → Fin N → ℝ)
    (i : Fin N) (j : Fin k) :
    weightedHistoryMatrix γ y i j = γ ^ (k - 1 - j.1) * y j i := by rfl

/-- Ambient second-moment matrix `M_k := Y_k * Y_kᵀ`. -/
def weightedSecondMoment {N k : ℕ} (γ : ℝ) (y : Fin k → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  weightedHistoryMatrix γ y * (weightedHistoryMatrix γ y)ᵀ

theorem weightedSecondMoment_def {N k : ℕ} (γ : ℝ) (y : Fin k → Fin N → ℝ) :
    weightedSecondMoment γ y = weightedHistoryMatrix γ y * (weightedHistoryMatrix γ y)ᵀ := by rfl

/-- Appending a new snapshot `yNew` updates `Y_{k+1} = [γ Y_k | yNew]`. -/
theorem weightedHistoryMatrix_snoc {N k : ℕ} (γ : ℝ) (y : Fin k → Fin N → ℝ)
    (yNew : Fin N → ℝ) :
    weightedHistoryMatrix γ (Fin.snoc y yNew) =
      Matrix.reindex (Equiv.refl (Fin N)) finSumFinEquiv
        (Matrix.fromCols (γ • weightedHistoryMatrix γ y)
          (Matrix.replicateCol (Fin 1) yNew)) := by
  ext i j
  induction j using Fin.lastCases with
  | last =>
    simp [weightedHistoryMatrix_apply, Fin.snoc_last, finSumFinEquiv_symm_last]
  | cast j =>
    have hjk : j.1 < k := j.2
    have hj : k + 1 - 1 - j.1 = (k - 1 - j.1) + 1 := by omega
    simp only [weightedHistoryMatrix_apply, Fin.val_castSucc, Fin.snoc_castSucc, hj, pow_succ',
      mul_assoc, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
      id_eq, finSumFinEquiv_symm_apply_castSucc, Matrix.fromCols_apply_inl, Matrix.smul_apply,
      smul_eq_mul]

/-- Recursive second-moment identity `M_{k+1} = γ² M_k + y yᵀ`. -/
theorem weightedSecondMoment_snoc {N k : ℕ} (γ : ℝ) (y : Fin k → Fin N → ℝ)
    (yNew : Fin N → ℝ) :
    weightedSecondMoment γ (Fin.snoc y yNew) =
      γ ^ 2 • weightedSecondMoment γ y + Matrix.vecMulVec yNew yNew := by
  rw [weightedSecondMoment_def, weightedHistoryMatrix_snoc, Matrix.transpose_reindex, reindex_mul,
    Matrix.reindex_refl_refl, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
    replicateCol_mul_replicateCol_transpose, weightedSecondMoment_def]

/-- Closed-form sum expansion `M_k = ∑_{j=0}^{k-1} γ^{2(k-1-j)} y_j y_jᵀ`. -/
theorem weightedSecondMoment_eq_sum {N k : ℕ} (γ : ℝ) (y : Fin k → Fin N → ℝ) :
    weightedSecondMoment γ y =
      ∑ j : Fin k, γ ^ (2 * (k - 1 - j.1)) • Matrix.vecMulVec (y j) (y j) := by
  ext a b
  simp only [weightedSecondMoment_def, Matrix.mul_apply, Matrix.transpose_apply,
    weightedHistoryMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [two_mul, pow_add]
  ring

/-- The exponentially weighted second-moment matrix `M_k = Y_k * Y_kᵀ` is positive
semidefinite. -/
theorem posSemidef_weightedSecondMoment {N k : ℕ} (γ : ℝ) (y : Fin k → Fin N → ℝ) :
    (weightedSecondMoment γ y).PosSemidef := by
  rw [weightedSecondMoment_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (weightedHistoryMatrix γ y)

end WeightedHistory

end Papers.arxiv_2607_02937
