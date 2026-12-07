module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Problem Setup, Block Coordinates, Weighted Norms, and Preliminary Facts

Foundational carriers, assumptions, and preliminary algebraic identities for the Adaptive
Delayed-Update Cyclic Algorithm (`ADUCA`) for generalized Minty variational inequalities
(`arXiv:2603.29128v1`, Sections 1 and 2).

## Main declarations

- `Papers.arxiv_2603_29128.BlockIdx`, `Papers.arxiv_2603_29128.BlockVec`,
  `Papers.arxiv_2603_29128.TotalVec`, `Papers.arxiv_2603_29128.blockExtract`,
  `Papers.arxiv_2603_29128.blockReassemble`, `Papers.arxiv_2603_29128.blockOp`,
  `Papers.arxiv_2603_29128.cyclicHybrid`: block-partitioned Euclidean space
  $\mathbb{R}^d = \bigoplus_{i=1}^m \mathbb{R}^{d_i}$, coordinate-block projections, block
  operators $\mathbf{F}^i$, and delayed cyclic hybrid vectors $\mathbf{u}_{k-1,i}$.
- `Papers.arxiv_2603_29128.IsPosBlockDiag`, `Papers.arxiv_2603_29128.blockDiag`,
  `Papers.arxiv_2603_29128.blockDiagInv`, `Papers.arxiv_2603_29128.concatDiag`,
  `Papers.arxiv_2603_29128.concatDiagInv`, `Papers.arxiv_2603_29128.truncateFirstBlocks`:
  positive diagonal block-scaling matrices $\boldsymbol{\Lambda}_i$, concatenated diagonal matrix
  $\boldsymbol{\Lambda}$, and block-truncated positive semidefinite matrices
  $\widehat{\mathbf{Q}}^i$.
- `Papers.arxiv_2603_29128.blockSumEReal`, `Papers.arxiv_2603_29128.IsGMVISolution`,
  `Papers.arxiv_2603_29128.gmviGap`, `Papers.arxiv_2603_29128.gmviGapEReal`: generalized Minty
  variational inequality problem and restricted gap functional.
- `Papers.arxiv_2603_29128.MonotoneSolvableVI`,
  `Papers.arxiv_2603_29128.BlockStronglyConvexReg`,
  `Papers.arxiv_2603_29128.LocalBlockLipschitzOp`: standing problem assumptions on $\mathbf{F}$
  and $g$.
- `Papers.arxiv_2603_29128.reverse_young_sq`,
  `Papers.arxiv_2603_29128.weightedNorm_sq_add_ge_reverse_young`,
  `Papers.arxiv_2603_29128.norm_sq_affine_comb`,
  `Papers.arxiv_2603_29128.weightedNorm_sq_affine_comb`: standard quadratic inequalities and
  convex-combination norm identities.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- `Eq. (P)` and `Eq. (P_approx)` (`main.tex:586-598`): `IsGMVISolution`, `gmviGap`,
  `gmviGapEReal`.
- Section 2 (`main.tex:645-665`): `BlockIdx`, `BlockVec`, `TotalVec`, `blockExtract`,
  `blockReassemble`, `blockOp`, `cyclicHybrid`, `truncateFirstBlocks`,
  `weightedNorm_sq_cyclicHybrid_eq_truncateFirstBlocks`.
- Assumption 2.1 (`main.tex:668-675`): `MonotoneSolvableVI`.
- Assumption 2.2 (`main.tex:677-688`): `BlockStronglyConvexReg`, `blockProx`.
- Assumption 2.3 (`main.tex:695-701`): `LocalBlockLipschitzOp`.
- Fact 2.4 (`main.tex:708-714`): `reverse_young_sq`,
  `weightedNorm_sq_add_ge_reverse_young`.
- Fact 2.5 (`main.tex:716-721`): `norm_sq_affine_comb`,
  `weightedNorm_sq_affine_comb`.

## Formalization Notes

None in this module. See `README.md#formalization-notes` for downstream theorem notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open Filter Set Topology BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Block-partitioned Euclidean space and cyclic hybrid vectors -/

/-- Coordinate index type $\bigsqcup_{i=1}^m \{1, \dots, d_i\}$ partitioning the coordinates into
$m$ ordered blocks of sizes $d_i$. -/
abbrev BlockIdx {m : ℕ} (d : Fin m → ℕ) : Type := Σ i : Fin m, Fin (d i)

/-- The $i$-th block Euclidean space $\mathbb{R}^{d_i}$. -/
abbrev BlockVec {m : ℕ} (d : Fin m → ℕ) (i : Fin m) : Type := EuclideanSpace ℝ (Fin (d i))

/-- The total block-partitioned Euclidean space
$\mathbb{R}^d \cong \bigoplus_{i=1}^m \mathbb{R}^{d_i}$ endowed with the standard $\ell_2$ inner
product and norm. -/
abbrev TotalVec {m : ℕ} (d : Fin m → ℕ) : Type := EuclideanSpace ℝ (BlockIdx d)

/-- Extraction $\mathbf{u} \mapsto \mathbf{u}^i \in \mathbb{R}^{d_i}$ of the $i$-th coordinate block
of $\mathbf{u}$. -/
def blockExtract {m : ℕ} {d : Fin m → ℕ} (u : TotalVec d) (i : Fin m) : BlockVec d i :=
  WithLp.toLp 2 fun j ↦ u.ofLp ⟨i, j⟩

theorem blockExtract_def {m : ℕ} {d : Fin m → ℕ} (u : TotalVec d) (i : Fin m) :
    blockExtract u i = WithLp.toLp 2 fun j ↦ u.ofLp ⟨i, j⟩ := by rfl

@[simp, grind =]
theorem blockExtract_ofLp {m : ℕ} {d : Fin m → ℕ} (u : TotalVec d) (i : Fin m) (j : Fin (d i)) :
    (blockExtract u i).ofLp j = u.ofLp ⟨i, j⟩ := by rfl

/-- Reassembly of block vectors $(\mathbf{w}^i)_{i \in [m]}$ into a full vector in
`TotalVec d`. -/
def blockReassemble {m : ℕ} {d : Fin m → ℕ} (w : ∀ i : Fin m, BlockVec d i) : TotalVec d :=
  WithLp.toLp 2 fun p ↦ (w p.1).ofLp p.2

theorem blockReassemble_def {m : ℕ} {d : Fin m → ℕ} (w : ∀ i : Fin m, BlockVec d i) :
    blockReassemble w = WithLp.toLp 2 fun p ↦ (w p.1).ofLp p.2 := by rfl

@[simp, grind =]
theorem blockReassemble_ofLp {m : ℕ} {d : Fin m → ℕ} (w : ∀ i : Fin m, BlockVec d i)
    (i : Fin m) (j : Fin (d i)) :
    (blockReassemble w).ofLp ⟨i, j⟩ = (w i).ofLp j := by rfl

@[simp, grind =]
theorem blockExtract_blockReassemble {m : ℕ} {d : Fin m → ℕ} (w : ∀ i : Fin m, BlockVec d i)
    (i : Fin m) : blockExtract (blockReassemble w) i = w i := by
  ext j; rfl

@[simp, grind =]
theorem blockReassemble_blockExtract {m : ℕ} {d : Fin m → ℕ} (u : TotalVec d) :
    blockReassemble (blockExtract u) = u := by
  ext ⟨i, j⟩; rfl

theorem totalVec_ext_block {m : ℕ} {d : Fin m → ℕ} {u v : TotalVec d}
    (h : ∀ i, blockExtract u i = blockExtract v i) : u = v := by
  rw [← blockReassemble_blockExtract u, ← blockReassemble_blockExtract v]
  congr 1; exact funext h

@[simp]
theorem blockExtract_zero {m : ℕ} {d : Fin m → ℕ} (i : Fin m) :
    blockExtract (0 : TotalVec d) i = 0 := by ext j; rfl

@[simp]
theorem blockExtract_add {m : ℕ} {d : Fin m → ℕ} (u v : TotalVec d) (i : Fin m) :
    blockExtract (u + v) i = blockExtract u i + blockExtract v i := by ext j; rfl

@[simp]
theorem blockExtract_sub {m : ℕ} {d : Fin m → ℕ} (u v : TotalVec d) (i : Fin m) :
    blockExtract (u - v) i = blockExtract u i - blockExtract v i := by ext j; rfl

@[simp]
theorem blockExtract_neg {m : ℕ} {d : Fin m → ℕ} (u : TotalVec d) (i : Fin m) :
    blockExtract (-u) i = -blockExtract u i := by ext j; rfl

@[simp]
theorem blockExtract_smul {m : ℕ} {d : Fin m → ℕ} (c : ℝ) (u : TotalVec d) (i : Fin m) :
    blockExtract (c • u) i = c • blockExtract u i := by ext j; rfl

/-- Decomposition of the Euclidean inner product on `TotalVec d` across blocks. -/
theorem inner_eq_sum_blockExtract {m : ℕ} {d : Fin m → ℕ} (u v : TotalVec d) :
    ⟪u, v⟫_ℝ = ∑ i : Fin m, ⟪blockExtract u i, blockExtract v i⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, blockExtract_ofLp]
  exact Fintype.sum_sigma (f := fun p : BlockIdx d ↦ v.ofLp p * u.ofLp p)

/-- The $i$-th block component $\mathbf{F}^i(\mathbf{u}) \in \mathbb{R}^{d_i}$ of an operator
$\mathbf{F} : \mathbb{R}^d \to \mathbb{R}^d$. -/
def blockOp {m : ℕ} {d : Fin m → ℕ} (F : TotalVec d → TotalVec d) (i : Fin m)
    (u : TotalVec d) : BlockVec d i :=
  blockExtract (F u) i

theorem blockOp_def {m : ℕ} {d : Fin m → ℕ} (F : TotalVec d → TotalVec d) (i : Fin m)
    (u : TotalVec d) : blockOp F i u = blockExtract (F u) i := by rfl

@[simp]
theorem blockReassemble_blockOp {m : ℕ} {d : Fin m → ℕ} (F : TotalVec d → TotalVec d)
    (u : TotalVec d) : blockReassemble (fun i ↦ blockOp F i u) = F u :=
  blockReassemble_blockExtract (F u)

/-- Partially updated cyclic vector
$\mathbf{u}_{\mathrm{new},\mathrm{old},i} =
(\mathbf{u}_{\mathrm{new}}^1, \dots, \mathbf{u}_{\mathrm{new}}^{i-1},
\mathbf{u}_{\mathrm{old}}^i, \dots, \mathbf{u}_{\mathrm{old}}^m)$ using updated blocks strictly
before $i$ and previous-cycle blocks from $i$ onward. -/
def cyclicHybrid {m : ℕ} {d : Fin m → ℕ} (uNew uOld : TotalVec d) (i : Fin m) : TotalVec d :=
  WithLp.toLp 2 fun p ↦ if p.1 < i then uNew.ofLp p else uOld.ofLp p

theorem cyclicHybrid_def {m : ℕ} {d : Fin m → ℕ} (uNew uOld : TotalVec d) (i : Fin m) :
    cyclicHybrid uNew uOld i =
      WithLp.toLp 2 fun p ↦ if p.1 < i then uNew.ofLp p else uOld.ofLp p := by rfl

@[simp]
theorem blockExtract_cyclicHybrid_of_lt {m : ℕ} {d : Fin m → ℕ} (uNew uOld : TotalVec d)
    {i j : Fin m} (hj : j < i) :
    blockExtract (cyclicHybrid uNew uOld i) j = blockExtract uNew j := by
  ext l; simp [cyclicHybrid_def, hj]

@[simp]
theorem blockExtract_cyclicHybrid_of_le {m : ℕ} {d : Fin m → ℕ} (uNew uOld : TotalVec d)
    {i j : Fin m} (hj : i ≤ j) :
    blockExtract (cyclicHybrid uNew uOld i) j = blockExtract uOld j := by
  ext l; simp [cyclicHybrid_def, not_lt.mpr hj]

@[simp]
theorem cyclicHybrid_self {m : ℕ} {d : Fin m → ℕ} (u : TotalVec d) (i : Fin m) :
    cyclicHybrid u u i = u := by
  ext ⟨j, l⟩; simp [cyclicHybrid_def]

@[simp]
theorem cyclicHybrid_zero_fin {m : ℕ} {d : Fin m → ℕ} (uNew uOld : TotalVec d) (hm : 0 < m) :
    cyclicHybrid uNew uOld ⟨0, hm⟩ = uOld := by
  apply totalVec_ext_block; intro j
  exact blockExtract_cyclicHybrid_of_le uNew uOld (Nat.zero_le j.1)

/-! ### Positive block-diagonal scaling matrices and truncated PSD matrices -/

/-- Positivity of all diagonal entries of block-scaling weights
$(\lambda_{i,j})_{i \in [m], j \in [d_i]}$. -/
def IsPosBlockDiag {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) : Prop :=
  ∀ i j, 0 < lam i j

theorem isPosBlockDiag_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    IsPosBlockDiag lam = ∀ i j, 0 < lam i j := by rfl

@[simp, grind =]
theorem isPosBlockDiag_iff {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ} :
    IsPosBlockDiag lam ↔ ∀ i j, 0 < lam i j := by rfl

/-- The $i$-th block diagonal matrix $\boldsymbol{\Lambda}_i = \mathrm{diag}(\lambda_i)$. -/
def blockDiag {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) (i : Fin m) :
    Matrix (Fin (d i)) (Fin (d i)) ℝ :=
  Matrix.diagonal (lam i)

theorem blockDiag_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) (i : Fin m) :
    blockDiag lam i = Matrix.diagonal (lam i) := by rfl

/-- The inverse $i$-th block diagonal matrix
$\boldsymbol{\Lambda}_i^{-1} = \mathrm{diag}(\lambda_i^{-1})$. -/
def blockDiagInv {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) (i : Fin m) :
    Matrix (Fin (d i)) (Fin (d i)) ℝ :=
  Matrix.diagonal fun j ↦ (lam i j)⁻¹

theorem blockDiagInv_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) (i : Fin m) :
    blockDiagInv lam i = Matrix.diagonal fun j ↦ (lam i j)⁻¹ := by rfl

/-- The concatenated positive diagonal matrix
$\boldsymbol{\Lambda} = \mathrm{diag}(\boldsymbol{\Lambda}_1, \dots, \boldsymbol{\Lambda}_m)$ on
`BlockIdx d`. -/
def concatDiag {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    Matrix (BlockIdx d) (BlockIdx d) ℝ :=
  Matrix.diagonal fun p ↦ lam p.1 p.2

theorem concatDiag_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    concatDiag lam = Matrix.diagonal fun p ↦ lam p.1 p.2 := by rfl

/-- The inverse concatenated diagonal matrix $\boldsymbol{\Lambda}^{-1}$ on `BlockIdx d`. -/
def concatDiagInv {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    Matrix (BlockIdx d) (BlockIdx d) ℝ :=
  Matrix.diagonal fun p ↦ (lam p.1 p.2)⁻¹

theorem concatDiagInv_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    concatDiagInv lam = Matrix.diagonal fun p ↦ (lam p.1 p.2)⁻¹ := by rfl

/-- Square root $\boldsymbol{\Lambda}^{1/2}$ of the concatenated diagonal scaling matrix. -/
def concatDiagSqrt {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    Matrix (BlockIdx d) (BlockIdx d) ℝ :=
  Matrix.diagonal fun p ↦ Real.sqrt (lam p.1 p.2)

theorem concatDiagSqrt_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    concatDiagSqrt lam = Matrix.diagonal fun p ↦ Real.sqrt (lam p.1 p.2) := by rfl

/-- Inverse square root $\boldsymbol{\Lambda}^{-1/2}$ of the concatenated diagonal scaling
matrix. -/
def concatDiagInvSqrt {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    Matrix (BlockIdx d) (BlockIdx d) ℝ :=
  Matrix.diagonal fun p ↦ (Real.sqrt (lam p.1 p.2))⁻¹

theorem concatDiagInvSqrt_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ) :
    concatDiagInvSqrt lam = Matrix.diagonal fun p ↦ (Real.sqrt (lam p.1 p.2))⁻¹ := by rfl

/-- Positive definiteness of $\boldsymbol{\Lambda}_i$ when all diagonal weights are positive. -/
theorem posDef_blockDiag {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (i : Fin m) : (blockDiag lam i).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun j ↦ hlam i j

/-- Positive definiteness of $\boldsymbol{\Lambda}_i^{-1}$ when all diagonal weights are
positive. -/
theorem posDef_blockDiagInv {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (i : Fin m) : (blockDiagInv lam i).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun j ↦ inv_pos.mpr (hlam i j)

/-- Positive definiteness of $\boldsymbol{\Lambda}$ when all diagonal weights are positive. -/
theorem posDef_concatDiag {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) : (concatDiag lam).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun p ↦ hlam p.1 p.2

/-- Positive definiteness of $\boldsymbol{\Lambda}^{-1}$ when all diagonal weights are positive. -/
theorem posDef_concatDiagInv {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) : (concatDiagInv lam).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun p ↦ inv_pos.mpr (hlam p.1 p.2)

theorem inv_blockDiag {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (i : Fin m) :
    (blockDiag lam i)⁻¹ = blockDiagInv lam i := by
  refine Matrix.inv_eq_right_inv ?_
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp [blockDiag_def, blockDiagInv_def, mul_inv_cancel₀ (hlam i j).ne']
  · simp [blockDiag_def, blockDiagInv_def, hjk]

theorem inv_concatDiag {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) :
    (concatDiag lam)⁻¹ = concatDiagInv lam := by
  refine Matrix.inv_eq_right_inv ?_
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [concatDiag_def, concatDiagInv_def, mul_inv_cancel₀ (hlam p.1 p.2).ne']
  · simp [concatDiag_def, concatDiagInv_def, hpq]

private lemma inner_toEuclideanLin_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M x y

/-- Explicit coordinate formula for $\|\mathbf{x}\|_{\boldsymbol{\Lambda}_i}^2$. -/
theorem weightedNorm_blockDiag_sq {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (i : Fin m) (x : BlockVec d i) :
    Matrix.weightedNorm (blockDiag lam i) x ^ 2 = ∑ j : Fin (d i), lam i j * x.ofLp j ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef (posDef_blockDiag hlam i).posSemidef,
    inner_toEuclideanLin_eq_dot]
  simp only [dotProduct, blockDiag_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Explicit coordinate formula for $\|\mathbf{x}\|_{\boldsymbol{\Lambda}_i^{-1}}^2$. -/
theorem weightedNorm_blockDiagInv_sq {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (i : Fin m) (x : BlockVec d i) :
    Matrix.weightedNorm (blockDiagInv lam i) x ^ 2 =
      ∑ j : Fin (d i), (lam i j)⁻¹ * x.ofLp j ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef (posDef_blockDiagInv hlam i).posSemidef,
    inner_toEuclideanLin_eq_dot]
  simp only [dotProduct, blockDiagInv_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Block-separability of the concatenated Mahalanobis norm:
$\|\mathbf{u}\|_{\boldsymbol{\Lambda}}^2 =
\sum_{i=1}^m \|\mathbf{u}^i\|_{\boldsymbol{\Lambda}_i}^2$. -/
theorem weightedNorm_concatDiag_sq {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (u : TotalVec d) :
    Matrix.weightedNorm (concatDiag lam) u ^ 2 =
      ∑ i : Fin m, Matrix.weightedNorm (blockDiag lam i) (blockExtract u i) ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef (posDef_concatDiag hlam).posSemidef,
    inner_toEuclideanLin_eq_dot]
  simp only [weightedNorm_blockDiag_sq hlam, blockExtract_ofLp, dotProduct, concatDiag_def,
    Matrix.mulVec_diagonal]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Block-separability of the inverse Mahalanobis norm:
$\|\mathbf{u}\|_{\boldsymbol{\Lambda}^{-1}}^2 =
\sum_{i=1}^m \|\mathbf{u}^i\|_{\boldsymbol{\Lambda}_i^{-1}}^2$. -/
theorem weightedNorm_concatDiagInv_sq {m : ℕ} {d : Fin m → ℕ} {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (u : TotalVec d) :
    Matrix.weightedNorm (concatDiagInv lam) u ^ 2 =
      ∑ i : Fin m, Matrix.weightedNorm (blockDiagInv lam i) (blockExtract u i) ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef (posDef_concatDiagInv hlam).posSemidef,
    inner_toEuclideanLin_eq_dot]
  simp only [weightedNorm_blockDiagInv_sq hlam, blockExtract_ofLp, dotProduct, concatDiagInv_def,
    Matrix.mulVec_diagonal]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Dual Mahalanobis Cauchy–Schwarz inequality:
$\langle \mathbf{x}, \mathbf{y} \rangle \le
\|\mathbf{x}\|_{\boldsymbol{\Lambda}^{-1}} \|\mathbf{y}\|_{\boldsymbol{\Lambda}}$. -/
theorem inner_le_weightedNorm_concatDiagInv_mul {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} (hlam : IsPosBlockDiag lam) (x y : TotalVec d) :
    ⟪x, y⟫_ℝ ≤ Matrix.weightedNorm (concatDiagInv lam) x *
      Matrix.weightedNorm (concatDiag lam) y := by
  have hAT1 : (concatDiagInvSqrt lam)ᵀ * concatDiagInvSqrt lam = concatDiagInv lam := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      have hp : 0 ≤ lam p.1 p.2 := (hlam p.1 p.2).le
      simp [concatDiagInvSqrt_def, concatDiagInv_def, ← mul_inv, Real.mul_self_sqrt hp]
    · simp [concatDiagInvSqrt_def, concatDiagInv_def, hpq]
  have hAT2 : (concatDiagSqrt lam)ᵀ * concatDiagSqrt lam = concatDiag lam := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      have hp : 0 ≤ lam p.1 p.2 := (hlam p.1 p.2).le
      simp [concatDiagSqrt_def, concatDiag_def, Real.mul_self_sqrt hp]
    · simp [concatDiagSqrt_def, concatDiag_def, hpq]
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT1,
    Matrix.weightedNorm_eq_norm_toEuclideanLin hAT2]
  have hid : ⟪x, y⟫_ℝ =
      ⟪(concatDiagInvSqrt lam).toEuclideanLin x, (concatDiagSqrt lam).toEuclideanLin y⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, ← Matrix.mul_toEuclideanLin_apply]
    have hmul : (concatDiagSqrt lam)ᵀ * concatDiagInvSqrt lam = 1 := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        have hpos : Real.sqrt (lam p.1 p.2) ≠ 0 := Real.sqrt_ne_zero'.mpr (hlam p.1 p.2)
        simp [concatDiagInvSqrt_def, concatDiagSqrt_def, mul_inv_cancel₀ hpos]
      · simp [concatDiagInvSqrt_def, concatDiagSqrt_def, hpq]
    rw [hmul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hid]
  exact real_inner_le_norm _ _

/-- Dual Mahalanobis Cauchy–Schwarz and Young inequality (`main.tex:1020`):
for every $\delta > 0$,
$\langle \mathbf{x}, \mathbf{y} \rangle \le
\frac{\delta}{2}\|\mathbf{x}\|_{\boldsymbol{\Lambda}^{-1}}^2 +
\frac{1}{2\delta}\|\mathbf{y}\|_{\boldsymbol{\Lambda}}^2$. -/
theorem inner_le_weightedNorm_young {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} (hlam : IsPosBlockDiag lam)
    {δ : ℝ} (hδ : 0 < δ) (x y : TotalVec d) :
    ⟪x, y⟫_ℝ ≤ (δ / 2) * Matrix.weightedNorm (concatDiagInv lam) x ^ 2 +
      (1 / (2 * δ)) * Matrix.weightedNorm (concatDiag lam) y ^ 2 := by
  have hcs := inner_le_weightedNorm_concatDiagInv_mul hlam x y
  set nx := Matrix.weightedNorm (concatDiagInv lam) x
  set ny := Matrix.weightedNorm (concatDiag lam) y
  have hsq : 0 ≤ (δ * nx - ny) ^ 2 := sq_nonneg _
  have hrew : (δ / 2) * nx ^ 2 + (1 / (2 * δ)) * ny ^ 2 - nx * ny =
      (δ * nx - ny) ^ 2 / (2 * δ) := by
    field_simp [hδ.ne']
    ring
  have hnn : 0 ≤ (δ * nx - ny) ^ 2 / (2 * δ) := div_nonneg hsq (by positivity)
  linarith

/-- Block-truncated matrix $\widehat{\mathbf{Q}}^i$ obtained from $\mathbf{Q}$ by setting the first
$i - 1$ blocks of rows and columns to zero (`main.tex:658-664`). -/
def truncateFirstBlocks {m : ℕ} {d : Fin m → ℕ} (Q : Matrix (BlockIdx d) (BlockIdx d) ℝ)
    (i : Fin m) : Matrix (BlockIdx d) (BlockIdx d) ℝ :=
  Matrix.of fun p q ↦ if i ≤ p.1 ∧ i ≤ q.1 then Q p q else 0

theorem truncateFirstBlocks_def {m : ℕ} {d : Fin m → ℕ} (Q : Matrix (BlockIdx d) (BlockIdx d) ℝ)
    (i : Fin m) :
    truncateFirstBlocks Q i = Matrix.of fun p q ↦ if i ≤ p.1 ∧ i ≤ q.1 then Q p q else 0 := by rfl

@[simp]
theorem truncateFirstBlocks_apply {m : ℕ} {d : Fin m → ℕ} (Q : Matrix (BlockIdx d) (BlockIdx d) ℝ)
    (i : Fin m) (p q : BlockIdx d) :
    truncateFirstBlocks Q i p q = if i ≤ p.1 ∧ i ≤ q.1 then Q p q else 0 := by rfl

/-- Truncating the first $i - 1$ blocks preserves positive semidefiniteness. -/
theorem posSemidef_truncateFirstBlocks {m : ℕ} {d : Fin m → ℕ}
    {Q : Matrix (BlockIdx d) (BlockIdx d) ℝ} (hQ : Q.PosSemidef) (i : Fin m) :
    (truncateFirstBlocks Q i).PosSemidef := by
  let P : Matrix (BlockIdx d) (BlockIdx d) ℝ :=
    Matrix.diagonal fun p ↦ if i ≤ p.1 then (1 : ℝ) else 0
  have hId : truncateFirstBlocks Q i = Pᵀ * Q * P := by
    ext p q
    simp only [truncateFirstBlocks_apply, P, Matrix.diagonal_transpose, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    by_cases hp : i ≤ p.1 <;> by_cases hq : i ≤ q.1 <;> simp [hp, hq]
  rw [hId]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same P

/-- Cyclic Mahalanobis norm identity (`main.tex:829-830`):
$\|\mathbf{u}_{\mathrm{new}} - \mathbf{u}_{\mathrm{new},\mathrm{old},i}\|_{\mathbf{Q}}^2 =
\|\mathbf{u}_{\mathrm{new}} - \mathbf{u}_{\mathrm{old}}\|_{\widehat{\mathbf{Q}}^i}^2$. -/
theorem weightedNorm_sq_cyclicHybrid_eq_truncateFirstBlocks {m : ℕ} {d : Fin m → ℕ}
    {Q : Matrix (BlockIdx d) (BlockIdx d) ℝ} (hQ : Q.PosSemidef)
    (uNew uOld : TotalVec d) (i : Fin m) :
    Matrix.weightedNorm Q (uNew - cyclicHybrid uNew uOld i) ^ 2 =
      Matrix.weightedNorm (truncateFirstBlocks Q i) (uNew - uOld) ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef hQ,
    Matrix.weightedNorm_sq_of_posSemidef (posSemidef_truncateFirstBlocks hQ i),
    inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot]
  simp only [dotProduct, Matrix.mulVec, cyclicHybrid_def, WithLp.ofLp_sub, Pi.sub_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : i ≤ p.1
  · have hp' : ¬ p.1 < i := not_lt.mpr hp
    simp only [hp', ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [truncateFirstBlocks_apply]
    by_cases hq : i ≤ q.1
    · have hq' : ¬ q.1 < i := not_lt.mpr hq
      simp [hp, hq, hq']
    · have hq' : q.1 < i := lt_of_not_ge hq
      simp [hp, hq, hq']
  · have hp' : p.1 < i := lt_of_not_ge hp
    have hzero : ∑ q : BlockIdx d,
        truncateFirstBlocks Q i p q * (uNew.ofLp q - uOld.ofLp q) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [truncateFirstBlocks_apply, hp]
    rw [hzero, mul_zero]
    simp [hp']

/-! ### Generalized Minty Variational Inequality, Gap, and Standing Assumptions -/

/-- Block-separable extended-real objective $g(\mathbf{u}) = \sum_{i=1}^m g^i(\mathbf{u}^i)$. -/
def blockSumEReal {m : ℕ} {d : Fin m → ℕ}
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u : TotalVec d) : EReal :=
  ∑ i : Fin m, gBlock i (blockExtract u i)

theorem blockSumEReal_def {m : ℕ} {d : Fin m → ℕ}
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (u : TotalVec d) :
    blockSumEReal gBlock u = ∑ i : Fin m, gBlock i (blockExtract u i) := by rfl

/-- Generalized Minty variational inequality solution (`Eq. (P)`, `main.tex:587`):
$\mathbf{u}^* \in \mathbb{R}^d$ solves (P) if
$\langle \mathbf{F}(\mathbf{u}), \mathbf{u} - \mathbf{u}^* \rangle + g(\mathbf{u}) - g(\mathbf{u}^*)
\ge 0$ for all $\mathbf{u} \in \mathbb{R}^d$. -/
def IsGMVISolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (uStar : E) : Prop :=
  ∀ u : E, (0 : EReal) ≤ (⟪F u, u - uStar⟫_ℝ : EReal) + g u - g uStar

theorem isGMVISolution_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (uStar : E) :
    IsGMVISolution F g uStar =
      ∀ u : E, (0 : EReal) ≤ (⟪F u, u - uStar⟫_ℝ : EReal) + g u - g uStar := by rfl

@[simp, grind =]
theorem isGMVISolution_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {g : E → EReal} {uStar : E} :
    IsGMVISolution F g uStar ↔
      ∀ u : E, (0 : EReal) ≤ (⟪F u, u - uStar⟫_ℝ : EReal) + g u - g uStar := by rfl

/-- Any GMVI solution for a proper functional $g$ lies in the effective domain
$\mathrm{dom}(g) = \{\mathbf{u} \mid g(\mathbf{u}) \neq \top\}$. -/
theorem IsGMVISolution.ne_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {g : E → EReal} {uStar : E}
    (hsol : IsGMVISolution F g uStar) (hprop : TauCeti.IsProper g) : g uStar ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hprop.exists_ne_top
  intro htop
  have h := hsol u₀
  rw [htop, ← EReal.coe_toReal hu₀ (hprop.ne_bot u₀), ← EReal.coe_add, EReal.sub_top] at h
  exact not_le_of_gt EReal.bot_lt_zero h

/-- Real-valued characterization of `IsGMVISolution` for proper $g$:
$\mathbf{u}^* \in \mathrm{dom}(g)$ and
$\langle \mathbf{F}(\mathbf{u}), \mathbf{u} - \mathbf{u}^* \rangle +
g(\mathbf{u}) - g(\mathbf{u}^*) \ge 0$ for all $\mathbf{u} \in \mathrm{dom}(g)$. -/
theorem isGMVISolution_iff_dom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {g : E → EReal} (hprop : TauCeti.IsProper g) {uStar : E} :
    IsGMVISolution F g uStar ↔
      g uStar ≠ ⊤ ∧ ∀ u : E, g u ≠ ⊤ →
        0 ≤ ⟪F u, u - uStar⟫_ℝ + (g u).toReal - (g uStar).toReal := by
  constructor
  · intro hsol
    have hst := hsol.ne_top hprop
    refine ⟨hst, fun u hu ↦ ?_⟩
    have h := hsol u
    rw [← EReal.coe_toReal hu (hprop.ne_bot u), ← EReal.coe_toReal hst (hprop.ne_bot uStar),
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_nonneg] at h
    exact h
  · rintro ⟨hst, hdom⟩ u
    rcases eq_or_ne (g u) ⊤ with hutop | hutop
    · rw [hutop, ← EReal.coe_toReal hst (hprop.ne_bot uStar), EReal.add_top_of_ne_bot
        (EReal.coe_ne_bot _), EReal.top_sub_coe]
      exact le_top
    · rw [← EReal.coe_toReal hutop (hprop.ne_bot u), ← EReal.coe_toReal hst (hprop.ne_bot uStar),
        ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_nonneg]
      exact hdom u hutop

/-- Extended-real restricted gap functional (`Eq. (P_approx)`, `main.tex:597`):
$\mathrm{Gap}(\mathbf{w}; \mathbf{u}) =
\langle \mathbf{F}(\mathbf{u}), \mathbf{w} - \mathbf{u} \rangle + g(\mathbf{w}) - g(\mathbf{u})$. -/
def gmviGapEReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (w u : E) : EReal :=
  (⟪F u, w - u⟫_ℝ : EReal) + g w - g u

theorem gmviGapEReal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (w u : E) :
    gmviGapEReal F g w u = (⟪F u, w - u⟫_ℝ : EReal) + g w - g u := by rfl

/-- Real-valued restricted gap functional on $\mathrm{dom}(g)$:
$\mathrm{Gap}(\mathbf{w}; \mathbf{u}) =
\langle \mathbf{F}(\mathbf{u}), \mathbf{w} - \mathbf{u} \rangle + g(\mathbf{w}) - g(\mathbf{u})$. -/
def gmviGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (w u : E) : ℝ :=
  ⟪F u, w - u⟫_ℝ + (g w).toReal - (g u).toReal

theorem gmviGap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (w u : E) :
    gmviGap F g w u = ⟪F u, w - u⟫_ℝ + (g w).toReal - (g u).toReal := by rfl

/-- On $\mathrm{dom}(g)$, `gmviGapEReal` is the coercion of `gmviGap`. -/
theorem gmviGapEReal_eq_coe_gmviGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {g : E → EReal} (hprop : TauCeti.IsProper g) {w u : E}
    (hw : g w ≠ ⊤) (hu : g u ≠ ⊤) :
    gmviGapEReal F g w u = (gmviGap F g w u : EReal) := by
  rw [gmviGapEReal_def, gmviGap_def]
  have hwg := EReal.coe_toReal hw (hprop.ne_bot w)
  have hug := EReal.coe_toReal hu (hprop.ne_bot u)
  rw [EReal.coe_sub, EReal.coe_add, hwg, hug]

/-- Standing monotonicity and solution-existence assumption (Assumption 2.1,
`main.tex:668-675`): $\mathbf{F}$ is monotone on the whole space and the GMVI solution set is
nonempty. -/
structure MonotoneSolvableVI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) : Prop where
  /-- Monotonicity $\langle \mathbf{F}(\mathbf{u}) - \mathbf{F}(\mathbf{v}), \mathbf{u} - \mathbf{v}
  \rangle \ge 0$ for all $\mathbf{u}, \mathbf{v}$. -/
  monotone : GameTheory.IsMonotoneOperatorOn Set.univ F
  /-- Existence of at least one GMVI solution $\mathbf{u}^*$. -/
  exists_sol : ∃ uStar : E, IsGMVISolution F g uStar

/-- Block-wise proximal operator (`main.tex:685-687`):
$\mathrm{prox}_{\eta g^i}(\mathbf{v}^i; \boldsymbol{\Lambda}_i) =
\mathrm{argmin}_{\mathbf{u}^i} \{ g^i(\mathbf{u}^i) +
\frac{1}{2\eta} \|\mathbf{u}^i - \mathbf{v}^i\|_{\boldsymbol{\Lambda}_i}^2 \}$, defined via the
canonical `TauCeti.variableMetricProx` carrier with metric $\eta^{-1}\boldsymbol{\Lambda}_i$. -/
def blockProx {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (i : Fin m) (η : ℝ) (v : BlockVec d i) :
    BlockVec d i :=
  TauCeti.variableMetricProx (η⁻¹ • blockDiag lam i) (gBlock i) v

theorem blockProx_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (i : Fin m) (η : ℝ) (v : BlockVec d i) :
    blockProx lam gBlock i η v =
      TauCeti.variableMetricProx (η⁻¹ • blockDiag lam i) (gBlock i) v := by rfl

/-- Standing regularity and block-separable weighted strong convexity assumption on $g$
(Assumption 2.2, `main.tex:677-688`): $g(\mathbf{u}) = \sum_{i=1}^m g^i(\mathbf{u}^i)$ with
each $g^i$ proper, convex, lower semicontinuous, and $\mu$-strongly convex ($\mu \ge 0$) with
respect to $\|\cdot\|_{\boldsymbol{\Lambda}_i}$. -/
structure BlockStronglyConvexReg {m : ℕ} {d : Fin m → ℕ}
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
    (μ : ℝ) : Prop where
  /-- Positive diagonal scaling matrices $\boldsymbol{\Lambda}_i$. -/
  posDiag : IsPosBlockDiag lam
  /-- Nonnegativity of the strong-convexity modulus $\mu \ge 0$. -/
  mu_nonneg : 0 ≤ μ
  /-- Properness of each block functional $g^i$. -/
  proper : ∀ i : Fin m, TauCeti.IsProper (gBlock i)
  /-- Convexity of the real epigraph of each block functional $g^i$. -/
  convex_epigraph : ∀ i : Fin m, Convex ℝ {p : BlockVec d i × ℝ | gBlock i p.1 ≤ p.2}
  /-- Lower semicontinuity of each block functional $g^i$. -/
  lsc : ∀ i : Fin m, LowerSemicontinuous (gBlock i)
  /-- Weighted $\mu$-strong convexity subgradient inequality (`main.tex:682`): for every
  $\mathbf{u}^i \in \mathrm{dom}(g^i)$, $\mathbf{v}^i$, and
  $\boldsymbol{\zeta}^i \in \partial g^i(\mathbf{v}^i)$,
  $g^i(\mathbf{u}^i) \ge g^i(\mathbf{v}^i) + \langle \boldsymbol{\zeta}^i, \mathbf{u}^i -
  \mathbf{v}^i \rangle + \frac{\mu}{2}\|\mathbf{u}^i - \mathbf{v}^i\|_{\boldsymbol{\Lambda}_i}^2$.
  -/
  subgrad_strongConvex :
    ∀ (i : Fin m) (u v ζ : BlockVec d i),
      ζ ∈ TauCeti.subdifferential (innerₗ (BlockVec d i)) (gBlock i) v →
      gBlock i u ≠ ⊤ →
      (gBlock i v).toReal + ⟪ζ, u - v⟫_ℝ +
        (μ / 2) * Matrix.weightedNorm (blockDiag lam i) (u - v) ^ 2 ≤ (gBlock i u).toReal

/-- Monotonicity of `BlockStronglyConvexReg` when replacing $\mu$ by any conservative lower bound
$\underline{\mu} \in [0, \mu]$ (`main.tex:873`). -/
theorem BlockStronglyConvexReg.mono_mu {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {μ μLow : ℝ} (hg : BlockStronglyConvexReg lam gBlock μ)
    (h0 : 0 ≤ μLow) (hle : μLow ≤ μ) : BlockStronglyConvexReg lam gBlock μLow where
  posDiag := hg.posDiag
  mu_nonneg := h0
  proper := hg.proper
  convex_epigraph := hg.convex_epigraph
  lsc := hg.lsc
  subgrad_strongConvex i u v ζ hζ hu := by
    have hbase := hg.subgrad_strongConvex i u v ζ hζ hu
    have hsq : 0 ≤ Matrix.weightedNorm (blockDiag lam i) (u - v) ^ 2 := sq_nonneg _
    nlinarith

/-- Standing local block-wise Lipschitz continuity assumption (Assumption 2.3,
`main.tex:695-701`): for every compact set $\mathcal{C} \subseteq \mathbb{R}^d$, there exist
positive semidefinite matrices $\{\mathbf{Q}_{\mathcal{C}}^i\}_{i \in [m]}$ such that
$\|\mathbf{F}^i(\mathbf{u}) - \mathbf{F}^i(\mathbf{v})\|_{\boldsymbol{\Lambda}_i^{-1}} \le
\|\mathbf{u} - \mathbf{v}\|_{\mathbf{Q}_{\mathcal{C}}^i}$ for all $\mathbf{u}, \mathbf{v} \in
\mathcal{C}$. -/
def LocalBlockLipschitzOp {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) : Prop :=
  ∀ C : Set (TotalVec d), IsCompact C →
    ∃ Q : Fin m → Matrix (BlockIdx d) (BlockIdx d) ℝ,
      (∀ i, (Q i).PosSemidef) ∧
      ∀ i : Fin m, ∀ u ∈ C, ∀ v ∈ C,
        Matrix.weightedNorm (blockDiagInv lam i) (blockOp F i u - blockOp F i v) ≤
          Matrix.weightedNorm (Q i) (u - v)

theorem localBlockLipschitzOp_def {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) :
    LocalBlockLipschitzOp lam F =
      ∀ C : Set (TotalVec d), IsCompact C →
        ∃ Q : Fin m → Matrix (BlockIdx d) (BlockIdx d) ℝ,
          (∀ i, (Q i).PosSemidef) ∧
          ∀ i : Fin m, ∀ u ∈ C, ∀ v ∈ C,
            Matrix.weightedNorm (blockDiagInv lam i) (blockOp F i u - blockOp F i v) ≤
              Matrix.weightedNorm (Q i) (u - v) := by rfl

/-! ### Standard Algebraic and Norm Facts -/

/-- Reverse Young inequality (Fact 2.4, `main.tex:708-714`):
for any $x, y \in \mathbb{R}$ and $\alpha > 0$,
$(x + y)^2 \ge \frac{\alpha}{1 + \alpha} x^2 - \alpha y^2$. -/
theorem reverse_young_sq {x y α : ℝ} (hα : 0 < α) :
    α / (1 + α) * x ^ 2 - α * y ^ 2 ≤ (x + y) ^ 2 := by
  have h1α : 0 < 1 + α := by linarith
  have hsq : 0 ≤ (x + (1 + α) * y) ^ 2 := sq_nonneg _
  have hident : (x + y) ^ 2 - (α / (1 + α) * x ^ 2 - α * y ^ 2) =
      (x + (1 + α) * y) ^ 2 / (1 + α) := by
    field_simp [h1α.ne']
    ring
  linarith [div_nonneg hsq h1α.le]

/-- Mahalanobis-seminorm reverse Young inequality (`main.tex:972`): for any positive semidefinite
matrix $\mathbf{M}$, vectors $\mathbf{x}, \mathbf{y}$, and $\alpha > 0$,
$\|\mathbf{x} + \mathbf{y}\|_{\mathbf{M}}^2 \ge
\frac{\alpha}{1 + \alpha}\|\mathbf{x}\|_{\mathbf{M}}^2 - \alpha \|\mathbf{y}\|_{\mathbf{M}}^2$. -/
theorem weightedNorm_sq_add_ge_reverse_young {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x y : EuclideanSpace ℝ ι) {α : ℝ} (hα : 0 < α) :
    α / (1 + α) * Matrix.weightedNorm M x ^ 2 - α * Matrix.weightedNorm M y ^ 2 ≤
      Matrix.weightedNorm M (x + y) ^ 2 := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  have hAT : Aᵀ * A = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  simp only [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT, map_add]
  set u := A.toEuclideanLin x
  set v := A.toEuclideanLin y
  have hcs : -‖u‖ * ‖v‖ ≤ ⟪u, v⟫_ℝ := by
    have := abs_real_inner_le_norm u v
    linarith [neg_abs_le ⟪u, v⟫_ℝ]
  have hsub : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u + v‖ ^ 2 := by
    rw [norm_add_sq_real]
    nlinarith
  have hry := reverse_young_sq (x := ‖u‖) (y := -‖v‖) hα
  linarith [show (‖u‖ + -‖v‖) ^ 2 = (‖u‖ - ‖v‖) ^ 2 by ring,
    show (-‖v‖) ^ 2 = ‖v‖ ^ 2 by ring]

/-- Euclidean norm of an affine combination (Fact 2.5, `main.tex:716-721`):
$\|\alpha \mathbf{x} + (1 - \alpha)\mathbf{y}\|^2 =
\alpha \|\mathbf{x}\|^2 + (1 - \alpha)\|\mathbf{y}\|^2 -
\alpha(1 - \alpha)\|\mathbf{x} - \mathbf{y}\|^2$. -/
theorem norm_sq_affine_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (α : ℝ) :
    ‖α • x + (1 - α) • y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Mahalanobis seminorm of an affine combination (Fact 2.5,
`main.tex:716-721`): for any positive semidefinite matrix $\mathbf{M}$,
$\|\alpha \mathbf{x} + (1 - \alpha)\mathbf{y}\|_{\mathbf{M}}^2 =
\alpha \|\mathbf{x}\|_{\mathbf{M}}^2 + (1 - \alpha)\|\mathbf{y}\|_{\mathbf{M}}^2 -
\alpha(1 - \alpha)\|\mathbf{x} - \mathbf{y}\|_{\mathbf{M}}^2$. -/
theorem weightedNorm_sq_affine_comb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x y : EuclideanSpace ℝ ι) (α : ℝ) :
    Matrix.weightedNorm M (α • x + (1 - α) • y) ^ 2 =
      α * Matrix.weightedNorm M x ^ 2 + (1 - α) * Matrix.weightedNorm M y ^ 2 -
        α * (1 - α) * Matrix.weightedNorm M (x - y) ^ 2 := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  have hAT : Aᵀ * A = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  simp only [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT, map_add, map_sub, map_smul]
  exact norm_sq_affine_comb (A.toEuclideanLin x) (A.toEuclideanLin y) α

/-! ### Proximal Linearized Subproblem, Merit Function, and Ergodic Average -/

/-- Linearized composite objective
$\mathbf{v} \mapsto a \langle \bar{\mathbf{F}}, \mathbf{v} \rangle + a g(\mathbf{v})$ inside the
proximal subproblems (`main.tex:727, 780, 789, 1183`). -/
def proxLinearObj {ι : Type*} [Fintype ι] (a : ℝ) (fBar : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EReal) (v : EuclideanSpace ℝ ι) : EReal :=
  ((a * ⟪fBar, v⟫_ℝ : ℝ) : EReal) + (a : EReal) * g v

theorem proxLinearObj_def {ι : Type*} [Fintype ι] (a : ℝ) (fBar : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EReal) (v : EuclideanSpace ℝ ι) :
    proxLinearObj a fBar g v = ((a * ⟪fBar, v⟫_ℝ : ℝ) : EReal) + (a : EReal) * g v := by rfl

/-- Variable-metric proximal update
$\mathbf{u}^+ = \mathrm{argmin}_{\mathbf{v}} \{ a \langle \bar{\mathbf{F}}, \mathbf{v} \rangle +
a g(\mathbf{v}) + \frac{1}{2}\|\mathbf{v} - \mathbf{u}\|_{\mathbf{M}}^2 \}$ (`main.tex:727`). -/
def proxLinearStep {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (a : ℝ)
    (fBar : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → EReal)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  TauCeti.variableMetricProx M (proxLinearObj a fBar g) u

theorem proxLinearStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (a : ℝ)
    (fBar : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → EReal)
    (u : EuclideanSpace ℝ ι) :
    proxLinearStep M a fBar g u = TauCeti.variableMetricProx M (proxLinearObj a fBar g) u := by rfl

/-- Individual merit function (`Eq. (2.2)`, `main.tex:743`):
$h_k(\mathbf{u}) =
a_k (\langle \mathbf{F}(\mathbf{u}_k), \mathbf{u}_k - \mathbf{u} \rangle +
g(\mathbf{u}_k) - g(\mathbf{u}))$. -/
def meritFunc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (a : ℝ) (uIter u : E) : ℝ :=
  a * (⟪F uIter, uIter - u⟫_ℝ + (g uIter).toReal - (g u).toReal)

theorem meritFunc_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (a : ℝ) (uIter u : E) :
    meritFunc F g a uIter u =
      a * (⟪F uIter, uIter - u⟫_ℝ + (g uIter).toReal - (g u).toReal) := by rfl

/-- Weighted ergodic average iterate (`main.tex:758, 794, 1091`):
$\hat{\mathbf{u}}_K = \frac{\sum_{k=1}^K \theta_k a_k \mathbf{u}_k}{\sum_{k=1}^K \theta_k a_k}$. -/
def ergodicAvg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℕ) (θ a : ℕ → ℝ) (uSeq : ℕ → E) : E :=
  (∑ k ∈ Finset.Icc 1 K, θ k * a k)⁻¹ • ∑ k ∈ Finset.Icc 1 K, (θ k * a k) • uSeq k

theorem ergodicAvg_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℕ) (θ a : ℕ → ℝ) (uSeq : ℕ → E) :
    ergodicAvg K θ a uSeq =
      (∑ k ∈ Finset.Icc 1 K, θ k * a k)⁻¹ • ∑ k ∈ Finset.Icc 1 K, (θ k * a k) • uSeq k := by rfl

end Papers.arxiv_2603_29128
