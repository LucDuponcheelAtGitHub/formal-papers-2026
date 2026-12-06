module

/- Source paper attribution (adapted work):
   Adapted from: Changjian Xie, "Efficient Multigrid Methods for Semi-implicit
   Landau-Lifshitz Schemes in Micromagnetic Simulations", arXiv:2608.09102 (v1),
   https://arxiv.org/abs/2608.09102v1. Copyright (c) 2026 Changjian Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# BDF1 Semi-Implicit Discretization of the Landau-Lifshitz-Gilbert System

Under standard Lean axioms, this module formalizes the BDF1 semi-implicit temporal discretization
and the resulting block linear algebraic systems for the undamped, damped, and full
Landau-Lifshitz-Gilbert (LLG) equations from `arXiv:2608.09102v1` (Sections 2.1 and 2.2), together
with their structural, commutator coercivity, unconditional general-`m` invertibility, and complex
spectral properties.

## Main declarations

- **Discrete vector fields & block operators**: `toVecField`, `applyLaplacian`, `blockLaplacian`,
  `discreteCrossMatrix`, `transpose_discreteCrossMatrix`, `discreteCrossMatrix_mulVec`,
  `discreteCrossMatrix_sq_mulVec`, `posSemidef_neg_discreteCrossMatrix_sq`,
  `commute_discreteCrossMatrix_const_blockLaplacian`.
- **BDF1 linear systems**: `bdf1UndampedMatrix` (with `3 × 3` block entries and equivalence lemmas),
  `bdf1DampedMatrix`, `bdf1FullLLGMatrix`, `bdf1FullLLGRhs`.
- **Pointwise orthogonality & norm growth**: `bdf1FullLLG_dotProduct_eq`,
  `bdf1FullLLG_dotProduct_self_eq`, `bdf1Damped_dotProduct_eq`, `bdf1Damped_dotProduct_self_ge`,
  `bdf1Damped_ne_zero_of_ne_zero`, `bdf1Damped_unit_norm_ge_one`.
- **General-`m` & constant-`m₀` structure, accretivity, and invertibility**:
  `bdf1UndampedMatrix_add_transpose`, `two_mul_dotProduct_bdf1UndampedMatrix_mulVec`,
  `le_dotProduct_bdf1UndampedMatrix_mulVec_of_commutator_bound`,
  `bdf1DampedMatrix_transpose_mulVec_toVecField`, `isUnit_bdf1UndampedMatrix`,
  `isUnit_bdf1DampedMatrix`, `isUnit_bdf1FullLLGMatrix`,
  `dotProduct_bdf1UndampedMatrix_const_mulVec`, `isUnit_bdf1UndampedMatrix_const`,
  `le_dotProduct_bdf1DampedMatrix_const_mulVec`, `isUnit_bdf1DampedMatrix_const`,
  `isUnit_bdf1FullLLGMatrix_const`.
- **Complex eigenvalues & concrete witnesses**: `hasEigenvalue_one_bdf1DampedMatrix`,
  `hasEigenvalue_bdf1DampedMatrix_const_plus/minus/one`,
  `exists_nonreal_eigenvalue_bdf1DampedMatrix_const`,
  `exists_nonreal_eigenvalue_bdf1UndampedMatrix_const`, `nonconstUnitMag2`,
  `bdf1UndampedMatrix_nonconst_neumann2_add_transpose_ne`,
  `bdf1UndampedMatrix_nonconst_not_accretive`, `hasEigenvalue_bdf1UndampedMatrix_nonconst_neumann2`,
  `bdf1UndampedMatrix_neumann2_not_symm`, `isUnit_bdf1DampedMatrix_neumann2`,
  `hasEigenvalue_bdf1UndampedMatrix_neumann2`, `bdf1UndampedMatrix_dirichlet2_not_symm`,
  `isUnit_bdf1DampedMatrix_dirichlet2`, `hasEigenvalue_bdf1UndampedMatrix_dirichlet2`.

## Source correspondence

From `draft1_simulation_v1.tex` (`arXiv:2608.09102v1`):
- Section 2.1: undamped, damped, and full LLG semi-implicit BDF1 systems (`bdf1UndampedMatrix`,
  `bdf1DampedMatrix`, `bdf1FullLLGMatrix`, `bdf1FullLLGRhs`, equivalence & block entry lemmas).
- Section 2.2: symmetric part, general-`m` unconditional invertibility (`isUnit_bdf1UndampedMatrix`,
  `isUnit_bdf1DampedMatrix`, `isUnit_bdf1FullLLGMatrix`), commutator coercivity, constant-`m₀`
  accretivity, and concrete Neumann/Dirichlet witnesses.
- Section 4: complex spectral analysis (`hasEigenvalue_one_bdf1DampedMatrix`,
  `exists_nonreal_eigenvalue_bdf1UndampedMatrix_const`,
  `hasEigenvalue_bdf1UndampedMatrix_neumann2`, `hasEigenvalue_bdf1UndampedMatrix_nonconst_neumann2`,
  `hasEigenvalue_bdf1UndampedMatrix_dirichlet2`).

## Formalization Notes

- Section 4 (eigenvalue distribution discussion) states in prose that all eigenvalues of the
  undamped BDF1 matrix `A = I + Δt m_h^n × Δ_h` lie along the negative real axis with zero
  imaginary components. In fact, for any spatially constant unit magnetization `m₀` (including
  `![0, 0, 1]`) and nonzero real eigenvalue `λ` of `Δ_h`, `A` has exact non-real complex
  eigenvalues `1 ± i Δt λ` (`exists_nonreal_eigenvalue_bdf1UndampedMatrix_const`,
  `hasEigenvalue_bdf1UndampedMatrix_neumann2`, `hasEigenvalue_bdf1UndampedMatrix_dirichlet2`),
  and the same holds for spatially varying unit magnetization
  (`hasEigenvalue_bdf1UndampedMatrix_nonconst_neumann2`).
-/

public section

namespace Papers.arxiv_2608_09102

open Matrix
open scoped Kronecker

/-! ### 1. Discrete Magnetization Vector Fields and Block Operators -/

section VecField

variable {I : Type*}

/-- Equivalence reindexing a node-indexed `ℝ³` vector field `I → Fin 3 → ℝ` into the
component-blocked vector `Fin 3 × I → ℝ` matching the `3 × 3` block linear system. -/
@[expose, nolint defsWithUnderscore] def toVecField : (I → Fin 3 → ℝ) ≃ (Fin 3 × I → ℝ) where
  toFun u p := u p.2 p.1
  invFun v i c := v (c, i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `toVecField` at `(c, i)`. -/
@[simp, grind =]
theorem toVecField_apply (u : I → Fin 3 → ℝ) (c : Fin 3) (i : I) :
    toVecField u (c, i) = u i c :=
  rfl

/-- Evaluation of `toVecField.symm` at `(i, c)`. -/
@[simp, grind =]
theorem toVecField_symm_apply (v : Fin 3 × I → ℝ) (i : I) (c : Fin 3) :
    toVecField.symm v i c = v (c, i) :=
  rfl

@[simp]
theorem toVecField_zero : toVecField (0 : I → Fin 3 → ℝ) = 0 :=
  rfl

@[simp]
theorem toVecField_add (u v : I → Fin 3 → ℝ) :
    toVecField (u + v) = toVecField u + toVecField v :=
  rfl

@[simp]
theorem toVecField_sub (u v : I → Fin 3 → ℝ) :
    toVecField (u - v) = toVecField u - toVecField v :=
  rfl

@[simp]
theorem toVecField_smul (a : ℝ) (u : I → Fin 3 → ℝ) :
    toVecField (a • u) = a • toVecField u :=
  rfl

/-- The Euclidean inner product on `Fin 3 × I → ℝ` decomposes as the spatial sum of pointwise
inner products in `ℝ³`. -/
theorem dotProduct_toVecField [Fintype I] (u v : I → Fin 3 → ℝ) :
    dotProduct (toVecField u) (toVecField v) = ∑ i : I, dotProduct (u i) (v i) := by
  simp only [dotProduct, Fintype.sum_prod_type, toVecField_apply]
  rw [Finset.sum_comm]

/-- Componentwise action of a discrete scalar Laplacian `L : Matrix I I ℝ` on a discrete vector
field `u : I → Fin 3 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def applyLaplacian [Fintype I] (L : Matrix I I ℝ) (u : I → Fin 3 → ℝ) (i : I) : Fin 3 → ℝ :=
  fun c ↦ (L *ᵥ fun j ↦ u j c) i

/-- Definitional unfolding of `applyLaplacian`. -/
theorem applyLaplacian_def [Fintype I] (L : Matrix I I ℝ) (u : I → Fin 3 → ℝ) (i : I) :
    applyLaplacian L u i = fun c ↦ (L *ᵥ fun j ↦ u j c) i := rfl

/-- Entry formula for `applyLaplacian`. -/
@[simp, grind =]
theorem applyLaplacian_apply [Fintype I] (L : Matrix I I ℝ) (u : I → Fin 3 → ℝ) (i : I)
    (c : Fin 3) :
    applyLaplacian L u i c = (L *ᵥ fun j ↦ u j c) i := rfl

end VecField

section BlockOperators

variable {I : Type*}

/-- Block-diagonal discrete Laplacian acting as `L` on each of the three magnetization
components. -/
@[expose, nolint defsWithUnderscore]
def blockLaplacian (L : Matrix I I ℝ) : Matrix (Fin 3 × I) (Fin 3 × I) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then L p.2 q.2 else 0

/-- Definitional unfolding of `blockLaplacian`. -/
theorem blockLaplacian_def (L : Matrix I I ℝ) :
    blockLaplacian L = Matrix.of fun p q ↦ if p.1 = q.1 then L p.2 q.2 else 0 := rfl

/-- Entry formula for `blockLaplacian`. -/
@[simp, grind =]
theorem blockLaplacian_apply (L : Matrix I I ℝ) (c₁ c₂ : Fin 3) (i j : I) :
    blockLaplacian L (c₁, i) (c₂, j) = if c₁ = c₂ then L i j else 0 := rfl

/-- `blockLaplacian L` coincides with the Kronecker product `1 ⊗ₖ L`. -/
theorem blockLaplacian_eq_one_kronecker (L : Matrix I I ℝ) :
    blockLaplacian L = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ L := by
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  simp [Matrix.one_apply]

@[simp]
theorem blockLaplacian_neg (L : Matrix I I ℝ) :
    blockLaplacian (-L) = -blockLaplacian L := by
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  by_cases h : c₁ = c₂ <;> simp [h]

/-- Transpose of `blockLaplacian L`. -/
@[simp]
theorem transpose_blockLaplacian (L : Matrix I I ℝ) :
    (blockLaplacian L)ᵀ = blockLaplacian Lᵀ := by
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  by_cases h : c₁ = c₂
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `blockLaplacian L` is symmetric whenever `L` is symmetric. -/
theorem isSymm_blockLaplacian {L : Matrix I I ℝ} (hL : L.IsSymm) :
    (blockLaplacian L).IsSymm := by
  rw [IsSymm, transpose_blockLaplacian, hL.eq]

/-- `blockLaplacian L` is positive semidefinite whenever `L` is positive semidefinite. -/
theorem posSemidef_blockLaplacian {L : Matrix I I ℝ} (hL : L.PosSemidef) :
    (blockLaplacian L).PosSemidef := by
  classical
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_blockLaplacian (isHermitian_iff_isSymm.mp hL.1)),
    fun x ↦ ?_⟩
  rw [blockLaplacian_eq_one_kronecker, Matrix.finsupp_sum_one_kronecker]
  exact Finsupp.sum_nonneg fun c _ ↦ hL.2 _

/-- Componentwise action of `blockLaplacian L` on `toVecField u`. -/
@[simp]
theorem blockLaplacian_mulVec [Fintype I] (L : Matrix I I ℝ) (u : I → Fin 3 → ℝ)
    (c : Fin 3) (i : I) :
    (blockLaplacian L *ᵥ toVecField u) (c, i) = (L *ᵥ fun j ↦ u j c) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

/-- Vector-field action of `blockLaplacian L`. -/
theorem blockLaplacian_mulVec_toVecField [Fintype I] (L : Matrix I I ℝ) (u : I → Fin 3 → ℝ) :
    blockLaplacian L *ᵥ toVecField u = toVecField (applyLaplacian L u) := by
  ext ⟨c, i⟩
  exact blockLaplacian_mulVec L u c i

/-- Pointwise cross-product operator `v ↦ (i ↦ m i ⨯₃ v i)` as a `(Fin 3 × I) × (Fin 3 × I)`
matrix. -/
@[expose, nolint defsWithUnderscore] def discreteCrossMatrix [DecidableEq I] (m : I → Fin 3 → ℝ) :
    Matrix (Fin 3 × I) (Fin 3 × I) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then TauCeti.crossProductMatrix ℝ (m p.2) p.1 q.1 else 0

/-- Definitional unfolding of `discreteCrossMatrix`. -/
theorem discreteCrossMatrix_def [DecidableEq I] (m : I → Fin 3 → ℝ) :
    discreteCrossMatrix m =
      Matrix.of fun p q ↦ if p.2 = q.2 then TauCeti.crossProductMatrix ℝ (m p.2) p.1 q.1 else 0 :=
  rfl

/-- Entry formula for `discreteCrossMatrix`. -/
@[simp, grind =]
theorem discreteCrossMatrix_apply [DecidableEq I] (m : I → Fin 3 → ℝ)
    (c₁ c₂ : Fin 3) (i j : I) :
    discreteCrossMatrix m (c₁, i) (c₂, j) =
      if i = j then TauCeti.crossProductMatrix ℝ (m i) c₁ c₂ else 0 :=
  rfl

/-- `discreteCrossMatrix m` is skew-symmetric: `(discreteCrossMatrix m)ᵀ = -discreteCrossMatrix m`.
-/
@[simp]
theorem transpose_discreteCrossMatrix [DecidableEq I] (m : I → Fin 3 → ℝ) :
    (discreteCrossMatrix m)ᵀ = -discreteCrossMatrix m := by
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  by_cases hij : i = j
  · subst hij
    have hskew := congrFun (congrFun (TauCeti.transpose_crossProductMatrix (R := ℝ) (m i)) c₁) c₂
    simpa [Matrix.transpose_apply] using hskew
  · simp [Matrix.transpose_apply, hij, Ne.symm hij]

/-- Action of `discreteCrossMatrix m` on `toVecField u` computes the pointwise cross product
`m i ⨯₃ u i`. -/
@[simp]
theorem discreteCrossMatrix_mulVec [Fintype I] [DecidableEq I] (m u : I → Fin 3 → ℝ)
    (c : Fin 3) (i : I) :
    (discreteCrossMatrix m *ᵥ toVecField u) (c, i) = (m i ⨯₃ u i) c := by
  have hmul : (discreteCrossMatrix m *ᵥ toVecField u) (c, i) =
      (TauCeti.crossProductMatrix ℝ (m i) *ᵥ u i) c := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, discreteCrossMatrix_apply,
      toVecField_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hmul, TauCeti.crossProductMatrix_mulVec]

/-- Vector-field action of `discreteCrossMatrix m`. -/
theorem discreteCrossMatrix_mulVec_toVecField [Fintype I] [DecidableEq I] (m u : I → Fin 3 → ℝ) :
    discreteCrossMatrix m *ᵥ toVecField u = toVecField (fun i ↦ m i ⨯₃ u i) := by
  ext ⟨c, i⟩
  exact discreteCrossMatrix_mulVec m u c i

/-- Action of the square `discreteCrossMatrix m * discreteCrossMatrix m` on `toVecField u`
computes the pointwise double cross product `m i ⨯₃ (m i ⨯₃ u i)`. -/
@[simp]
theorem discreteCrossMatrix_sq_mulVec [Fintype I] [DecidableEq I] (m u : I → Fin 3 → ℝ)
    (c : Fin 3) (i : I) :
    ((discreteCrossMatrix m * discreteCrossMatrix m) *ᵥ toVecField u) (c, i) =
      (m i ⨯₃ (m i ⨯₃ u i)) c := by
  rw [← mulVec_mulVec, discreteCrossMatrix_mulVec_toVecField, discreteCrossMatrix_mulVec]

/-- Vector-field action of `discreteCrossMatrix m * discreteCrossMatrix m`. -/
theorem discreteCrossMatrix_sq_mulVec_toVecField [Fintype I] [DecidableEq I]
    (m u : I → Fin 3 → ℝ) :
    (discreteCrossMatrix m * discreteCrossMatrix m) *ᵥ toVecField u =
      toVecField (fun i ↦ m i ⨯₃ (m i ⨯₃ u i)) := by
  ext ⟨c, i⟩
  exact discreteCrossMatrix_sq_mulVec m u c i

/-- `-(discreteCrossMatrix m * discreteCrossMatrix m)` equals the Gram matrix
`(discreteCrossMatrix m)ᵀ * discreteCrossMatrix m`. -/
theorem neg_discreteCrossMatrix_sq_eq_transpose_mul [Fintype I] [DecidableEq I]
    (m : I → Fin 3 → ℝ) :
    -(discreteCrossMatrix m * discreteCrossMatrix m) =
      (discreteCrossMatrix m)ᵀ * discreteCrossMatrix m := by
  rw [transpose_discreteCrossMatrix, neg_mul]

/-- `-(discreteCrossMatrix m * discreteCrossMatrix m)` is symmetric. -/
theorem isSymm_neg_discreteCrossMatrix_sq [Fintype I] [DecidableEq I] (m : I → Fin 3 → ℝ) :
    (-(discreteCrossMatrix m * discreteCrossMatrix m)).IsSymm := by
  rw [neg_discreteCrossMatrix_sq_eq_transpose_mul, IsSymm, transpose_mul, transpose_transpose]

/-- `-(discreteCrossMatrix m * discreteCrossMatrix m)` is positive semidefinite. -/
theorem posSemidef_neg_discreteCrossMatrix_sq [Fintype I] [DecidableEq I] (m : I → Fin 3 → ℝ) :
    (-(discreteCrossMatrix m * discreteCrossMatrix m)).PosSemidef := by
  rw [neg_discreteCrossMatrix_sq_eq_transpose_mul]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (discreteCrossMatrix m)

/-- For a spatially constant magnetization `m₀`, `discreteCrossMatrix` factors as a Kronecker
product `crossProductMatrix ℝ m₀ ⊗ₖ 1`. -/
theorem discreteCrossMatrix_const [DecidableEq I] (m₀ : Fin 3 → ℝ) :
    discreteCrossMatrix (fun _ : I ↦ m₀) =
      TauCeti.crossProductMatrix ℝ m₀ ⊗ₖ (1 : Matrix I I ℝ) := by
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  simp [Matrix.one_apply]

/-- Entry formula for `discreteCrossMatrix m * blockLaplacian L`. -/
theorem discreteCrossMatrix_mul_blockLaplacian_apply [Fintype I] [DecidableEq I]
    (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) (c₁ c₂ : Fin 3) (i j : I) :
    (discreteCrossMatrix m * blockLaplacian L) (c₁, i) (c₂, j) =
      TauCeti.crossProductMatrix ℝ (m i) c₁ c₂ * L i j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

/-- Entry formula for `blockLaplacian L * discreteCrossMatrix m`. -/
theorem blockLaplacian_mul_discreteCrossMatrix_apply [Fintype I] [DecidableEq I]
    (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) (c₁ c₂ : Fin 3) (i j : I) :
    (blockLaplacian L * discreteCrossMatrix m) (c₁, i) (c₂, j) =
      L i j * TauCeti.crossProductMatrix ℝ (m j) c₁ c₂ := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq']

/-- For a spatially constant magnetization `m₀`, `discreteCrossMatrix` commutes with
`blockLaplacian L` for every discrete Laplacian `L`. -/
theorem commute_discreteCrossMatrix_const_blockLaplacian [Fintype I] [DecidableEq I]
    (m₀ : Fin 3 → ℝ) (L : Matrix I I ℝ) :
    Commute (discreteCrossMatrix (fun _ : I ↦ m₀)) (blockLaplacian L) := by
  rw [Commute, SemiconjBy]
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  rw [discreteCrossMatrix_mul_blockLaplacian_apply, blockLaplacian_mul_discreteCrossMatrix_apply,
    mul_comm]

end BlockOperators

/-! ### 2. Exact BDF1 Semi-Implicit System Matrices -/

section BDF1Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The undamped semi-implicit BDF1 system matrix `I + dt • (m × Δ_h)` from Section 2.1. -/
@[expose, nolint defsWithUnderscore]
def bdf1UndampedMatrix (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    Matrix (Fin 3 × I) (Fin 3 × I) ℝ :=
  1 + dt • (discreteCrossMatrix m * blockLaplacian L)

/-- Definitional unfolding of `bdf1UndampedMatrix`. -/
theorem bdf1UndampedMatrix_def (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1UndampedMatrix dt m L = 1 + dt • (discreteCrossMatrix m * blockLaplacian L) := rfl

private lemma bdf1UndampedMatrix_offdiag_entry (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) (i j : I) :
    bdf1UndampedMatrix dt m L (c₁, i) (c₂, j) =
      dt * TauCeti.crossProductMatrix ℝ (m i) c₁ c₂ * L i j := by
  simp [bdf1UndampedMatrix_def, hc, discreteCrossMatrix_mul_blockLaplacian_apply, mul_assoc]

/-- Diagonal block `(c, c)` of `bdf1UndampedMatrix dt m L` is the identity `I`. -/
@[simp]
theorem bdf1UndampedMatrix_diag (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    (c : Fin 3) (i j : I) :
    bdf1UndampedMatrix dt m L (c, i) (c, j) = if i = j then 1 else 0 := by
  simp only [bdf1UndampedMatrix_def, Matrix.add_apply, Matrix.one_apply, Prod.mk.injEq, true_and,
    Matrix.smul_apply, smul_eq_mul, discreteCrossMatrix_mul_blockLaplacian_apply,
    TauCeti.crossProductMatrix_apply]
  fin_cases c <;> simp

/-- Block `(0, 1)` of `bdf1UndampedMatrix dt m L` equals `-dt * m_3 * Δ_h`. -/
@[simp]
theorem bdf1UndampedMatrix_zero_one (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) (i j : I) :
    bdf1UndampedMatrix dt m L (0, i) (1, j) = -dt * m i 2 * L i j := by
  rw [bdf1UndampedMatrix_offdiag_entry _ _ _ (by decide), TauCeti.crossProductMatrix_apply]
  simp [mul_assoc, neg_mul]

/-- Block `(0, 2)` of `bdf1UndampedMatrix dt m L` equals `dt * m_2 * Δ_h`. -/
@[simp]
theorem bdf1UndampedMatrix_zero_two (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) (i j : I) :
    bdf1UndampedMatrix dt m L (0, i) (2, j) = dt * m i 1 * L i j := by
  rw [bdf1UndampedMatrix_offdiag_entry _ _ _ (by decide), TauCeti.crossProductMatrix_apply]
  norm_num

/-- Block `(1, 0)` of `bdf1UndampedMatrix dt m L` equals `dt * m_3 * Δ_h`. -/
@[simp]
theorem bdf1UndampedMatrix_one_zero (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) (i j : I) :
    bdf1UndampedMatrix dt m L (1, i) (0, j) = dt * m i 2 * L i j := by
  rw [bdf1UndampedMatrix_offdiag_entry _ _ _ (by decide), TauCeti.crossProductMatrix_apply]
  norm_num

/-- Block `(1, 2)` of `bdf1UndampedMatrix dt m L` equals `-dt * m_1 * Δ_h`. -/
@[simp]
theorem bdf1UndampedMatrix_one_two (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) (i j : I) :
    bdf1UndampedMatrix dt m L (1, i) (2, j) = -dt * m i 0 * L i j := by
  rw [bdf1UndampedMatrix_offdiag_entry _ _ _ (by decide), TauCeti.crossProductMatrix_apply]
  simp [mul_assoc, neg_mul]

/-- Block `(2, 0)` of `bdf1UndampedMatrix dt m L` equals `-dt * m_2 * Δ_h`. -/
@[simp]
theorem bdf1UndampedMatrix_two_zero (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) (i j : I) :
    bdf1UndampedMatrix dt m L (2, i) (0, j) = -dt * m i 1 * L i j := by
  rw [bdf1UndampedMatrix_offdiag_entry _ _ _ (by decide), TauCeti.crossProductMatrix_apply]
  simp [mul_assoc, neg_mul]

/-- Block `(2, 1)` of `bdf1UndampedMatrix dt m L` equals `dt * m_1 * Δ_h`. -/
@[simp]
theorem bdf1UndampedMatrix_two_one (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) (i j : I) :
    bdf1UndampedMatrix dt m L (2, i) (1, j) = dt * m i 0 * L i j := by
  rw [bdf1UndampedMatrix_offdiag_entry _ _ _ (by decide), TauCeti.crossProductMatrix_apply]
  norm_num

/-- Action of `bdf1UndampedMatrix dt m L` on `toVecField u`. -/
theorem bdf1UndampedMatrix_mulVec_toVecField (dt : ℝ) (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1UndampedMatrix dt m L *ᵥ toVecField u =
      toVecField fun i ↦ u i + dt • (m i ⨯₃ applyLaplacian L u i) := by
  rw [bdf1UndampedMatrix_def, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec,
    blockLaplacian_mulVec_toVecField, discreteCrossMatrix_mulVec_toVecField]
  rfl

/-- Exact equivalence between the matrix equation `bdf1UndampedMatrix dt m L *ᵥ toVecField u =
toVecField m` and the linearized BDF1 equation `u i + dt • (m i ⨯₃ Δ_h u i) = m i`. -/
theorem bdf1UndampedMatrix_mulVec_eq_iff (dt : ℝ) (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1UndampedMatrix dt m L *ᵥ toVecField u = toVecField m ↔
      ∀ i, u i + dt • (m i ⨯₃ applyLaplacian L u i) = m i := by
  rw [bdf1UndampedMatrix_mulVec_toVecField, Equiv.apply_eq_iff_eq, funext_iff]

private lemma forall_fin_three_iff (P : Fin 3 → Prop) :
    (∀ c : Fin 3, P c) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ c
    fin_cases c <;> assumption

private lemma inv_smul_sub_eq_iff {dt : ℝ} (hdt : dt ≠ 0) (u m r : Fin 3 → ℝ) :
    u + dt • r = m ↔ dt⁻¹ • (u - m) = -r := by
  constructor
  · intro h
    have hsub : u - m = -(dt • r) := by
      ext c; have hc := congrFun h c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [hsub, smul_neg, smul_smul, inv_mul_cancel₀ hdt, one_smul]
  · intro h
    have hmul : dt • (dt⁻¹ • (u - m)) = dt • (-r) := congrArg (dt • ·) h
    rw [smul_smul, mul_inv_cancel₀ hdt, one_smul, smul_neg] at hmul
    ext c; have hc := congrFun hmul c
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- For `dt ≠ 0`, `bdf1UndampedMatrix dt m L *ᵥ toVecField u = toVecField m` is equivalent to the
semi-implicit BDF1 difference scheme `(u i - m i) / dt = -(m i ⨯₃ Δ_h u i)`. -/
theorem bdf1UndampedMatrix_mulVec_eq_iff_difference {dt : ℝ} (hdt : dt ≠ 0)
    (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1UndampedMatrix dt m L *ᵥ toVecField u = toVecField m ↔
      ∀ i, dt⁻¹ • (u i - m i) = -(m i ⨯₃ applyLaplacian L u i) := by
  rw [bdf1UndampedMatrix_mulVec_eq_iff]
  exact forall_congr' fun i ↦ inv_smul_sub_eq_iff hdt (u i) (m i) _

/-- Componentwise equivalence of the undamped BDF1 linear system with the three scalar equations
in Section 2.1. -/
theorem bdf1UndampedMatrix_mulVec_eq_iff_components (dt : ℝ) (m u : I → Fin 3 → ℝ)
    (L : Matrix I I ℝ) :
    bdf1UndampedMatrix dt m L *ᵥ toVecField u = toVecField m ↔
      ∀ i,
        (u i 0 + dt * (m i 1 * applyLaplacian L u i 2 - m i 2 * applyLaplacian L u i 1) = m i 0) ∧
        (u i 1 + dt * (m i 2 * applyLaplacian L u i 0 - m i 0 * applyLaplacian L u i 2) = m i 1) ∧
        (u i 2 + dt * (m i 0 * applyLaplacian L u i 1 - m i 1 * applyLaplacian L u i 0) = m i 2) :=
  by
  rw [bdf1UndampedMatrix_mulVec_eq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff, forall_fin_three_iff]
  simp [cross_apply]

/-- The damped semi-implicit BDF1 system matrix
`I + dt • (m × Δ_h) + (α * dt) • (m × (m × Δ_h))` from Section 2.1. -/
@[expose, nolint defsWithUnderscore]
def bdf1DampedMatrix (dt α : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    Matrix (Fin 3 × I) (Fin 3 × I) ℝ :=
  1 + dt • (discreteCrossMatrix m * blockLaplacian L) +
    (α * dt) • (discreteCrossMatrix m * discreteCrossMatrix m * blockLaplacian L)

/-- Definitional unfolding of `bdf1DampedMatrix`. -/
theorem bdf1DampedMatrix_def (dt α : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1DampedMatrix dt α m L =
      1 + dt • (discreteCrossMatrix m * blockLaplacian L) +
        (α * dt) • (discreteCrossMatrix m * discreteCrossMatrix m * blockLaplacian L) := rfl

/-- Setting the damping parameter `α = 0` recovers `bdf1UndampedMatrix`. -/
@[simp]
theorem bdf1DampedMatrix_zero_damping (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1DampedMatrix dt 0 m L = bdf1UndampedMatrix dt m L := by
  simp [bdf1DampedMatrix_def, bdf1UndampedMatrix_def]

/-- Action of `bdf1DampedMatrix dt α m L` on `toVecField u`. -/
theorem bdf1DampedMatrix_mulVec_toVecField (dt α : ℝ) (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1DampedMatrix dt α m L *ᵥ toVecField u =
      toVecField fun i ↦
        u i + dt • (m i ⨯₃ applyLaplacian L u i) +
          (α * dt) • (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i)) := by
  rw [bdf1DampedMatrix_def, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, blockLaplacian_mulVec_toVecField,
    discreteCrossMatrix_mulVec_toVecField, discreteCrossMatrix_sq_mulVec_toVecField]
  rfl

/-- Exact equivalence between `bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m` and the
damped BDF1 equation `u i + dt • (m i ⨯₃ Δ_h u i) + (α * dt) • (m i ⨯₃ (m i ⨯₃ Δ_h u i)) = m i`.
-/
theorem bdf1DampedMatrix_mulVec_eq_iff (dt α : ℝ) (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m ↔
      ∀ i, u i + dt • (m i ⨯₃ applyLaplacian L u i) +
        (α * dt) • (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i)) = m i := by
  rw [bdf1DampedMatrix_mulVec_toVecField, Equiv.apply_eq_iff_eq, funext_iff]

/-- For `dt ≠ 0`, `bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m` is equivalent to the
damped semi-implicit BDF1 difference scheme
`(u i - m i) / dt = -(m i ⨯₃ Δ_h u i) - α • (m i ⨯₃ (m i ⨯₃ Δ_h u i))`. -/
theorem bdf1DampedMatrix_mulVec_eq_iff_difference {dt : ℝ} (hdt : dt ≠ 0) (α : ℝ)
    (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m ↔
      ∀ i, dt⁻¹ • (u i - m i) =
        -(m i ⨯₃ applyLaplacian L u i) - α • (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i)) := by
  rw [bdf1DampedMatrix_mulVec_eq_iff]
  refine forall_congr' fun i ↦ ?_
  have hrew : u i + dt • (m i ⨯₃ applyLaplacian L u i) +
      (α * dt) • (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i)) =
      u i + dt • (m i ⨯₃ applyLaplacian L u i + α • (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i))) := by
    rw [smul_add, smul_smul, mul_comm dt α, add_assoc]
  rw [hrew, inv_smul_sub_eq_iff hdt, neg_add, ← sub_eq_add_neg]

/-- Componentwise equivalence of the damped BDF1 linear system with the expanded three-component
equations in Section 2.1. -/
theorem bdf1DampedMatrix_mulVec_eq_iff_components (dt α : ℝ) (m u : I → Fin 3 → ℝ)
    (L : Matrix I I ℝ) :
    bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m ↔
      ∀ i,
        let d := applyLaplacian L u i
        (u i 0 + dt * (m i 1 * d 2 - m i 2 * d 1) +
          (α * dt) * (-(m i 1 ^ 2 + m i 2 ^ 2) * d 0 +
            m i 0 * m i 1 * d 1 + m i 0 * m i 2 * d 2) = m i 0) ∧
        (u i 1 + dt * (m i 2 * d 0 - m i 0 * d 2) +
          (α * dt) * (m i 0 * m i 1 * d 0 -
            (m i 0 ^ 2 + m i 2 ^ 2) * d 1 + m i 1 * m i 2 * d 2) = m i 1) ∧
        (u i 2 + dt * (m i 0 * d 1 - m i 1 * d 0) +
          (α * dt) * (m i 0 * m i 2 * d 0 + m i 1 * m i 2 * d 1 -
            (m i 0 ^ 2 + m i 1 ^ 2) * d 2) = m i 2) := by
  rw [bdf1DampedMatrix_mulVec_eq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff, forall_fin_three_iff]
  dsimp only
  have hdbl : ∀ c : Fin 3, (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i)) c =
      (dotProduct (m i) (applyLaplacian L u i)) * m i c -
        (dotProduct (m i) (m i)) * applyLaplacian L u i c := fun c ↦ by
    fin_cases c <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  have hcr0 : (m i ⨯₃ applyLaplacian L u i) 0 =
      m i 1 * applyLaplacian L u i 2 - m i 2 * applyLaplacian L u i 1 := by simp [cross_apply]
  have hcr1 : (m i ⨯₃ applyLaplacian L u i) 1 =
      m i 2 * applyLaplacian L u i 0 - m i 0 * applyLaplacian L u i 2 := by simp [cross_apply]
  have hcr2 : (m i ⨯₃ applyLaplacian L u i) 2 =
      m i 0 * applyLaplacian L u i 1 - m i 1 * applyLaplacian L u i 0 := by simp [cross_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdbl, hcr0, hcr1, hcr2,
    dotProduct, Fin.sum_univ_three]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- The full LLG semi-implicit BDF1 system matrix with exchange parameter `ε` and damping
parameter `α`. -/
@[expose, nolint defsWithUnderscore]
def bdf1FullLLGMatrix (dt α ε : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    Matrix (Fin 3 × I) (Fin 3 × I) ℝ :=
  bdf1DampedMatrix (ε * dt) α m L

/-- Definitional unfolding of `bdf1FullLLGMatrix`. -/
theorem bdf1FullLLGMatrix_def (dt α ε : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1FullLLGMatrix dt α ε m L = bdf1DampedMatrix (ε * dt) α m L := rfl

/-- Explicit right-hand side vector for the full LLG semi-implicit BDF1 linear system with lower-
order effective field `f`. -/
@[expose, nolint defsWithUnderscore]
def bdf1FullLLGRhs (dt α : ℝ) (m f : I → Fin 3 → ℝ) : Fin 3 × I → ℝ :=
  toVecField fun i ↦ m i - dt • (m i ⨯₃ f i) - (α * dt) • (m i ⨯₃ (m i ⨯₃ f i))

omit [Fintype I] [DecidableEq I] in
/-- Definitional unfolding of `bdf1FullLLGRhs`. -/
theorem bdf1FullLLGRhs_def (dt α : ℝ) (m f : I → Fin 3 → ℝ) :
    bdf1FullLLGRhs dt α m f =
      toVecField fun i ↦ m i - dt • (m i ⨯₃ f i) - (α * dt) • (m i ⨯₃ (m i ⨯₃ f i)) :=
  rfl

@[simp]
theorem bdf1FullLLGMatrix_one_exchange (dt α : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1FullLLGMatrix dt α 1 m L = bdf1DampedMatrix dt α m L := by
  simp [bdf1FullLLGMatrix_def]

omit [Fintype I] [DecidableEq I] in
@[simp]
theorem bdf1FullLLGRhs_zero_field (dt α : ℝ) (m : I → Fin 3 → ℝ) :
    bdf1FullLLGRhs dt α m 0 = toVecField m := by
  simp [bdf1FullLLGRhs_def]

/-- For `dt ≠ 0`, the linear system `bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u =
bdf1FullLLGRhs dt α m f` is equivalent to the full LLG semi-implicit BDF1 scheme from Section 2.1:
`(u i - m i) / dt = -m i × (ε Δ_h u i + f i) - α m i × (m i × (ε Δ_h u i + f i))`. -/
theorem bdf1FullLLGMatrix_mulVec_eq_rhs_iff {dt : ℝ} (hdt : dt ≠ 0) (α ε : ℝ)
    (m f u : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u = bdf1FullLLGRhs dt α m f ↔
      ∀ i, dt⁻¹ • (u i - m i) =
        -(m i ⨯₃ (ε • applyLaplacian L u i + f i)) -
          α • (m i ⨯₃ (m i ⨯₃ (ε • applyLaplacian L u i + f i))) := by
  rw [bdf1FullLLGMatrix_def, bdf1DampedMatrix_mulVec_toVecField, bdf1FullLLGRhs_def,
    Equiv.apply_eq_iff_eq, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hcross1 : m i ⨯₃ (ε • applyLaplacian L u i + f i) =
      ε • (m i ⨯₃ applyLaplacian L u i) + (m i ⨯₃ f i) := by
    simp [map_add, map_smul]
  have hcross2 : m i ⨯₃ (m i ⨯₃ (ε • applyLaplacian L u i + f i)) =
      ε • (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i)) + (m i ⨯₃ (m i ⨯₃ f i)) := by
    rw [hcross1]; simp [map_add, map_smul]
  rw [hcross2, hcross1]
  have hiff : u i + (ε * dt) • (m i ⨯₃ applyLaplacian L u i) +
      (α * (ε * dt)) • (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i)) =
      m i - dt • (m i ⨯₃ f i) - (α * dt) • (m i ⨯₃ (m i ⨯₃ f i)) ↔
      u i + dt • (ε • (m i ⨯₃ applyLaplacian L u i) + (m i ⨯₃ f i) +
        α • (ε • (m i ⨯₃ (m i ⨯₃ applyLaplacian L u i)) + (m i ⨯₃ (m i ⨯₃ f i)))) = m i := by
    constructor <;> intro h <;> ext c <;> have hc := congrFun h c <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢ <;> linarith
  rw [hiff, inv_smul_sub_eq_iff hdt, neg_add, ← sub_eq_add_neg]

end BDF1Matrices

/-! ### 3. Pointwise Orthogonality, Norm Growth, Coercivity, and Invertibility -/

section StructuralAnalysis

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma dotProduct_self_cross_eq_zero (a b : Fin 3 → ℝ) :
    dotProduct a (a ⨯₃ b) = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (v : n → ℝ) :
    0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℝ) :
    dotProduct v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp

/-- **Pointwise orthogonality for the full LLG BDF1 scheme (without projection)**: any solution
`u` satisfies `m i ⬝ᵥ u i = m i ⬝ᵥ m i` at every grid node `i`. -/
theorem bdf1FullLLG_dotProduct_eq (dt α ε : ℝ) (m f u : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    (hsol : bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u = bdf1FullLLGRhs dt α m f) (i : I) :
    dotProduct (m i) (u i) = dotProduct (m i) (m i) := by
  rw [bdf1FullLLGMatrix_def, bdf1DampedMatrix_mulVec_toVecField, bdf1FullLLGRhs_def,
    Equiv.apply_eq_iff_eq, funext_iff] at hsol
  have hi := congrArg (dotProduct (m i)) (hsol i)
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_self_cross_eq_zero, mul_zero, add_zero, sub_zero] at hi
  exact hi

/-- **Exact Pythagorean norm-growth identity** for the full LLG BDF1 scheme without projection:
`‖u i‖₂² = ‖m i‖₂² + ‖u i - m i‖₂²`. -/
theorem bdf1FullLLG_dotProduct_self_eq (dt α ε : ℝ) (m f u : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    (hsol : bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u = bdf1FullLLGRhs dt α m f) (i : I) :
    dotProduct (u i) (u i) = dotProduct (m i) (m i) + dotProduct (u i - m i) (u i - m i) := by
  have horth := bdf1FullLLG_dotProduct_eq dt α ε m f u L hsol i
  have hcomm : dotProduct (u i) (m i) = dotProduct (m i) (u i) := dotProduct_comm _ _
  simp only [dotProduct_sub, sub_dotProduct, hcomm, horth]
  ring

/-- Pointwise orthogonality for the damped BDF1 linear system `bdf1DampedMatrix dt α m L *ᵥ u = m`:
`m i ⬝ᵥ u i = m i ⬝ᵥ m i` at every grid node `i`. -/
theorem bdf1Damped_dotProduct_eq (dt α : ℝ) (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    (hsol : bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m) (i : I) :
    dotProduct (m i) (u i) = dotProduct (m i) (m i) := by
  have hsol' : bdf1FullLLGMatrix dt α 1 m L *ᵥ toVecField u = bdf1FullLLGRhs dt α m 0 := by
    simpa using hsol
  exact bdf1FullLLG_dotProduct_eq dt α 1 m 0 u L hsol' i

/-- **Pointwise norm non-decrease** for the damped BDF1 scheme without projection:
`m i ⬝ᵥ m i ≤ u i ⬝ᵥ u i` at every grid node `i`. -/
theorem bdf1Damped_dotProduct_self_ge (dt α : ℝ) (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    (hsol : bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m) (i : I) :
    dotProduct (m i) (m i) ≤ dotProduct (u i) (u i) := by
  have hsol' : bdf1FullLLGMatrix dt α 1 m L *ᵥ toVecField u = bdf1FullLLGRhs dt α m 0 := by
    simpa using hsol
  rw [bdf1FullLLG_dotProduct_self_eq dt α 1 m 0 u L hsol' i]
  linarith [dotProduct_self_nonneg (u i - m i)]

/-- Non-vanishing preservation: if `m i ≠ 0` then any BDF1 iterate satisfies `u i ≠ 0`. -/
theorem bdf1Damped_ne_zero_of_ne_zero (dt α : ℝ) (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    (hsol : bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m)
    {i : I} (hm : m i ≠ 0) : u i ≠ 0 := by
  intro hu
  have hge := bdf1Damped_dotProduct_self_ge dt α m u L hsol i
  rw [hu, dotProduct_zero] at hge
  have h0 : dotProduct (m i) (m i) = 0 := le_antisymm hge (dotProduct_self_nonneg (m i))
  exact hm ((dotProduct_self_eq_zero_iff (m i)).mp h0)

/-- If `m i` has unit Euclidean length, then any BDF1 iterate `u i` satisfies `1 ≤ ‖u i‖₂²` and
`u i ≠ 0`, guaranteeing that pointwise renormalization never divides by zero. -/
theorem bdf1Damped_unit_norm_ge_one (dt α : ℝ) (m u : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    (hsol : bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m)
    {i : I} (hm : dotProduct (m i) (m i) = 1) :
    1 ≤ dotProduct (u i) (u i) ∧ u i ≠ 0 := by
  have hge := bdf1Damped_dotProduct_self_ge dt α m u L hsol i
  rw [hm] at hge
  refine ⟨hge, fun hu ↦ ?_⟩
  rw [hu, dotProduct_zero] at hge
  linarith

/-- **Exact symmetric-part commutator identity** for the undamped BDF1 matrix with any symmetric
Laplacian `L`:
`A + Aᵀ = 2 I + dt • [discreteCrossMatrix m, blockLaplacian L]`. -/
theorem bdf1UndampedMatrix_add_transpose (dt : ℝ) (m : I → Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : L.IsSymm) :
    bdf1UndampedMatrix dt m L + (bdf1UndampedMatrix dt m L)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) +
        dt • (discreteCrossMatrix m * blockLaplacian L -
          blockLaplacian L * discreteCrossMatrix m) := by
  rw [bdf1UndampedMatrix_def, transpose_add, transpose_one, transpose_smul, transpose_mul,
    transpose_discreteCrossMatrix, (isSymm_blockLaplacian hL).eq, mul_neg, smul_neg, smul_sub,
    two_smul]
  abel

/-- Entrywise formula for the symmetric part `A + Aᵀ` of `bdf1UndampedMatrix dt m L` when `L` is
symmetric. -/
theorem bdf1UndampedMatrix_add_transpose_apply (dt : ℝ) (m : I → Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : L.IsSymm) (c₁ c₂ : Fin 3) (i j : I) :
    (bdf1UndampedMatrix dt m L + (bdf1UndampedMatrix dt m L)ᵀ) (c₁, i) (c₂, j) =
      (if (c₁, i) = (c₂, j) then 2 else 0) +
        dt * ((TauCeti.crossProductMatrix ℝ (m i) c₁ c₂ -
          TauCeti.crossProductMatrix ℝ (m j) c₁ c₂) * L i j) := by
  rw [bdf1UndampedMatrix_add_transpose dt m hL]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    discreteCrossMatrix_mul_blockLaplacian_apply, blockLaplacian_mul_discreteCrossMatrix_apply]
  split_ifs <;> ring

/-- When `m` is spatially constant and `L` is symmetric, the symmetric part of
`bdf1UndampedMatrix dt (fun _ ↦ m₀) L` is identically `2 I`. -/
theorem bdf1UndampedMatrix_const_add_transpose (dt : ℝ) (m₀ : Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : L.IsSymm) :
    bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L + (bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) := by
  rw [bdf1UndampedMatrix_add_transpose dt _ hL,
    (commute_discreteCrossMatrix_const_blockLaplacian m₀ L).eq, sub_self, smul_zero, add_zero]

/-- **Exact accretivity identity for spatially constant magnetization**: for any symmetric `L` and
any `dt : ℝ`, `v ⬝ᵥ (bdf1UndampedMatrix dt (fun _ ↦ m₀) L *ᵥ v) = v ⬝ᵥ v`. -/
theorem dotProduct_bdf1UndampedMatrix_const_mulVec (dt : ℝ) (m₀ : Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : L.IsSymm) (v : Fin 3 × I → ℝ) :
    dotProduct v (bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L *ᵥ v) = dotProduct v v := by
  set A := bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L
  have hT : dotProduct v (Aᵀ *ᵥ v) = dotProduct v (A *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsum : dotProduct v ((A + Aᵀ) *ᵥ v) = 2 * dotProduct v (A *ᵥ v) := by
    rw [add_mulVec, dotProduct_add, hT]; ring
  rw [bdf1UndampedMatrix_const_add_transpose dt m₀ hL, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul] at hsum
  linarith

private lemma isUnit_of_le_dotProduct_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ∀ v : n → ℝ, dotProduct v v ≤ dotProduct v (A *ᵥ v)) :
    IsUnit A := by
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have hsub : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hle := hA (x - y)
    rw [hsub, dotProduct_zero] at hle
    have h0 : dotProduct (x - y) (x - y) = 0 := le_antisymm hle (dotProduct_self_nonneg (x - y))
    exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff (x - y)).mp h0)
  exact Matrix.mulVec_injective_iff_isUnit.mp hinj

private lemma posSemidef_mulVec_eq_zero {K : Type*} [Fintype K]
    {P : Matrix K K ℝ} (hP : P.PosSemidef) {v : K → ℝ}
    (hv : dotProduct v (P *ᵥ v) = 0) : P *ᵥ v = 0 := by
  classical
  set w := P *ᵥ v
  have hsym : P.IsSymm := isHermitian_iff_isSymm.mp hP.1
  by_contra hw0
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw0
  have hww : 0 < dotProduct w w :=
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i)) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hPw : 0 ≤ dotProduct w (P *ᵥ w) := by simpa using hP.dotProduct_mulVec_nonneg w
  let t : ℝ := -(dotProduct w w) / (dotProduct w (P *ᵥ w) + 1)
  have hden : 0 < dotProduct w (P *ᵥ w) + 1 := by linarith
  have hnn : 0 ≤ dotProduct (v + t • w) (P *ᵥ (v + t • w)) := by
    simpa using hP.dotProduct_mulVec_nonneg (v + t • w)
  have hvPw : dotProduct v (P *ᵥ w) = dotProduct w w := by
    rw [dotProduct_mulVec, ← hsym.eq, vecMul_transpose, dotProduct_comm]
  have hwPv : dotProduct w (P *ᵥ v) = dotProduct w w := rfl
  have hv0 : dotProduct v (P *ᵥ v) = 0 := hv
  have hexp : dotProduct (v + t • w) (P *ᵥ (v + t • w)) =
      2 * t * dotProduct w w + t ^ 2 * dotProduct w (P *ᵥ w) := by
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hv0, hvPw, hwPv]; ring
  rw [hexp] at hnn
  have hneg : 2 * t * dotProduct w w + t ^ 2 * dotProduct w (P *ᵥ w) < 0 := by
    have hfac : 2 * t * dotProduct w w + t ^ 2 * dotProduct w (P *ᵥ w) =
        -(dotProduct w w) ^ 2 * (dotProduct w (P *ᵥ w) + 2) / (dotProduct w (P *ᵥ w) + 1) ^ 2 := by
      dsimp [t]; field_simp [hden.ne']; ring
    rw [hfac]; exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hww]) (sq_pos_of_pos hden)
  linarith

/-- **Unconditional invertibility for arbitrary spatially varying magnetization (damped BDF1)**:
for any `m : I → Fin 3 → ℝ`, negative semidefinite symmetric `L` (`(-L).PosSemidef`), and
`0 ≤ α * dt`, `bdf1DampedMatrix dt α m L` is invertible (`IsUnit`). -/
theorem isUnit_bdf1DampedMatrix {dt α : ℝ} (hαdt : 0 ≤ α * dt) (m : I → Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : (-L).PosSemidef) :
    IsUnit (bdf1DampedMatrix dt α m L) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  set v := x - y
  have hv : bdf1DampedMatrix dt α m L *ᵥ v = 0 := by rw [mulVec_sub, hxy, sub_self]
  set M := discreteCrossMatrix m; set B := blockLaplacian L
  have hdef : bdf1DampedMatrix dt α m L = 1 + dt • (M * B) + (α * dt) • (M * M * B) := rfl
  have hB : (-B).PosSemidef := by
    change (-blockLaplacian L).PosSemidef
    rw [← blockLaplacian_neg L]; exact posSemidef_blockLaplacian hL
  have hskew : ∀ w : Fin 3 × I → ℝ, dotProduct w (M *ᵥ w) = 0 := fun w ↦ by
    have h : dotProduct w (M *ᵥ w) = -dotProduct w (M *ᵥ w) := by
      calc dotProduct w (M *ᵥ w)
          = dotProduct (w ᵥ* M) w := dotProduct_mulVec _ _ _
        _ = dotProduct (w ᵥ* (-Mᵀ)) w := by rw [transpose_discreteCrossMatrix, neg_neg]
        _ = -dotProduct (M *ᵥ w) w := by rw [vecMul_neg, vecMul_transpose, neg_dotProduct]
        _ = -dotProduct w (M *ᵥ w) := by rw [dotProduct_comm]
    linarith
  have hpair : dotProduct ((-B) *ᵥ v) (bdf1DampedMatrix dt α m L *ᵥ v) = 0 := by
    rw [hv, dotProduct_zero]
  have h1 : dotProduct ((-B) *ᵥ v) v = dotProduct v ((-B) *ᵥ v) := dotProduct_comm _ _
  have h2 : dotProduct ((-B) *ᵥ v) (M *ᵥ (B *ᵥ v)) = 0 := by
    rw [neg_mulVec, neg_dotProduct, hskew, neg_zero]
  have h3 : dotProduct ((-B) *ᵥ v) ((M * M) *ᵥ (B *ᵥ v)) =
      dotProduct (B *ᵥ v) ((-(M * M)) *ᵥ (B *ᵥ v)) := by
    rw [neg_mulVec, neg_dotProduct, neg_mulVec, dotProduct_neg]
  rw [hdef, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1, h2, mul_zero, add_zero,
    h3] at hpair
  have ht1 : 0 ≤ dotProduct v ((-B) *ᵥ v) := by simpa using hB.dotProduct_mulVec_nonneg v
  have ht2 : 0 ≤ (α * dt) * dotProduct (B *ᵥ v) ((-(M * M)) *ᵥ (B *ᵥ v)) :=
    mul_nonneg hαdt (by
      simpa using (posSemidef_neg_discreteCrossMatrix_sq m).dotProduct_mulVec_nonneg (B *ᵥ v))
  have hBv0 : B *ᵥ v = 0 := by
    have hnegB := posSemidef_mulVec_eq_zero hB (by linarith)
    rw [neg_mulVec, neg_eq_zero] at hnegB; exact hnegB
  have hv0 : v = 0 := by
    rw [hdef, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec,
      hBv0, mulVec_zero, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero] at hv
    exact hv
  exact sub_eq_zero.mp hv0

/-- **Unconditional invertibility for arbitrary spatially varying magnetization
(undamped BDF1)**. -/
theorem isUnit_bdf1UndampedMatrix (dt : ℝ) (m : I → Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : (-L).PosSemidef) :
    IsUnit (bdf1UndampedMatrix dt m L) := by
  simpa only [bdf1DampedMatrix_zero_damping] using
    isUnit_bdf1DampedMatrix (dt := dt) (α := 0) (by simp) m hL

/-- **Unconditional invertibility for arbitrary spatially varying magnetization
(full LLG BDF1)**. -/
theorem isUnit_bdf1FullLLGMatrix {dt α ε : ℝ} (hαεdt : 0 ≤ α * (ε * dt)) (m : I → Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : (-L).PosSemidef) :
    IsUnit (bdf1FullLLGMatrix dt α ε m L) :=
  isUnit_bdf1DampedMatrix hαεdt m hL

/-- **Exact quadratic-form commutator identity** for arbitrary `m` and symmetric `L`:
`2 * v ⬝ᵥ (A *ᵥ v) = 2 * (v ⬝ᵥ v) + dt * v ⬝ᵥ ([M, B] *ᵥ v)`. -/
theorem two_mul_dotProduct_bdf1UndampedMatrix_mulVec (dt : ℝ) (m : I → Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : L.IsSymm) (v : Fin 3 × I → ℝ) :
    2 * dotProduct v (bdf1UndampedMatrix dt m L *ᵥ v) =
      2 * dotProduct v v +
        dt * dotProduct v ((discreteCrossMatrix m * blockLaplacian L -
          blockLaplacian L * discreteCrossMatrix m) *ᵥ v) := by
  set A := bdf1UndampedMatrix dt m L
  have hT : dotProduct v (Aᵀ *ᵥ v) = dotProduct v (A *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsum : dotProduct v ((A + Aᵀ) *ᵥ v) = 2 * dotProduct v (A *ᵥ v) := by
    rw [add_mulVec, dotProduct_add, hT]; ring
  rw [← hsum, bdf1UndampedMatrix_add_transpose dt m hL, add_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- **General-`m` coercivity from a commutator quadratic-form bound** for undamped BDF1:
if `|v ⬝ᵥ ([M, B] *ᵥ v)| ≤ C * (v ⬝ᵥ v)`, then `A` is `(1 - |dt| * C / 2)`-coercive. -/
theorem le_dotProduct_bdf1UndampedMatrix_mulVec_of_commutator_bound (dt : ℝ) (m : I → Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : L.IsSymm) {C : ℝ}
    (hcomm : ∀ v : Fin 3 × I → ℝ,
      |dotProduct v ((discreteCrossMatrix m * blockLaplacian L -
        blockLaplacian L * discreteCrossMatrix m) *ᵥ v)| ≤ C * dotProduct v v)
    (v : Fin 3 × I → ℝ) :
    (1 - |dt| * C / 2) * dotProduct v v ≤ dotProduct v (bdf1UndampedMatrix dt m L *ᵥ v) := by
  have h := two_mul_dotProduct_bdf1UndampedMatrix_mulVec dt m hL v
  have h1 : -( |dt| * (C * dotProduct v v)) ≤
      dt * dotProduct v ((discreteCrossMatrix m * blockLaplacian L -
        blockLaplacian L * discreteCrossMatrix m) *ᵥ v) := by
    have habs : |dt * dotProduct v ((discreteCrossMatrix m * blockLaplacian L -
        blockLaplacian L * discreteCrossMatrix m) *ᵥ v)| ≤ |dt| * (C * dotProduct v v) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcomm v) (abs_nonneg dt)
    exact (abs_le.mp habs).1
  linarith

/-- **General adjoint fixed-point identity** for arbitrary `dt, α, m, L`:
`(bdf1DampedMatrix dt α m L)ᵀ *ᵥ toVecField m = toVecField m`. -/
theorem bdf1DampedMatrix_transpose_mulVec_toVecField (dt α : ℝ) (m : I → Fin 3 → ℝ)
    (L : Matrix I I ℝ) :
    (bdf1DampedMatrix dt α m L)ᵀ *ᵥ toVecField m = toVecField m := by
  set M := discreteCrossMatrix m; set B := blockLaplacian L
  have hdef : bdf1DampedMatrix dt α m L = 1 + dt • (M * B) + (α * dt) • (M * M * B) := rfl
  have hMm : M *ᵥ toVecField m = 0 := by
    rw [discreteCrossMatrix_mulVec_toVecField]; ext ⟨c, i⟩; simp [toVecField_apply, cross_self]
  have hM2T : (M * M)ᵀ = M * M := by
    rw [transpose_mul, transpose_discreteCrossMatrix, neg_mul, mul_neg, neg_neg]
  have hT : (bdf1DampedMatrix dt α m L)ᵀ =
      1 - dt • (Bᵀ * M) + (α * dt) • (Bᵀ * (M * M)) := by
    rw [hdef, transpose_add, transpose_add, transpose_one, transpose_smul, transpose_smul,
      transpose_mul M B, transpose_mul (M * M) B, hM2T, transpose_discreteCrossMatrix, mul_neg,
      smul_neg, ← sub_eq_add_neg]
  rw [hT, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMm, mulVec_zero, mulVec_zero, mulVec_zero,
    smul_zero, smul_zero, sub_zero, add_zero]

/-- **General adjoint fixed-point identity** for the full LLG BDF1 matrix. -/
theorem bdf1FullLLGMatrix_transpose_mulVec_toVecField (dt α ε : ℝ) (m : I → Fin 3 → ℝ)
    (L : Matrix I I ℝ) :
    (bdf1FullLLGMatrix dt α ε m L)ᵀ *ᵥ toVecField m = toVecField m :=
  bdf1DampedMatrix_transpose_mulVec_toVecField (ε * dt) α m L

/-- **Unconditional invertibility** of the undamped BDF1 matrix for spatially constant `m₀` and
any symmetric discrete Laplacian `L` (for every `dt : ℝ`). -/
theorem isUnit_bdf1UndampedMatrix_const (dt : ℝ) (m₀ : Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : L.IsSymm) :
    IsUnit (bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L) :=
  isUnit_of_le_dotProduct_mulVec fun v ↦
    (dotProduct_bdf1UndampedMatrix_const_mulVec dt m₀ hL v).ge

/-- For spatially constant `m₀` and negative semidefinite symmetric `L` (`(-L).PosSemidef`), the
damping operator `M² B` is symmetric positive semidefinite. -/
theorem posSemidef_discreteCrossMatrix_const_sq_mul_blockLaplacian (m₀ : Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : (-L).PosSemidef) :
    (discreteCrossMatrix (fun _ : I ↦ m₀) * discreteCrossMatrix (fun _ : I ↦ m₀) *
      blockLaplacian L).PosSemidef := by
  set M := discreteCrossMatrix (fun _ : I ↦ m₀)
  set B := blockLaplacian L
  have hcomm : M * B = B * M := commute_discreteCrossMatrix_const_blockLaplacian m₀ L
  have hfactor : M * M * B = Mᴴ * blockLaplacian (-L) * M := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_discreteCrossMatrix, blockLaplacian_neg,
      neg_mul, mul_neg, neg_neg, Matrix.mul_assoc M M B, hcomm, ← Matrix.mul_assoc M B M, hcomm,
      Matrix.mul_assoc B M M]
  rw [hfactor]
  exact (posSemidef_blockLaplacian hL).conjTranspose_mul_mul_same M

/-- **Strict accretivity with coercivity constant `1`** for the damped BDF1 matrix with spatially
constant `m₀`, negative semidefinite symmetric `L` (`(-L).PosSemidef`), and `0 ≤ α * dt`. -/
theorem le_dotProduct_bdf1DampedMatrix_const_mulVec {dt α : ℝ} (hαdt : 0 ≤ α * dt)
    (m₀ : Fin 3 → ℝ) {L : Matrix I I ℝ} (hL : (-L).PosSemidef) (v : Fin 3 × I → ℝ) :
    dotProduct v v ≤ dotProduct v (bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L *ᵥ v) := by
  have hsymL : L.IsSymm := by
    have hneg : (-L).IsSymm := isHermitian_iff_isSymm.mp hL.1
    rw [IsSymm, ← neg_inj, ← transpose_neg]
    exact hneg.eq
  have hundamp := dotProduct_bdf1UndampedMatrix_const_mulVec dt m₀ hsymL v
  have hpsd := (posSemidef_discreteCrossMatrix_const_sq_mul_blockLaplacian m₀ hL
    ).dotProduct_mulVec_nonneg v
  rw [bdf1DampedMatrix_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  change dotProduct v v ≤ dotProduct v (bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L *ᵥ v) +
    (α * dt) * dotProduct v
      ((discreteCrossMatrix (fun _ : I ↦ m₀) * discreteCrossMatrix (fun _ : I ↦ m₀) *
        blockLaplacian L) *ᵥ v)
  rw [hundamp]
  have hnn : 0 ≤ (α * dt) * dotProduct v
      ((discreteCrossMatrix (fun _ : I ↦ m₀) * discreteCrossMatrix (fun _ : I ↦ m₀) *
        blockLaplacian L) *ᵥ v) := mul_nonneg hαdt (by simpa using hpsd)
  linarith

/-- **Unconditional invertibility** of the damped BDF1 matrix for spatially constant `m₀`,
negative semidefinite symmetric `L`, and `0 ≤ α * dt`. -/
theorem isUnit_bdf1DampedMatrix_const {dt α : ℝ} (hαdt : 0 ≤ α * dt)
    (m₀ : Fin 3 → ℝ) {L : Matrix I I ℝ} (hL : (-L).PosSemidef) :
    IsUnit (bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L) :=
  isUnit_of_le_dotProduct_mulVec (le_dotProduct_bdf1DampedMatrix_const_mulVec hαdt m₀ hL)

/-- **Unconditional invertibility** of the full LLG BDF1 matrix for spatially constant `m₀`,
negative semidefinite symmetric `L`, and `0 ≤ α * (ε * dt)`. -/
theorem isUnit_bdf1FullLLGMatrix_const {dt α ε : ℝ} (hαεdt : 0 ≤ α * (ε * dt))
    (m₀ : Fin 3 → ℝ) {L : Matrix I I ℝ} (hL : (-L).PosSemidef) :
    IsUnit (bdf1FullLLGMatrix dt α ε (fun _ : I ↦ m₀) L) :=
  isUnit_bdf1DampedMatrix_const hαεdt m₀ hL

end StructuralAnalysis

/-! ### 4. Exact Complex Spectral Analysis for Spatially Constant Magnetization -/

section ComplexSpectrum

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma hasEigenvalue_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (μ : ℂ) (z : n → ℂ) (hz : z ≠ 0) (heig : A *ᵥ z = μ • z) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hz⟩
  rw [Module.End.mem_eigenspace_iff]
  exact heig

private lemma cross_mulVec_complex (m₀ a b : Fin 3 → ℝ) (z : Fin 3 → ℂ)
    (hz : ∀ c, z c = (a c : ℂ) + Complex.I * (b c : ℂ)) :
    (TauCeti.crossProductMatrix ℝ m₀).map Complex.ofReal *ᵥ z =
      fun c ↦ ((m₀ ⨯₃ a) c : ℂ) + Complex.I * ((m₀ ⨯₃ b) c : ℂ) := by
  ext c
  have h1 : ∀ d, (TauCeti.crossProductMatrix ℝ m₀ *ᵥ a) d = (m₀ ⨯₃ a) d := fun d ↦
    congrFun (TauCeti.crossProductMatrix_mulVec m₀ a) d
  have h2 : ∀ d, (TauCeti.crossProductMatrix ℝ m₀ *ᵥ b) d = (m₀ ⨯₃ b) d := fun d ↦
    congrFun (TauCeti.crossProductMatrix_mulVec m₀ b) d
  rw [← h1 c, ← h2 c]
  simp only [mulVec, dotProduct, Matrix.map_apply, hz, mul_add, Finset.sum_add_distrib]
  congr 1
  · push_cast; rfl
  · push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [DecidableEq I] in
private lemma blockLaplacian_map_mulVec_sep (L : Matrix I I ℝ) {w : I → ℝ} {lam : ℝ}
    (hw : L *ᵥ w = lam • w) (v : Fin 3 → ℂ) :
    (blockLaplacian L).map Complex.ofReal *ᵥ (fun p : Fin 3 × I ↦ v p.1 * (w p.2 : ℂ)) =
      (lam : ℂ) • (fun p : Fin 3 × I ↦ v p.1 * (w p.2 : ℂ)) := by
  ext ⟨c, i⟩
  simp only [mulVec, dotProduct, Matrix.map_apply, Fintype.sum_prod_type, blockLaplacian_apply,
    Pi.smul_apply, smul_eq_mul]
  have hite : ∀ c' : Fin 3,
      (∑ j : I, (↑(if c = c' then L i j else 0) : ℂ) * (v c' * (w j : ℂ))) =
        if c = c' then v c' * ∑ j : I, (L i j : ℂ) * (w j : ℂ) else 0 := fun c' ↦ by
    split_ifs with hc
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp
  simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hwi : (∑ j : I, (L i j : ℂ) * (w j : ℂ)) = (lam : ℂ) * (w i : ℂ) := by
    have hreal : ∑ j : I, L i j * w j = lam * w i := congrFun hw i
    exact_mod_cast hreal
  rw [hwi]; ring

private lemma discreteCrossMatrix_const_map_mulVec_sep (m₀ : Fin 3 → ℝ) (w : I → ℝ)
    (v : Fin 3 → ℂ) :
    (discreteCrossMatrix (fun _ : I ↦ m₀)).map Complex.ofReal *ᵥ
        (fun p : Fin 3 × I ↦ v p.1 * (w p.2 : ℂ)) =
      fun p : Fin 3 × I ↦
        ((TauCeti.crossProductMatrix ℝ m₀).map Complex.ofReal *ᵥ v) p.1 * (w p.2 : ℂ) := by
  ext ⟨c, i⟩
  simp only [mulVec, dotProduct, Matrix.map_apply, Fintype.sum_prod_type,
    discreteCrossMatrix_apply]
  have hinner : ∀ c' : Fin 3,
      (∑ j : I, (↑(if i = j then TauCeti.crossProductMatrix ℝ m₀ c c' else 0) : ℂ) *
          (v c' * (w j : ℂ))) =
        (TauCeti.crossProductMatrix ℝ m₀ c c' : ℂ) * v c' * (w i : ℂ) := fun c' ↦ by
    have hpt : ∀ j : I,
        (↑(if i = j then TauCeti.crossProductMatrix ℝ m₀ c c' else 0) : ℂ) *
          (v c' * (w j : ℂ)) =
          if i = j then (TauCeti.crossProductMatrix ℝ m₀ c c' : ℂ) * v c' * (w j : ℂ) else 0 :=
      fun j ↦ by split_ifs <;> simp [mul_assoc]
    simp_rw [hpt, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hinner, ← Finset.sum_mul]

private lemma bdf1DampedMatrix_map_ofReal (dt α : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    (bdf1DampedMatrix dt α m L).map Complex.ofReal =
      1 + (dt : ℂ) •
        ((discreteCrossMatrix m).map Complex.ofReal * (blockLaplacian L).map Complex.ofReal) +
      ((α * dt : ℝ) : ℂ) •
        ((discreteCrossMatrix m).map Complex.ofReal *
          (discreteCrossMatrix m).map Complex.ofReal * (blockLaplacian L).map Complex.ofReal) := by
  have hmul : ∀ A B : Matrix (Fin 3 × I) (Fin 3 × I) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B ↦ by
    ext p q; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  have h1 : ((1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) (c₁, i) (c₂, j) : ℂ) =
      (1 : Matrix (Fin 3 × I) (Fin 3 × I) ℂ) (c₁, i) (c₂, j) := by
    simp only [Matrix.one_apply]; split_ifs <;> simp
  simp only [bdf1DampedMatrix_def, add_assoc, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  have h2 := congrFun (congrFun (hmul (discreteCrossMatrix m) (blockLaplacian L)) (c₁, i)) (c₂, j)
  have h3 : (((discreteCrossMatrix m * discreteCrossMatrix m * blockLaplacian L) (c₁, i) (c₂, j) :
      ℝ) : ℂ) =
      ((discreteCrossMatrix m).map Complex.ofReal * (discreteCrossMatrix m).map Complex.ofReal *
        (blockLaplacian L).map Complex.ofReal) (c₁, i) (c₂, j) := by
    rw [← hmul, ← hmul]; rfl
  simp only [Matrix.map_apply] at h2; rw [h1, h2, h3]

private lemma cross_double_orth {m₀ e₁ : Fin 3 → ℝ}
    (hm₀ : dotProduct m₀ m₀ = 1) (horth : dotProduct m₀ e₁ = 0) :
    m₀ ⨯₃ (m₀ ⨯₃ e₁) = -e₁ := by
  have hm : m₀ 0 * m₀ 0 + m₀ 1 * m₀ 1 + m₀ 2 * m₀ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hm₀
  have ho : m₀ 0 * e₁ 0 + m₀ 1 * e₁ 1 + m₀ 2 * e₁ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using horth
  ext c; fin_cases c <;> simp [cross_apply]
  · linear_combination m₀ 0 * ho - e₁ 0 * hm
  · linear_combination m₀ 1 * ho - e₁ 1 * hm
  · linear_combination m₀ 2 * ho - e₁ 2 * hm

private lemma hasEigenvalue_bdf1DampedMatrix_const_signed (dt α : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {m₀ e₁ : Fin 3 → ℝ} (hm₀ : dotProduct m₀ m₀ = 1) (he₁ : e₁ ≠ 0)
    (horth : dotProduct m₀ e₁ = 0)
    {L : Matrix I I ℝ} {w : I → ℝ} {lam : ℝ} (hw : L *ᵥ w = lam • w) (hw0 : w ≠ 0) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L).map Complex.ofReal))
      (((1 - α * dt * lam : ℝ) : ℂ) + (s : ℂ) * Complex.I * ((dt * lam : ℝ) : ℂ)) := by
  set e₂ := m₀ ⨯₃ e₁
  set v : Fin 3 → ℂ := fun c ↦ (e₁ c : ℂ) + Complex.I * (((-s) • e₂) c : ℂ)
  set z : Fin 3 × I → ℂ := fun p ↦ v p.1 * (w p.2 : ℂ)
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcv : (TauCeti.crossProductMatrix ℝ m₀).map Complex.ofReal *ᵥ v =
      ((s : ℂ) * Complex.I) • v := by
    rw [cross_mulVec_complex m₀ e₁ ((-s) • e₂) v (fun _ ↦ rfl)]; ext c
    have hdbl : m₀ ⨯₃ ((-s) • e₂) = s • e₁ := by
      rw [map_smul, cross_double_orth hm₀ horth, smul_neg, neg_smul, neg_neg]
    have hc : (m₀ ⨯₃ ((-s) • e₂)) c = s * e₁ c := congrFun hdbl c
    simp only [e₂, v, hc, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    calc (e₂ c : ℂ) + Complex.I * ((s : ℂ) * (e₁ c : ℂ))
        = (e₂ c : ℂ) * ((s : ℂ) * (s : ℂ)) + Complex.I * ((s : ℂ) * (e₁ c : ℂ)) := by
            rw [hs2]; ring
      _ = (s : ℂ) * Complex.I * ((e₁ c : ℂ) + Complex.I * (-(s : ℂ) * (e₂ c : ℂ))) := by
            ring_nf; simp [Complex.I_sq]
  have hz0 : z ≠ 0 := by
    intro h0; obtain ⟨c, hc⟩ := Function.ne_iff.mp he₁; obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    rcases mul_eq_zero.mp (congrFun h0 (c, i)) with hv | hwi
    · have hre : ((e₁ c : ℂ) + Complex.I * (((-s) • e₂) c : ℂ)).re = 0 := by
        simpa only [v, Complex.zero_re] using congrArg Complex.re hv
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero] at hre
      exact hc hre
    · exact hi (Complex.ofReal_eq_zero.mp hwi)
  refine hasEigenvalue_of_mulVec_eq _ _ z hz0 ?_
  rw [bdf1DampedMatrix_map_ofReal, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, blockLaplacian_map_mulVec_sep L hw v,
    mulVec_smul, mulVec_smul, discreteCrossMatrix_const_map_mulVec_sep m₀ w v, hcv]
  have hIv : (fun p : Fin 3 × I ↦ (((s : ℂ) * Complex.I) • v) p.1 * (w p.2 : ℂ)) =
      ((s : ℂ) * Complex.I) • z := by ext ⟨c, i⟩; simp [z, mul_assoc]
  rw [hIv, mulVec_smul, discreteCrossMatrix_const_map_mulVec_sep m₀ w v, hcv, hIv]
  ext ⟨c, i⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul]
  calc z (c, i) + (dt : ℂ) * ((lam : ℂ) * ((s : ℂ) * Complex.I * z (c, i))) +
        (α : ℂ) * (dt : ℂ) * ((lam : ℂ) * ((s : ℂ) * Complex.I *
          ((s : ℂ) * Complex.I * z (c, i))))
      = (1 + (s : ℂ) * Complex.I * ((dt : ℂ) * (lam : ℂ)) +
          (α : ℂ) * (dt : ℂ) * (lam : ℂ) * ((s : ℂ) * (s : ℂ)) * (Complex.I * Complex.I)) *
          z (c, i) := by ring
    _ = ((1 - (α : ℂ) * (dt : ℂ) * (lam : ℂ)) +
          (s : ℂ) * Complex.I * ((dt : ℂ) * (lam : ℂ))) * z (c, i) := by
          rw [hs2, Complex.I_mul_I]; ring

/-- **Exact complex eigenpair (upper conjugate branch)** of
`bdf1DampedMatrix dt α (fun _ ↦ m₀) L`. -/
theorem hasEigenvalue_bdf1DampedMatrix_const_plus (dt α : ℝ)
    {m₀ e₁ : Fin 3 → ℝ} (hm₀ : dotProduct m₀ m₀ = 1) (he₁ : e₁ ≠ 0)
    (horth : dotProduct m₀ e₁ = 0)
    {L : Matrix I I ℝ} {w : I → ℝ} {lam : ℝ} (hw : L *ᵥ w = lam • w) (hw0 : w ≠ 0) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L).map Complex.ofReal))
      (((1 - α * dt * lam : ℝ) : ℂ) + Complex.I * ((dt * lam : ℝ) : ℂ)) := by
  simpa using hasEigenvalue_bdf1DampedMatrix_const_signed dt α 1 (Or.inl rfl) hm₀ he₁ horth hw hw0

/-- **Exact complex eigenpair (lower conjugate branch)** of
`bdf1DampedMatrix dt α (fun _ ↦ m₀) L`. -/
theorem hasEigenvalue_bdf1DampedMatrix_const_minus (dt α : ℝ)
    {m₀ e₁ : Fin 3 → ℝ} (hm₀ : dotProduct m₀ m₀ = 1) (he₁ : e₁ ≠ 0)
    (horth : dotProduct m₀ e₁ = 0)
    {L : Matrix I I ℝ} {w : I → ℝ} {lam : ℝ} (hw : L *ᵥ w = lam • w) (hw0 : w ≠ 0) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L).map Complex.ofReal))
      (((1 - α * dt * lam : ℝ) : ℂ) - Complex.I * ((dt * lam : ℝ) : ℂ)) := by
  simpa [sub_eq_add_neg, mul_comm, mul_assoc] using
    hasEigenvalue_bdf1DampedMatrix_const_signed dt α (-1) (Or.inr rfl) hm₀ he₁ horth hw hw0

/-- Along the magnetization direction `m₀`, every real eigenpair of `L` yields eigenvalue `1`. -/
theorem hasEigenvalue_bdf1DampedMatrix_const_one (dt α : ℝ)
    {m₀ : Fin 3 → ℝ} (hm₀ : m₀ ≠ 0)
    {L : Matrix I I ℝ} {w : I → ℝ} {lam : ℝ} (hw : L *ᵥ w = lam • w) (hw0 : w ≠ 0) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L).map Complex.ofReal)) 1 := by
  set v : Fin 3 → ℂ := fun c ↦ (m₀ c : ℂ)
  set z : Fin 3 × I → ℂ := fun p ↦ v p.1 * (w p.2 : ℂ)
  have hcv : (TauCeti.crossProductMatrix ℝ m₀).map Complex.ofReal *ᵥ v = 0 := by
    have hv : ∀ c, v c = (m₀ c : ℂ) + Complex.I * ((0 : Fin 3 → ℝ) c : ℂ) := fun c ↦ by simp [v]
    rw [cross_mulVec_complex m₀ m₀ 0 v hv]; ext c; simp [cross_self]
  have hz0 : z ≠ 0 := by
    intro h0; obtain ⟨c, hc⟩ := Function.ne_iff.mp hm₀; obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    rcases mul_eq_zero.mp (congrFun h0 (c, i)) with hmc | hwi
    · exact hc (Complex.ofReal_eq_zero.mp hmc)
    · exact hi (Complex.ofReal_eq_zero.mp hwi)
  refine hasEigenvalue_of_mulVec_eq _ _ z hz0 ?_
  rw [bdf1DampedMatrix_map_ofReal, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, blockLaplacian_map_mulVec_sep L hw v,
    mulVec_smul, mulVec_smul, discreteCrossMatrix_const_map_mulVec_sep m₀ w v, hcv]
  have h0v : (fun p : Fin 3 × I ↦ (0 : Fin 3 → ℂ) p.1 * (w p.2 : ℂ)) = 0 := by ext ⟨c, i⟩; simp
  rw [h0v, mulVec_zero, smul_zero, smul_zero, smul_zero, add_zero, add_zero, one_smul]

private lemma exists_nonzero_orth (m₀ : Fin 3 → ℝ) :
    ∃ e₁ : Fin 3 → ℝ, e₁ ≠ 0 ∧ dotProduct m₀ e₁ = 0 := by
  by_cases h0 : m₀ 0 = 0
  · exact ⟨![1, 0, 0], fun h ↦ by have := congrFun h 0; norm_num at this,
      by simp [dotProduct, Fin.sum_univ_three, h0]⟩
  · exact ⟨![-m₀ 1, m₀ 0, 0], fun h ↦ by have := congrFun h 1; simp [h0] at this,
      by simp [dotProduct, Fin.sum_univ_three]; ring⟩

/-- **Non-real complex eigenvalue theorem for damped BDF1**. -/
theorem exists_nonreal_eigenvalue_bdf1DampedMatrix_const {dt : ℝ} (hdt : dt ≠ 0) (α : ℝ)
    {m₀ : Fin 3 → ℝ} (hm₀ : dotProduct m₀ m₀ = 1)
    {L : Matrix I I ℝ} {w : I → ℝ} {lam : ℝ} (hw : L *ᵥ w = lam • w) (hw0 : w ≠ 0)
    (hlam : lam ≠ 0) :
    ∃ μ : ℂ,
      Module.End.HasEigenvalue
        (Matrix.toLin' ((bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L).map Complex.ofReal)) μ ∧
      μ.re = 1 - α * dt * lam ∧ μ.im ≠ 0 := by
  obtain ⟨e₁, he₁, horth⟩ := exists_nonzero_orth m₀
  exact ⟨((1 - α * dt * lam : ℝ) : ℂ) + Complex.I * ((dt * lam : ℝ) : ℂ),
    hasEigenvalue_bdf1DampedMatrix_const_plus dt α hm₀ he₁ horth hw hw0,
    by simp, by simp [mul_ne_zero hdt hlam]⟩

/-- **Non-real complex eigenvalue theorem for undamped BDF1**. -/
theorem exists_nonreal_eigenvalue_bdf1UndampedMatrix_const {dt : ℝ} (hdt : dt ≠ 0)
    {m₀ : Fin 3 → ℝ} (hm₀ : dotProduct m₀ m₀ = 1)
    {L : Matrix I I ℝ} {w : I → ℝ} {lam : ℝ} (hw : L *ᵥ w = lam • w) (hw0 : w ≠ 0)
    (hlam : lam ≠ 0) :
    ∃ μ : ℂ,
      Module.End.HasEigenvalue
        (Matrix.toLin' ((bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L).map Complex.ofReal)) μ ∧
      μ.re = 1 ∧ μ.im = dt * lam ∧ μ.im ≠ 0 := by
  obtain ⟨e₁, he₁, horth⟩ := exists_nonzero_orth m₀
  have heig := hasEigenvalue_bdf1DampedMatrix_const_plus dt 0 hm₀ he₁ horth hw hw0
  rw [bdf1DampedMatrix_zero_damping] at heig
  exact ⟨((1 - 0 * dt * lam : ℝ) : ℂ) + Complex.I * ((dt * lam : ℝ) : ℂ), heig,
    by simp, by simp, by simp [mul_ne_zero hdt hlam]⟩

/-- For any `dt, α : ℝ`, any nonzero magnetization `m : I → Fin 3 → ℝ` (possibly spatially
varying), and any `L : Matrix I I ℝ`, `1` is a complex eigenvalue of `bdf1DampedMatrix dt α m L`
(via the adjoint fixed point `(bdf1DampedMatrix dt α m L)ᵀ *ᵥ toVecField m = toVecField m`). -/
theorem hasEigenvalue_one_bdf1DampedMatrix (dt α : ℝ) {m : I → Fin 3 → ℝ} (hm : m ≠ 0)
    (L : Matrix I I ℝ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((bdf1DampedMatrix dt α m L).map Complex.ofReal)) 1 := by
  set A := (bdf1DampedMatrix dt α m L).map Complex.ofReal
  have hT_real : ((bdf1DampedMatrix dt α m L)ᵀ - 1) *ᵥ toVecField m = 0 := by
    rw [sub_mulVec, bdf1DampedMatrix_transpose_mulVec_toVecField, one_mulVec, sub_self]
  let zT : Fin 3 × I → ℂ := fun p ↦ (toVecField m p : ℂ)
  have hzT0 : zT ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hi
    exact hc (Complex.ofReal_eq_zero.mp (congrFun h0 (c, i)))
  have hzT : (A - 1)ᵀ *ᵥ zT = 0 := by
    ext p
    have hp : (((bdf1DampedMatrix dt α m L)ᵀ - 1) *ᵥ toVecField m) p = 0 := congrFun hT_real p
    calc ((A - 1)ᵀ *ᵥ zT) p
        = ∑ q : Fin 3 × I,
            ((((bdf1DampedMatrix dt α m L)ᵀ - 1) p q * toVecField m q : ℝ) : ℂ) := by
          simp only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply, Matrix.map_apply,
            Matrix.one_apply, zT, A]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hpq : p = q
          · subst hpq; simp
          · simp [hpq, Ne.symm hpq]
      _ = 0 := by
          rw [← Complex.ofReal_sum]
          change ((((bdf1DampedMatrix dt α m L)ᵀ - 1) *ᵥ toVecField m) p : ℂ) = 0
          rw [hp, Complex.ofReal_zero]
  have hdetT : ((A - 1)ᵀ).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨zT, hzT0, hzT⟩
  have hdet : (A - 1).det = 0 := by rwa [← Matrix.det_transpose (A - 1)]
  obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hasEigenvalue_of_mulVec_eq A 1 z hz0 ?_
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hz
  simpa only [one_smul] using hz

end ComplexSpectrum

/-! ### 5. Concrete Finite-Difference Instantiations and Sharpness Witnesses -/

section ConcreteWitnesses

private lemma dotProduct_self_e3 : dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![0, 0, 1] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- **Non-symmetry witness** on `Fin 2` with the discrete Neumann Laplacian `-L₂`. -/
theorem bdf1UndampedMatrix_neumann2_not_symm {dt : ℝ} (hdt : dt ≠ 0) :
    bdf1UndampedMatrix dt (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.neumannLaplacian1D 2) ≠
      (bdf1UndampedMatrix dt (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.neumannLaplacian1D 2))ᵀ := by
  intro hsym
  have hentry := congrFun (congrFun hsym (0, (0 : Fin 2))) (1, (0 : Fin 2))
  simp only [Matrix.transpose_apply, bdf1UndampedMatrix_zero_one, bdf1UndampedMatrix_one_zero,
    Matrix.neg_apply, Matrix.neumannLaplacian1D_apply] at hentry
  norm_num at hentry; exact hdt (by linarith)

/-- Unconditional invertibility of damped BDF1 on `Fin 2` with `-neumannLaplacian1D 2`. -/
theorem isUnit_bdf1DampedMatrix_neumann2 {dt α : ℝ} (hαdt : 0 ≤ α * dt) :
    IsUnit (bdf1DampedMatrix dt α (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.neumannLaplacian1D 2)) := by
  refine isUnit_bdf1DampedMatrix_const hαdt ![0, 0, 1] ?_
  simpa using Matrix.posSemidef_neumannLaplacian1D 2

/-- **Exact complex eigenvalues on `Fin 2` with `-neumannLaplacian1D 2`**: `1 ± i * (2 * dt)`. -/
theorem hasEigenvalue_bdf1UndampedMatrix_neumann2 (dt : ℝ) :
    Module.End.HasEigenvalue
        (Matrix.toLin'
          ((bdf1UndampedMatrix dt (fun _ : Fin 2 ↦ ![0, 0, 1])
            (-Matrix.neumannLaplacian1D 2)).map Complex.ofReal))
        (1 + Complex.I * ((2 * dt : ℝ) : ℂ)) ∧
      Module.End.HasEigenvalue
        (Matrix.toLin'
          ((bdf1UndampedMatrix dt (fun _ : Fin 2 ↦ ![0, 0, 1])
            (-Matrix.neumannLaplacian1D 2)).map Complex.ofReal))
        (1 - Complex.I * ((2 * dt : ℝ) : ℂ)) := by
  have hw : (-Matrix.neumannLaplacian1D 2) *ᵥ (![1, -1] : Fin 2 → ℝ) =
      (-2 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
    rw [neg_mulVec, (Matrix.neumannLaplacian1D_two_mulVec_alt).1, neg_smul]
  have hw0 : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have he1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have horth : dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![1, 0, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hm := hasEigenvalue_bdf1DampedMatrix_const_minus dt 0 dotProduct_self_e3 he1 horth hw hw0
  have hp := hasEigenvalue_bdf1DampedMatrix_const_plus dt 0 dotProduct_self_e3 he1 horth hw hw0
  rw [bdf1DampedMatrix_zero_damping] at hm hp
  exact ⟨by convert hm using 1; push_cast; ring, by convert hp using 1; push_cast; ring⟩

/-- A spatially varying unit-sphere magnetization on `Fin 2`: `m 0 = (0, 0, 1)` and
`m 1 = (1, 0, 0)`. -/
@[expose, nolint defsWithUnderscore]
def nonconstUnitMag2 : Fin 2 → Fin 3 → ℝ := ![![0, 0, 1], ![1, 0, 0]]
theorem nonconstUnitMag2_def : nonconstUnitMag2 = ![![0, 0, 1], ![1, 0, 0]] := rfl
@[simp, grind =] theorem nonconstUnitMag2_zero : nonconstUnitMag2 0 = ![0, 0, 1] := rfl
@[simp, grind =] theorem nonconstUnitMag2_one : nonconstUnitMag2 1 = ![1, 0, 0] := rfl

theorem dotProduct_self_nonconstUnitMag2 (i : Fin 2) :
    dotProduct (nonconstUnitMag2 i) (nonconstUnitMag2 i) = 1 := by
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]

/-- **Spatially varying commutator obstruction**: for `nonconstUnitMag2` on `Fin 2` with
`-neumannLaplacian1D 2` and any `dt ≠ 0`, `A + Aᵀ ≠ 2 I`. -/
theorem bdf1UndampedMatrix_nonconst_neumann2_add_transpose_ne {dt : ℝ} (hdt : dt ≠ 0) :
    bdf1UndampedMatrix dt nonconstUnitMag2 (-Matrix.neumannLaplacian1D 2) +
        (bdf1UndampedMatrix dt nonconstUnitMag2 (-Matrix.neumannLaplacian1D 2))ᵀ ≠
      (2 : ℝ) • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) := by
  intro heq
  have hsymL : (-Matrix.neumannLaplacian1D 2).IsSymm := (Matrix.isSymm_neumannLaplacian1D 2).neg
  have hentry := congrFun (congrFun heq (0, (0 : Fin 2))) (1, (1 : Fin 2))
  rw [bdf1UndampedMatrix_add_transpose_apply dt nonconstUnitMag2 hsymL 0 1 0 1] at hentry
  simp only [TauCeti.crossProductMatrix_apply, nonconstUnitMag2_zero, nonconstUnitMag2_one,
    Matrix.neg_apply, Matrix.neumannLaplacian1D_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hentry
  norm_num at hentry; exact hdt (by linarith)

/-- **Sharpness witness for non-constant accretivity**: for spatially varying `nonconstUnitMag2`
on `Fin 2` with `-neumannLaplacian1D 2` and any `dt > 2`, accretivity fails
(`v ⬝ᵥ (A *ᵥ v) = 2 - dt < 0`), demonstrating that the commutator/step-size bound in
`le_dotProduct_bdf1UndampedMatrix_mulVec_of_commutator_bound` is sharp (while `A` remains
unconditionally invertible by `isUnit_bdf1UndampedMatrix`). -/
theorem bdf1UndampedMatrix_nonconst_not_accretive {dt : ℝ} (hdt : 2 < dt) :
    ∃ v : Fin 3 × Fin 2 → ℝ,
      dotProduct v
        (bdf1UndampedMatrix dt nonconstUnitMag2 (-Matrix.neumannLaplacian1D 2) *ᵥ v) < 0 := by
  let v : Fin 3 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) ∨ p = (1, 1) then 1 else 0
  refine ⟨v, ?_⟩
  have hval : dotProduct v
      (bdf1UndampedMatrix dt nonconstUnitMag2 (-Matrix.neumannLaplacian1D 2) *ᵥ v) = 2 - dt := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      v, bdf1UndampedMatrix_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, discreteCrossMatrix_mul_blockLaplacian_apply,
      TauCeti.crossProductMatrix_apply, nonconstUnitMag2_zero, nonconstUnitMag2_one,
      Matrix.neg_apply, Matrix.neumannLaplacian1D_apply]
    norm_num; ring
  linarith

/-- **Non-real complex eigenvalue for spatially varying unit magnetization**:
`1 + i * (dt * √2)` is an exact complex eigenvalue of
`bdf1UndampedMatrix dt nonconstUnitMag2 (-neumannLaplacian1D 2)`. -/
theorem hasEigenvalue_bdf1UndampedMatrix_nonconst_neumann2 (dt : ℝ) :
    Module.End.HasEigenvalue
      (Matrix.toLin'
        ((bdf1UndampedMatrix dt nonconstUnitMag2
          (-Matrix.neumannLaplacian1D 2)).map Complex.ofReal))
      (1 + Complex.I * ((dt * Real.sqrt 2 : ℝ) : ℂ)) := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let μ : ℂ := Complex.I * s
  let z : Fin 3 × Fin 2 → ℂ := fun p ↦
    match p with
    | (0, 0) => -μ | (1, 0) => 1 | (2, 0) => 0 | (0, 1) => 0 | (1, 1) => -1 | (2, 1) => -μ
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hμ2 : μ * μ = -2 := by
    dsimp [μ, s]
    calc (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))
        = (Complex.I * Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) := by ring
      _ = -2 := by rw [Complex.I_mul_I, hsq]; norm_num
  have hz0 : z ≠ 0 := fun h ↦ by have := congrFun h (1, (0 : Fin 2)); simp [z] at this
  refine hasEigenvalue_of_mulVec_eq _ _ z hz0 ?_
  ext ⟨c, i⟩; fin_cases c <;> fin_cases i
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, z]
    linear_combination (dt : ℂ) * hμ2
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, z]
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, z, μ, s]
    ring
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, z, μ, s]
    ring
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, z]
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, z]
    linear_combination (dt : ℂ) * hμ2

/-- **Non-symmetry witness** on `Fin 2` with the discrete Dirichlet Laplacian. -/
theorem bdf1UndampedMatrix_dirichlet2_not_symm {dt h : ℝ} (hdt : dt ≠ 0) (hh : h ≠ 0) :
    bdf1UndampedMatrix dt (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.dirichletLaplacian1D 2 h) ≠
      (bdf1UndampedMatrix dt (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.dirichletLaplacian1D 2 h))ᵀ := by
  intro hsym
  have hentry := congrFun (congrFun hsym (0, (0 : Fin 2))) (1, (0 : Fin 2))
  simp only [Matrix.transpose_apply, bdf1UndampedMatrix_zero_one, bdf1UndampedMatrix_one_zero,
    Matrix.neg_apply, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply] at hentry
  norm_num at hentry
  have hzero : dt * (h ^ 2)⁻¹ * 2 = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h1 | h2
  · rcases mul_eq_zero.mp h1 with hdt0 | hinv0
    · exact hdt hdt0
    · exact hh (sq_eq_zero_iff.mp (inv_eq_zero.mp hinv0))
  · norm_num at h2

/-- Unconditional invertibility of damped BDF1 on `Fin 2` with `-dirichletLaplacian1D 2 h`. -/
theorem isUnit_bdf1DampedMatrix_dirichlet2 {dt α h : ℝ} (hαdt : 0 ≤ α * dt) (hh : h ≠ 0) :
    IsUnit (bdf1DampedMatrix dt α (fun _ : Fin 2 ↦ ![0, 0, 1])
      (-Matrix.dirichletLaplacian1D 2 h)) :=
  isUnit_bdf1DampedMatrix_const hαdt ![0, 0, 1]
    (by simpa using (Matrix.posDef_dirichletLaplacian1D 2 hh).posSemidef)

/-- **Exact complex eigenvalues on `Fin 2` with `-dirichletLaplacian1D 2 1`**:
`1 ± i * dt` and `1 ± i * (3 * dt)`. -/
theorem hasEigenvalue_bdf1UndampedMatrix_dirichlet2 (dt : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((bdf1UndampedMatrix dt
        (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.dirichletLaplacian1D 2 1)).map Complex.ofReal))
        (1 + Complex.I * (dt : ℂ)) ∧
      Module.End.HasEigenvalue (Matrix.toLin' ((bdf1UndampedMatrix dt
        (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.dirichletLaplacian1D 2 1)).map Complex.ofReal))
        (1 - Complex.I * (dt : ℂ)) ∧
      Module.End.HasEigenvalue (Matrix.toLin' ((bdf1UndampedMatrix dt
        (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.dirichletLaplacian1D 2 1)).map Complex.ofReal))
        (1 + Complex.I * ((3 * dt : ℝ) : ℂ)) ∧
      Module.End.HasEigenvalue (Matrix.toLin' ((bdf1UndampedMatrix dt
        (fun _ : Fin 2 ↦ ![0, 0, 1]) (-Matrix.dirichletLaplacian1D 2 1)).map Complex.ofReal))
        (1 - Complex.I * ((3 * dt : ℝ) : ℂ)) := by
  have hw1 : (-Matrix.dirichletLaplacian1D 2 1) *ᵥ (![1, 1] : Fin 2 → ℝ) =
      (-1 : ℝ) • (![1, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hw2 : (-Matrix.dirichletLaplacian1D 2 1) *ᵥ (![1, -1] : Fin 2 → ℝ) =
      (-3 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have horth : dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![1, 0, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have he1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hw10 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hw20 : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hc1m := hasEigenvalue_bdf1DampedMatrix_const_minus dt 0 dotProduct_self_e3 he1 horth hw1 hw10
  have hc1p := hasEigenvalue_bdf1DampedMatrix_const_plus dt 0 dotProduct_self_e3 he1 horth hw1 hw10
  have hc2m := hasEigenvalue_bdf1DampedMatrix_const_minus dt 0 dotProduct_self_e3 he1 horth hw2 hw20
  have hc2p := hasEigenvalue_bdf1DampedMatrix_const_plus dt 0 dotProduct_self_e3 he1 horth hw2 hw20
  rw [bdf1DampedMatrix_zero_damping] at hc1m hc1p hc2m hc2p
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hc1m using 2; push_cast; ring
  · convert hc1p using 2; push_cast; ring
  · convert hc2m using 2; push_cast; ring
  · convert hc2p using 2; push_cast; ring

end ConcreteWitnesses
end Papers.arxiv_2608_09102
