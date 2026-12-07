module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan D. Djordjevic, Nebojsa C. Dincic,
   Mihailo Djuric, "Commutator-based Solutions to $AXA = XAX$ when $A^n = tA^2$",
   arXiv:2607.09720, https://arxiv.org/abs/2607.09720. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09720.CommutatorReduction

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Consistency of the Coupled Linear System and Special Commutator Cases

This module formalizes Section 2.2 (consistency and general solution parameterization of the
coupled linear off-diagonal equations via Kronecker vectorization and inner inverses) and
Section 5 (special cases of the commutator matrix $Y$: block-diagonal $Y$, commuting solutions
and singularity of nontrivial invertible-core solutions, one-sided off-diagonal vanishing
$Y_2 = 0$ or $Y_3 = 0$, and anti-diagonal $Y$) of Djordjević, Dinčić, and Djurić,
`arXiv:2607.09720`.

## Main declarations

* `Papers.arxiv_2607_09720.coupledMatrix`, `Papers.arxiv_2607_09720.coupledRhs`,
  `Papers.arxiv_2607_09720.coupledVec`: the $2 \times 2$ block Kronecker system matrix
  $\mathcal{A}$, right-hand side vector $\mathbf{b}$, and stacked vectorization $\mathbf{x}$
  of $(X_1, X_4)$.
* `Papers.arxiv_2607_09720.coupledMatrix_mulVec_coupledVec_eq_coupledRhs_iff`,
  `Papers.arxiv_2607_09720.coupled_consistent_iff_isInnerInverse`,
  `Papers.arxiv_2607_09720.coupled_consistent_iff_exists_isInnerInverse`,
  `Papers.arxiv_2607_09720.coupled_consistent_iff_pinv`,
  `Papers.arxiv_2607_09720.coupled_solutions_iff_exists`,
  `Papers.arxiv_2607_09720.coupled_solutions_iff_exists_pinv`: vectorization equivalence,
  inner-inverse and Moore–Penrose consistency criteria, and general $(Z_1, Z_4)$ solution
  parameterization.
* `Papers.arxiv_2607_09720.blockDiag_Y_iff_blockDiag_X`,
  `Papers.arxiv_2607_09720.mem_commutatorSolSet_blockDiag_Y_iff`: decoupled block-diagonal
  reduction when $Y_2 = 0$ and $Y_3 = 0$.
* `Papers.arxiv_2607_09720.commute_mem_ybmeSolSet_iff`,
  `Papers.arxiv_2607_09720.singular`: quadratic reduction $A_2 X_4 = X_4^2$ and singularity of
  nontrivial commuting solutions for invertible $A_2$.
* `Papers.arxiv_2607_09720.mem_commutatorSolSet_Y3_zero_iff`,
  `Papers.arxiv_2607_09720.mem_commutatorSolSet_Y2_zero_iff`: partially decoupled systems when
  $Y_3 = 0$ or $Y_2 = 0$.
* `Papers.arxiv_2607_09720.quad_final`, `Papers.arxiv_2607_09720.quad_final_consistent`,
  `Papers.arxiv_2607_09720.quad_final_of_sqc`: necessary conditions on $(Y_2, Y_3)$ and
  algebraic equations for $(X_1, X_4)$ when $Y$ is anti-diagonal in the core–nilpotent
  decomposition.

## Source correspondence

* `Djordjevic_Dincic_Djuric-Manuscript.tex`:
  - Section 2.2, Theorem 2.3 and Eq. (29) (L374–430):
    `coupledMatrix`, `coupledRhs`, `coupledVec`, `existsUnique_coupledVec`,
    `coupledMatrix_mulVec_coupledVec_eq_coupledRhs_iff`,
    `coupled_consistent_iff_isInnerInverse`,
    `coupled_consistent_iff_exists_isInnerInverse`, `coupled_consistent_iff_pinv`,
    `coupled_solutions_iff_exists`, `coupled_solutions_iff_exists_pinv`.
  - Section 5.1, Eq. (75) and Eq. (76) (L1238–1250):
    `blockDiag_Y_iff_blockDiag_X`, `mem_commutatorSolSet_blockDiag_Y_iff`.
  - Section 5.2, Theorem 5.1 (L1252–1265):
    `commute_mem_ybmeSolSet_iff`, `singular`.
  - Section 5.3, Eq. (77) and Eq. (78) (L1270–1291):
    `mem_commutatorSolSet_Y3_zero_iff`, `mem_commutatorSolSet_Y2_zero_iff`.
  - Section 5.4, Theorem 5.2 and Eq. (79)–Eq. (88) (L1292–1349):
    `quad_final`, `quad_final_consistent`, `quad_final_of_sqc`.
-/

public section

namespace Papers.arxiv_2607_09720

open Matrix
open scoped Kronecker

section CoupledLinearSystem

/-- Block Kronecker coefficient matrix for the coupled linear off-diagonal equations in `X₁` and
`X₄`. -/
@[expose]
noncomputable def coupledMatrix {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) :
    Matrix ((n₂ × n₁) ⊕ (n₁ × n₂)) ((n₁ × n₁) ⊕ (n₂ × n₂)) R :=
  fromBlocks
    ((A₁ * hatY₂ A₁ A₂ Y₂)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R))
    ((1 : Matrix n₂ n₂ R) ⊗ₖ (hatY₂ A₁ A₂ Y₂ * A₂))
    ((1 : Matrix n₁ n₁ R) ⊗ₖ (hatY₃ A₁ A₂ Y₃ * A₁))
    ((A₂ * hatY₃ A₁ A₂ Y₃)ᵀ ⊗ₖ (1 : Matrix n₂ n₂ R))

/-- Definitional characterization of `coupledMatrix`. -/
theorem coupledMatrix_def {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing R] :
    (coupledMatrix : Matrix n₁ n₁ R → Matrix n₂ n₂ R → Matrix n₁ n₂ R → Matrix n₂ n₁ R →
        Matrix ((n₂ × n₁) ⊕ (n₁ × n₂)) ((n₁ × n₁) ⊕ (n₂ × n₂)) R) =
      fun A₁ A₂ Y₂ Y₃ ↦
        fromBlocks
          ((A₁ * hatY₂ A₁ A₂ Y₂)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R))
          ((1 : Matrix n₂ n₂ R) ⊗ₖ (hatY₂ A₁ A₂ Y₂ * A₂))
          ((1 : Matrix n₁ n₁ R) ⊗ₖ (hatY₃ A₁ A₂ Y₃ * A₁))
          ((A₂ * hatY₃ A₁ A₂ Y₃)ᵀ ⊗ₖ (1 : Matrix n₂ n₂ R)) :=
  rfl

/-- Explicit block-matrix formula for `coupledMatrix A₁ A₂ Y₂ Y₃`. -/
theorem coupledMatrix_eq {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) :
    coupledMatrix A₁ A₂ Y₂ Y₃ =
      fromBlocks
        ((A₁ * hatY₂ A₁ A₂ Y₂)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R))
        ((1 : Matrix n₂ n₂ R) ⊗ₖ (hatY₂ A₁ A₂ Y₂ * A₂))
        ((1 : Matrix n₁ n₁ R) ⊗ₖ (hatY₃ A₁ A₂ Y₃ * A₁))
        ((A₂ * hatY₃ A₁ A₂ Y₃)ᵀ ⊗ₖ (1 : Matrix n₂ n₂ R)) :=
  rfl

@[simp, grind =]
theorem coupledMatrix_apply_inl_inl {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) (i : n₂ × n₁) (j : n₁ × n₁) :
    coupledMatrix A₁ A₂ Y₂ Y₃ (Sum.inl i) (Sum.inl j) =
      ((A₁ * hatY₂ A₁ A₂ Y₂)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) i j := rfl

@[simp, grind =]
theorem coupledMatrix_apply_inl_inr {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) (i : n₂ × n₁) (j : n₂ × n₂) :
    coupledMatrix A₁ A₂ Y₂ Y₃ (Sum.inl i) (Sum.inr j) =
      ((1 : Matrix n₂ n₂ R) ⊗ₖ (hatY₂ A₁ A₂ Y₂ * A₂)) i j := rfl

@[simp, grind =]
theorem coupledMatrix_apply_inr_inl {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) (i : n₁ × n₂) (j : n₁ × n₁) :
    coupledMatrix A₁ A₂ Y₂ Y₃ (Sum.inr i) (Sum.inl j) =
      ((1 : Matrix n₁ n₁ R) ⊗ₖ (hatY₃ A₁ A₂ Y₃ * A₁)) i j := rfl

@[simp, grind =]
theorem coupledMatrix_apply_inr_inr {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) (i : n₁ × n₂) (j : n₂ × n₂) :
    coupledMatrix A₁ A₂ Y₂ Y₃ (Sum.inr i) (Sum.inr j) =
      ((A₂ * hatY₃ A₁ A₂ Y₃)ᵀ ⊗ₖ (1 : Matrix n₂ n₂ R)) i j := rfl

/-- Stacked right-hand side vector for the coupled linear system in `(X₁, X₄)`. -/
@[expose]
noncomputable def coupledRhs {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] [CommRing R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) : (n₂ × n₁) ⊕ (n₁ × n₂) → R :=
  Sum.elim (A₁ * hatY₂ A₁ A₂ Y₂ * A₂).vec (A₂ * hatY₃ A₁ A₂ Y₃ * A₁).vec

/-- Definitional characterization of `coupledRhs`. -/
theorem coupledRhs_def {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [CommRing R] :
    (coupledRhs : Matrix n₁ n₁ R → Matrix n₂ n₂ R → Matrix n₁ n₂ R → Matrix n₂ n₁ R →
        ((n₂ × n₁) ⊕ (n₁ × n₂) → R)) =
      fun A₁ A₂ Y₂ Y₃ ↦
        Sum.elim (A₁ * hatY₂ A₁ A₂ Y₂ * A₂).vec (A₂ * hatY₃ A₁ A₂ Y₃ * A₁).vec := rfl

/-- Explicit `Sum.elim` formula for `coupledRhs A₁ A₂ Y₂ Y₃`. -/
theorem coupledRhs_eq {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [CommRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) :
    coupledRhs A₁ A₂ Y₂ Y₃ =
      Sum.elim (A₁ * hatY₂ A₁ A₂ Y₂ * A₂).vec (A₂ * hatY₃ A₁ A₂ Y₃ * A₁).vec := rfl

@[simp, grind =]
theorem coupledRhs_apply_inl {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] [CommRing R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) (i : n₂ × n₁) :
    coupledRhs A₁ A₂ Y₂ Y₃ (Sum.inl i) = (A₁ * hatY₂ A₁ A₂ Y₂ * A₂).vec i := rfl

@[simp, grind =]
theorem coupledRhs_apply_inr {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] [CommRing R] (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) (i : n₁ × n₂) :
    coupledRhs A₁ A₂ Y₂ Y₃ (Sum.inr i) = (A₂ * hatY₃ A₁ A₂ Y₃ * A₁).vec i := rfl

/-- Stacked column-vectorization of a pair of square matrices `(X₁, X₄)`. -/
@[expose]
def coupledVec {n₁ n₂ R : Type*} (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R) :
    (n₁ × n₁) ⊕ (n₂ × n₂) → R :=
  Sum.elim X₁.vec X₄.vec

/-- Definitional characterization of `coupledVec`. -/
theorem coupledVec_def {n₁ n₂ R : Type*} :
    (coupledVec : Matrix n₁ n₁ R → Matrix n₂ n₂ R → ((n₁ × n₁) ⊕ (n₂ × n₂) → R)) =
      fun X₁ X₄ ↦ Sum.elim X₁.vec X₄.vec := rfl

/-- Explicit `Sum.elim` formula for `coupledVec X₁ X₄`. -/
theorem coupledVec_eq {n₁ n₂ R : Type*} (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R) :
    coupledVec X₁ X₄ = Sum.elim X₁.vec X₄.vec := rfl

@[simp, grind =]
theorem coupledVec_apply_inl {n₁ n₂ R : Type*} (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R)
    (i : n₁ × n₁) : coupledVec X₁ X₄ (Sum.inl i) = X₁.vec i := rfl

@[simp, grind =]
theorem coupledVec_apply_inr {n₁ n₂ R : Type*} (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R)
    (i : n₂ × n₂) : coupledVec X₁ X₄ (Sum.inr i) = X₄.vec i := rfl

@[simp, grind =]
theorem coupledVec_inj {n₁ n₂ R : Type*} {X₁ X₁' : Matrix n₁ n₁ R} {X₄ X₄' : Matrix n₂ n₂ R} :
    coupledVec X₁ X₄ = coupledVec X₁' X₄' ↔ X₁ = X₁' ∧ X₄ = X₄' := by
  refine ⟨fun h ↦ ⟨Matrix.vec_inj.mp (funext fun i ↦ congr_fun h (Sum.inl i)),
    Matrix.vec_inj.mp (funext fun i ↦ congr_fun h (Sum.inr i))⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- Every vector in `(n₁ × n₁) ⊕ (n₂ × n₂) → R` arises uniquely as `coupledVec Z₁ Z₄` for a
unique matrix pair `(Z₁, Z₄)`. -/
theorem existsUnique_coupledVec {n₁ n₂ R : Type*} (z : (n₁ × n₁) ⊕ (n₂ × n₂) → R) :
    ∃! p : Matrix n₁ n₁ R × Matrix n₂ n₂ R, coupledVec p.1 p.2 = z := by
  let p : Matrix n₁ n₁ R × Matrix n₂ n₂ R :=
    (Matrix.of fun i j ↦ z (Sum.inl (j, i)), Matrix.of fun i j ↦ z (Sum.inr (j, i)))
  have hp : coupledVec p.1 p.2 = z := by ext (⟨j, i⟩ | ⟨j, i⟩) <;> rfl
  refine ⟨p, hp, ?_⟩
  rintro ⟨Z₁, Z₄⟩ hz
  rcases coupledVec_inj.mp (hz.trans hp.symm) with ⟨rfl, rfl⟩
  rfl

/-- Action of `coupledMatrix A₁ A₂ Y₂ Y₃` on `coupledVec X₁ X₄` expressed via stacked matrix
vectorizations. -/
theorem coupledMatrix_mulVec_coupledVec
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R)
    (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R) :
    coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ coupledVec X₁ X₄ =
      Sum.elim
        (X₁ * (A₁ * hatY₂ A₁ A₂ Y₂) + (hatY₂ A₁ A₂ Y₂ * A₂) * X₄).vec
        ((hatY₃ A₁ A₂ Y₃ * A₁) * X₁ + X₄ * (A₂ * hatY₃ A₁ A₂ Y₃)).vec := by
  rw [coupledMatrix_eq, coupledVec_eq, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h11 : ((A₁ * hatY₂ A₁ A₂ Y₂)ᵀ ⊗ₖ (1 : Matrix n₁ n₁ R)) *ᵥ X₁.vec =
      (X₁ * (A₁ * hatY₂ A₁ A₂ Y₂)).vec := by rw [← vec_mul_mul, Matrix.one_mul]
  have h12 : ((1 : Matrix n₂ n₂ R) ⊗ₖ (hatY₂ A₁ A₂ Y₂ * A₂)) *ᵥ X₄.vec =
      ((hatY₂ A₁ A₂ Y₂ * A₂) * X₄).vec := by
    rw [← Matrix.transpose_one (n := n₂) (α := R), ← vec_mul_mul, Matrix.mul_one]
  have h21 : ((1 : Matrix n₁ n₁ R) ⊗ₖ (hatY₃ A₁ A₂ Y₃ * A₁)) *ᵥ X₁.vec =
      ((hatY₃ A₁ A₂ Y₃ * A₁) * X₁).vec := by
    rw [← Matrix.transpose_one (n := n₁) (α := R), ← vec_mul_mul, Matrix.mul_one]
  have h22 : ((A₂ * hatY₃ A₁ A₂ Y₃)ᵀ ⊗ₖ (1 : Matrix n₂ n₂ R)) *ᵥ X₄.vec =
      (X₄ * (A₂ * hatY₃ A₁ A₂ Y₃)).vec := by rw [← vec_mul_mul, Matrix.one_mul]
  rw [h11, h12, h21, h22, ← Matrix.vec_add, ← Matrix.vec_add]

/-- Vectorization reformulation of the coupled linear equations for `(X₁, X₄)`:
`coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ coupledVec X₁ X₄ = coupledRhs A₁ A₂ Y₂ Y₃` holds if and only if
`(X₁, X₄)` satisfies both off-diagonal coupling equations. -/
theorem coupledMatrix_mulVec_coupledVec_eq_coupledRhs_iff
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R)
    (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R) :
    coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ coupledVec X₁ X₄ = coupledRhs A₁ A₂ Y₂ Y₃ ↔
      (X₁ * (A₁ * hatY₂ A₁ A₂ Y₂) + (hatY₂ A₁ A₂ Y₂ * A₂) * X₄ =
          A₁ * hatY₂ A₁ A₂ Y₂ * A₂ ∧
        (hatY₃ A₁ A₂ Y₃ * A₁) * X₁ + X₄ * (A₂ * hatY₃ A₁ A₂ Y₃) =
          A₂ * hatY₃ A₁ A₂ Y₃ * A₁) := by
  rw [coupledMatrix_mulVec_coupledVec, coupledRhs_eq]
  constructor
  · intro h
    have h₁ := funext fun i ↦ congr_fun h (Sum.inl i)
    have h₂ := funext fun i ↦ congr_fun h (Sum.inr i)
    exact ⟨Matrix.vec_inj.mp h₁, Matrix.vec_inj.mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

/-- Given an inner inverse `G` of `coupledMatrix A₁ A₂ Y₂ Y₃`, the coupled linear system in
`(X₁, X₄)` is consistent if and only if
`coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ (G *ᵥ coupledRhs A₁ A₂ Y₂ Y₃) = coupledRhs A₁ A₂ Y₂ Y₃`. -/
theorem coupled_consistent_iff_isInnerInverse
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {Y₂ : Matrix n₁ n₂ R} {Y₃ : Matrix n₂ n₁ R}
    {G : Matrix ((n₁ × n₁) ⊕ (n₂ × n₂)) ((n₂ × n₁) ⊕ (n₁ × n₂)) R}
    (hG : IsInnerInverse (coupledMatrix A₁ A₂ Y₂ Y₃) G) :
    (∃ (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R),
        X₁ * (A₁ * hatY₂ A₁ A₂ Y₂) + (hatY₂ A₁ A₂ Y₂ * A₂) * X₄ =
          A₁ * hatY₂ A₁ A₂ Y₂ * A₂ ∧
        (hatY₃ A₁ A₂ Y₃ * A₁) * X₁ + X₄ * (A₂ * hatY₃ A₁ A₂ Y₃) =
          A₂ * hatY₃ A₁ A₂ Y₃ * A₁) ↔
      coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ (G *ᵥ coupledRhs A₁ A₂ Y₂ Y₃) = coupledRhs A₁ A₂ Y₂ Y₃ := by
  rw [← hG.exists_mulVec_eq_iff]
  constructor
  · rintro ⟨X₁, X₄, h⟩
    exact ⟨coupledVec X₁ X₄, (coupledMatrix_mulVec_coupledVec_eq_coupledRhs_iff
      A₁ A₂ Y₂ Y₃ X₁ X₄).mpr h⟩
  · rintro ⟨x, hx⟩
    obtain ⟨⟨X₁, X₄⟩, hvec, -⟩ := existsUnique_coupledVec x
    rw [← hvec] at hx
    exact ⟨X₁, X₄, (coupledMatrix_mulVec_coupledVec_eq_coupledRhs_iff
      A₁ A₂ Y₂ Y₃ X₁ X₄).mp hx⟩

/-- Over a star-ordered field, the coupled linear system in `(X₁, X₄)` is consistent if and only
if there exists an inner inverse `G` of `coupledMatrix A₁ A₂ Y₂ Y₃` satisfying
`coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ (G *ᵥ coupledRhs A₁ A₂ Y₂ Y₃) = coupledRhs A₁ A₂ Y₂ Y₃`. -/
theorem coupled_consistent_iff_exists_isInnerInverse
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) :
    (∃ (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R),
        X₁ * (A₁ * hatY₂ A₁ A₂ Y₂) + (hatY₂ A₁ A₂ Y₂ * A₂) * X₄ =
          A₁ * hatY₂ A₁ A₂ Y₂ * A₂ ∧
        (hatY₃ A₁ A₂ Y₃ * A₁) * X₁ + X₄ * (A₂ * hatY₃ A₁ A₂ Y₃) =
          A₂ * hatY₃ A₁ A₂ Y₃ * A₁) ↔
      ∃ G : Matrix ((n₁ × n₁) ⊕ (n₂ × n₂)) ((n₂ × n₁) ⊕ (n₁ × n₂)) R,
        IsInnerInverse (coupledMatrix A₁ A₂ Y₂ Y₃) G ∧
          coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ (G *ᵥ coupledRhs A₁ A₂ Y₂ Y₃) =
            coupledRhs A₁ A₂ Y₂ Y₃ := by
  constructor
  · intro h
    have hpinv : IsInnerInverse (coupledMatrix A₁ A₂ Y₂ Y₃) (coupledMatrix A₁ A₂ Y₂ Y₃).pinv :=
      (isReflexiveInverse_pinv _).isInnerInverse
    exact ⟨(coupledMatrix A₁ A₂ Y₂ Y₃).pinv, hpinv,
      (coupled_consistent_iff_isInnerInverse hpinv).mp h⟩
  · rintro ⟨G, hG, hcons⟩
    exact (coupled_consistent_iff_isInnerInverse hG).mpr hcons

/-- Moore–Penrose consistency criterion for the coupled linear system over a star-ordered field:
the coupled off-diagonal equations are consistent if and only if
`M *ᵥ (M.pinv *ᵥ b) = b` for `M = coupledMatrix A₁ A₂ Y₂ Y₃` and `b = coupledRhs A₁ A₂ Y₂ Y₃`. -/
theorem coupled_consistent_iff_pinv
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (Y₂ : Matrix n₁ n₂ R) (Y₃ : Matrix n₂ n₁ R) :
    (∃ (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R),
        X₁ * (A₁ * hatY₂ A₁ A₂ Y₂) + (hatY₂ A₁ A₂ Y₂ * A₂) * X₄ =
          A₁ * hatY₂ A₁ A₂ Y₂ * A₂ ∧
        (hatY₃ A₁ A₂ Y₃ * A₁) * X₁ + X₄ * (A₂ * hatY₃ A₁ A₂ Y₃) =
          A₂ * hatY₃ A₁ A₂ Y₃ * A₁) ↔
      coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ
          ((coupledMatrix A₁ A₂ Y₂ Y₃).pinv *ᵥ coupledRhs A₁ A₂ Y₂ Y₃) =
        coupledRhs A₁ A₂ Y₂ Y₃ :=
  coupled_consistent_iff_isInnerInverse (isReflexiveInverse_pinv _).isInnerInverse

/-- General solution parameterization of the consistent coupled linear system in terms of
arbitrary matrices `Z₁ : Matrix n₁ n₁ R` and `Z₄ : Matrix n₂ n₂ R` and an inner inverse `G` of
`coupledMatrix A₁ A₂ Y₂ Y₃`. -/
theorem coupled_solutions_iff_exists
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {Y₂ : Matrix n₁ n₂ R} {Y₃ : Matrix n₂ n₁ R}
    {G : Matrix ((n₁ × n₁) ⊕ (n₂ × n₂)) ((n₂ × n₁) ⊕ (n₁ × n₂)) R}
    (hG : IsInnerInverse (coupledMatrix A₁ A₂ Y₂ Y₃) G)
    (hcons : coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ (G *ᵥ coupledRhs A₁ A₂ Y₂ Y₃) =
      coupledRhs A₁ A₂ Y₂ Y₃)
    (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R) :
    (X₁ * (A₁ * hatY₂ A₁ A₂ Y₂) + (hatY₂ A₁ A₂ Y₂ * A₂) * X₄ =
        A₁ * hatY₂ A₁ A₂ Y₂ * A₂ ∧
      (hatY₃ A₁ A₂ Y₃ * A₁) * X₁ + X₄ * (A₂ * hatY₃ A₁ A₂ Y₃) =
        A₂ * hatY₃ A₁ A₂ Y₃ * A₁) ↔
      ∃ (Z₁ : Matrix n₁ n₁ R) (Z₄ : Matrix n₂ n₂ R),
        coupledVec X₁ X₄ =
          G *ᵥ coupledRhs A₁ A₂ Y₂ Y₃ +
            (1 - G * coupledMatrix A₁ A₂ Y₂ Y₃) *ᵥ coupledVec Z₁ Z₄ := by
  rw [← coupledMatrix_mulVec_coupledVec_eq_coupledRhs_iff, hG.mulVec_eq_iff_exists hcons]
  have hproj : ∀ z : (n₁ × n₁) ⊕ (n₂ × n₂) → R,
      (1 - G * coupledMatrix A₁ A₂ Y₂ Y₃) *ᵥ z =
        z - G *ᵥ (coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ z) := fun z ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨Z₁, Z₄⟩, hvec, -⟩ := existsUnique_coupledVec z
    exact ⟨Z₁, Z₄, by rw [hproj, hvec, hz]⟩
  · rintro ⟨Z₁, Z₄, hz⟩
    exact ⟨coupledVec Z₁ Z₄, by rwa [hproj] at hz⟩

/-- Moore–Penrose specialization of `coupled_solutions_iff_exists` over a star-ordered field. -/
theorem coupled_solutions_iff_exists_pinv
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {Y₂ : Matrix n₁ n₂ R} {Y₃ : Matrix n₂ n₁ R}
    (hcons : coupledMatrix A₁ A₂ Y₂ Y₃ *ᵥ
        ((coupledMatrix A₁ A₂ Y₂ Y₃).pinv *ᵥ coupledRhs A₁ A₂ Y₂ Y₃) =
      coupledRhs A₁ A₂ Y₂ Y₃)
    (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R) :
    (X₁ * (A₁ * hatY₂ A₁ A₂ Y₂) + (hatY₂ A₁ A₂ Y₂ * A₂) * X₄ =
        A₁ * hatY₂ A₁ A₂ Y₂ * A₂ ∧
      (hatY₃ A₁ A₂ Y₃ * A₁) * X₁ + X₄ * (A₂ * hatY₃ A₁ A₂ Y₃) =
        A₂ * hatY₃ A₁ A₂ Y₃ * A₁) ↔
      ∃ (Z₁ : Matrix n₁ n₁ R) (Z₄ : Matrix n₂ n₂ R),
        coupledVec X₁ X₄ =
          (coupledMatrix A₁ A₂ Y₂ Y₃).pinv *ᵥ coupledRhs A₁ A₂ Y₂ Y₃ +
            (1 - (coupledMatrix A₁ A₂ Y₂ Y₃).pinv * coupledMatrix A₁ A₂ Y₂ Y₃) *ᵥ
              coupledVec Z₁ Z₄ :=
  coupled_solutions_iff_exists (isReflexiveInverse_pinv _).isInnerInverse hcons X₁ X₄

end CoupledLinearSystem

section BlockDiagonalY

/-- When `A₁ ^ 2 = 0`, `A₂` is invertible, and the commutator of `fromBlocks A₁ 0 0 A₂` with
`fromBlocks X₁ X₂ X₃ X₄` equals `fromBlocks Y₁ Y₂ Y₃ Y₄`, the commutator matrix `Y` is
block-diagonal (`Y₂ = 0 ∧ Y₃ = 0`) if and only if `X` is block-diagonal (`X₂ = 0 ∧ X₃ = 0`). -/
theorem blockDiag_Y_iff_blockDiag_X
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {X₁ Y₁ : Matrix n₁ n₁ R} {X₂ Y₂ : Matrix n₁ n₂ R}
    {X₃ Y₃ : Matrix n₂ n₁ R} {X₄ Y₄ : Matrix n₂ n₂ R}
    (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    (hY : fromBlocks A₁ 0 0 A₂ * fromBlocks X₁ X₂ X₃ X₄ -
      fromBlocks X₁ X₂ X₃ X₄ * fromBlocks A₁ 0 0 A₂ = fromBlocks Y₁ Y₂ Y₃ Y₄) :
    (Y₂ = 0 ∧ Y₃ = 0) ↔ (X₂ = 0 ∧ X₃ = 0) := by
  rcases commutator_fromBlocks_eq_iff.mp hY with ⟨_, hY₂, hY₃, _⟩
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨(eq_hatY₂_of_sylvester hA₁ hA₂ hY₂).trans (hatY₂_zero A₁ A₂),
      (eq_hatY₃_of_sylvester hA₂ hA₁ hY₃).trans (hatY₃_zero A₁ A₂)⟩
  · rintro ⟨rfl, rfl⟩
    rw [Matrix.mul_zero, Matrix.zero_mul, sub_self] at hY₂ hY₃
    exact ⟨hY₂.symm, hY₃.symm⟩

/-- Decoupled characterization of `commutatorSolSet` for block-diagonal `Y = fromBlocks Y₁ 0 0 Y₄`
when `A₁ ^ 2 = 0` and `A₂` is invertible: the off-diagonal blocks `X₂` and `X₃` vanish and `X₁`,
`X₄` independently belong to `commutatorSolSet A₁ Y₁` and `commutatorSolSet A₂ Y₄`. -/
theorem mem_commutatorSolSet_blockDiag_Y_iff
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    (X₁ Y₁ : Matrix n₁ n₁ R) (X₂ : Matrix n₁ n₂ R)
    (X₃ : Matrix n₂ n₁ R) (X₄ Y₄ : Matrix n₂ n₂ R) :
    fromBlocks X₁ X₂ X₃ X₄ ∈
        commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks Y₁ 0 0 Y₄) ↔
      X₂ = 0 ∧ X₃ = 0 ∧ X₁ ∈ commutatorSolSet A₁ Y₁ ∧ X₄ ∈ commutatorSolSet A₂ Y₄ := by
  rw [mem_commutatorSolSet_fromBlocks_iff hA₁ hA₂ X₁ Y₁ X₂ 0 X₃ 0 X₄ Y₄]
  simp only [hatY₂_zero, hatY₃_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    mem_commutatorSolSet_iff, true_and]
  tauto

end BlockDiagonalY

section CommutingSolutions

/-- If `A₂` is invertible and commutes with `X₄`, then `X₄` solves the homogeneous Yang–Baxter
matrix equation `A₂ * X₄ * A₂ = X₄ * A₂ * X₄` if and only if `A₂ * X₄ = X₄ ^ 2`. -/
theorem commute_mem_ybmeSolSet_iff
    {n₂ R : Type*} [Fintype n₂] [DecidableEq n₂] [Semiring R]
    {A₂ X₄ : Matrix n₂ n₂ R} (hA₂ : IsUnit A₂) (hcomm : A₂ * X₄ = X₄ * A₂) :
    X₄ ∈ ybmeSolSet A₂ ↔ A₂ * X₄ = X₄ ^ 2 := by
  rw [mem_ybmeSolSet_iff, sq]
  have hR : X₄ * A₂ * X₄ = (X₄ * X₄) * A₂ := by
    rw [Matrix.mul_assoc X₄ A₂ X₄, hcomm, ← Matrix.mul_assoc]
  rw [hR]
  exact ⟨hA₂.mul_right_cancel, fun h ↦ congrArg (· * A₂) h⟩

/-- If `A₂` is an invertible matrix, then every nontrivial commuting solution `X₄ ≠ A₂` to
`A₂ * X₄ * A₂ = X₄ * A₂ * X₄` is singular (`¬ IsUnit X₄`). -/
theorem singular
    {n₂ R : Type*} [Fintype n₂] [DecidableEq n₂] [Semiring R]
    {A₂ X₄ : Matrix n₂ n₂ R} (hA₂ : IsUnit A₂) (hcomm : A₂ * X₄ = X₄ * A₂)
    (hX₄ : X₄ ∈ ybmeSolSet A₂) (hne : X₄ ≠ A₂) :
    ¬ IsUnit X₄ := by
  intro hunit
  have hsq : A₂ * X₄ = X₄ * X₄ := by
    simpa only [sq] using (commute_mem_ybmeSolSet_iff hA₂ hcomm).mp hX₄
  exact hne (hunit.mul_right_cancel hsq).symm

end CommutingSolutions

section OneOffDiagonalZero

/-- Reduced characterization of `commutatorSolSet` when `Y₃ = 0`, `A₁ ^ 2 = 0`, and `A₂` is
invertible: `X₁` and `X₄` solve the decoupled homogeneous Yang–Baxter-like equations together with
their Sylvester commutator equations and the single remaining linear coupling equation for
`hatY₂ A₁ A₂ Y₂`. -/
theorem mem_commutatorSolSet_Y3_zero_iff
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R} (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    (X₁ Y₁ : Matrix n₁ n₁ R) (X₂ Y₂ : Matrix n₁ n₂ R)
    (X₃ : Matrix n₂ n₁ R) (X₄ Y₄ : Matrix n₂ n₂ R) :
    fromBlocks X₁ X₂ X₃ X₄ ∈
        commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks Y₁ Y₂ 0 Y₄) ↔
      X₂ = hatY₂ A₁ A₂ Y₂ ∧ X₃ = 0 ∧ A₁ * X₁ - X₁ * A₁ = Y₁ ∧ A₂ * X₄ - X₄ * A₂ = Y₄ ∧
        X₁ ∈ ybmeSolSet A₁ ∧
        X₁ * A₁ * hatY₂ A₁ A₂ Y₂ = A₁ * hatY₂ A₁ A₂ Y₂ * A₂ - hatY₂ A₁ A₂ Y₂ * A₂ * X₄ ∧
        X₄ ∈ ybmeSolSet A₂ := by
  rw [mem_commutatorSolSet_fromBlocks_iff hA₁ hA₂ X₁ Y₁ X₂ Y₂ X₃ 0 X₄ Y₄]
  simp only [hatY₃_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, mem_ybmeSolSet_iff,
    eq_sub_iff_add_eq]
  tauto

/-- Reduced characterization of `commutatorSolSet` when `Y₂ = 0`, `A₁ ^ 2 = 0`, and `A₂` is
invertible: `X₁` and `X₄` solve the decoupled homogeneous Yang–Baxter-like equations together with
their Sylvester commutator equations and the single remaining linear coupling equation for
`hatY₃ A₁ A₂ Y₃`. -/
theorem mem_commutatorSolSet_Y2_zero_iff
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R} (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    (X₁ Y₁ : Matrix n₁ n₁ R) (X₂ : Matrix n₁ n₂ R)
    (X₃ Y₃ : Matrix n₂ n₁ R) (X₄ Y₄ : Matrix n₂ n₂ R) :
    fromBlocks X₁ X₂ X₃ X₄ ∈
        commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks Y₁ 0 Y₃ Y₄) ↔
      X₂ = 0 ∧ X₃ = hatY₃ A₁ A₂ Y₃ ∧ A₁ * X₁ - X₁ * A₁ = Y₁ ∧ A₂ * X₄ - X₄ * A₂ = Y₄ ∧
        X₁ ∈ ybmeSolSet A₁ ∧
        X₄ * A₂ * hatY₃ A₁ A₂ Y₃ = A₂ * hatY₃ A₁ A₂ Y₃ * A₁ - hatY₃ A₁ A₂ Y₃ * A₁ * X₁ ∧
        X₄ ∈ ybmeSolSet A₂ := by
  rw [mem_commutatorSolSet_fromBlocks_iff hA₁ hA₂ X₁ Y₁ X₂ 0 X₃ Y₃ X₄ Y₄]
  simp only [hatY₂_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, mem_ybmeSolSet_iff]
  have hcoupl : hatY₃ A₁ A₂ Y₃ * A₁ * X₁ + X₄ * A₂ * hatY₃ A₁ A₂ Y₃ =
      A₂ * hatY₃ A₁ A₂ Y₃ * A₁ ↔
    X₄ * A₂ * hatY₃ A₁ A₂ Y₃ = A₂ * hatY₃ A₁ A₂ Y₃ * A₁ - hatY₃ A₁ A₂ Y₃ * A₁ * X₁ := by
    rw [add_comm, eq_sub_iff_add_eq]
  rw [hcoupl]
  tauto

end OneOffDiagonalZero

section AntiDiagonalY

/-- Necessary consistency conditions on `(Y₂, Y₃)` and algebraic equations satisfied by `(X₁, X₄)`
whenever `fromBlocks X₁ X₂ X₃ X₄` belongs to `commutatorSolSet` for block-diagonal
`A = fromBlocks A₁ 0 0 A₂` (with `A₁ ^ 2 = 0` and invertible `A₂`) and anti-diagonal
`Y = fromBlocks 0 Y₂ Y₃ 0`. -/
theorem quad_final
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {X₁ : Matrix n₁ n₁ R} {X₂ Y₂ : Matrix n₁ n₂ R}
    {X₃ Y₃ : Matrix n₂ n₁ R} {X₄ : Matrix n₂ n₂ R}
    (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    (hX : fromBlocks X₁ X₂ X₃ X₄ ∈
      commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks 0 Y₂ Y₃ 0)) :
    ((Y₂ * A₂⁻¹ + A₁ * Y₂ * A₂⁻¹ ^ 2) * Y₃ * A₁ = 0 ∧
        Y₃ * A₁ * Y₂ * A₂ = A₂ * Y₃ * A₁ * Y₂) ∧
      (X₁ * A₁ = A₁ * X₁ ∧
        X₄ * A₂ = A₂ * X₄ ∧
        A₁ * Y₂ * X₄ = 0 ∧
        X₄ * Y₃ * A₁ = 0 ∧
        X₄ * (A₂ - X₄) * A₂ ^ 3 = -(Y₃ * A₁ * Y₂) ∧
        X₁ ^ 2 * A₁ = -(hatY₂ A₁ A₂ Y₂ * A₂ * hatY₃ A₁ A₂ Y₃) ∧
        Y₂ * X₄ = A₁ * Y₂ - X₁ * A₁ * Y₂ * A₂⁻¹ ∧
        X₄ * Y₃ = Y₃ * A₁ - A₂⁻¹ * Y₃ * A₁ * X₁) := by
  have hdet : IsUnit A₂.det := (Matrix.isUnit_iff_isUnit_det A₂).mp hA₂
  have hAAinv : A₂ * A₂⁻¹ = 1 := Matrix.mul_nonsing_inv A₂ hdet
  have hAinvA : A₂⁻¹ * A₂ = 1 := Matrix.nonsing_inv_mul A₂ hdet
  have hA₁A₁ : A₁ * A₁ = 0 := by simpa only [sq] using hA₁
  rcases (mem_commutatorSolSet_fromBlocks_iff hA₁ hA₂ X₁ 0 X₂ Y₂ X₃ Y₃ X₄ 0).mp hX with
    ⟨_, _, hcomm₁_sub, hcomm₄_sub, e1, e2, e3, e4⟩
  have hcomm₁ : X₁ * A₁ = A₁ * X₁ := (sub_eq_zero.mp hcomm₁_sub).symm
  have hcomm₄ : X₄ * A₂ = A₂ * X₄ := (sub_eq_zero.mp hcomm₄_sub).symm
  have hcomm₄_inv : A₂⁻¹ * X₄ = X₄ * A₂⁻¹ := by
    calc A₂⁻¹ * X₄ = A₂⁻¹ * X₄ * (A₂ * A₂⁻¹) := by rw [hAAinv, Matrix.mul_one]
      _ = A₂⁻¹ * (X₄ * A₂) * A₂⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (A₂⁻¹ * A₂) * X₄ * A₂⁻¹ := by rw [hcomm₄]; simp only [Matrix.mul_assoc]
      _ = X₄ * A₂⁻¹ := by rw [hAinvA, Matrix.one_mul]
  have hhatY₂_mul_A₂ : hatY₂ A₁ A₂ Y₂ * A₂ = -(Y₂ + A₁ * Y₂ * A₂⁻¹) := by
    rw [hatY₂_eq, Matrix.mul_assoc, hAinvA, Matrix.mul_one]
  have hA₁_mul_hatY₂ : A₁ * hatY₂ A₁ A₂ Y₂ = -(A₁ * Y₂ * A₂⁻¹) := by
    rw [hatY₂_eq, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_add,
      ← Matrix.mul_assoc A₁ (A₁ * Y₂), ← Matrix.mul_assoc A₁ A₁, hA₁A₁, Matrix.zero_mul,
      Matrix.zero_mul, add_zero]
  have hA₂_mul_hatY₃ : A₂ * hatY₃ A₁ A₂ Y₃ = Y₃ + A₂⁻¹ * Y₃ * A₁ := by
    rw [hatY₃_eq, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
  have hhatY₃_mul_A₁ : hatY₃ A₁ A₂ Y₃ * A₁ = A₂⁻¹ * Y₃ * A₁ := by
    rw [hatY₃_eq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hA₁A₁, Matrix.mul_zero, add_zero]
  have hX₁_sq : X₁ ^ 2 * A₁ = -(hatY₂ A₁ A₂ Y₂ * A₂ * hatY₃ A₁ A₂ Y₃) := by
    have hL : A₁ * X₁ * A₁ = 0 := by rw [← hcomm₁, Matrix.mul_assoc, hA₁A₁, Matrix.mul_zero]
    have hR : X₁ * A₁ * X₁ = X₁ ^ 2 * A₁ := by
      rw [Matrix.mul_assoc, ← hcomm₁, ← Matrix.mul_assoc, sq]
    rw [hL, hR] at e1
    exact eq_neg_of_add_eq_zero_left e1.symm
  have hY_cons : (Y₂ * A₂⁻¹ + A₁ * Y₂ * A₂⁻¹ ^ 2) * Y₃ * A₁ = 0 := by
    have h0 : (X₁ ^ 2 * A₁) * A₁ = 0 := by rw [Matrix.mul_assoc, hA₁A₁, Matrix.mul_zero]
    rw [hX₁_sq, Matrix.neg_mul, neg_eq_zero] at h0
    have hexp : hatY₂ A₁ A₂ Y₂ * A₂ * hatY₃ A₁ A₂ Y₃ * A₁ =
        -((Y₂ * A₂⁻¹ + A₁ * Y₂ * A₂⁻¹ ^ 2) * Y₃ * A₁) := by
      have hmid : A₂ * hatY₃ A₁ A₂ Y₃ * A₁ = Y₃ * A₁ := by
        rw [Matrix.mul_assoc, hhatY₃_mul_A₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAAinv,
          Matrix.one_mul]
      calc hatY₂ A₁ A₂ Y₂ * A₂ * hatY₃ A₁ A₂ Y₃ * A₁
          = hatY₂ A₁ A₂ Y₂ * (A₂ * hatY₃ A₁ A₂ Y₃ * A₁) := by simp only [Matrix.mul_assoc]
        _ = hatY₂ A₁ A₂ Y₂ * (Y₃ * A₁) := by rw [hmid]
        _ = -((Y₂ * A₂⁻¹ + A₁ * Y₂ * A₂⁻¹ ^ 2) * Y₃ * A₁) := by
            rw [hatY₂_eq, sq]; simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]
    rwa [hexp, neg_eq_zero] at h0
  have hC₄ : Commute X₄ A₂ := hcomm₄
  have hC_quad : Commute (X₄ * (A₂ - X₄)) A₂ := hC₄.mul_left ((Commute.refl A₂).sub_left hC₄)
  have hX₄_quad : X₄ * (A₂ - X₄) * A₂ ^ 3 = -(Y₃ * A₁ * Y₂) := by
    have hprod : hatY₃ A₁ A₂ Y₃ * A₁ * hatY₂ A₁ A₂ Y₂ = -(A₂⁻¹ * Y₃ * A₁ * Y₂ * A₂⁻¹) := by
      rw [hhatY₃_mul_A₁, hatY₂_eq]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A₁ A₁, hA₁A₁, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero,
        add_zero]
    have hdiff : A₂ * X₄ * A₂ - X₄ * A₂ * X₄ = -(A₂⁻¹ * Y₃ * A₁ * Y₂ * A₂⁻¹) := by
      rw [← hprod]; exact sub_eq_of_eq_add' e4
    have hmul := congrArg (fun M ↦ A₂ * M * A₂) hdiff
    have hRHS : A₂ * -(A₂⁻¹ * Y₃ * A₁ * Y₂ * A₂⁻¹) * A₂ = -(Y₃ * A₁ * Y₂) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [hAinvA, Matrix.mul_one, ← Matrix.mul_assoc A₂ A₂⁻¹, hAAinv, Matrix.one_mul]
    have hLHS : A₂ * (A₂ * X₄ * A₂ - X₄ * A₂ * X₄) * A₂ = X₄ * (A₂ - X₄) * A₂ ^ 3 := by
      have hmid : A₂ * X₄ * A₂ - X₄ * A₂ * X₄ = X₄ * (A₂ - X₄) * A₂ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        · rw [hcomm₄]
        · rw [Matrix.mul_assoc, ← hcomm₄, ← Matrix.mul_assoc]
      calc A₂ * (A₂ * X₄ * A₂ - X₄ * A₂ * X₄) * A₂
          = (A₂ * (X₄ * (A₂ - X₄))) * (A₂ * A₂) := by
              rw [hmid]; simp only [Matrix.mul_assoc]
        _ = X₄ * (A₂ - X₄) * A₂ ^ 3 := by
              rw [← hC_quad.eq, show A₂ ^ 3 = A₂ * (A₂ * A₂) by
                rw [pow_succ', pow_succ', pow_one]]
              simp only [Matrix.mul_assoc]
    rwa [hLHS, hRHS] at hmul
  have hY_comm : Y₃ * A₁ * Y₂ * A₂ = A₂ * Y₃ * A₁ * Y₂ := by
    have hL_comm : (X₄ * (A₂ - X₄) * A₂ ^ 3) * A₂ = A₂ * (X₄ * (A₂ - X₄) * A₂ ^ 3) :=
      (hC_quad.mul_left ((Commute.refl A₂).pow_left 3)).eq
    rw [hX₄_quad, Matrix.neg_mul, Matrix.mul_neg, neg_inj] at hL_comm
    simpa only [Matrix.mul_assoc] using hL_comm
  have he2_clean : X₁ * A₁ * Y₂ * A₂⁻¹ + Y₂ * X₄ + A₁ * Y₂ * A₂⁻¹ * X₄ = A₁ * Y₂ := by
    have he2' := congrArg Neg.neg e2
    have hL2 : -(X₁ * A₁ * hatY₂ A₁ A₂ Y₂ + hatY₂ A₁ A₂ Y₂ * A₂ * X₄) =
        X₁ * A₁ * Y₂ * A₂⁻¹ + Y₂ * X₄ + A₁ * Y₂ * A₂⁻¹ * X₄ := by
      rw [Matrix.mul_assoc X₁ A₁, hA₁_mul_hatY₂, hhatY₂_mul_A₂]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]
      abel
    have hR2 : -(A₁ * hatY₂ A₁ A₂ Y₂ * A₂) = A₁ * Y₂ := by
      rw [hA₁_mul_hatY₂, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hAinvA, Matrix.mul_one]
    rwa [hL2, hR2] at he2'
  have hA₁Y₂X₄ : A₁ * Y₂ * X₄ = 0 := by
    have hm := congrArg (fun M ↦ A₁ * M) he2_clean
    have h1 : A₁ * (X₁ * A₁ * Y₂ * A₂⁻¹) = 0 := by
      calc A₁ * (X₁ * A₁ * Y₂ * A₂⁻¹)
          = (A₁ * X₁) * A₁ * Y₂ * A₂⁻¹ := by simp only [Matrix.mul_assoc]
        _ = X₁ * (A₁ * A₁) * Y₂ * A₂⁻¹ := by rw [← hcomm₁, Matrix.mul_assoc X₁ A₁ A₁]
        _ = 0 := by rw [hA₁A₁, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    have h3 : A₁ * (A₁ * Y₂ * A₂⁻¹ * X₄) = 0 := by
      simp only [← Matrix.mul_assoc, hA₁A₁, Matrix.zero_mul]
    have hR : A₁ * (A₁ * Y₂) = 0 := by rw [← Matrix.mul_assoc, hA₁A₁, Matrix.zero_mul]
    simp only [Matrix.mul_add] at hm
    rw [h1, h3, hR, zero_add, add_zero, ← Matrix.mul_assoc] at hm
    exact hm
  have hY₂X₄ : Y₂ * X₄ = A₁ * Y₂ - X₁ * A₁ * Y₂ * A₂⁻¹ := by
    have h30 : A₁ * Y₂ * A₂⁻¹ * X₄ = 0 := by
      rw [Matrix.mul_assoc (A₁ * Y₂), hcomm₄_inv, ← Matrix.mul_assoc (A₁ * Y₂), hA₁Y₂X₄,
        Matrix.zero_mul]
    rw [h30, add_zero, add_comm] at he2_clean
    exact eq_sub_of_add_eq he2_clean
  have he3_clean : A₂⁻¹ * Y₃ * A₁ * X₁ + X₄ * Y₃ + X₄ * A₂⁻¹ * Y₃ * A₁ = Y₃ * A₁ := by
    have hL3 : hatY₃ A₁ A₂ Y₃ * A₁ * X₁ + X₄ * A₂ * hatY₃ A₁ A₂ Y₃ =
        A₂⁻¹ * Y₃ * A₁ * X₁ + X₄ * Y₃ + X₄ * A₂⁻¹ * Y₃ * A₁ := by
      rw [hhatY₃_mul_A₁, Matrix.mul_assoc X₄ A₂, hA₂_mul_hatY₃]
      simp only [Matrix.mul_add, Matrix.mul_assoc]
      abel
    have hR3 : A₂ * hatY₃ A₁ A₂ Y₃ * A₁ = Y₃ * A₁ := by
      rw [Matrix.mul_assoc, hhatY₃_mul_A₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAAinv,
        Matrix.one_mul]
    rwa [hL3, hR3] at e3
  have hX₄Y₃A₁ : X₄ * Y₃ * A₁ = 0 := by
    have hm := congrArg (fun M ↦ M * A₁) he3_clean
    have h1 : (A₂⁻¹ * Y₃ * A₁ * X₁) * A₁ = 0 := by
      rw [Matrix.mul_assoc (A₂⁻¹ * Y₃ * A₁), hcomm₁, Matrix.mul_assoc (A₂⁻¹ * Y₃),
        ← Matrix.mul_assoc A₁ A₁, hA₁A₁, Matrix.zero_mul, Matrix.mul_zero]
    have h3 : (X₄ * A₂⁻¹ * Y₃ * A₁) * A₁ = 0 := by
      rw [Matrix.mul_assoc, hA₁A₁, Matrix.mul_zero]
    have hR : (Y₃ * A₁) * A₁ = 0 := by rw [Matrix.mul_assoc, hA₁A₁, Matrix.mul_zero]
    simp only [Matrix.add_mul] at hm
    rw [h1, h3, hR, zero_add, add_zero] at hm
    exact hm
  have hX₄Y₃ : X₄ * Y₃ = Y₃ * A₁ - A₂⁻¹ * Y₃ * A₁ * X₁ := by
    have h30 : X₄ * A₂⁻¹ * Y₃ * A₁ = 0 := by
      rw [← hcomm₄_inv, Matrix.mul_assoc A₂⁻¹, Matrix.mul_assoc A₂⁻¹, hX₄Y₃A₁, Matrix.mul_zero]
    rw [h30, add_zero, add_comm] at he3_clean
    exact eq_sub_of_add_eq he3_clean
  exact ⟨⟨hY_cons, hY_comm⟩,
    ⟨hcomm₁, hcomm₄, hA₁Y₂X₄, hX₄Y₃A₁, hX₄_quad, hX₁_sq, hY₂X₄, hX₄Y₃⟩⟩

/-- Consistency-level form of `quad_final`: if `commutatorSolSet (fromBlocks A₁ 0 0 A₂)
(fromBlocks 0 Y₂ Y₃ 0)` is nonempty with `A₁ ^ 2 = 0` and invertible `A₂`, then `(Y₂, Y₃)`
satisfy the anti-diagonal consistency conditions and there exist diagonal solution blocks
`(X₁, X₄)` satisfying all six reduced algebraic equations. -/
theorem quad_final_consistent
    {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R} {Y₂ : Matrix n₁ n₂ R} {Y₃ : Matrix n₂ n₁ R}
    (hA₁ : A₁ ^ 2 = 0) (hA₂ : IsUnit A₂)
    (hcons : (commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks 0 Y₂ Y₃ 0)).Nonempty) :
    ((Y₂ * A₂⁻¹ + A₁ * Y₂ * A₂⁻¹ ^ 2) * Y₃ * A₁ = 0 ∧
        Y₃ * A₁ * Y₂ * A₂ = A₂ * Y₃ * A₁ * Y₂) ∧
      ∃ (X₁ : Matrix n₁ n₁ R) (X₄ : Matrix n₂ n₂ R),
        fromBlocks X₁ (hatY₂ A₁ A₂ Y₂) (hatY₃ A₁ A₂ Y₃) X₄ ∈
          commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks 0 Y₂ Y₃ 0) ∧
        X₁ * A₁ = A₁ * X₁ ∧ X₄ * A₂ = A₂ * X₄ ∧ A₁ * Y₂ * X₄ = 0 ∧ X₄ * Y₃ * A₁ = 0 ∧
        X₄ * (A₂ - X₄) * A₂ ^ 3 = -(Y₃ * A₁ * Y₂) ∧
        X₁ ^ 2 * A₁ = -(hatY₂ A₁ A₂ Y₂ * A₂ * hatY₃ A₁ A₂ Y₃) ∧
        Y₂ * X₄ = A₁ * Y₂ - X₁ * A₁ * Y₂ * A₂⁻¹ ∧
        X₄ * Y₃ = Y₃ * A₁ - A₂⁻¹ * Y₃ * A₁ * X₁ := by
  obtain ⟨X, hX⟩ := hcons
  rw [← Matrix.fromBlocks_toBlocks X] at hX
  have hqf := quad_final hA₁ hA₂ hX
  have hblocks := (mem_commutatorSolSet_fromBlocks_iff hA₁ hA₂
    X.toBlocks₁₁ 0 X.toBlocks₁₂ Y₂ X.toBlocks₂₁ Y₃ X.toBlocks₂₂ 0).mp hX
  rw [hblocks.1, hblocks.2.1] at hX
  exact ⟨hqf.1, ⟨X.toBlocks₁₁, X.toBlocks₂₂, hX, hqf.2.1, hqf.2.2.1, hqf.2.2.2.1,
    hqf.2.2.2.2.1, hqf.2.2.2.2.2.1, hqf.2.2.2.2.2.2.1, hqf.2.2.2.2.2.2.2.1,
    hqf.2.2.2.2.2.2.2.2⟩⟩

/-- Anti-diagonal commutator theorem directly for an arbitrary square-cyclic matrix
`A : Matrix m m 𝕜` (`A ^ n = t • A ^ 2` with `2 < n` and `t ≠ 0`): in the core–nilpotent
decomposition `(Q⁻¹ * A * Q).submatrix e e = fromBlocks A₁ 0 0 A₂`, any `Y` whose core–nilpotent
form is anti-diagonal `fromBlocks 0 Y₂ Y₃ 0` and for which `commutatorSolSet A Y` is nonempty
satisfies both consistency constraints on `(Y₂, Y₃)` and admits `(X₁, X₄)` satisfying all
anti-diagonal algebraic equations. -/
theorem quad_final_of_sqc
    {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Field 𝕜]
    {A : Matrix m m 𝕜} {n : ℕ} {t : 𝕜} (hn : 2 < n) (ht : t ≠ 0) (hA : A ^ n = t • A ^ 2) :
    ∃ (N₁ N₂ : ℕ) (e : Fin N₁ ⊕ Fin N₂ ≃ m) (Q : Matrix m m 𝕜)
      (A₁ : Matrix (Fin N₁) (Fin N₁) 𝕜) (A₂ : Matrix (Fin N₂) (Fin N₂) 𝕜),
      N₁ = Module.finrank 𝕜 (LinearMap.ker (A ^ 2).mulVecLin) ∧
        N₂ = Module.finrank 𝕜 (LinearMap.range (A ^ 2).mulVecLin) ∧
        IsUnit Q ∧ A₁ ^ 2 = 0 ∧ IsUnit A₂ ∧
        (Q⁻¹ * A * Q).submatrix e e = fromBlocks A₁ 0 0 A₂ ∧
        ∀ (Y : Matrix m m 𝕜) (Y₂ : Matrix (Fin N₁) (Fin N₂) 𝕜)
          (Y₃ : Matrix (Fin N₂) (Fin N₁) 𝕜),
          (Q⁻¹ * Y * Q).submatrix e e = fromBlocks 0 Y₂ Y₃ 0 →
          (commutatorSolSet A Y).Nonempty →
          ((Y₂ * A₂⁻¹ + A₁ * Y₂ * A₂⁻¹ ^ 2) * Y₃ * A₁ = 0 ∧
              Y₃ * A₁ * Y₂ * A₂ = A₂ * Y₃ * A₁ * Y₂) ∧
            ∃ (X₁ : Matrix (Fin N₁) (Fin N₁) 𝕜) (X₄ : Matrix (Fin N₂) (Fin N₂) 𝕜),
              fromBlocks X₁ (hatY₂ A₁ A₂ Y₂) (hatY₃ A₁ A₂ Y₃) X₄ ∈
                commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks 0 Y₂ Y₃ 0) ∧
              X₁ * A₁ = A₁ * X₁ ∧ X₄ * A₂ = A₂ * X₄ ∧ A₁ * Y₂ * X₄ = 0 ∧ X₄ * Y₃ * A₁ = 0 ∧
              X₄ * (A₂ - X₄) * A₂ ^ 3 = -(Y₃ * A₁ * Y₂) ∧
              X₁ ^ 2 * A₁ = -(hatY₂ A₁ A₂ Y₂ * A₂ * hatY₃ A₁ A₂ Y₃) ∧
              Y₂ * X₄ = A₁ * Y₂ - X₁ * A₁ * Y₂ * A₂⁻¹ ∧
              X₄ * Y₃ = Y₃ * A₁ - A₂⁻¹ * Y₃ * A₁ * X₁ := by
  obtain ⟨N₁, N₂, e, Q, A₁, A₂, hN₁, hN₂, hQ, hA₁, hA₂, hsubA, _, _, _⟩ :=
    core_nilpotent_decomp hn ht hA
  refine ⟨N₁, N₂, e, Q, A₁, A₂, hN₁, hN₂, hQ, hA₁, hA₂, hsubA, fun Y Y₂ Y₃ hsubY ⟨X, hX⟩ ↦ ?_⟩
  have hX' : (Q⁻¹ * X * Q).submatrix e e ∈
      commutatorSolSet (fromBlocks A₁ 0 0 A₂) (fromBlocks 0 Y₂ Y₃ 0) := by
    rw [← hsubA, ← hsubY]
    exact (mem_commutatorSolSet_conj_submatrix_iff hQ e).mpr hX
  exact quad_final_consistent hA₁ hA₂ ⟨_, hX'⟩

end AntiDiagonalY

end Papers.arxiv_2607_09720
