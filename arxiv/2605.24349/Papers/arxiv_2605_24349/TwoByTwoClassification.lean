/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-Eddine Fahssi, "The limits of Schur
   multipliers in Pólya conversion problems for the $q$-permanent function", arXiv:2605.24349v2,
   https://arxiv.org/abs/2605.24349v1. Original paper copyright (c) 2026 Nour-Eddine Fahssi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_24349.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Classification of $2 \times 2$ $q$-Permanent Linear Converters

This module formalizes Section 2.2 of `q-permanent.tex`
(`arXiv:2605.24349v2`), classifying linear transformations
$\varphi : \mathbb{C}^{2 \times 2} \to \mathbb{C}^{2 \times 2}$ converting $\mathrm{Per}_q$
into $\det$ (`IsDetConverter 2 q φ`) and into $\mathrm{Per}_{q'}$ (`IsGeneralConverter 2 q q' φ`)
for $q, q' \neq 0$.

## Main declarations

* `Papers.arxiv_2605_24349.flattenTwo`,
  `Papers.arxiv_2605_24349.toFourByFourMatrix`,
  `Papers.arxiv_2605_24349.ofFourByFourMatrix`: linear identification between
  `Matrix (Fin 2) (Fin 2) ℂ` and `Fin 4 → ℂ` and $4 \times 4$ matrix representation of linear
  endomorphisms, together with `ofBlocks` and `topLeft`/`topRight`/`botLeft`/`botRight`.
* `Papers.arxiv_2605_24349.blockE`, `Papers.arxiv_2605_24349.blockQ`,
  `Papers.arxiv_2605_24349.J_neg_one`, `Papers.arxiv_2605_24349.J_q`,
  `Papers.arxiv_2605_24349.congruence_iff_detConverter`,
  `Papers.arxiv_2605_24349.congruence_iff_blockSystem`: bilinear-form congruence
  $M^T J(-1) M = J(q)$ and its $2 \times 2$ block equations.
* `Papers.arxiv_2605_24349.familyIMatrix`, `Papers.arxiv_2605_24349.familyIIMatrix`,
  `Papers.arxiv_2605_24349.InFamilyI`, `Papers.arxiv_2605_24349.InFamilyII`,
  `Papers.arxiv_2605_24349.InFamilyIII`: the three strata of $2 \times 2$ determinant
  converters (`rank A = 2`, `rank A = 0`, and the transposition-induced `rank A = 1` family).
* `Papers.arxiv_2605_24349.counterexampleConverter`,
  `Papers.arxiv_2605_24349.not_th0_literal`,
  `Papers.arxiv_2605_24349.twoByTwo_detConverter_iff`,
  `Papers.arxiv_2605_24349.twoByTwo_detConverter_of_det_eq_neg_iff`: refutation of the
  literal two-family claim in Theorem 2.2 and sharp repairs (complete three-stratum
  classification and $\det M = -q$ component restriction).
* `Papers.arxiv_2605_24349.detToQPermEquiv`,
  `Papers.arxiv_2605_24349.isGeneralConverter_iff_isDetConverter`,
  `Papers.arxiv_2605_24349.twoByTwo_generalConverter_iff`: Remark 2.3 extension to general
  parameters $q, q' \neq 0$.
* Concrete non-vacuity witnesses for all families (`witness_familyI_two`, `witness_familyII_two`,
  `witness_familyIII_two`, `witness_generalConverter`).

## Source correspondence

Corresponds to `q-permanent.tex` Section 2.2 (L211--322):
* Theorem 2.2 (`\label{th0}`, `\label{acc}`, L213--264) and block congruence proof
  (`\label{congru}`, `\label{group}`, L266--289); see `README.md` (`## Formalization Notes`)
  for the missing $\mathrm{rank}(A) = 1$ Family (III) counterexample and three-stratum repair.
* Remark 2.3 (L321--322): general $(q, q')$ conversion.
-/

public section

namespace Papers.arxiv_2605_24349

open Matrix
open scoped Matrix

/-! ### 1. Matrix representation and block decomposition -/

section LinearRepresentation

/-- Linear equivalence identifying a `2 × 2` matrix `[[x, y], [z, t]]` with `![x, y, z, t]`. -/
def flattenTwo : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun X := ![X 0 0, X 0 1, X 1 0, X 1 1]
  invFun w := !![w 0, w 1; w 2, w 3]
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> rfl
  left_inv X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv w := by ext i; fin_cases i <;> rfl

theorem flattenTwo_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    flattenTwo X = ![X 0 0, X 0 1, X 1 0, X 1 1] := by rfl

theorem flattenTwo_symm_def (w : Fin 4 → ℂ) :
    flattenTwo.symm w = !![w 0, w 1; w 2, w 3] := by rfl

@[simp]
theorem flattenTwo_apply (X : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) :
    flattenTwo X i = ![X 0 0, X 0 1, X 1 0, X 1 1] i := by rfl

@[simp]
theorem flattenTwo_symm_apply (w : Fin 4 → ℂ) (i j : Fin 2) :
    flattenTwo.symm w i j = !![w 0, w 1; w 2, w 3] i j := by rfl

/-- The `4 × 4` matrix representing a `ℂ`-linear endomorphism of `Matrix (Fin 2) (Fin 2) ℂ`
in the basis `flattenTwo`. -/
def toFourByFourMatrix
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ flattenTwo (φ (flattenTwo.symm (Pi.single j 1))) i

theorem toFourByFourMatrix_def
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    toFourByFourMatrix φ =
      Matrix.of fun i j ↦ flattenTwo (φ (flattenTwo.symm (Pi.single j 1))) i := by rfl

@[simp]
theorem toFourByFourMatrix_apply
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    toFourByFourMatrix φ i j = flattenTwo (φ (flattenTwo.symm (Pi.single j 1))) i := by rfl

/-- Reconstructs a `ℂ`-linear endomorphism of `Matrix (Fin 2) (Fin 2) ℂ` from a `4 × 4`
matrix via `flattenTwo`. -/
def ofFourByFourMatrix :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ]
      (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) where
  toFun M :=
    flattenTwo.symm.toLinearMap.comp ((Matrix.mulVecLin M).comp flattenTwo.toLinearMap)
  map_add' M N := by ext X i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c M := by ext X i j; fin_cases i <;> fin_cases j <;> simp

theorem ofFourByFourMatrix_def (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ofFourByFourMatrix M =
      flattenTwo.symm.toLinearMap.comp ((Matrix.mulVecLin M).comp flattenTwo.toLinearMap) := by
  rfl

@[simp]
theorem ofFourByFourMatrix_apply (M : Matrix (Fin 4) (Fin 4) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ofFourByFourMatrix M X = flattenTwo.symm (M *ᵥ flattenTwo X) := by rfl

@[simp]
theorem toFourByFourMatrix_mulVec
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    toFourByFourMatrix φ *ᵥ flattenTwo X = flattenTwo (φ X) := by
  have hX : X = ∑ j : Fin 4, flattenTwo X j • flattenTwo.symm (Pi.single j 1) := by
    apply flattenTwo.injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    ext i; simp [Pi.single_apply]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

@[simp]
theorem ofFourByFourMatrix_toFourByFourMatrix
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    ofFourByFourMatrix (toFourByFourMatrix φ) = φ := by
  ext X i j
  fin_cases i <;> fin_cases j <;> simp [ofFourByFourMatrix_apply, toFourByFourMatrix_mulVec]

@[simp]
theorem toFourByFourMatrix_ofFourByFourMatrix (M : Matrix (Fin 4) (Fin 4) ℂ) :
    toFourByFourMatrix (ofFourByFourMatrix M) = M := by
  ext i j; fin_cases i <;> simp [Matrix.mulVec_single]

@[simp]
theorem toFourByFourMatrix_id :
    toFourByFourMatrix (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem toFourByFourMatrix_comp
    (ψ φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    toFourByFourMatrix (ψ.comp φ) = toFourByFourMatrix ψ * toFourByFourMatrix φ := by
  ext i j
  have hsingle : Pi.single j (1 : ℂ) = flattenTwo (flattenTwo.symm (Pi.single j 1)) :=
    (flattenTwo.apply_symm_apply _).symm
  have hmul : (toFourByFourMatrix ψ * toFourByFourMatrix φ) *ᵥ Pi.single j 1 =
      toFourByFourMatrix ψ *ᵥ (toFourByFourMatrix φ *ᵥ Pi.single j 1) := by
    rw [Matrix.mulVec_mulVec]
  have h1 : toFourByFourMatrix φ *ᵥ Pi.single j 1 =
      flattenTwo (φ (flattenTwo.symm (Pi.single j 1))) := by
    rw [hsingle, toFourByFourMatrix_mulVec, flattenTwo.apply_symm_apply]
  have h2 : toFourByFourMatrix (ψ.comp φ) *ᵥ Pi.single j 1 =
      (toFourByFourMatrix ψ * toFourByFourMatrix φ) *ᵥ Pi.single j 1 := by
    rw [hmul, h1, toFourByFourMatrix_mulVec, hsingle, toFourByFourMatrix_mulVec,
      flattenTwo.apply_symm_apply]
    rfl
  simpa [Matrix.mulVec_single] using congrFun h2 i

theorem function_injective_iff_det_ne_zero
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    Function.Injective φ ↔ (toFourByFourMatrix φ).det ≠ 0 := by
  have hinj : Function.Injective φ ↔ Function.Injective (toFourByFourMatrix φ).mulVec := by
    refine ⟨fun hφ v₁ v₂ hv ↦ flattenTwo.symm.injective (hφ (flattenTwo.injective ?_)),
      fun hM X₁ X₂ hX ↦ flattenTwo.injective (hM ?_)⟩
    · rw [← toFourByFourMatrix_mulVec, ← toFourByFourMatrix_mulVec]
      simpa using hv
    · rw [toFourByFourMatrix_mulVec, toFourByFourMatrix_mulVec, hX]
  rw [hinj, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Assembles four `2 × 2` blocks into a `4 × 4` matrix. -/
def ofBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

theorem ofBlocks_def (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    ofBlocks A B C D = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D) :=
  by rfl

/-- Extracts the top-left `2 × 2` block of a `4 × 4` matrix. -/
def topLeft (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ M (Fin.castAdd 2 i) (Fin.castAdd 2 j)

theorem topLeft_def (M : Matrix (Fin 4) (Fin 4) ℂ) :
    topLeft M = Matrix.of fun i j ↦ M (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by rfl

@[simp]
theorem topLeft_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    topLeft M i j = M (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by rfl

/-- Extracts the top-right `2 × 2` block of a `4 × 4` matrix. -/
def topRight (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ M (Fin.castAdd 2 i) (Fin.natAdd 2 j)

theorem topRight_def (M : Matrix (Fin 4) (Fin 4) ℂ) :
    topRight M = Matrix.of fun i j ↦ M (Fin.castAdd 2 i) (Fin.natAdd 2 j) := by rfl

@[simp]
theorem topRight_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    topRight M i j = M (Fin.castAdd 2 i) (Fin.natAdd 2 j) := by rfl

/-- Extracts the bottom-left `2 × 2` block of a `4 × 4` matrix. -/
def botLeft (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ M (Fin.natAdd 2 i) (Fin.castAdd 2 j)

theorem botLeft_def (M : Matrix (Fin 4) (Fin 4) ℂ) :
    botLeft M = Matrix.of fun i j ↦ M (Fin.natAdd 2 i) (Fin.castAdd 2 j) := by rfl

@[simp]
theorem botLeft_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    botLeft M i j = M (Fin.natAdd 2 i) (Fin.castAdd 2 j) := by rfl

/-- Extracts the bottom-right `2 × 2` block of a `4 × 4` matrix. -/
def botRight (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ M (Fin.natAdd 2 i) (Fin.natAdd 2 j)

theorem botRight_def (M : Matrix (Fin 4) (Fin 4) ℂ) :
    botRight M = Matrix.of fun i j ↦ M (Fin.natAdd 2 i) (Fin.natAdd 2 j) := by rfl

@[simp]
theorem botRight_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    botRight M i j = M (Fin.natAdd 2 i) (Fin.natAdd 2 j) := by rfl

@[simp]
theorem topLeft_ofBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    topLeft (ofBlocks A B C D) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofBlocks_def, finSumFinEquiv, Fin.addCases]

@[simp]
theorem topRight_ofBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    topRight (ofBlocks A B C D) = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofBlocks_def, finSumFinEquiv, Fin.addCases]

@[simp]
theorem botLeft_ofBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    botLeft (ofBlocks A B C D) = C := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofBlocks_def, finSumFinEquiv, Fin.addCases]

@[simp]
theorem botRight_ofBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    botRight (ofBlocks A B C D) = D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofBlocks_def, finSumFinEquiv, Fin.addCases]

@[simp]
theorem ofBlocks_eta (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ofBlocks (topLeft M) (topRight M) (botLeft M) (botRight M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofBlocks_def, finSumFinEquiv, Fin.addCases]

theorem ofBlocks_eq_iff (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    ofBlocks A₁ B₁ C₁ D₁ = ofBlocks A₂ B₂ C₂ D₂ ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  · simpa using congrArg topLeft h
  · simpa using congrArg topRight h
  · simpa using congrArg botLeft h
  · simpa using congrArg botRight h

@[simp]
theorem ofBlocks_transpose (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (ofBlocks A B C D)ᵀ = ofBlocks Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp [ofBlocks_def, Matrix.fromBlocks_transpose]

@[simp]
theorem ofBlocks_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    ofBlocks A₁ B₁ C₁ D₁ * ofBlocks A₂ B₂ C₂ D₂ =
      ofBlocks (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  simp [ofBlocks_def, Matrix.fromBlocks_multiply]

theorem det_ofBlocks_botLeft_zero (A B D : Matrix (Fin 2) (Fin 2) ℂ) :
    (ofBlocks A B 0 D).det = A.det * D.det := by
  rw [ofBlocks_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem det_ofBlocks_topRight_zero (A C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (ofBlocks A 0 C D).det = A.det * D.det := by
  rw [ofBlocks_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

theorem det_ofBlocks_topLeft_zero (B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (ofBlocks 0 B C D).det = C.det * B.det := by
  have hfac : ofBlocks 0 B C D = ofBlocks 0 1 1 0 * ofBlocks C D 0 B := by simp [ofBlocks_mul]
  have hswap : (ofBlocks 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0).det = 1 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, ofBlocks_def, finSumFinEquiv,
      Fin.addCases, Fin.succAbove]
  rw [hfac, Matrix.det_mul, hswap, one_mul, det_ofBlocks_botLeft_zero]

theorem det_ofBlocks_botLeft_smul (A B D : Matrix (Fin 2) (Fin 2) ℂ) (α : ℂ) :
    (ofBlocks A B (α • A) D).det = A.det * (D - α • B).det := by
  have hfac : ofBlocks A B (α • A) D =
      ofBlocks 1 0 (α • 1) 1 * ofBlocks A B 0 (D - α • B) := by simp [ofBlocks_mul]
  rw [hfac, Matrix.det_mul, det_ofBlocks_botLeft_zero, det_ofBlocks_topRight_zero]
  simp

end LinearRepresentation

/-! ### 2. Bilinear forms and the matrix congruence equation -/

section Congruence

/-- The `2 × 2` symplectic matrix `E = !![0, 1; -1, 0]`. -/
def blockE : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem blockE_def : blockE = !![0, 1; -1, 0] := by rfl

@[simp]
theorem blockE_apply (i j : Fin 2) : blockE i j = !![0, 1; -1, 0] i j := by rfl

@[simp]
theorem blockE_transpose : blockEᵀ = -blockE := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem blockE_mul_blockE : blockE * blockE = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem det_blockE : blockE.det = 1 := by simp [Matrix.det_fin_two]

/-- The `2 × 2` block `Q_q = !![0, 1; q, 0]`. -/
def blockQ (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; q, 0]

theorem blockQ_def (q : ℂ) : blockQ q = !![0, 1; q, 0] := by rfl

@[simp]
theorem blockQ_apply (q : ℂ) (i j : Fin 2) : blockQ q i j = !![0, 1; q, 0] i j := by rfl

@[simp]
theorem det_blockQ (q : ℂ) : (blockQ q).det = -q := by simp [Matrix.det_fin_two]

@[simp]
theorem blockQ_neg_one : blockQ (-1) = blockE := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `4 × 4` symmetric matrix `J(-1)` representing the quadratic form `2 * det X`. -/
def J_neg_one : Matrix (Fin 4) (Fin 4) ℂ := ofBlocks 0 blockE (-blockE) 0

theorem J_neg_one_def : J_neg_one = ofBlocks 0 blockE (-blockE) 0 := by rfl

/-- The `4 × 4` symmetric matrix `J(q)` representing the quadratic form `2 * Per_q(X)`. -/
def J_q (q : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := ofBlocks 0 (blockQ q) (blockQ q)ᵀ 0

theorem J_q_def (q : ℂ) : J_q q = ofBlocks 0 (blockQ q) (blockQ q)ᵀ 0 := by rfl

@[simp]
theorem J_q_neg_one : J_q (-1) = J_neg_one := by
  rw [J_q_def, J_neg_one_def, blockQ_neg_one, blockE_transpose]

@[simp]
theorem J_neg_one_transpose : J_neg_oneᵀ = J_neg_one := by
  rw [J_neg_one_def, ofBlocks_transpose]; simp

@[simp]
theorem J_q_transpose (q : ℂ) : (J_q q)ᵀ = J_q q := by
  rw [J_q_def, ofBlocks_transpose]; simp

@[simp]
theorem det_J_neg_one : J_neg_one.det = 1 := by
  rw [J_neg_one_def, det_ofBlocks_topLeft_zero]; simp [Matrix.det_neg]

@[simp]
theorem det_J_q (q : ℂ) : (J_q q).det = q ^ 2 := by
  rw [J_q_def, det_ofBlocks_topLeft_zero]; simp [sq]

theorem det_eq_quadratic_form (X : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * X.det = flattenTwo X ⬝ᵥ (J_neg_one *ᵥ flattenTwo X) := by
  rw [Matrix.det_fin_two]
  simp only [J_neg_one_def, ofBlocks_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv, Equiv.coe_fn_symm_mk,
    Fin.addCases]
  simp [Matrix.fromBlocks]; ring

theorem qPermanent_eq_quadratic_form (q : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * X.qPermanent q = flattenTwo X ⬝ᵥ (J_q q *ᵥ flattenTwo X) := by
  rw [Matrix.qPermanent_fin_two]
  simp only [J_q_def, ofBlocks_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv, Equiv.coe_fn_symm_mk,
    Fin.addCases]
  simp [Matrix.fromBlocks]; ring

private lemma eq_of_symm_quadratic_eq {S₁ S₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂)
    (h : ∀ w : Fin 4 → ℂ, w ⬝ᵥ (S₁ *ᵥ w) = w ⬝ᵥ (S₂ *ᵥ w)) : S₁ = S₂ := by
  have hbil : ∀ (S : Matrix (Fin 4) (Fin 4) ℂ), Sᵀ = S → ∀ u v : Fin 4 → ℂ,
      (u + v) ⬝ᵥ (S *ᵥ (u + v)) - u ⬝ᵥ (S *ᵥ u) - v ⬝ᵥ (S *ᵥ v) = 2 * (u ⬝ᵥ (S *ᵥ v)) := by
    intro S hS u v
    have huv : v ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (S *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show S b a = S a b by simpa using congrFun (congrFun hS a) b]; ring
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, huv]; ring
  ext i j
  have heq :
      (Pi.single i (1 : ℂ) + Pi.single j 1) ⬝ᵥ (S₁ *ᵥ (Pi.single i 1 + Pi.single j 1)) -
        Pi.single i 1 ⬝ᵥ (S₁ *ᵥ Pi.single i 1) - Pi.single j 1 ⬝ᵥ (S₁ *ᵥ Pi.single j 1) =
      (Pi.single i (1 : ℂ) + Pi.single j 1) ⬝ᵥ (S₂ *ᵥ (Pi.single i 1 + Pi.single j 1)) -
        Pi.single i 1 ⬝ᵥ (S₂ *ᵥ Pi.single i 1) - Pi.single j 1 ⬝ᵥ (S₂ *ᵥ Pi.single j 1) := by
    rw [h, h, h]
  have hentry : ∀ S : Matrix (Fin 4) (Fin 4) ℂ,
      Pi.single i (1 : ℂ) ⬝ᵥ (S *ᵥ Pi.single j 1) = S i j := fun S ↦ by
    simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
  rw [hbil S₁ hS₁, hbil S₂ hS₂, hentry S₁, hentry S₂] at heq
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) heq

theorem congruence_iff_forall_qPermanent_eq_det (q : ℂ)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.qPermanent q = (φ X).det) ↔
      (toFourByFourMatrix φ)ᵀ * J_neg_one * toFourByFourMatrix φ = J_q q := by
  set M := toFourByFourMatrix φ
  have hquad : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      2 * (φ X).det = flattenTwo X ⬝ᵥ ((Mᵀ * J_neg_one * M) *ᵥ flattenTwo X) := by
    intro X
    rw [det_eq_quadratic_form (φ X), ← toFourByFourMatrix_mulVec φ X]
    conv_rhs =>
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  refine ⟨fun hφ ↦ eq_of_symm_quadratic_eq ?_ (J_q_transpose q) fun w ↦ ?_, fun hcong X ↦ ?_⟩
  · simp [Matrix.mul_assoc]
  · rw [← flattenTwo.apply_symm_apply w, ← hquad _, ← qPermanent_eq_quadratic_form q _, hφ]
  · exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by
      rw [qPermanent_eq_quadratic_form q X, hquad X, hcong])

theorem injective_of_congruence {q : ℂ} (hq : q ≠ 0) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hcong : Mᵀ * J_neg_one * M = J_q q) :
    M.det ^ 2 = q ^ 2 ∧ M.det ≠ 0 := by
  have hdet := congrArg Matrix.det hcong
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_J_neg_one, mul_one,
    det_J_q, ← sq] at hdet
  refine ⟨hdet, fun h0 ↦ hq (sq_eq_zero_iff.mp (by rw [← hdet, h0, zero_pow (by decide)]))⟩

theorem congruence_iff_detConverter {q : ℂ} (hq : q ≠ 0)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    IsDetConverter 2 q φ ↔
      (toFourByFourMatrix φ)ᵀ * J_neg_one * toFourByFourMatrix φ = J_q q := by
  rw [isDetConverter_iff, congruence_iff_forall_qPermanent_eq_det]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun hcong ↦ ⟨?_, hcong⟩⟩
  rw [function_injective_iff_det_ne_zero]
  exact (injective_of_congruence hq hcong).2

theorem congruence_iff_blockSystem (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Mᵀ * J_neg_one * M = J_q q ↔
      (topLeft M)ᵀ * blockE * botLeft M - (botLeft M)ᵀ * blockE * topLeft M = 0 ∧
      (botRight M)ᵀ * blockE * topRight M - (topRight M)ᵀ * blockE * botRight M = 0 ∧
      (topLeft M)ᵀ * blockE * botRight M - (botLeft M)ᵀ * blockE * topRight M = blockQ q := by
  set A := topLeft M; set B := topRight M; set C := botLeft M; set D := botRight M
  conv_lhs => rw [(ofBlocks_eta M).symm, J_neg_one_def, J_q_def]
  rw [ofBlocks_transpose, ofBlocks_mul, ofBlocks_mul, ofBlocks_eq_iff]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg]
  have h1 : -(Cᵀ * blockE * A) + Aᵀ * blockE * C = Aᵀ * blockE * C - Cᵀ * blockE * A := by
    rw [sub_eq_add_neg, add_comm]
  have h2 : -(Dᵀ * blockE * B) + Bᵀ * blockE * D = -(Dᵀ * blockE * B - Bᵀ * blockE * D) := by
    rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]
  have h3 : -(Cᵀ * blockE * B) + Aᵀ * blockE * D = Aᵀ * blockE * D - Cᵀ * blockE * B := by
    rw [sub_eq_add_neg, add_comm]
  have h4 : -(Dᵀ * blockE * A) + Bᵀ * blockE * C = (Aᵀ * blockE * D - Cᵀ * blockE * B)ᵀ := by
    rw [Matrix.transpose_sub]
    simp only [Matrix.transpose_mul, blockE_transpose, Matrix.transpose_transpose,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
  rw [h1, h2, h3, h4]
  refine ⟨fun ⟨hc1, hc3, _, hc2⟩ ↦ ⟨hc1, neg_eq_zero.mp hc2, hc3⟩,
    fun ⟨hc1, hc2, hc3⟩ ↦ ⟨hc1, hc3, congrArg Matrix.transpose hc3, by simp [hc2]⟩⟩

end Congruence

/-! ### 3. Algebraic identities on $2 \times 2$ matrices -/

section TwoByTwoLemmas

/-- Fundamental `2 × 2` identity `Xᵀ * E * X = X.det • E`. -/
theorem transpose_mul_blockE_mul (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Xᵀ * blockE * X = X.det • blockE := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Dual `2 × 2` identity `X * E * Xᵀ = X.det • E`. -/
theorem mul_blockE_mul_transpose (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X * blockE * Xᵀ = X.det • blockE := by
  simpa using transpose_mul_blockE_mul Xᵀ

private lemma skew_symm_fin_two_eq_smul_blockE {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : Sᵀ = -S) : ∃ l : ℂ, S = l • blockE := by
  have hdiag : ∀ i : Fin 2, S i i = 0 := fun i ↦ mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (by have h := congrFun (congrFun hS i) i; simp at h; linear_combination h)
  have h10 : S 1 0 = -S 0 1 := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS 0) 1
  refine ⟨S 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [hdiag 0, hdiag 1, h10]

private lemma comm_blockE_eq_smul_one {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : Xᵀ * blockE = blockE * X) : ∃ μ : ℂ, X = μ • 1 := by
  have h00 := congrFun (congrFun hX 0) 0
  have h01 := congrFun (congrFun hX 0) 1
  have h11 := congrFun (congrFun hX 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, blockE_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    mul_one, mul_neg, zero_mul, one_mul, neg_mul, zero_add, add_zero] at h00 h01 h11
  have h10z : X 1 0 = 0 :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination -h00)
  have h01z : X 0 1 = 0 :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h11)
  refine ⟨X 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10z, h01z, h01]

private lemma inv_left_mul_of_det_ne_zero {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.det ≠ 0) :
    (-(G.det)⁻¹ • (blockE * Gᵀ * blockE)) * G = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ blockE G,
    transpose_mul_blockE_mul, Matrix.mul_smul, blockE_mul_blockE, smul_smul]
  simp [hG]

private lemma mul_inv_right_of_det_ne_zero {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.det ≠ 0) :
    G * (-(G.det)⁻¹ • (blockE * Gᵀ * blockE)) = 1 := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_blockE_mul_transpose,
    Matrix.smul_mul, blockE_mul_blockE, smul_smul]
  simp [hG]

theorem fin_two_rank_eq_two_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.rank = 2 ↔ A.det ≠ 0 := by
  refine ⟨fun hr ↦ ?_, fun hdet ↦ by simpa using Matrix.rank_of_det_ne_zero hdet⟩
  have hsurj : A.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr)
  obtain ⟨v₀, hv₀⟩ := hsurj (Pi.single 0 1)
  obtain ⟨v₁, hv₁⟩ := hsurj (Pi.single 1 1)
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then v₀ i else v₁ i
  have hAR : A * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, R, Fin.sum_univ_two]
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₀ 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₁ 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₀ 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₁ 1
  intro h0
  have hdet := congrArg Matrix.det hAR
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

theorem fin_two_rank_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.rank = 0 ↔ A = 0 := by
  refine ⟨fun hr ↦ ?_, by rintro rfl; exact Matrix.rank_zero⟩
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  ext i j
  have hmem : A.mulVec (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVec_single] using congrFun hmem i

theorem fin_two_rank_eq_one_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.rank = 1 ↔ A ≠ 0 ∧ A.det = 0 := by
  have hle : A.rank ≤ 2 := Matrix.rank_le_width A
  refine ⟨fun hr ↦ ⟨fun h0 ↦ ?_, by
    by_contra hdet
    rw [(fin_two_rank_eq_two_iff A).mpr hdet] at hr
    exact absurd hr (by decide)⟩, fun ⟨h0, hdet⟩ ↦ ?_⟩
  · rw [(fin_two_rank_eq_zero_iff A).mpr h0] at hr; exact absurd hr (by decide)
  · have hne0 : A.rank ≠ 0 := mt (fin_two_rank_eq_zero_iff A).mp h0
    have hne2 : A.rank ≠ 2 := mt (fin_two_rank_eq_two_iff A).mp (not_not.mpr hdet)
    omega

end TwoByTwoLemmas

/-! ### 4. The three families of $2 \times 2$ determinant converters -/

section Families

/-- Matrix in Family (I) from `G ∈ GL_2(ℂ)` and scalars `α, β, γ` (`th0` item (I)). -/
noncomputable def familyIMatrix (q : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (α β γ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ofBlocks G
    !![-β * G 0 0, β * G 0 1 / q; -β * G 1 0, β * G 1 1 / q]
    (α • G)
    !![γ * G 0 0, -γ * G 0 1 / q; γ * G 1 0, -γ * G 1 1 / q]

theorem familyIMatrix_def (q : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (α β γ : ℂ) :
    familyIMatrix q G α β γ =
      ofBlocks G
        !![-β * G 0 0, β * G 0 1 / q; -β * G 1 0, β * G 1 1 / q]
        (α • G)
        !![γ * G 0 0, -γ * G 0 1 / q; γ * G 1 0, -γ * G 1 1 / q] := by rfl

@[simp]
theorem topLeft_familyIMatrix (q : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (α β γ : ℂ) :
    topLeft (familyIMatrix q G α β γ) = G := by rw [familyIMatrix_def, topLeft_ofBlocks]

@[simp]
theorem botLeft_familyIMatrix (q : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (α β γ : ℂ) :
    botLeft (familyIMatrix q G α β γ) = α • G := by rw [familyIMatrix_def, botLeft_ofBlocks]

/-- Matrix in Family (II) from `G ∈ GL_2(ℂ)` and scalar `μ` (`th0` item (II)). -/
noncomputable def familyIIMatrix (q : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ofBlocks 0
    ((G.det)⁻¹ • !![G 0 0 * q, -G 0 1; G 1 0 * q, -G 1 1])
    G
    (μ • ((G.det)⁻¹ • !![G 0 0 * q, -G 0 1; G 1 0 * q, -G 1 1]))

theorem familyIIMatrix_def (q : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    familyIIMatrix q G μ =
      ofBlocks 0
        ((G.det)⁻¹ • !![G 0 0 * q, -G 0 1; G 1 0 * q, -G 1 1])
        G
        (μ • ((G.det)⁻¹ • !![G 0 0 * q, -G 0 1; G 1 0 * q, -G 1 1])) := by rfl

@[simp]
theorem topLeft_familyIIMatrix (q : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    topLeft (familyIIMatrix q G μ) = 0 := by rw [familyIIMatrix_def, topLeft_ofBlocks]

@[simp]
theorem botLeft_familyIIMatrix (q : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    botLeft (familyIIMatrix q G μ) = G := by rw [familyIIMatrix_def, botLeft_ofBlocks]

/-- Predicate for membership in Family (I) (`th0` item (I), `eq:acc`). -/
def InFamilyI (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ G : Matrix (Fin 2) (Fin 2) ℂ, ∃ α β γ : ℂ,
    G.det ≠ 0 ∧ α * β + γ = -q / G.det ∧ M = familyIMatrix q G α β γ

theorem InFamilyI_def (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    InFamilyI q M =
      (∃ G : Matrix (Fin 2) (Fin 2) ℂ, ∃ α β γ : ℂ,
        G.det ≠ 0 ∧ α * β + γ = -q / G.det ∧ M = familyIMatrix q G α β γ) := by rfl

@[simp]
theorem InFamilyI_iff (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    InFamilyI q M ↔
      ∃ G : Matrix (Fin 2) (Fin 2) ℂ, ∃ α β γ : ℂ,
        G.det ≠ 0 ∧ α * β + γ = -q / G.det ∧ M = familyIMatrix q G α β γ := Iff.rfl

/-- Predicate for membership in Family (II) (`th0` item (II)). -/
def InFamilyII (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ G : Matrix (Fin 2) (Fin 2) ℂ, ∃ μ : ℂ, G.det ≠ 0 ∧ M = familyIIMatrix q G μ

theorem InFamilyII_def (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    InFamilyII q M =
      (∃ G : Matrix (Fin 2) (Fin 2) ℂ, ∃ μ : ℂ,
        G.det ≠ 0 ∧ M = familyIIMatrix q G μ) := by rfl

@[simp]
theorem InFamilyII_iff (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    InFamilyII q M ↔
      ∃ G : Matrix (Fin 2) (Fin 2) ℂ, ∃ μ : ℂ,
        G.det ≠ 0 ∧ M = familyIIMatrix q G μ := Iff.rfl

/-- The linear transposition map `X ↦ Xᵀ` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def transposeLinearMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

theorem transposeLinearMap_def :
    transposeLinearMap =
      { toFun := fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ Xᵀ
        map_add' := fun _ _ ↦ Matrix.transpose_add _ _
        map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ } := by rfl

@[simp]
theorem transposeLinearMap_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    transposeLinearMap X = Xᵀ := by rfl

/-- The `4 × 4` matrix representing `X ↦ Xᵀ` (swaps rows/columns `1` and `2`). -/
def transposeRepMatrix : Matrix (Fin 4) (Fin 4) ℂ := toFourByFourMatrix transposeLinearMap

theorem transposeRepMatrix_def :
    transposeRepMatrix = toFourByFourMatrix transposeLinearMap := by rfl

@[simp]
theorem transposeRepMatrix_mul_self : transposeRepMatrix * transposeRepMatrix = 1 := by
  rw [transposeRepMatrix_def, ← toFourByFourMatrix_comp,
    show transposeLinearMap.comp transposeLinearMap = LinearMap.id by ext X i j; simp,
    toFourByFourMatrix_id]

@[simp]
theorem transposeRepMatrix_transpose : transposeRepMatrixᵀ = transposeRepMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [transposeRepMatrix_def, toFourByFourMatrix_apply]

@[simp]
theorem det_transposeRepMatrix : transposeRepMatrix.det = -1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, transposeRepMatrix_def,
    toFourByFourMatrix_apply, Fin.succAbove]

theorem transposeRepMatrix_congruence :
    transposeRepMatrixᵀ * J_neg_one * transposeRepMatrix = J_neg_one := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [transposeRepMatrix_def, toFourByFourMatrix_apply, J_neg_one_def, ofBlocks_def,
      Matrix.mul_apply, Fin.sum_univ_four, finSumFinEquiv, Fin.addCases]

/-- The third converter family (`rank (topLeft M) = 1`, `det M = +q`), obtained by
post-composing Family (I) or Family (II) with matrix transposition. -/
def InFamilyIII (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  InFamilyI q (transposeRepMatrix * M) ∨ InFamilyII q (transposeRepMatrix * M)

theorem InFamilyIII_def (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    InFamilyIII q M =
      (InFamilyI q (transposeRepMatrix * M) ∨ InFamilyII q (transposeRepMatrix * M)) := by rfl

@[simp]
theorem InFamilyIII_iff (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    InFamilyIII q M ↔
      InFamilyI q (transposeRepMatrix * M) ∨ InFamilyII q (transposeRepMatrix * M) := Iff.rfl

theorem congruence_of_inFamilyI {q : ℂ} (hq : q ≠ 0) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyI q M) : Mᵀ * J_neg_one * M = J_q q := by
  rcases hM with ⟨G, α, β, γ, hG, hacc, rfl⟩
  rw [congruence_iff_blockSystem, familyIMatrix_def, topLeft_ofBlocks, topRight_ofBlocks,
    botLeft_ofBlocks, botRight_ofBlocks]
  refine ⟨by simp, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have hDB : !![γ * G 0 0, -γ * G 0 1 / q; γ * G 1 0, -γ * G 1 1 / q] -
        α • !![-β * G 0 0, β * G 0 1 / q; -β * G 1 0, β * G 1 1 / q] =
        (α * β + γ) • (G * !![1, 0; 0, -1 / q]) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hlhs : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
        Gᵀ * blockE * Y - (α • G)ᵀ * blockE * X = Gᵀ * blockE * (Y - α • X) := fun X Y ↦ by
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul]
    rw [hlhs, hDB, Matrix.mul_smul, ← Matrix.mul_assoc, transpose_mul_blockE_mul,
      Matrix.smul_mul, smul_smul, hacc, show (-q / G.det) * G.det = -q by field_simp [hG]]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hq]

theorem det_of_inFamilyI {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : InFamilyI q M) :
    M.det = -q := by
  rcases hM with ⟨G, α, β, γ, hG, hacc, rfl⟩
  rw [familyIMatrix_def, det_ofBlocks_botLeft_smul]
  have hDB : !![γ * G 0 0, -γ * G 0 1 / q; γ * G 1 0, -γ * G 1 1 / q] -
      α • !![-β * G 0 0, β * G 0 1 / q; -β * G 1 0, β * G 1 1 / q] =
      (α * β + γ) • (G * !![1, 0; 0, -1 / q]) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hDB, hacc, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    show (!![(1 : ℂ), 0; 0, -1 / q]).det = -1 / q by simp [Matrix.det_fin_two]]
  by_cases hq : q = 0
  · subst hq; simp
  · field_simp [hG, hq]

theorem topLeft_det_ne_zero_of_inFamilyI {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyI q M) : (topLeft M).det ≠ 0 := by
  rcases hM with ⟨G, α, β, γ, hG, -, rfl⟩; simpa using hG

theorem isDetConverter_of_inFamilyI {q : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hφ : InFamilyI q (toFourByFourMatrix φ)) : IsDetConverter 2 q φ :=
  (congruence_iff_detConverter hq φ).mpr (congruence_of_inFamilyI hq hφ)

theorem congruence_of_inFamilyII {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyII q M) : Mᵀ * J_neg_one * M = J_q q := by
  rcases hM with ⟨G, μ, hG, rfl⟩
  rw [congruence_iff_blockSystem, familyIIMatrix_def, topLeft_ofBlocks, topRight_ofBlocks,
    botLeft_ofBlocks, botRight_ofBlocks]
  refine ⟨by simp, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have hB : (G.det)⁻¹ • !![G 0 0 * q, -G 0 1; G 1 0 * q, -G 1 1] =
        (G.det)⁻¹ • (G * !![q, 0; 0, -1]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hB, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, zero_sub, Matrix.mul_smul,
      ← Matrix.mul_assoc, transpose_mul_blockE_mul, Matrix.smul_mul, ← neg_smul, smul_smul,
      neg_mul, inv_mul_cancel₀ hG, neg_one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem det_of_inFamilyII {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : InFamilyII q M) :
    M.det = -q := by
  rcases hM with ⟨G, μ, hG, rfl⟩
  rw [familyIIMatrix_def, det_ofBlocks_topLeft_zero]
  have hB : (G.det)⁻¹ • !![G 0 0 * q, -G 0 1; G 1 0 * q, -G 1 1] =
      (G.det)⁻¹ • (G * !![q, 0; 0, -1]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hB, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    show (!![(q : ℂ), 0; 0, -1]).det = -q by simp [Matrix.det_fin_two]]
  field_simp [hG]

theorem topLeft_eq_zero_of_inFamilyII {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyII q M) : topLeft M = 0 := by
  rcases hM with ⟨G, μ, -, rfl⟩; simp

theorem isDetConverter_of_inFamilyII {q : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hφ : InFamilyII q (toFourByFourMatrix φ)) : IsDetConverter 2 q φ :=
  (congruence_iff_detConverter hq φ).mpr (congruence_of_inFamilyII hφ)

theorem congruence_of_inFamilyIII {q : ℂ} (hq : q ≠ 0) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyIII q M) : Mᵀ * J_neg_one * M = J_q q := by
  set M' := transposeRepMatrix * M
  have hcong' : M'ᵀ * J_neg_one * M' = J_q q :=
    hM.elim (congruence_of_inFamilyI hq) congruence_of_inFamilyII
  rw [show M = transposeRepMatrix * M' by simp [M', ← Matrix.mul_assoc]]
  calc
    (transposeRepMatrix * M')ᵀ * J_neg_one * (transposeRepMatrix * M')
        = M'ᵀ * (transposeRepMatrixᵀ * J_neg_one * transposeRepMatrix) * M' := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = J_q q := by rw [transposeRepMatrix_congruence, hcong']

theorem det_of_inFamilyIII {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : InFamilyIII q M) :
    M.det = q := by
  have hdet' : (transposeRepMatrix * M).det = -q :=
    hM.elim det_of_inFamilyI det_of_inFamilyII
  rw [Matrix.det_mul, det_transposeRepMatrix, neg_one_mul] at hdet'
  exact neg_inj.mp hdet'

private lemma swapRow12_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (transposeRepMatrix * M) i j =
      if i = 1 then M 2 j else if i = 2 then M 1 j else M i j := by
  fin_cases i <;> fin_cases j <;>
    simp [transposeRepMatrix_def, toFourByFourMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four]

theorem topLeft_ne_zero_and_det_zero_of_inFamilyIII {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyIII q M) : topLeft M ≠ 0 ∧ (topLeft M).det = 0 := by
  have hMrel : M = transposeRepMatrix * (transposeRepMatrix * M) := by simp [← Matrix.mul_assoc]
  have hrow0 : ∀ j : Fin 2, topLeft M 0 j = (transposeRepMatrix * M) 0 (Fin.castAdd 2 j) := by
    intro j; conv_lhs => rw [topLeft_apply, hMrel]; rw [swapRow12_apply]; simp
  have hrow1 : ∀ j : Fin 2, topLeft M 1 j = (transposeRepMatrix * M) 2 (Fin.castAdd 2 j) := by
    intro j; conv_lhs => rw [topLeft_apply, hMrel]; rw [swapRow12_apply]; simp
  rcases hM with ⟨G, α, β, γ, hG, -, hEq⟩ | ⟨G, μ, hG, hEq⟩
  · have hA00 : topLeft M 0 0 = G 0 0 := by rw [hrow0, hEq]; rfl
    have hA01 : topLeft M 0 1 = G 0 1 := by rw [hrow0, hEq]; rfl
    have hA10 : topLeft M 1 0 = α * G 0 0 := by
      rw [hrow1, hEq]; simp [familyIMatrix_def, ofBlocks_def, finSumFinEquiv, Fin.addCases]
    have hA11 : topLeft M 1 1 = α * G 0 1 := by
      rw [hrow1, hEq]; simp [familyIMatrix_def, ofBlocks_def, finSumFinEquiv, Fin.addCases]
    refine ⟨fun h0 ↦ hG (by simp [Matrix.det_fin_two,
      show G 0 0 = 0 by rw [← hA00, h0]; rfl, show G 0 1 = 0 by rw [← hA01, h0]; rfl]),
      by rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]; ring⟩
  · have hA00 : topLeft M 0 0 = 0 := by
      rw [hrow0, hEq]; simp [familyIIMatrix_def, ofBlocks_def, finSumFinEquiv, Fin.addCases]
    have hA01 : topLeft M 0 1 = 0 := by
      rw [hrow0, hEq]; simp [familyIIMatrix_def, ofBlocks_def, finSumFinEquiv, Fin.addCases]
    have hA10 : topLeft M 1 0 = G 0 0 := by
      rw [hrow1, hEq]; simp [familyIIMatrix_def, ofBlocks_def, finSumFinEquiv, Fin.addCases]
    have hA11 : topLeft M 1 1 = G 0 1 := by
      rw [hrow1, hEq]; simp [familyIIMatrix_def, ofBlocks_def, finSumFinEquiv, Fin.addCases]
    refine ⟨fun h0 ↦ hG (by simp [Matrix.det_fin_two,
      show G 0 0 = 0 by rw [← hA10, h0]; rfl, show G 0 1 = 0 by rw [← hA11, h0]; rfl]),
      by rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]; ring⟩

theorem isDetConverter_of_inFamilyIII {q : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hφ : InFamilyIII q (toFourByFourMatrix φ)) : IsDetConverter 2 q φ :=
  (congruence_iff_detConverter hq φ).mpr (congruence_of_inFamilyIII hq hφ)

theorem disjoint_familyI_familyII (q : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ¬ (InFamilyI q M ∧ InFamilyII q M) := by
  rintro ⟨hI, hII⟩
  have h1 := topLeft_det_ne_zero_of_inFamilyI hI
  rw [topLeft_eq_zero_of_inFamilyII hII, Matrix.det_zero] at h1
  exact h1 rfl

theorem disjoint_familyI_or_II_familyIII {q : ℂ} (hq : q ≠ 0) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ¬ ((InFamilyI q M ∨ InFamilyII q M) ∧ InFamilyIII q M) := by
  rintro ⟨h12, hIII⟩
  have hdet12 : M.det = -q := h12.elim det_of_inFamilyI det_of_inFamilyII
  rw [det_of_inFamilyIII hIII] at hdet12
  exact hq (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hdet12))

end Families

/-! ### 5. Proof of the repaired 2 × 2 classification (Theorem 2.2) -/

section Classification

private lemma skew_of_blockEq1 {A C : Matrix (Fin 2) (Fin 2) ℂ}
    (h : Aᵀ * blockE * C - Cᵀ * blockE * A = 0) :
    (Aᵀ * blockE * C)ᵀ = -(Aᵀ * blockE * C) := by
  have hEq : Cᵀ * blockE * A = Aᵀ * blockE * C := (sub_eq_zero.mp h).symm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, blockE_transpose, Matrix.transpose_transpose]
  simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hEq]

private lemma mul_blockE_mul_transpose_mul (G X : Matrix (Fin 2) (Fin 2) ℂ) :
    (G * blockE) * (Gᵀ * blockE * X) = (-G.det) • X := by
  calc
    (G * blockE) * (Gᵀ * blockE * X) = ((G * blockE * Gᵀ) * blockE) * X := by
      simp only [Matrix.mul_assoc]
    _ = ((G.det • blockE) * blockE) * X := by rw [mul_blockE_mul_transpose]
    _ = (-G.det) • X := by simp [blockE_mul_blockE]

private lemma case_det_ne_zero {q : ℂ} (hq : q ≠ 0) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hcong : Mᵀ * J_neg_one * M = J_q q) (hG : (topLeft M).det ≠ 0) :
    InFamilyI q M := by
  set G := topLeft M; set B := topRight M; set C := botLeft M; set D := botRight M
  obtain ⟨hc1, hc2, hc3⟩ := (congruence_iff_blockSystem q M).mp hcong
  obtain ⟨l, hl⟩ := skew_symm_fin_two_eq_smul_blockE (skew_of_blockEq1 hc1)
  set α : ℂ := l / G.det
  have hC : C = α • G := by
    have hmul := congrArg ((G * blockE) * ·) hl
    rw [mul_blockE_mul_transpose_mul, Matrix.mul_smul, Matrix.mul_assoc,
      blockE_mul_blockE, Matrix.mul_neg, Matrix.mul_one, smul_neg] at hmul
    have hinv := congrArg ((-G.det)⁻¹ • ·) hmul
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hG), one_smul, smul_neg, inv_neg, neg_smul,
      neg_neg, smul_smul, show G.det⁻¹ * l = α by simp [α, div_eq_mul_inv, mul_comm]] at hinv
    exact hinv
  have hc3' : Gᵀ * blockE * (D - α • B) = blockQ q := by
    have h1 : (α • G)ᵀ * blockE * B = α • (Gᵀ * blockE * B) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul]
    rw [Matrix.mul_sub, Matrix.mul_smul, ← h1, ← hC]
    exact hc3
  have hDB : D - α • B = -(G.det)⁻¹ • (G * blockE * blockQ q) := by
    have hmul := congrArg ((G * blockE) * ·) hc3'
    rw [mul_blockE_mul_transpose_mul] at hmul
    have hinv := congrArg ((-G.det)⁻¹ • ·) hmul
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hG), one_smul, inv_neg, neg_smul,
      Matrix.mul_assoc] at hinv
    simpa [neg_smul, Matrix.mul_assoc] using hinv
  have hD_eq : D = α • B - (G.det)⁻¹ • (G * blockE * blockQ q) := by
    have h := congrArg (· + α • B) hDB
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, neg_smul] using h
  let Ginv : Matrix (Fin 2) (Fin 2) ℂ := -(G.det)⁻¹ • (blockE * Gᵀ * blockE)
  let K : Matrix (Fin 2) (Fin 2) ℂ := Ginv * B
  have hGK : G * K = B := by
    rw [← Matrix.mul_assoc, mul_inv_right_of_det_ne_zero hG, Matrix.one_mul]
  have hskewDB : (Dᵀ * blockE * B)ᵀ = -(Dᵀ * blockE * B) := skew_of_blockEq1 hc2
  have hskewRem : ((blockQ q)ᵀ * K)ᵀ = -((blockQ q)ᵀ * K) := by
    have hterm : (G * blockE * blockQ q)ᵀ * blockE * B = G.det • ((blockQ q)ᵀ * K) := by
      calc
        (G * blockE * blockQ q)ᵀ * blockE * B
            = (blockQ q)ᵀ * (-blockE) * (Gᵀ * blockE * (G * K)) := by
              rw [hGK, Matrix.transpose_mul, Matrix.transpose_mul, blockE_transpose]
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (blockQ q)ᵀ * (-blockE) * ((Gᵀ * blockE * G) * K) := by simp only [Matrix.mul_assoc]
        _ = (blockQ q)ᵀ * (-blockE) * ((G.det • blockE) * K) := by
              rw [transpose_mul_blockE_mul]
        _ = G.det • ((blockQ q)ᵀ * ((-blockE) * blockE) * K) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = G.det • ((blockQ q)ᵀ * K) := by simp
    have hsub : Dᵀ * blockE * B = (α * B.det) • blockE - (blockQ q)ᵀ * K := by
      rw [hD_eq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, transpose_mul_blockE_mul B, hterm, smul_smul, smul_smul,
        inv_mul_cancel₀ hG, one_smul]
    have hKeq : (blockQ q)ᵀ * K = (α * B.det) • blockE - Dᵀ * blockE * B := by rw [hsub]; abel
    rw [hKeq, Matrix.transpose_sub, Matrix.transpose_smul, blockE_transpose, hskewDB, smul_neg,
      sub_neg_eq_add]
    abel
  obtain ⟨β, hβ⟩ := skew_symm_fin_two_eq_smul_blockE hskewRem
  let Qinv : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1 / q, 0]
  have hQinv : Qinv * (blockQ q)ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qinv, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hq]
  have hK : K = !![-β, 0; 0, β / q] := by
    have hmul := congrArg (Qinv * ·) hβ
    rw [← Matrix.mul_assoc, hQinv, Matrix.one_mul, Matrix.mul_smul] at hmul
    rw [hmul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Qinv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
  have hB : B = !![-β * G 0 0, β * G 0 1 / q; -β * G 1 0, β * G 1 1 / q] := by
    rw [← hGK, hK]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  set γ : ℂ := -q / G.det - α * β
  have hD : D = !![γ * G 0 0, -γ * G 0 1 / q; γ * G 1 0, -γ * G 1 1 / q] := by
    rw [hD_eq, hB]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hG, hq] <;> ring
  refine ⟨G, α, β, γ, hG, by ring, ?_⟩
  rw [familyIMatrix_def, ← hC, ← hB, ← hD]
  exact (ofBlocks_eta M).symm

private lemma case_topLeft_zero {q : ℂ} (hq : q ≠ 0) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hcong : Mᵀ * J_neg_one * M = J_q q) (hA : topLeft M = 0) :
    InFamilyII q M := by
  set B := topRight M; set G := botLeft M; set D := botRight M
  obtain ⟨_, hc2, hc3⟩ := (congruence_iff_blockSystem q M).mp hcong
  rw [hA, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, zero_sub] at hc3
  have hc3pos : Gᵀ * blockE * B = -blockQ q := neg_eq_iff_eq_neg.mp hc3
  have hdetGB : G.det * B.det = -q := by
    have hdet := congrArg Matrix.det hc3pos
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_blockE, mul_one,
      Matrix.det_neg, Fintype.card_fin, det_blockQ] at hdet
    simpa using hdet
  have hG : G.det ≠ 0 := fun h0 ↦ hq (neg_eq_zero.mp (by rw [← hdetGB, h0, zero_mul]))
  have hBdet : B.det ≠ 0 := fun h0 ↦ hq (neg_eq_zero.mp (by rw [← hdetGB, h0, mul_zero]))
  have hB : B = (G.det)⁻¹ • !![G 0 0 * q, -G 0 1; G 1 0 * q, -G 1 1] := by
    have hmul := congrArg ((G * blockE) * ·) hc3pos
    rw [mul_blockE_mul_transpose_mul, Matrix.mul_neg] at hmul
    have hinv := congrArg ((-G.det)⁻¹ • ·) hmul
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hG), one_smul, smul_neg,
      inv_neg, neg_smul, neg_neg, Matrix.mul_assoc] at hinv
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let Binv : Matrix (Fin 2) (Fin 2) ℂ := -(B.det)⁻¹ • (blockE * Bᵀ * blockE)
  have hBBinv : B * Binv = 1 := mul_inv_right_of_det_ne_zero hBdet
  let X : Matrix (Fin 2) (Fin 2) ℂ := D * Binv
  have hXB : X * B = D := by
    rw [Matrix.mul_assoc, inv_left_mul_of_det_ne_zero hBdet, Matrix.mul_one]
  have hcomm : Xᵀ * blockE = blockE * X := by
    have hc2' : Dᵀ * blockE * B = Bᵀ * blockE * D := sub_eq_zero.mp hc2
    rw [← hXB] at hc2'
    have hc2'' : Bᵀ * (Xᵀ * blockE) * B = Bᵀ * (blockE * X) * B := by
      simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hc2'
    have hL := congrArg (Binvᵀ * ·) hc2''
    have hBT : Binvᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, hBBinv, Matrix.transpose_one]
    simp only [← Matrix.mul_assoc] at hL
    rw [hBT, Matrix.one_mul, Matrix.one_mul] at hL
    have hR := congrArg (· * Binv) hL
    simpa only [Matrix.mul_assoc, hBBinv, Matrix.mul_one] using hR
  obtain ⟨μ, hμ⟩ := comm_blockE_eq_smul_one hcomm
  have hD : D = μ • B := by rw [← hXB, hμ, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨G, μ, hG, ?_⟩
  rw [familyIIMatrix_def, ← hB, ← hD, ← hA]
  exact (ofBlocks_eta M).symm

private lemma case_rank_one {q : ℂ} (hq : q ≠ 0) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hcong : Mᵀ * J_neg_one * M = J_q q)
    (hAne : topLeft M ≠ 0) (hAdet : (topLeft M).det = 0) :
    InFamilyIII q M := by
  set A := topLeft M; set B := topRight M; set C := botLeft M; set D := botRight M
  obtain ⟨hc1, _, hc3⟩ := (congruence_iff_blockSystem q M).mp hcong
  obtain ⟨l, hl⟩ := skew_symm_fin_two_eq_smul_blockE (skew_of_blockEq1 hc1)
  have hl0 : l = 0 := by
    have hdet := congrArg Matrix.det hl
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hAdet, zero_mul, zero_mul,
      Matrix.det_smul, Fintype.card_fin, det_blockE, mul_one] at hdet
    exact sq_eq_zero_iff.mp (by simpa [sq] using hdet.symm)
  have hAEC : Aᵀ * blockE * C = 0 := by rw [hl, hl0, zero_smul]
  set M' := transposeRepMatrix * M
  have hcong' : M'ᵀ * J_neg_one * M' = J_q q := by
    calc
      M'ᵀ * J_neg_one * M'
          = Mᵀ * (transposeRepMatrixᵀ * J_neg_one * transposeRepMatrix) * M := by
            simp [M', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J_q q := by rw [transposeRepMatrix_congruence, hcong]
  have hA'00 : topLeft M' 0 0 = A 0 0 := by simp [M', swapRow12_apply, A]
  have hA'01 : topLeft M' 0 1 = A 0 1 := by simp [M', swapRow12_apply, A]
  have hA'10 : topLeft M' 1 0 = C 0 0 := by simp [M', swapRow12_apply, C]
  have hA'11 : topLeft M' 1 1 = C 0 1 := by simp [M', swapRow12_apply, C]
  have hEnt : ∀ i j : Fin 2, (Aᵀ * blockE * C) i j = 0 := fun i j ↦ by rw [hAEC]; rfl
  have e00 : A 0 0 * C 1 0 - A 1 0 * C 0 0 = 0 := by
    have h := hEnt 0 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
  have e01 : A 0 0 * C 1 1 - A 1 0 * C 0 1 = 0 := by
    have h := hEnt 0 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
  have e10 : A 0 1 * C 1 0 - A 1 1 * C 0 0 = 0 := by
    have h := hEnt 1 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
  have e11 : A 0 1 * C 1 1 - A 1 1 * C 0 1 = 0 := by
    have h := hEnt 1 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
  by_cases hrow0 : A 0 0 = 0 ∧ A 0 1 = 0
  · rcases hrow0 with ⟨h00, h01⟩
    rw [h00, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at e00 e01
    rw [h01, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at e10 e11
    have hrow1nz : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
      by_contra hno; push Not at hno
      exact hAne (by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, hno.1, hno.2])
    have hC00 : C 0 0 = 0 := by rcases hrow1nz with h | h <;> simp_all
    have hC01 : C 0 1 = 0 := by rcases hrow1nz with h | h <;> simp_all
    have hA'0 : topLeft M' = 0 := by
      ext i j; fin_cases i <;> fin_cases j
      · exact hA'00.trans h00
      · exact hA'01.trans h01
      · exact hA'10.trans hC00
      · exact hA'11.trans hC01
    exact Or.inr (case_topLeft_zero hq hcong' hA'0)
  · have hA'det : (topLeft M').det ≠ 0 := by
      intro hdet'
      rw [Matrix.det_fin_two, hA'00, hA'01, hA'10, hA'11] at hdet'
      have hAdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
        simpa [Matrix.det_fin_two] using hAdet
      have hCm : ∃ m : ℂ, C = m • A := by
        by_cases ha00 : A 0 0 ≠ 0
        · refine ⟨C 0 0 / A 0 0, ?_⟩
          have h11 : A 0 0 * C 1 1 = C 0 0 * A 1 1 := mul_left_cancel₀ ha00
            (by linear_combination A 0 0 * e01 + A 1 0 * hdet' - C 0 0 * hAdet')
          have hsc : ∀ i j : Fin 2, A 0 0 * C i j = C 0 0 * A i j := fun i j ↦ by
            fin_cases i <;> fin_cases j
            · exact (by ring : A 0 0 * C 0 0 = C 0 0 * A 0 0)
            · exact (by linear_combination hdet' : A 0 0 * C 0 1 = C 0 0 * A 0 1)
            · exact (by linear_combination e00 : A 0 0 * C 1 0 = C 0 0 * A 1 0)
            · exact h11
          ext i j; apply mul_left_cancel₀ ha00; simp only [Matrix.smul_apply, smul_eq_mul]
          rw [hsc i j, ← mul_assoc, mul_div_cancel₀ _ ha00]
        · have ha01 : A 0 1 ≠ 0 := fun h01 ↦ hrow0 ⟨not_not.mp ha00, h01⟩
          refine ⟨C 0 1 / A 0 1, ?_⟩
          have h10 : A 0 1 * C 1 0 = C 0 1 * A 1 0 := mul_left_cancel₀ ha01
            (by linear_combination A 0 1 * e10 - A 1 1 * hdet' + C 0 1 * hAdet')
          have hsc : ∀ i j : Fin 2, A 0 1 * C i j = C 0 1 * A i j := fun i j ↦ by
            fin_cases i <;> fin_cases j
            · exact (by linear_combination -hdet' : A 0 1 * C 0 0 = C 0 1 * A 0 0)
            · exact (by ring : A 0 1 * C 0 1 = C 0 1 * A 0 1)
            · exact h10
            · exact (by linear_combination e11 : A 0 1 * C 1 1 = C 0 1 * A 1 1)
          ext i j; apply mul_left_cancel₀ ha01; simp only [Matrix.smul_apply, smul_eq_mul]
          rw [hsc i j, ← mul_assoc, mul_div_cancel₀ _ ha01]
      obtain ⟨m, hm⟩ := hCm
      have hc3' : Aᵀ * blockE * (D - m • B) = blockQ q := by
        have h1 : (m • A)ᵀ * blockE * B = m • (Aᵀ * blockE * B) := by
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul]
        rw [Matrix.mul_sub, Matrix.mul_smul, ← h1, ← hm]
        exact hc3
      have hdetQ := congrArg Matrix.det hc3'
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hAdet, zero_mul, zero_mul,
        det_blockQ] at hdetQ
      exact hq (neg_eq_zero.mp hdetQ.symm)
    exact Or.inl (case_det_ne_zero hq hcong' hA'det)

/-- Complete congruence classification of `Mᵀ * J(-1) * M = J(q)` into the three disjoint
families for `q ≠ 0`. -/
theorem twoByTwo_congruence_iff {q : ℂ} (hq : q ≠ 0) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Mᵀ * J_neg_one * M = J_q q ↔
      InFamilyI q M ∨ InFamilyII q M ∨ InFamilyIII q M := by
  refine ⟨fun hcong ↦ ?_, fun h ↦ ?_⟩
  · by_cases hG : (topLeft M).det ≠ 0
    · exact Or.inl (case_det_ne_zero hq hcong hG)
    · by_cases hA0 : topLeft M = 0
      · exact Or.inr (Or.inl (case_topLeft_zero hq hcong hA0))
      · exact Or.inr (Or.inr (case_rank_one hq hcong hA0 (not_not.mp hG)))
  · rcases h with hI | hII | hIII
    · exact congruence_of_inFamilyI hq hI
    · exact congruence_of_inFamilyII hII
    · exact congruence_of_inFamilyIII hq hIII

/-- Sharp repair of Theorem 2.2 (`\label{th0}`): complete classification of `IsDetConverter 2 q φ`
for `q ≠ 0` into Family (I), Family (II), and the transposition-induced Family (III). -/
theorem twoByTwo_detConverter_iff {q : ℂ} (hq : q ≠ 0)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    IsDetConverter 2 q φ ↔
      InFamilyI q (toFourByFourMatrix φ) ∨
      InFamilyII q (toFourByFourMatrix φ) ∨
      InFamilyIII q (toFourByFourMatrix φ) :=
  (congruence_iff_detConverter hq φ).trans (twoByTwo_congruence_iff hq (toFourByFourMatrix φ))

/-- Equivalent classification without assuming `Function.Injective φ` a priori (`q ≠ 0`). -/
theorem twoByTwo_forall_qPermanent_eq_det_iff {q : ℂ} (hq : q ≠ 0)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.qPermanent q = (φ X).det) ↔
      InFamilyI q (toFourByFourMatrix φ) ∨
      InFamilyII q (toFourByFourMatrix φ) ∨
      InFamilyIII q (toFourByFourMatrix φ) :=
  (congruence_iff_forall_qPermanent_eq_det q φ).trans
    (twoByTwo_congruence_iff hq (toFourByFourMatrix φ))

/-- Component-restricted repair of Theorem 2.2: on the `det M = -q` component, converters
belong precisely to Family (I) or Family (II). -/
theorem twoByTwo_detConverter_of_det_eq_neg_iff {q : ℂ} (hq : q ≠ 0)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    (IsDetConverter 2 q φ ∧ (toFourByFourMatrix φ).det = -q) ↔
      InFamilyI q (toFourByFourMatrix φ) ∨ InFamilyII q (toFourByFourMatrix φ) := by
  refine ⟨fun ⟨hconv, hdet⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (twoByTwo_detConverter_iff hq φ).mp hconv with hI | hII | hIII
    · exact Or.inl hI
    · exact Or.inr hII
    · rw [det_of_inFamilyIII hIII] at hdet
      exact absurd (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hdet)) hq
  · rcases h with hI | hII
    · exact ⟨isDetConverter_of_inFamilyI hq hI, det_of_inFamilyI hI⟩
    · exact ⟨isDetConverter_of_inFamilyII hq hII, det_of_inFamilyII hII⟩

/-- Rank-restricted repair of Theorem 2.2: excluding `rank (topLeft M) = 1` characterizes
Family (I) and Family (II). -/
theorem twoByTwo_detConverter_of_topLeft_rank_ne_one_iff {q : ℂ} (hq : q ≠ 0)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    (IsDetConverter 2 q φ ∧ (topLeft (toFourByFourMatrix φ)).rank ≠ 1) ↔
      InFamilyI q (toFourByFourMatrix φ) ∨ InFamilyII q (toFourByFourMatrix φ) := by
  refine ⟨fun ⟨hconv, hrank⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (twoByTwo_detConverter_iff hq φ).mp hconv with hI | hII | hIII
    · exact Or.inl hI
    · exact Or.inr hII
    · exact absurd
        ((fin_two_rank_eq_one_iff _).mpr (topLeft_ne_zero_and_det_zero_of_inFamilyIII hIII)) hrank
  · rcases h with hI | hII
    · refine ⟨isDetConverter_of_inFamilyI hq hI, ?_⟩
      rw [(fin_two_rank_eq_two_iff _).mpr (topLeft_det_ne_zero_of_inFamilyI hI)]; decide
    · refine ⟨isDetConverter_of_inFamilyII hq hII, ?_⟩
      rw [(fin_two_rank_eq_zero_iff _).mpr (topLeft_eq_zero_of_inFamilyII hII)]; decide

theorem topLeft_rank_eq_two_of_inFamilyI {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyI q M) : (topLeft M).rank = 2 :=
  (fin_two_rank_eq_two_iff _).mpr (topLeft_det_ne_zero_of_inFamilyI hM)

theorem topLeft_rank_eq_zero_of_inFamilyII {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyII q M) : (topLeft M).rank = 0 :=
  (fin_two_rank_eq_zero_iff _).mpr (topLeft_eq_zero_of_inFamilyII hM)

theorem topLeft_rank_eq_one_of_inFamilyIII {q : ℂ} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : InFamilyIII q M) : (topLeft M).rank = 1 :=
  (fin_two_rank_eq_one_iff _).mpr (topLeft_ne_zero_and_det_zero_of_inFamilyIII hM)

end Classification

/-! ### 6. Counterexample and disproof of the literal two-family claim -/

section ErratumCounterexample

/-- Explicit `rank A = 1` converter `!![x, y; z, t] ↦ !![x, -q * z; y, t]`. -/
def counterexampleConverter (q : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := !![X 0 0, -q * X 1 0; X 0 1, X 1 1]
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c X := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]

theorem counterexampleConverter_def (q : ℂ) :
    counterexampleConverter q =
      { toFun := fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ !![X 0 0, -q * X 1 0; X 0 1, X 1 1]
        map_add' := fun X Y ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
        map_smul' := fun c X ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm] } := by rfl

@[simp]
theorem counterexampleConverter_apply (q : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    counterexampleConverter q X = !![X 0 0, -q * X 1 0; X 0 1, X 1 1] := by rfl

theorem counterexample_isDetConverter {q : ℂ} (hq : q ≠ 0) :
    IsDetConverter 2 q (counterexampleConverter q) := by
  rw [isDetConverter_iff]
  refine ⟨fun X Y hXY ↦ ?_, fun X ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j
    · simpa using congrFun (congrFun hXY 0) 0
    · simpa using congrFun (congrFun hXY 1) 0
    · exact mul_left_cancel₀ (neg_ne_zero.mpr hq)
        (by simpa using congrFun (congrFun hXY 0) 1)
    · simpa using congrFun (congrFun hXY 1) 1
  · rw [Matrix.qPermanent_fin_two, counterexampleConverter_apply, Matrix.det_fin_two]
    simp; ring

theorem counterexample_inFamilyIII {q : ℂ} (hq : q ≠ 0) :
    InFamilyIII q (toFourByFourMatrix (counterexampleConverter q)) := by
  rw [InFamilyIII_iff]
  refine Or.inl ⟨1, 0, 0, -q, by simp, by simp, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [familyIMatrix_def, ofBlocks_def, finSumFinEquiv, Fin.addCases, swapRow12_apply,
      toFourByFourMatrix_apply, div_self hq]

theorem counterexample_not_inFamilyI (q : ℂ) :
    ¬ InFamilyI q (toFourByFourMatrix (counterexampleConverter q)) := fun hI ↦
  topLeft_det_ne_zero_of_inFamilyI hI (by simp [Matrix.det_fin_two, toFourByFourMatrix_apply])

theorem counterexample_not_inFamilyII (q : ℂ) :
    ¬ InFamilyII q (toFourByFourMatrix (counterexampleConverter q)) := by
  intro hII
  have h00 := congrFun (congrFun (topLeft_eq_zero_of_inFamilyII hII) 0) 0
  simp [toFourByFourMatrix_apply] at h00

theorem counterexample_blocks_singular {q : ℂ} (hq : q ≠ 0) :
    let M := toFourByFourMatrix (counterexampleConverter q)
    M.det = q ∧ (topLeft M).rank = 1 ∧ (topRight M).det = 0 ∧ (botRight M).det = 0 :=
  ⟨det_of_inFamilyIII (counterexample_inFamilyIII hq),
    topLeft_rank_eq_one_of_inFamilyIII (counterexample_inFamilyIII hq),
    by simp [Matrix.det_fin_two, toFourByFourMatrix_apply],
    by simp [Matrix.det_fin_two, toFourByFourMatrix_apply]⟩

/-- Refutation of the literal two-family claim in Theorem 2.2 (`\label{th0}`) for any `q ≠ 0`. -/
theorem not_th0_literal_at {q : ℂ} (hq : q ≠ 0) :
    ¬ ∀ φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsDetConverter 2 q φ ↔
        InFamilyI q (toFourByFourMatrix φ) ∨ InFamilyII q (toFourByFourMatrix φ) := fun h ↦
  ((h (counterexampleConverter q)).mp (counterexample_isDetConverter hq)).elim
    (counterexample_not_inFamilyI q) (counterexample_not_inFamilyII q)

/-- Refutation of the literal two-family claim in Theorem 2.2 (`\label{th0}`). -/
theorem not_th0_literal :
    ¬ ∀ (q : ℂ), q ≠ 0 →
      ∀ φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        IsDetConverter 2 q φ ↔
          InFamilyI q (toFourByFourMatrix φ) ∨ InFamilyII q (toFourByFourMatrix φ) := fun h ↦
  not_th0_literal_at one_ne_zero (h 1 one_ne_zero)

end ErratumCounterexample

/-! ### 7. Extension to general conversion `Per_q(X) = Per_{q'}(φ(X))` (Remark 2.3) -/

section GeneralConversion

/-- Canonical linear equivalence converting `det` to `qPermanent q'` for `q' ≠ 0`,
scaling the `(0, 1)` entry by `-q'⁻¹`. -/
noncomputable def detToQPermEquiv (q' : ℂ) (hq' : q' ≠ 0) :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := !![X 0 0, -q'⁻¹ * X 0 1; X 1 0, X 1 1]
  invFun Y := !![Y 0 0, -q' * Y 0 1; Y 1 0, Y 1 1]
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c X := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]
  left_inv X := by ext i j; fin_cases i <;> fin_cases j <;> simp [hq']
  right_inv Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [hq']

theorem detToQPermEquiv_def (q' : ℂ) (hq' : q' ≠ 0) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    detToQPermEquiv q' hq' X = !![X 0 0, -q'⁻¹ * X 0 1; X 1 0, X 1 1] := by rfl

@[simp]
theorem detToQPermEquiv_apply (q' : ℂ) (hq' : q' ≠ 0) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    detToQPermEquiv q' hq' X i j = !![X 0 0, -q'⁻¹ * X 0 1; X 1 0, X 1 1] i j := by rfl

@[simp]
theorem detToQPermEquiv_symm_apply (q' : ℂ) (hq' : q' ≠ 0) (Y : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    (detToQPermEquiv q' hq').symm Y i j = !![Y 0 0, -q' * Y 0 1; Y 1 0, Y 1 1] i j := by rfl

theorem detToQPermEquiv_qPermanent {q' : ℂ} (hq' : q' ≠ 0) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (detToQPermEquiv q' hq' X).qPermanent q' = X.det := by
  rw [Matrix.qPermanent_fin_two, Matrix.det_fin_two]
  simp only [detToQPermEquiv_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hq']; ring

theorem detToQPermEquiv_symm_det {q' : ℂ} (hq' : q' ≠ 0) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ((detToQPermEquiv q' hq').symm Y).det = Y.qPermanent q' := by
  have h := detToQPermEquiv_qPermanent hq' ((detToQPermEquiv q' hq').symm Y)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

@[simp]
theorem toFourByFourMatrix_detToQPermEquiv_symm (q' : ℂ) (hq' : q' ≠ 0) :
    toFourByFourMatrix (detToQPermEquiv q' hq').symm.toLinearMap =
      Matrix.diagonal ![1, -q', 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toFourByFourMatrix_apply]

theorem isGeneralConverter_iff_isDetConverter {q q' : ℂ} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    IsGeneralConverter 2 q q' φ ↔
      IsDetConverter 2 q ((detToQPermEquiv q' hq').symm.toLinearMap.comp φ) := by
  rw [isGeneralConverter_iff, isDetConverter_iff]
  have hdet : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (((detToQPermEquiv q' hq').symm.toLinearMap.comp φ) X).det =
        (φ X).qPermanent q' := fun X ↦ detToQPermEquiv_symm_det hq' (φ X)
  simp only [hdet]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hcong := (congruence_iff_forall_qPermanent_eq_det q
    ((detToQPermEquiv q' hq').symm.toLinearMap.comp φ)).mp fun X ↦ by rw [hdet]; exact h X
  rw [function_injective_iff_det_ne_zero]
  exact (injective_of_congruence hq hcong).2

theorem isGeneralConverter_iff_congruence {q q' : ℂ} (hq' : q' ≠ 0)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    IsGeneralConverter 2 q q' φ ↔
      (toFourByFourMatrix φ)ᵀ * J_q q' * toFourByFourMatrix φ = J_q q := by
  set D := Matrix.diagonal ![(1 : ℂ), -q', 1, 1]
  have hDJ : Dᵀ * J_neg_one * D = J_q q' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, J_neg_one_def, J_q_def, ofBlocks_def, Matrix.mul_apply, Fin.sum_univ_four,
        finSumFinEquiv, Fin.addCases]
  have heq :
      (toFourByFourMatrix ((detToQPermEquiv q' hq').symm.toLinearMap.comp φ))ᵀ * J_neg_one *
          toFourByFourMatrix ((detToQPermEquiv q' hq').symm.toLinearMap.comp φ) =
        (toFourByFourMatrix φ)ᵀ * J_q q' * toFourByFourMatrix φ := by
    rw [toFourByFourMatrix_comp, toFourByFourMatrix_detToQPermEquiv_symm]
    calc
      (D * toFourByFourMatrix φ)ᵀ * J_neg_one * (D * toFourByFourMatrix φ)
          = (toFourByFourMatrix φ)ᵀ * (Dᵀ * J_neg_one * D) * toFourByFourMatrix φ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (toFourByFourMatrix φ)ᵀ * J_q q' * toFourByFourMatrix φ := by rw [hDJ]
  rw [isGeneralConverter_iff, ← heq, ← congruence_iff_forall_qPermanent_eq_det]
  refine forall_congr' fun X ↦ ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, detToQPermEquiv_symm_det]

/-- Repaired classification for general converters `Per_q(X) = Per_{q'}(φ(X))` (`Remark 2.3`). -/
theorem twoByTwo_generalConverter_iff {q q' : ℂ} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    IsGeneralConverter 2 q q' φ ↔
      let M' := Matrix.diagonal ![1, -q', 1, 1] * toFourByFourMatrix φ
      InFamilyI q M' ∨ InFamilyII q M' ∨ InFamilyIII q M' := by
  dsimp only
  rw [isGeneralConverter_iff_isDetConverter hq hq' φ, twoByTwo_detConverter_iff hq,
    toFourByFourMatrix_comp, toFourByFourMatrix_detToQPermEquiv_symm]

end GeneralConversion

/-! ### 8. Concrete non-vacuity witnesses -/

section NonVacuity

/-- Non-vacuity witness in Family (I) for any `q ≠ 0` using `G = !![1, 1; 0, 1]` and
`α = 1, β = 1, γ = -1 - q`. -/
theorem witness_familyI_param {q : ℂ} (hq : q ≠ 0) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let M := familyIMatrix q G 1 1 (-1 - q)
    InFamilyI q M ∧ IsDetConverter 2 q (ofFourByFourMatrix M) ∧ M.det = -q := by
  dsimp only
  have hG : (!![(1 : ℂ), 1; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
  have hI : InFamilyI q (familyIMatrix q !![1, 1; 0, 1] 1 1 (-1 - q)) :=
    ⟨!![1, 1; 0, 1], 1, 1, -1 - q, by rw [hG]; exact one_ne_zero, by rw [hG]; ring, rfl⟩
  exact ⟨hI, isDetConverter_of_inFamilyI hq (by simpa using hI), det_of_inFamilyI hI⟩

/-- Non-vacuity witness in Family (II) for any `q ≠ 0` using `G = !![0, 1; 1, 0]`, `μ = 2`. -/
theorem witness_familyII_param {q : ℂ} (hq : q ≠ 0) :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let M := familyIIMatrix q G 2
    InFamilyII q M ∧ IsDetConverter 2 q (ofFourByFourMatrix M) ∧ M.det = -q := by
  dsimp only
  have hG : (!![(0 : ℂ), 1; 1, 0]).det = -1 := by simp [Matrix.det_fin_two]
  have hII : InFamilyII q (familyIIMatrix q !![0, 1; 1, 0] 2) :=
    ⟨!![0, 1; 1, 0], 2, by rw [hG]; norm_num, rfl⟩
  exact ⟨hII, isDetConverter_of_inFamilyII hq (by simpa using hII), det_of_inFamilyII hII⟩

/-- Concrete `q = 2` Family (I) witness. -/
theorem witness_familyI_two :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let M := familyIMatrix 2 G 1 1 (-3)
    InFamilyI 2 M ∧ IsDetConverter 2 2 (ofFourByFourMatrix M) ∧ (topLeft M).rank = 2 := by
  have hw := witness_familyI_param (q := 2) (by norm_num)
  have h3 : (-1 - (2 : ℂ)) = -3 := by norm_num
  rw [h3] at hw
  exact ⟨hw.1, hw.2.1, topLeft_rank_eq_two_of_inFamilyI hw.1⟩

/-- Concrete `q = 2` Family (II) witness. -/
theorem witness_familyII_two :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let M := familyIIMatrix 2 G 2
    InFamilyII 2 M ∧ IsDetConverter 2 2 (ofFourByFourMatrix M) ∧ (topLeft M).rank = 0 := by
  have hw := witness_familyII_param (q := 2) (by norm_num)
  exact ⟨hw.1, hw.2.1, topLeft_rank_eq_zero_of_inFamilyII hw.1⟩

/-- Concrete `q = 2` Family (III) witness. -/
theorem witness_familyIII_two :
    IsDetConverter 2 2 (counterexampleConverter 2) ∧
      InFamilyIII 2 (toFourByFourMatrix (counterexampleConverter 2)) ∧
      (topLeft (toFourByFourMatrix (counterexampleConverter 2))).rank = 1 :=
  ⟨counterexample_isDetConverter (by norm_num),
    counterexample_inFamilyIII (by norm_num),
    topLeft_rank_eq_one_of_inFamilyIII (counterexample_inFamilyIII (by norm_num))⟩

/-- Non-vacuity general `(q, q')` witnesses for both Family (I) and Family (II) branches. -/
theorem witness_generalConverter {q q' : ℂ} (hq : q ≠ 0) (hq' : q' ≠ 0) :
    let ψ₁ := (detToQPermEquiv q' hq').toLinearMap.comp
      (ofFourByFourMatrix (familyIMatrix q !![1, 1; 0, 1] 1 1 (-1 - q)))
    let ψ₂ := (detToQPermEquiv q' hq').toLinearMap.comp
      (ofFourByFourMatrix (familyIIMatrix q !![0, 1; 1, 0] 2))
    IsGeneralConverter 2 q q' ψ₁ ∧ IsGeneralConverter 2 q q' ψ₂ := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isGeneralConverter_iff_isDetConverter hq hq',
      show (detToQPermEquiv q' hq').symm.toLinearMap.comp
          ((detToQPermEquiv q' hq').toLinearMap.comp
            (ofFourByFourMatrix (familyIMatrix q !![1, 1; 0, 1] 1 1 (-1 - q)))) =
        ofFourByFourMatrix (familyIMatrix q !![1, 1; 0, 1] 1 1 (-1 - q)) by ext X i j; simp]
    exact (witness_familyI_param hq).2.1
  · rw [isGeneralConverter_iff_isDetConverter hq hq',
      show (detToQPermEquiv q' hq').symm.toLinearMap.comp
          ((detToQPermEquiv q' hq').toLinearMap.comp
            (ofFourByFourMatrix (familyIIMatrix q !![0, 1; 1, 0] 2))) =
        ofFourByFourMatrix (familyIIMatrix q !![0, 1; 1, 0] 2) by ext X i j; simp]
    exact (witness_familyII_param hq).2.1

end NonVacuity

end Papers.arxiv_2605_24349
