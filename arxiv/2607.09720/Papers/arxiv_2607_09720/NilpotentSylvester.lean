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

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift
import Papers.arxiv_2607_09720.Preliminaries

/-!
# The Nilpotent Sylvester Equation and Block-Zero-Extension Analysis

This module formalizes Section 3 (excluding Subsection 3.1) of the manuscript: consistency and
particular Moore–Penrose solutions of the singular Sylvester equation `A₁ * X₁ - X₁ * A₁ = Y₁`
when `A₁` has index-two nilpotency.

## Main declarations

* `Papers.arxiv_2607_09720.kronecker_one_superdiagonalShift_two_sq`,
  `Papers.arxiv_2607_09720.kronecker_one_superdiagonalShift_two_proj_sum`:
  nilpotency `A₁ ^ 2 = 0` and projection sum `A₁ * A₁.pinv + A₁.pinv * A₁ = 1` for
  `A₁ = I ⊗ₖ J₂(0)`.
* `Papers.arxiv_2607_09720.prvaSyl`, `Papers.arxiv_2607_09720.prvaSyl_particular`,
  `Papers.arxiv_2607_09720.prvaSyl_fin`:
  Theorem 3.1 characterizing solvability of `A₁ * X₁ - X₁ * A₁ = Y₁` for
  `A₁ = I ⊗ₖ J₂(0)` by `A₁ * Y₁ + Y₁ * A₁ = 0` with particular solution `A₁.pinv * Y₁`.
* `Papers.arxiv_2607_09720.pinv_fromBlocks_zero`:
  Moore–Penrose pseudoinverse of `fromBlocks A₁₁ 0 0 0`.
* `Papers.arxiv_2607_09720.th3_2_iff`, `Papers.arxiv_2607_09720.th3_2_particular`,
  `Papers.arxiv_2607_09720.th3_2_fin`:
  Theorem 3.2 for `A₁ = fromBlocks (I ⊗ₖ J₂(0)) 0 0 0` with particular solution
  `X₀ = A₁.pinv * Y₁ - J * Y₁ * A₁.pinv`.
* `Papers.arxiv_2607_09720.acca2_iff_mapsTo_ker_range`,
  `Papers.arxiv_2607_09720.one_sub_mul_pinv_mul_eq_zero_iff_mapsTo_ker_range`,
  `Papers.arxiv_2607_09720.toBlocks₂₂_eq_zero_of_acca2`,
  `Papers.arxiv_2607_09720.acca2_iff_toBlocks₂₂_eq_zero_of_acca1`,
  `Papers.arxiv_2607_09720.range_pinv_orthogonal_eq_ker`,
  `Papers.arxiv_2607_09720.range_pinv_orthogonal_eq_ker_general`:
  the valid equivalences and `(range A₁.pinv)ᗮ = ker A₁` from the Remark following Theorem 3.2.
  (Note that the remark's additional claim `(range A₁.pinv)ᗮ ⊆ ker Y₁` fails in general,
  even in Example 3.1 when `Y₁ 0 0 ≠ 0` or `Y₁ 0 2 ≠ 0`.)
* `Papers.arxiv_2607_09720.ex1A₁`, `Papers.arxiv_2607_09720.ex1A₁_def`,
  `Papers.arxiv_2607_09720.ex1J`, `Papers.arxiv_2607_09720.ex1J_def`,
  `Papers.arxiv_2607_09720.ex1A₁_submatrix_finSumFinEquiv`,
  `Papers.arxiv_2607_09720.ex1J_submatrix_finSumFinEquiv`,
  `Papers.arxiv_2607_09720.ex1A₁_pinv`, `Papers.arxiv_2607_09720.ex1_sylvester_iff`,
  `Papers.arxiv_2607_09720.ex1_acca`, `Papers.arxiv_2607_09720.ex1_particular_eq`,
  `Papers.arxiv_2607_09720.ex1_particular_sol`,
  `Papers.arxiv_2607_09720.ex1_source_particular_ne_of_ne_zero`:
  Example 3.1 for `A₁ = J₂(0) ⊕ 0` on `Fin 3`, with the repaired explicit formula for
  `X₀ = A₁.pinv * Y₁ - J * Y₁ * A₁.pinv`.

## Source correspondence

* `Djordjevic_Dincic_Djuric-Manuscript.tex`:
  - Theorem 3.1 (Eq. (32), L447–494):
    `prvaSyl`, `prvaSyl_particular`, `prvaSyl_fin`.
  - Theorem 3.2 (Eq. (34), Eq. (35), Eq. (36), L498–626):
    `th3_2_iff`, `th3_2_particular`, `th3_2_fin`.
  - Remark (L629–631): `acca2_iff_mapsTo_ker_range`, `toBlocks₂₂_eq_zero_of_acca2`,
    `acca2_iff_toBlocks₂₂_eq_zero_of_acca1`, `range_pinv_orthogonal_eq_ker`.
  - Example 3.1 (L634–672): `ex1A₁`, `ex1J`, `ex1_sylvester_iff`, `ex1_acca`,
    `ex1_particular_eq`, `ex1_particular_sol`.

## Formalization notes

* In Example 3.1 (L665–670), the manuscript omits the `(1, 0)` entry `Y₁ 0 0` and
  `(1, 2)` entry `Y₁ 0 2` (in 1-based indexing, `y₁₁` and `y₁₃`) from
  `X₀ = A₁.pinv * Y₁ - J * Y₁ * A₁.pinv`.
  `ex1_particular_eq` and `ex1_particular_sol` record and verify the repaired matrix.
* In the Remark (L629–631), the claimed inclusion `(R(A₁^\dag))^\bot \subset N(Y₁)` fails in
  general (e.g. in Example 3.1 when `y₁₁ ≠ 0` or `y₁₃ ≠ 0`); only the valid claims
  `Y₁(N(A₁)) ⊆ R(A₁)`, `Y₂₂ = 0` (under Eq. (34)), and `(R(A₁^\dag))^\bot = N(A₁)`
  are stated as theorems.
-/

public section

namespace Papers.arxiv_2607_09720

open Matrix
open scoped Kronecker

section NilpotentPureJordanTwo

/-- For any index type `ι` and commutative semiring `R`, `(1 : Matrix ι ι R) ⊗ₖ J₂(0)` has
square zero. -/
theorem kronecker_one_superdiagonalShift_two_sq {ι R : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] :
    ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) ^ 2 = 0 := by
  rw [sq, ← mul_kronecker_mul, Matrix.one_mul, ← sq, superdiagonalShift_two_sq, kronecker_zero]

/-- For `A₁ = (1 : Matrix ι ι R) ⊗ₖ J₂(0)` over a star-ordered field `R`, the two orthogonal
projections `A₁ * A₁.pinv` and `A₁.pinv * A₁` sum to the identity `1`. -/
theorem kronecker_one_superdiagonalShift_two_proj_sum {ι R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype ι] [DecidableEq ι] :
    let A₁ : Matrix (ι × Fin 2) (ι × Fin 2) R :=
      (1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2
    A₁ * A₁.pinv + A₁.pinv * A₁ = 1 := by
  intro A₁
  have hpinv : A₁.pinv = (1 : Matrix ι ι R) ⊗ₖ (TauCeti.superdiagonalShift (A := R) 2)ᵀ := by
    change ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2).pinv = _
    rw [pinv_kronecker, pinv_one, pinv_superdiagonalShift_two]
  have hL : A₁ * A₁.pinv =
      (1 : Matrix ι ι R) ⊗ₖ
        (TauCeti.superdiagonalShift (A := R) 2 * (TauCeti.superdiagonalShift (A := R) 2)ᵀ) := by
    rw [hpinv]
    change ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) *
      ((1 : Matrix ι ι R) ⊗ₖ (TauCeti.superdiagonalShift (A := R) 2)ᵀ) = _
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hR : A₁.pinv * A₁ =
      (1 : Matrix ι ι R) ⊗ₖ
        ((TauCeti.superdiagonalShift (A := R) 2)ᵀ * TauCeti.superdiagonalShift (A := R) 2) := by
    rw [hpinv]
    change ((1 : Matrix ι ι R) ⊗ₖ (TauCeti.superdiagonalShift (A := R) 2)ᵀ) *
      ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) = _
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [hL, hR, ← kronecker_add, superdiagonalShift_two_mul_transpose_add_transpose_mul_self,
    one_kronecker_one]

/-- Particular solution for Theorem 3.1: if `A₁ = I ⊗ₖ J₂(0)` satisfies
`A₁ * Y₁ + Y₁ * A₁ = 0`, then `X₀ = A₁.pinv * Y₁` satisfies `A₁ * X₀ - X₀ * A₁ = Y₁`. -/
theorem prvaSyl_particular {ι R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype ι] [DecidableEq ι]
    {Y₁ : Matrix (ι × Fin 2) (ι × Fin 2) R}
    (hY : ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) * Y₁ +
      Y₁ * ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) = 0) :
    let A₁ : Matrix (ι × Fin 2) (ι × Fin 2) R :=
      (1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2
    A₁ * (A₁.pinv * Y₁) - (A₁.pinv * Y₁) * A₁ = Y₁ := by
  intro A₁
  have hYA : Y₁ * A₁ = -(A₁ * Y₁) := eq_neg_of_add_eq_zero_right hY
  calc A₁ * (A₁.pinv * Y₁) - (A₁.pinv * Y₁) * A₁
      = (A₁ * A₁.pinv) * Y₁ - A₁.pinv * (Y₁ * A₁) := by simp only [Matrix.mul_assoc]
    _ = (A₁ * A₁.pinv) * Y₁ - A₁.pinv * (-(A₁ * Y₁)) := by rw [hYA]
    _ = (A₁ * A₁.pinv) * Y₁ + (A₁.pinv * A₁) * Y₁ := by
        rw [Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc]
    _ = (A₁ * A₁.pinv + A₁.pinv * A₁) * Y₁ := by rw [Matrix.add_mul]
    _ = 1 * Y₁ := by rw [kronecker_one_superdiagonalShift_two_proj_sum]
    _ = Y₁ := Matrix.one_mul Y₁

/-- **Theorem 3.1** (Eq. (32)): for `A₁ = I ⊗ₖ J₂(0)`, the singular Sylvester
equation `A₁ * X₁ - X₁ * A₁ = Y₁` is consistent if and only if `A₁ * Y₁ + Y₁ * A₁ = 0`. -/
theorem prvaSyl {ι R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype ι] [DecidableEq ι] (Y₁ : Matrix (ι × Fin 2) (ι × Fin 2) R) :
    (∃ X₁ : Matrix (ι × Fin 2) (ι × Fin 2) R,
        ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) * X₁ -
          X₁ * ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) = Y₁) ↔
      ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) * Y₁ +
        Y₁ * ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) = 0 := by
  set A₁ : Matrix (ι × Fin 2) (ι × Fin 2) R :=
    (1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2
  constructor
  · rintro ⟨X₁, rfl⟩
    have hsq : A₁ * A₁ = 0 := by
      simpa only [sq] using kronecker_one_superdiagonalShift_two_sq (ι := ι) (R := R)
    calc A₁ * (A₁ * X₁ - X₁ * A₁) + (A₁ * X₁ - X₁ * A₁) * A₁
        = (A₁ * A₁) * X₁ - A₁ * X₁ * A₁ + (A₁ * X₁ * A₁ - X₁ * (A₁ * A₁)) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by
          simp only [hsq, Matrix.zero_mul, Matrix.mul_zero, zero_sub, sub_zero, neg_add_cancel]
  · intro hY
    exact ⟨A₁.pinv * Y₁, prvaSyl_particular hY⟩

/-- Specialization of Theorem 3.1 to `I_{k + 1} ⊗ J₂(0)` (`k + 1 ≥ 1`). -/
theorem prvaSyl_fin {k : ℕ} {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] (Y₁ : Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) R) :
    let A₁ : Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) R :=
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2
    ((∃ X₁, A₁ * X₁ - X₁ * A₁ = Y₁) ↔ A₁ * Y₁ + Y₁ * A₁ = 0) ∧
      (A₁ * Y₁ + Y₁ * A₁ = 0 → A₁ * (A₁.pinv * Y₁) - (A₁.pinv * Y₁) * A₁ = Y₁) :=
  ⟨prvaSyl Y₁, fun hY ↦ prvaSyl_particular hY⟩

end NilpotentPureJordanTwo

section BlockMoorePenroseAndTh32

/-- Moore–Penrose pseudoinverse of a block matrix with a single nonzero top-left block:
`(fromBlocks A₁₁ 0 0 0).pinv = fromBlocks A₁₁.pinv 0 0 0`. -/
theorem pinv_fromBlocks_zero {m n α β R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] [Fintype α] [Fintype β] (A₁₁ : Matrix m n R) :
    (fromBlocks A₁₁ (0 : Matrix m β R) (0 : Matrix α n R) (0 : Matrix α β R)).pinv =
      fromBlocks A₁₁.pinv 0 0 0 := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, mul_pinv_mul_self]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      pinv_mul_self_mul_pinv]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact IsHermitian.fromBlocks (isHermitian_mul_pinv A₁₁) conjTranspose_zero isHermitian_zero
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact IsHermitian.fromBlocks (isHermitian_pinv_mul A₁₁) conjTranspose_zero isHermitian_zero

private theorem block_one_sub_mul_pinv {m n α β R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype α] [DecidableEq α] [Fintype β]
    (A₁₁ : Matrix m n R) :
    (1 : Matrix (m ⊕ α) (m ⊕ α) R) -
        fromBlocks A₁₁ (0 : Matrix m β R) (0 : Matrix α n R) 0 *
          (fromBlocks A₁₁ (0 : Matrix m β R) (0 : Matrix α n R) 0).pinv =
      fromBlocks (1 - A₁₁ * A₁₁.pinv) 0 0 1 := by
  rw [pinv_fromBlocks_zero, ← fromBlocks_one, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, ← sub_eq_add_neg]

private theorem block_one_sub_pinv_mul {m n α β R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] [DecidableEq β]
    (A₁₁ : Matrix m n R) :
    (1 : Matrix (n ⊕ β) (n ⊕ β) R) -
        (fromBlocks A₁₁ (0 : Matrix m β R) (0 : Matrix α n R) 0).pinv *
          fromBlocks A₁₁ (0 : Matrix m β R) (0 : Matrix α n R) 0 =
      fromBlocks (1 - A₁₁.pinv * A₁₁) 0 0 1 := by
  rw [pinv_fromBlocks_zero, ← fromBlocks_one, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, ← sub_eq_add_neg]

/-- Particular solution Eq. (36) in Theorem 3.2: for
`A₁ = fromBlocks (I ⊗ₖ J₂(0)) 0 0 0` and `J = fromBlocks 0 0 0 1`, if
`A₁ * Y₁ + Y₁ * A₁ = 0` and `(1 - A₁ * A₁.pinv) * Y₁ * (1 - A₁.pinv * A₁) = 0`, then
`X₀ = A₁.pinv * Y₁ - J * Y₁ * A₁.pinv` satisfies `A₁ * X₀ - X₀ * A₁ = Y₁`. -/
theorem th3_2_particular {ι α R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {Y₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R}
    (h1 : fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
        (0 : Matrix (ι × Fin 2) α R) 0 0 * Y₁ +
      Y₁ * fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
        (0 : Matrix (ι × Fin 2) α R) 0 0 = 0)
    (h2 : (1 - fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
          (0 : Matrix (ι × Fin 2) α R) 0 0 *
        (fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
          (0 : Matrix (ι × Fin 2) α R) 0 0).pinv) * Y₁ *
        (1 - (fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
            (0 : Matrix (ι × Fin 2) α R) 0 0).pinv *
          fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
            (0 : Matrix (ι × Fin 2) α R) 0 0) = 0) :
    let A₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R :=
      fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) 0 0 0
    let J : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R := fromBlocks 0 0 0 1
    let X₀ := A₁.pinv * Y₁ - J * Y₁ * A₁.pinv
    A₁ * X₀ - X₀ * A₁ = Y₁ := by
  intro A₁ J X₀
  set A₁₁ : Matrix (ι × Fin 2) (ι × Fin 2) R :=
    (1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2
  have hYdecomp : Y₁ = fromBlocks Y₁.toBlocks₁₁ Y₁.toBlocks₁₂ Y₁.toBlocks₂₁ Y₁.toBlocks₂₂ :=
    (fromBlocks_toBlocks Y₁).symm
  have h1block :
      fromBlocks (A₁₁ * Y₁.toBlocks₁₁ + Y₁.toBlocks₁₁ * A₁₁) (A₁₁ * Y₁.toBlocks₁₂)
        (Y₁.toBlocks₂₁ * A₁₁) 0 = 0 := by
    have h1' := h1
    rw [hYdecomp] at h1'
    simpa only [A₁, A₁₁, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add] using h1'
  have h11 : A₁₁ * Y₁.toBlocks₁₁ + Y₁.toBlocks₁₁ * A₁₁ = 0 :=
    congrArg Matrix.toBlocks₁₁ h1block
  have h2block :
      fromBlocks ((1 - A₁₁ * A₁₁.pinv) * Y₁.toBlocks₁₁ * (1 - A₁₁.pinv * A₁₁))
        ((1 - A₁₁ * A₁₁.pinv) * Y₁.toBlocks₁₂) (Y₁.toBlocks₂₁ * (1 - A₁₁.pinv * A₁₁))
        Y₁.toBlocks₂₂ = 0 := by
    have h2' := h2
    rw [block_one_sub_mul_pinv A₁₁, block_one_sub_pinv_mul A₁₁, hYdecomp] at h2'
    simpa only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one] using h2'
  have h2_12 : (1 - A₁₁ * A₁₁.pinv) * Y₁.toBlocks₁₂ = 0 := congrArg Matrix.toBlocks₁₂ h2block
  have h2_21 : Y₁.toBlocks₂₁ * (1 - A₁₁.pinv * A₁₁) = 0 := congrArg Matrix.toBlocks₂₁ h2block
  have h2_22 : Y₁.toBlocks₂₂ = 0 := congrArg Matrix.toBlocks₂₂ h2block
  have hY₁₁ : A₁₁ * (A₁₁.pinv * Y₁.toBlocks₁₁) - (A₁₁.pinv * Y₁.toBlocks₁₁) * A₁₁ =
      Y₁.toBlocks₁₁ :=
    prvaSyl_particular h11
  have hY₁₂ : A₁₁ * (A₁₁.pinv * Y₁.toBlocks₁₂) = Y₁.toBlocks₁₂ := by
    rw [← Matrix.mul_assoc]
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h2_12
  have hY₂₁ : Y₁.toBlocks₂₁ * A₁₁.pinv * A₁₁ = Y₁.toBlocks₂₁ := by
    rw [Matrix.mul_assoc]
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at h2_21
  have hX₀ : X₀ =
      fromBlocks (A₁₁.pinv * Y₁.toBlocks₁₁) (A₁₁.pinv * Y₁.toBlocks₁₂)
        (-(Y₁.toBlocks₂₁ * A₁₁.pinv)) 0 := by
    dsimp only [X₀, A₁, J]
    rw [pinv_fromBlocks_zero A₁₁]
    conv_lhs => rw [hYdecomp]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply,
      sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, neg_zero]
  have hA₁ : A₁ = fromBlocks A₁₁ 0 0 0 := rfl
  rw [hX₀, hA₁]
  conv_rhs => rw [hYdecomp]
  rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, neg_neg,
    neg_zero, ← sub_eq_add_neg, hY₁₁, hY₁₂, hY₂₁, h2_22]

/-- **Theorem 3.2** (Eq. (34), Eq. (35)): for
`A₁ = fromBlocks (I ⊗ₖ J₂(0)) 0 0 0`, the singular Sylvester equation `A₁ * X₁ - X₁ * A₁ = Y₁` is
consistent if and only if both `A₁ * Y₁ + Y₁ * A₁ = 0` and
`(1 - A₁ * A₁.pinv) * Y₁ * (1 - A₁.pinv * A₁) = 0`. -/
theorem th3_2_iff {ι α R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Y₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R) :
    let A₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R :=
      fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) 0 0 0
    (∃ X₁, A₁ * X₁ - X₁ * A₁ = Y₁) ↔
      A₁ * Y₁ + Y₁ * A₁ = 0 ∧ (1 - A₁ * A₁.pinv) * Y₁ * (1 - A₁.pinv * A₁) = 0 := by
  intro A₁
  constructor
  · rintro ⟨X₁, rfl⟩
    have hsq : A₁ * A₁ = 0 := by
      dsimp only [A₁]
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      have h11 : ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) *
          ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) = 0 := by
        simpa only [sq] using kronecker_one_superdiagonalShift_two_sq (ι := ι) (R := R)
      rw [h11, fromBlocks_zero]
    refine ⟨?_, ?_⟩
    · calc A₁ * (A₁ * X₁ - X₁ * A₁) + (A₁ * X₁ - X₁ * A₁) * A₁
          = (A₁ * A₁) * X₁ - A₁ * X₁ * A₁ + (A₁ * X₁ * A₁ - X₁ * (A₁ * A₁)) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = 0 := by
            simp only [hsq, Matrix.zero_mul, Matrix.mul_zero, zero_sub, sub_zero, neg_add_cancel]
    · have hL : (1 - A₁ * A₁.pinv) * A₁ = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self]
      have hR : A₁ * (1 - A₁.pinv * A₁) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]
      calc (1 - A₁ * A₁.pinv) * (A₁ * X₁ - X₁ * A₁) * (1 - A₁.pinv * A₁)
          = ((1 - A₁ * A₁.pinv) * A₁) * X₁ * (1 - A₁.pinv * A₁) -
              (1 - A₁ * A₁.pinv) * X₁ * (A₁ * (1 - A₁.pinv * A₁)) := by
              rw [Matrix.mul_sub (1 - A₁ * A₁.pinv), Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
        _ = 0 := by simp only [hL, hR, Matrix.zero_mul, Matrix.mul_zero, sub_self]
  · rintro ⟨h1, h2⟩
    exact ⟨A₁.pinv * Y₁ - fromBlocks 0 0 0 1 * Y₁ * A₁.pinv, th3_2_particular h1 h2⟩

section ComplexSpecialization

open scoped ComplexOrder

/-- Specialization of Theorem 3.2 to `Fin (k + 1) × Fin 2` and `Fin m` blocks over
`ℂ`. -/
theorem th3_2_fin {k m : ℕ}
    (Y₁ : Matrix ((Fin (k + 1) × Fin 2) ⊕ Fin m) ((Fin (k + 1) × Fin 2) ⊕ Fin m) ℂ) :
    let A₁ : Matrix ((Fin (k + 1) × Fin 2) ⊕ Fin m) ((Fin (k + 1) × Fin 2) ⊕ Fin m) ℂ :=
      fromBlocks ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) ⊗ₖ
        TauCeti.superdiagonalShift (A := ℂ) 2) 0 0 0
    let J : Matrix ((Fin (k + 1) × Fin 2) ⊕ Fin m) ((Fin (k + 1) × Fin 2) ⊕ Fin m) ℂ :=
      fromBlocks 0 0 0 1
    ((∃ X₁, A₁ * X₁ - X₁ * A₁ = Y₁) ↔
        A₁ * Y₁ + Y₁ * A₁ = 0 ∧ (1 - A₁ * A₁.pinv) * Y₁ * (1 - A₁.pinv * A₁) = 0) ∧
      (A₁ * Y₁ + Y₁ * A₁ = 0 → (1 - A₁ * A₁.pinv) * Y₁ * (1 - A₁.pinv * A₁) = 0 →
        A₁ * (A₁.pinv * Y₁ - J * Y₁ * A₁.pinv) - (A₁.pinv * Y₁ - J * Y₁ * A₁.pinv) * A₁ = Y₁) :=
  ⟨th3_2_iff Y₁, fun h1 h2 ↦ th3_2_particular h1 h2⟩

end ComplexSpecialization

end BlockMoorePenroseAndTh32

section RemarkValidClaims

/-- For any matrix `A : Matrix m n R` over a star-ordered field, `(1 - A * A.pinv) * Y *
(1 - A.pinv * A) = 0` holds if and only if `Y` maps `ker A.mulVecLin` into `range A.mulVecLin`. -/
theorem one_sub_mul_pinv_mul_eq_zero_iff_mapsTo_ker_range {m n R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A Y : Matrix m n R) :
    (1 - A * A.pinv) * Y * (1 - A.pinv * A) = 0 ↔
      ∀ v ∈ LinearMap.ker A.mulVecLin, Y *ᵥ v ∈ LinearMap.range A.mulVecLin := by
  constructor
  · intro h v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    have hvproj : (1 - A.pinv * A) *ᵥ v = v := by
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hv, mulVec_zero, sub_zero]
    have h0 : (1 - A * A.pinv) *ᵥ (Y *ᵥ v) = 0 := by
      calc (1 - A * A.pinv) *ᵥ (Y *ᵥ v)
          = ((1 - A * A.pinv) * Y * (1 - A.pinv * A)) *ᵥ v := by
              rw [← mulVec_mulVec, ← mulVec_mulVec, hvproj]
        _ = 0 := by rw [h, zero_mulVec]
    refine ⟨A.pinv *ᵥ (Y *ᵥ v), ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec]
    rwa [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm] at h0
  · intro h
    refine ext_of_mulVec_single fun i ↦ ?_
    rw [zero_mulVec]
    set v : n → R := (1 - A.pinv * A) *ᵥ Pi.single i 1
    have hv : v ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self, zero_mulVec]
    obtain ⟨x, hx⟩ := h v hv
    rw [mulVecLin_apply] at hx
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    change (1 - A * A.pinv) *ᵥ (Y *ᵥ v) = 0
    rw [← hx, mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self,
      zero_mulVec]

/-- Remark (L629–631, valid part): for `A₁ = fromBlocks (I ⊗ₖ J₂(0)) 0 0 0`, the consistency
condition Eq. (35) holds if and only if `Y₁` maps `ker A₁.mulVecLin` into
`range A₁.mulVecLin`. -/
theorem acca2_iff_mapsTo_ker_range {ι α R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Y₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R) :
    let A₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R :=
      fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) 0 0 0
    (1 - A₁ * A₁.pinv) * Y₁ * (1 - A₁.pinv * A₁) = 0 ↔
      ∀ v ∈ LinearMap.ker A₁.mulVecLin, Y₁ *ᵥ v ∈ LinearMap.range A₁.mulVecLin :=
  one_sub_mul_pinv_mul_eq_zero_iff_mapsTo_ker_range _ Y₁

/-- Remark (L629–631, valid part): the condition Eq. (35) implies that the bottom-right
block `Y₁.toBlocks₂₂` vanishes. -/
theorem toBlocks₂₂_eq_zero_of_acca2 {ι α R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {Y₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R}
    (h2 : (1 - fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
          (0 : Matrix (ι × Fin 2) α R) 0 0 *
        (fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
          (0 : Matrix (ι × Fin 2) α R) 0 0).pinv) * Y₁ *
        (1 - (fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
            (0 : Matrix (ι × Fin 2) α R) 0 0).pinv *
          fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
            (0 : Matrix (ι × Fin 2) α R) 0 0) = 0) :
    Y₁.toBlocks₂₂ = 0 := by
  set A₁₁ : Matrix (ι × Fin 2) (ι × Fin 2) R :=
    (1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2
  have hYdecomp : Y₁ = fromBlocks Y₁.toBlocks₁₁ Y₁.toBlocks₁₂ Y₁.toBlocks₂₁ Y₁.toBlocks₂₂ :=
    (fromBlocks_toBlocks Y₁).symm
  rw [block_one_sub_mul_pinv A₁₁, block_one_sub_pinv_mul A₁₁, hYdecomp] at h2
  have h2' :
      fromBlocks ((1 - A₁₁ * A₁₁.pinv) * Y₁.toBlocks₁₁ * (1 - A₁₁.pinv * A₁₁))
        ((1 - A₁₁ * A₁₁.pinv) * Y₁.toBlocks₁₂) (Y₁.toBlocks₂₁ * (1 - A₁₁.pinv * A₁₁))
        Y₁.toBlocks₂₂ = 0 := by
    simpa only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one] using h2
  exact congrArg Matrix.toBlocks₂₂ h2'

/-- Remark (L629–631, valid part): under Eq. (34) (`A₁ * Y₁ + Y₁ * A₁ = 0`), condition
Eq. (35) is equivalent to `Y₁.toBlocks₂₂ = 0`. -/
theorem acca2_iff_toBlocks₂₂_eq_zero_of_acca1 {ι α R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {Y₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R}
    (h1 : fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
        (0 : Matrix (ι × Fin 2) α R) 0 0 * Y₁ +
      Y₁ * fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2)
        (0 : Matrix (ι × Fin 2) α R) 0 0 = 0) :
    let A₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R :=
      fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) 0 0 0
    (1 - A₁ * A₁.pinv) * Y₁ * (1 - A₁.pinv * A₁) = 0 ↔ Y₁.toBlocks₂₂ = 0 := by
  intro A₁
  refine ⟨fun h2 ↦ toBlocks₂₂_eq_zero_of_acca2 h2, fun h22 ↦ ?_⟩
  set A₁₁ : Matrix (ι × Fin 2) (ι × Fin 2) R :=
    (1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2
  have hYdecomp : Y₁ = fromBlocks Y₁.toBlocks₁₁ Y₁.toBlocks₁₂ Y₁.toBlocks₂₁ Y₁.toBlocks₂₂ :=
    (fromBlocks_toBlocks Y₁).symm
  have h1block :
      fromBlocks (A₁₁ * Y₁.toBlocks₁₁ + Y₁.toBlocks₁₁ * A₁₁) (A₁₁ * Y₁.toBlocks₁₂)
        (Y₁.toBlocks₂₁ * A₁₁) 0 = 0 := by
    have h1' := h1
    rw [hYdecomp] at h1'
    simpa only [A₁, A₁₁, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add] using h1'
  have h11 : A₁₁ * Y₁.toBlocks₁₁ + Y₁.toBlocks₁₁ * A₁₁ = 0 := congrArg Matrix.toBlocks₁₁ h1block
  have h12 : A₁₁ * Y₁.toBlocks₁₂ = 0 := congrArg Matrix.toBlocks₁₂ h1block
  have h21 : Y₁.toBlocks₂₁ * A₁₁ = 0 := congrArg Matrix.toBlocks₂₁ h1block
  have hsum : A₁₁ * A₁₁.pinv + A₁₁.pinv * A₁₁ = 1 :=
    kronecker_one_superdiagonalShift_two_proj_sum
  have hL : 1 - A₁₁ * A₁₁.pinv = A₁₁.pinv * A₁₁ := (eq_sub_of_add_eq' hsum).symm
  have hR : 1 - A₁₁.pinv * A₁₁ = A₁₁ * A₁₁.pinv := (eq_sub_of_add_eq hsum).symm
  have hA₁₁YA₁₁ : A₁₁ * Y₁.toBlocks₁₁ * A₁₁ = 0 := by
    have hsq : A₁₁ * A₁₁ = 0 := by
      simpa only [sq] using kronecker_one_superdiagonalShift_two_sq (ι := ι) (R := R)
    calc A₁₁ * Y₁.toBlocks₁₁ * A₁₁
        = A₁₁ * (Y₁.toBlocks₁₁ * A₁₁) := Matrix.mul_assoc _ _ _
      _ = A₁₁ * (-(A₁₁ * Y₁.toBlocks₁₁)) := by rw [eq_neg_of_add_eq_zero_right h11]
      _ = -((A₁₁ * A₁₁) * Y₁.toBlocks₁₁) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hsq, Matrix.zero_mul, neg_zero]
  have hb11 : (1 - A₁₁ * A₁₁.pinv) * Y₁.toBlocks₁₁ * (1 - A₁₁.pinv * A₁₁) = 0 := by
    rw [hL, hR]
    calc A₁₁.pinv * A₁₁ * Y₁.toBlocks₁₁ * (A₁₁ * A₁₁.pinv)
        = A₁₁.pinv * (A₁₁ * Y₁.toBlocks₁₁ * A₁₁) * A₁₁.pinv := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA₁₁YA₁₁, Matrix.mul_zero, Matrix.zero_mul]
  have hb12 : (1 - A₁₁ * A₁₁.pinv) * Y₁.toBlocks₁₂ = 0 := by
    rw [hL, Matrix.mul_assoc, h12, Matrix.mul_zero]
  have hb21 : Y₁.toBlocks₂₁ * (1 - A₁₁.pinv * A₁₁) = 0 := by
    rw [hR, ← Matrix.mul_assoc, h21, Matrix.zero_mul]
  dsimp only [A₁]
  rw [block_one_sub_mul_pinv A₁₁, block_one_sub_pinv_mul A₁₁, hYdecomp]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one, hb11, hb12, hb21, h22, fromBlocks_zero]

private theorem dotProduct_star_self_eq_zero_iff {n R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n] (y : n → R) :
    star y ⬝ᵥ y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp only [star_zero, zero_dotProduct]⟩
  let L : Matrix n Unit R := Matrix.of fun i _ ↦ y i
  have hLL : Lᴴ * L = 0 := by
    ext ⟨⟩ ⟨⟩
    simpa only [L, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
      conjTranspose_apply, of_apply, Matrix.zero_apply, dotProduct, Pi.star_apply] using h
  have hnot : ¬ IsUnit (Lᴴ * L) := by
    rw [hLL]
    intro hu
    obtain ⟨u, hu'⟩ := hu
    have h01 : (0 : Matrix Unit Unit R) = 1 := by
      calc (0 : Matrix Unit Unit R) = (0 : Matrix Unit Unit R) * ↑u⁻¹ := (Matrix.zero_mul _).symm
        _ = (u : Matrix Unit Unit R) * ↑u⁻¹ := by rw [hu']
        _ = 1 := by exact_mod_cast Units.mul_inv u
    have h00 := congrArg (fun M : Matrix Unit Unit R ↦ M () ()) h01
    simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h00
    exact zero_ne_one h00
  have hninj : ¬ Function.Injective L.mulVec :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective L).not.mp hnot
  have hker : ∃ c : Unit → R, c ≠ 0 ∧ L *ᵥ c = 0 := by
    by_contra hnone
    push Not at hnone
    apply hninj
    intro u v huv
    have hsub : L *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    by_contra hne
    exact hnone (u - v) (sub_ne_zero.mpr hne) hsub
  obtain ⟨c, hc0, hLc⟩ := hker
  have hcunit : c () ≠ 0 := fun h0 ↦ hc0 (funext fun ⟨⟩ ↦ h0)
  ext i
  have hi := congrFun hLc i
  simp only [L, mulVec, dotProduct, Fintype.univ_punit, Finset.sum_singleton, of_apply,
    Pi.zero_apply, mul_eq_zero] at hi
  exact hi.resolve_right hcunit

/-- For any matrix `A : Matrix m n R` over a star-ordered field `R`, the Hermitian orthogonal
complement of the column space of `A.pinv` equals `ker A`: `(R(A^\dag))^\bot = N(A)`. -/
theorem range_pinv_orthogonal_eq_ker_general {m n R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] (A : Matrix m n R) :
    ∀ v : n → R, (∀ w, (∃ u : m → R, A.pinv *ᵥ u = w) → star w ⬝ᵥ v = 0) ↔ A *ᵥ v = 0 := by
  intro v
  have hdot : ∀ u : m → R, star (A.pinv *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (A.pinvᴴ *ᵥ v) := by
    intro u
    rw [star_mulVec, dotProduct_mulVec]
  constructor
  · intro h
    have hzero : ∀ u : m → R, star u ⬝ᵥ (A.pinvᴴ *ᵥ v) = 0 := fun u ↦ by
      rw [← hdot u]
      exact h (A.pinv *ᵥ u) ⟨u, rfl⟩
    have hpinvH : A.pinvᴴ *ᵥ v = 0 :=
      (dotProduct_star_self_eq_zero_iff (A.pinvᴴ *ᵥ v)).mp (hzero (A.pinvᴴ *ᵥ v))
    have hAfact : A = A * Aᴴ * A.pinvᴴ := by
      calc A = A * (A.pinv * A) := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]
        _ = A * (A.pinv * A)ᴴ := by rw [(isHermitian_pinv_mul A).eq]
        _ = A * (Aᴴ * A.pinvᴴ) := by rw [conjTranspose_mul]
        _ = A * Aᴴ * A.pinvᴴ := (Matrix.mul_assoc _ _ _).symm
    rw [hAfact, ← mulVec_mulVec, hpinvH, mulVec_zero]
  · rintro hv w ⟨u, rfl⟩
    rw [hdot u]
    have hpinvHfact : A.pinvᴴ = (A.pinvᴴ * A.pinv) * A := by
      calc A.pinvᴴ = (A.pinv * A * A.pinv)ᴴ := by rw [pinv_mul_self_mul_pinv]
        _ = A.pinvᴴ * (A.pinv * A)ᴴ := by rw [conjTranspose_mul]
        _ = A.pinvᴴ * (A.pinv * A) := by rw [(isHermitian_pinv_mul A).eq]
        _ = (A.pinvᴴ * A.pinv) * A := (Matrix.mul_assoc _ _ _).symm
    rw [hpinvHfact, ← mulVec_mulVec, hv, mulVec_zero, dotProduct_zero]

/-- Remark (L629–631, valid part): for `A₁ = fromBlocks (I ⊗ₖ J₂(0)) 0 0 0`, the Hermitian
orthogonal complement of `R(A₁.pinv)` equals `N(A₁)`. -/
theorem range_pinv_orthogonal_eq_ker {ι α R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype ι] [DecidableEq ι] [Fintype α] :
    let A₁ : Matrix ((ι × Fin 2) ⊕ α) ((ι × Fin 2) ⊕ α) R :=
      fromBlocks ((1 : Matrix ι ι R) ⊗ₖ TauCeti.superdiagonalShift (A := R) 2) 0 0 0
    ∀ v : (ι × Fin 2) ⊕ α → R,
      (∀ w, (∃ u, A₁.pinv *ᵥ u = w) → star w ⬝ᵥ v = 0) ↔ A₁ *ᵥ v = 0 :=
  range_pinv_orthogonal_eq_ker_general _

end RemarkValidClaims

section WorkedExampleEx1

open scoped ComplexOrder

/-- The `3 × 3` nilpotent matrix `A₁ = J₂(0) ⊕ 0` from Example 3.1. -/
@[expose]
def ex1A₁ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- Definitional characterization of `ex1A₁`. -/
theorem ex1A₁_def : ex1A₁ = !![0, 1, 0; 0, 0, 0; 0, 0, 0] := rfl

/-- Entrywise characterization of `ex1A₁`. -/
@[simp, grind =]
theorem ex1A₁_apply (i j : Fin 3) :
    ex1A₁ i j = if i = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex1A₁]

/-- The block projection matrix `J = diag(0, 0, 1)` from Theorem 3.2 for `Fin 3`. -/
@[expose]
def ex1J : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

/-- Definitional characterization of `ex1J`. -/
theorem ex1J_def : ex1J = !![0, 0, 0; 0, 0, 0; 0, 0, 1] := rfl

/-- Entrywise characterization of `ex1J`. -/
@[simp, grind =]
theorem ex1J_apply (i j : Fin 3) :
    ex1J i j = if i = 2 ∧ j = 2 then (1 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex1J]

/-- Block identification of `ex1A₁` with `fromBlocks (J₂(0)) 0 0 0` via `finSumFinEquiv`. -/
theorem ex1A₁_submatrix_finSumFinEquiv :
    ex1A₁.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (TauCeti.superdiagonalShift (A := ℂ) 2) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
      simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, ex1A₁_apply, TauCeti.superdiagonalShift_apply, Matrix.zero_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;>
      norm_num [Fin.ext_iff]

/-- Block identification of `ex1J` with `fromBlocks 0 0 0 1` via `finSumFinEquiv`. -/
theorem ex1J_submatrix_finSumFinEquiv :
    ex1J.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
      simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, ex1J_apply, Matrix.zero_apply, Matrix.one_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;>
      norm_num [Fin.ext_iff]

/-- Explicit Moore–Penrose pseudoinverse of `ex1A₁`. -/
@[simp, grind =]
theorem ex1A₁_pinv : ex1A₁.pinv = !![0, 0, 0; 1, 0, 0; 0, 0, 0] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, ex1A₁_apply, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, ex1A₁_apply, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num
  · rw [IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, ex1A₁_apply,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] <;>
      norm_num
  · rw [IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, ex1A₁_apply,
        Matrix.of_apply, Fin.isValue] <;>
      norm_num

/-- **Example 3.1** (L640–663): explicit entrywise equivalence for the singular
Sylvester equation `ex1A₁ * X₁ - X₁ * ex1A₁ = Y₁`. -/
theorem ex1_sylvester_iff (X₁ Y₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    ex1A₁ * X₁ - X₁ * ex1A₁ = Y₁ ↔
      (Y₁ 1 0 = 0 ∧ Y₁ 1 1 = -Y₁ 0 0 ∧ Y₁ 1 2 = 0 ∧ Y₁ 2 0 = 0 ∧ Y₁ 2 2 = 0) ∧
      (X₁ 1 0 = Y₁ 0 0 ∧ X₁ 1 1 = Y₁ 0 1 + X₁ 0 0 ∧ X₁ 1 2 = Y₁ 0 2 ∧ X₁ 2 0 = -Y₁ 2 1) := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) h
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 0) h
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) h
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) h
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 0) h
    have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 1) h
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) h
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, ex1A₁_apply,
      Fin.isValue] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    norm_num at h00 h01 h02 h10 h11 h12 h20 h21 h22
    refine ⟨⟨h10.symm, ?_, h12.symm, h20.symm, h22.symm⟩, ⟨h00, ?_, h02, ?_⟩⟩
    · linear_combination -h11 - h00
    · linear_combination h01
    · linear_combination -h21
  · rintro ⟨⟨hy10, hy11, hy12, hy20, hy22⟩, ⟨hx10, hx11, hx12, hx20⟩⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, ex1A₁_apply,
        Fin.isValue] <;>
      norm_num [hy10, hy11, hy12, hy20, hy22, hx10, hx11, hx12, hx20]

/-- **Example 3.1** (L664): verification of the two consistency conditions
Eq. (34) and Eq. (35) in terms of the entries of `Y₁`. -/
theorem ex1_acca (Y₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    (ex1A₁ * Y₁ + Y₁ * ex1A₁ = 0 ∧
        (1 - ex1A₁ * ex1A₁.pinv) * Y₁ * (1 - ex1A₁.pinv * ex1A₁) = 0) ↔
      (Y₁ 1 0 = 0 ∧ Y₁ 1 1 = -Y₁ 0 0 ∧ Y₁ 1 2 = 0 ∧ Y₁ 2 0 = 0 ∧ Y₁ 2 2 = 0) := by
  rw [ex1A₁_pinv]
  constructor
  · rintro ⟨h1, h2⟩
    have h1_00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h1
    have h1_01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) h1
    have h1_02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) h1
    have h1_21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 1) h1
    have h2_22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) h2
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Fin.sum_univ_three, ex1A₁_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at h1_00 h1_01 h1_02 h1_21 h2_22
    norm_num at h1_00 h1_01 h1_02 h1_21 h2_22
    refine ⟨h1_00, ?_, h1_02, h1_21, h2_22⟩
    linear_combination h1_01
  · rintro ⟨hy10, hy11, hy12, hy20, hy22⟩
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.zero_apply, Fin.sum_univ_three, ex1A₁_apply, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num [hy10, hy11, hy12, hy20, hy22]

/-- **Example 3.1** (L665–670, repaired): exact evaluation of
`X₀ = ex1A₁.pinv * Y₁ - ex1J * Y₁ * ex1A₁.pinv`, restoring the entries `Y₁ 0 0` and `Y₁ 0 2`
omitted in the manuscript. -/
theorem ex1_particular_eq (Y₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    ex1A₁.pinv * Y₁ - ex1J * Y₁ * ex1A₁.pinv =
      !![0, 0, 0; Y₁ 0 0, Y₁ 0 1, Y₁ 0 2; -Y₁ 2 1, 0, 0] := by
  rw [ex1A₁_pinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, ex1J_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;>
    norm_num

/-- **Example 3.1** (L671, repaired): under the consistency conditions on `Y₁`, the
repaired matrix `X₀ = ex1A₁.pinv * Y₁ - ex1J * Y₁ * ex1A₁.pinv` solves
`ex1A₁ * X₀ - X₀ * ex1A₁ = Y₁`. -/
theorem ex1_particular_sol {Y₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hY : Y₁ 1 0 = 0 ∧ Y₁ 1 1 = -Y₁ 0 0 ∧ Y₁ 1 2 = 0 ∧ Y₁ 2 0 = 0 ∧ Y₁ 2 2 = 0) :
    let X₀ := ex1A₁.pinv * Y₁ - ex1J * Y₁ * ex1A₁.pinv
    ex1A₁ * X₀ - X₀ * ex1A₁ = Y₁ := by
  intro X₀
  dsimp only [X₀]
  rw [ex1_particular_eq Y₁, ex1_sylvester_iff]
  exact ⟨hY, by simp⟩

/-- Counterexample showing the manuscript's formula `!![0, 0, 0; 0, y₁₂, 0; -y₃₂, 0, 0]` in
Example 3.1 (L665–670) fails to satisfy `ex1A₁ * X - X * ex1A₁ = Y₁` when `Y₁ 0 0 ≠ 0`
or `Y₁ 0 2 ≠ 0`. -/
theorem ex1_source_particular_ne_of_ne_zero {Y₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hne : Y₁ 0 0 ≠ 0 ∨ Y₁ 0 2 ≠ 0) :
    let X₀_manuscript : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, Y₁ 0 1, 0; -Y₁ 2 1, 0, 0]
    ex1A₁ * X₀_manuscript - X₀_manuscript * ex1A₁ ≠ Y₁ := by
  intro X₀_manuscript h
  rw [ex1_sylvester_iff] at h
  rcases hne with h00 | h02
  · exact h00 (by simpa [X₀_manuscript] using h.2.1.symm)
  · exact h02 (by simpa [X₀_manuscript] using h.2.2.2.1.symm)

end WorkedExampleEx1

end Papers.arxiv_2607_09720
