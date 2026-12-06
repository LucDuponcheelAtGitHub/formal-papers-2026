module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32760.PolarButterfly
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrix Representation of Arıkan's Polar Transform

This module formalizes Arıkan's `2 × 2` kernel matrix `arikanG2 = [[1, 0], [1, 1]]`, its `n`-fold
Kronecker power `arikanMatrix n = [[1, 0], [1, 1]]^{\otimes n}`, and proves that the recursive
butterfly polar transform `polarTransform` coincides coordinatewise with the bit-reversed matrix
product `Y^N B_N [[1, 0], [1, 1]]^{\otimes n}` (Equation (7)).

## Main declarations

- `Papers.arxiv_2610_32760.arikanG2`: Arıkan's `2 × 2` kernel matrix `[[1, 0], [1, 1]]`.
- `Papers.arxiv_2610_32760.arikanMatrix`: `n`-fold Kronecker power
  `[[1, 0], [1, 1]]^{\otimes n}` of size `2^n × 2^n`.
- `Papers.arxiv_2610_32760.polarTransform_eq_matrix_mul`: equivalence of `polarTransform` with
  `Y^N B_N [[1, 0], [1, 1]]^{\otimes n}` (Equation (7)).

## Source correspondence

Corresponds to `template_ITW_2027.tex`, Section III–IV:
- Equation (7): `Papers.arxiv_2610_32760.arikanG2`,
  `Papers.arxiv_2610_32760.arikanMatrix`,
  `Papers.arxiv_2610_32760.polarTransform_eq_matrix_mul`.
-/

public section

open scoped Kronecker BigOperators

namespace Papers.arxiv_2610_32760

section MatrixRepresentation

/-- Arıkan's `2 × 2` kernel matrix `[[1, 0], [1, 1]]`. -/
@[expose, nolint defsWithUnderscore]
def arikanG2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1

private lemma arikanG2_apply :
    arikanG2 0 0 = 1 ∧ arikanG2 0 1 = 0 ∧ arikanG2 1 0 = 1 ∧ arikanG2 1 1 = 1 := by
  decide

/-- The `n`-fold Kronecker power `[[1, 0], [1, 1]]^{\otimes n}` of size `2^n × 2^n`. -/
@[expose, nolint defsWithUnderscore]
def arikanMatrix : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ
  | 0 => 1
  | n + 1 => Matrix.reindex (splitEquiv n) (splitEquiv n) (arikanG2 ⊗ₖ arikanMatrix n)

private def arikanEntry (n : ℕ) (k i : Fin (2 ^ n)) : ℤ := arikanMatrix n k i

private theorem polarTransform_eq_entry_mul {Y : Type*} [AddCommGroup Y] :
    ∀ (n : ℕ) (y : Fin (2 ^ n) → Y) (i : Fin (2 ^ n)),
      polarTransform n y i = ∑ k : Fin (2 ^ n), arikanEntry n k i • y (bitRevPerm n k)
  | 0, y, i => by
    have hi : i = ⟨0, Nat.two_pow_pos 0⟩ := Fin.eq_zero i
    rw [hi]
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, Nat.two_pow_pos 0⟩} := by
      ext k
      simp [Fin.eq_zero k]
    rw [huniv, Finset.sum_singleton, polarTransform_zero, bitRevPerm_zero]
    simp [arikanEntry, arikanMatrix]
  | n + 1, y, i => by
    have hsum :
        (∑ k : Fin (2 ^ (n + 1)), arikanEntry (n + 1) k i • y (bitRevPerm (n + 1) k)) =
          ∑ q : Fin 2, ∑ r : Fin (2 ^ n),
            arikanEntry (n + 1) (splitEquiv n (q, r)) i •
              y (bitRevPerm (n + 1) (splitEquiv n (q, r))) := by
      rw [← Equiv.sum_comp (splitEquiv n), Fintype.sum_prod_type]
    rw [hsum, Fin.sum_univ_two]
    by_cases h : i.1 < 2 ^ n
    · have hi : i = splitEquiv n (0, ⟨i.1, h⟩) := by
        ext
        simp
      have hleft : i = halfSumEquiv n (.inl ⟨i.1, h⟩) := by
        ext
        simp
      conv_lhs => rw [hleft]
      rw [polarTransform_succ_left, polarTransform_eq_entry_mul n]
      conv_rhs => rw [hi]
      simp only [arikanEntry, arikanMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, arikanG2_apply, one_mul,
        bitRevPerm_splitEquiv]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_add]
    · have hi_lt : i.1 - 2 ^ n < 2 ^ n := by
        have hi2 : i.1 < 2 ^ (n + 1) := i.2
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      have hi : i = splitEquiv n (1, ⟨i.1 - 2 ^ n, hi_lt⟩) := by
        ext
        simp only [splitEquiv_apply, Fin.val_one, one_mul]
        omega
      have hright : i = halfSumEquiv n (.inr ⟨i.1 - 2 ^ n, hi_lt⟩) := by
        ext
        simp only [halfSumEquiv_inr]
        omega
      conv_lhs => rw [hright]
      rw [polarTransform_succ_right, polarTransform_eq_entry_mul n]
      conv_rhs => rw [hi]
      simp only [arikanEntry, arikanMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, arikanG2_apply, one_mul, zero_mul,
        zero_smul, Finset.sum_const_zero, zero_add, bitRevPerm_splitEquiv]

/-- **Equation (7)**: Arıkan's recursive butterfly transform coincides
coordinatewise with the row-vector product `Y^N B_N [[1, 0], [1, 1]]^{\otimes n}`. -/
theorem polarTransform_eq_matrix_mul {Y : Type*} [AddCommGroup Y]
    (n : ℕ) (y : Fin (2 ^ n) → Y) (i : Fin (2 ^ n)) :
    polarTransform n y i = ∑ k : Fin (2 ^ n), arikanMatrix n k i • y (bitRevPerm n k) :=
  polarTransform_eq_entry_mul n y i

end MatrixRepresentation

end Papers.arxiv_2610_32760
