module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07707.SequenceMatrixEntries

/-!
# Section 4 (Part 2a): Matrix $W(x) = A_n(x)^2 + 3 A_n(x)$ and Top-Row Congruences

This module defines the quadratic matrix $W_n(x) = A_n(x)^2 + 3 A_n(x)$ over
$\mathbb{Z}[X]/(X^{2n+3} - 1)$ (`byzovPushkarevMatrixW`) and verifies the four independent
top-row entries $W_n(x)[0, 0]$, $W_n(x)[0, 1]$, $W_n(x)[0, 5]$, and $W_n(x)[0, 6]$ (`1`-indexed
columns `1, 2, 6, 7`) in the proof of `\label{th:main}` of Viktor A. Byzov and Igor A. Pushkarev,
`arXiv:2603.07707v2`.

## Main declarations

- `Papers.arxiv_2603_07707.byzovPushkarevMatrixW`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_def`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_apply`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_zero_eq`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_six_eq`
- `Papers.arxiv_2603_07707.root_mul_polyR`, `Papers.arxiv_2603_07707.root_sq_mul_polyR`,
  `Papers.arxiv_2603_07707.root_pow_n_add_one_mul_polyR`,
  `Papers.arxiv_2603_07707.root_mul_polyS`, `Papers.arxiv_2603_07707.root_sq_mul_polyS`,
  `Papers.arxiv_2603_07707.root_pow_n_add_one_mul_polyS`
- `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_zero_zero`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_zero_one`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_zero_five`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_zero_six`

## Source correspondence

- `article.tex` (`\label{sec:sequence}`,
  equations (15)–(20) at `lines 315–365`): top-row entries of $W_n(x)$.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators Polynomial

namespace Papers.arxiv_2603_07707

/-! ### 1. Definition of `W_n(x)` and Monomial-Shift Helpers for `R` and `S` -/

section MatrixWAndShifts

/-- The quadratic expression `W_n(x) = A_n(x)^2 + 3 A_n(x)` in `M_9(ℤ[X] / (X^{2n+3} - 1))`. -/
noncomputable def byzovPushkarevMatrixW (n : ℕ) :
    Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])) :=
  byzovPushkarevCompactMatrix n ^ 2 + (3 : ℤ) • byzovPushkarevCompactMatrix n

/-- Definitional unfolding of `byzovPushkarevMatrixW`. -/
theorem byzovPushkarevMatrixW_def (n : ℕ) :
    byzovPushkarevMatrixW n =
      byzovPushkarevCompactMatrix n ^ 2 + (3 : ℤ) • byzovPushkarevCompactMatrix n := by
  rfl

private lemma sum_fin_nine_eq {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  abel_nf

/-- Entry `(r, c)` of `byzovPushkarevMatrixW n` expanded as a 9-term row-column sum plus
`3 A_n(x)[r, c]`. -/
theorem byzovPushkarevMatrixW_apply (n : ℕ) (r c : Fin 9) :
    byzovPushkarevMatrixW n r c =
      ∑ k : Fin 9, byzovPushkarevCompactMatrix n r k * byzovPushkarevCompactMatrix n k c +
        (3 : ℤ) • byzovPushkarevCompactMatrix n r c := by
  rw [byzovPushkarevMatrixW_def, Matrix.add_apply, sq, Matrix.mul_apply, Matrix.smul_apply]

private lemma root_mul_pow (n a : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ a =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (a + 1) :=
  (pow_succ' _ a).symm

private lemma root_pow_mul_self (n a : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ a *
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (a + 1) :=
  (pow_succ _ a).symm

private lemma root_pow_mul_pow (n a b : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ a *
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ b =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (a + b) :=
  (pow_add _ a b).symm

private lemma root_pow_mod_eq (n b : ℕ) {a : ℕ} (h : a = 2 * n + 3 + b) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ a =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ b := by
  rw [h, ← root_pow_mul_pow, root_pow_two_mul_add_three, one_mul]

/-- Expanded formula for row `0` (`1`-indexed row `1`) of `byzovPushkarevMatrixW n`. -/
theorem byzovPushkarevMatrixW_zero_eq (n : ℕ) (c : Fin 9) :
    byzovPushkarevMatrixW n 0 c =
      byzovPushkarevPolyP n *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
            byzovPushkarevCompactRowZero n c) +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) * byzovPushkarevPolyP n *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 *
            byzovPushkarevCompactRowZero n c) +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 1) *
            byzovPushkarevPolyP n *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 3 *
            byzovPushkarevCompactRowZero n c) +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 2) *
            byzovPushkarevPolyP n *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 4 *
            byzovPushkarevCompactRowZero n c) +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (2 * n) *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 5 *
            byzovPushkarevCompactRowZero n c) +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
            (1 + AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ n) *
          byzovPushkarevCompactRowSix n c +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 * byzovPushkarevPolyP n *
          byzovPushkarevCompactRowSix n c +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) * byzovPushkarevPolyP n *
          byzovPushkarevCompactRowSix n c +
        (3 : ℤ) • byzovPushkarevCompactRowZero n c := by
  rw [byzovPushkarevMatrixW_apply, sum_fin_nine_eq]
  simp only [byzovPushkarevCompactMatrix_zero_apply, byzovPushkarevCompactMatrix_one_apply,
    byzovPushkarevCompactMatrix_two_apply, byzovPushkarevCompactMatrix_three_apply,
    byzovPushkarevCompactMatrix_four_apply, byzovPushkarevCompactMatrix_five_apply,
    byzovPushkarevCompactMatrix_six_apply, byzovPushkarevCompactMatrix_seven_apply,
    byzovPushkarevCompactMatrix_eight_apply, byzovPushkarevCompactRowZero_zero,
    byzovPushkarevCompactRowZero_one, byzovPushkarevCompactRowZero_two,
    byzovPushkarevCompactRowZero_three, byzovPushkarevCompactRowZero_four,
    byzovPushkarevCompactRowZero_five, byzovPushkarevCompactRowZero_six,
    byzovPushkarevCompactRowZero_seven, byzovPushkarevCompactRowZero_eight, zero_mul, zero_add]

/-- Expanded formula for row `6` (`1`-indexed row `7`) of `byzovPushkarevMatrixW n`. -/
theorem byzovPushkarevMatrixW_six_eq (n : ℕ) (c : Fin 9) :
    byzovPushkarevMatrixW n 6 c =
      byzovPushkarevPolyQ n * byzovPushkarevCompactRowZero n c +
        1 * (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
          byzovPushkarevCompactRowZero n c) +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 *
            byzovPushkarevCompactRowZero n c) +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 1) *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 3 *
            byzovPushkarevCompactRowZero n c) +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 2) *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 4 *
            byzovPushkarevCompactRowZero n c) +
        byzovPushkarevPolyR n *
          (AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 5 *
            byzovPushkarevCompactRowZero n c) +
        byzovPushkarevPolyS n * byzovPushkarevCompactRowSix n c +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 *
          byzovPushkarevCompactRowSix n c +
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
          byzovPushkarevCompactRowSix n c +
        (3 : ℤ) • byzovPushkarevCompactRowSix n c := by
  rw [byzovPushkarevMatrixW_apply, sum_fin_nine_eq]
  simp only [byzovPushkarevCompactMatrix_zero_apply, byzovPushkarevCompactMatrix_one_apply,
    byzovPushkarevCompactMatrix_two_apply, byzovPushkarevCompactMatrix_three_apply,
    byzovPushkarevCompactMatrix_four_apply, byzovPushkarevCompactMatrix_five_apply,
    byzovPushkarevCompactMatrix_six_apply, byzovPushkarevCompactMatrix_seven_apply,
    byzovPushkarevCompactMatrix_eight_apply, byzovPushkarevCompactRowSix_zero,
    byzovPushkarevCompactRowSix_one, byzovPushkarevCompactRowSix_two,
    byzovPushkarevCompactRowSix_three, byzovPushkarevCompactRowSix_four,
    byzovPushkarevCompactRowSix_five, byzovPushkarevCompactRowSix_six,
    byzovPushkarevCompactRowSix_seven, byzovPushkarevCompactRowSix_eight]

/-- Product `x * R(x) = Q(x) - x^n - x^{2n+2}` in `ℤ[X] / (X^{2n+3} - 1)`. -/
theorem root_mul_polyR {n : ℕ} (hn : 1 ≤ n) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    x * byzovPushkarevPolyR n = byzovPushkarevPolyQ n - x ^ n - x ^ (2 * n + 2) := by
  intro x
  rw [byzovPushkarevPolyR_def]
  have ha : x * x ^ (n - 1) = x ^ n := by rw [root_mul_pow, show n - 1 + 1 = n by omega]
  have hb : x * x ^ (2 * n + 1) = x ^ (2 * n + 2) := by rw [root_mul_pow]
  calc x * (byzovPushkarevPolyQ n - x ^ (n - 1) - x ^ (2 * n + 1))
      = x * byzovPushkarevPolyQ n - x * x ^ (n - 1) - x * x ^ (2 * n + 1) := by ring
    _ = byzovPushkarevPolyQ n - x ^ n - x ^ (2 * n + 2) := by
        rw [root_mul_byzovPushkarevPolyQ, ha, hb]

/-- Product `x^2 * R(x) = Q(x) - x^{n+1} - 1` in `ℤ[X] / (X^{2n+3} - 1)`. -/
theorem root_sq_mul_polyR {n : ℕ} (hn : 1 ≤ n) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    x ^ 2 * byzovPushkarevPolyR n = byzovPushkarevPolyQ n - x ^ (n + 1) - 1 := by
  intro x
  rw [byzovPushkarevPolyR_def]
  have ha : x ^ 2 * x ^ (n - 1) = x ^ (n + 1) := by
    rw [root_pow_mul_pow, show 2 + (n - 1) = n + 1 by omega]
  have hb : x ^ 2 * x ^ (2 * n + 1) = 1 := by
    rw [root_pow_mul_pow, show 2 + (2 * n + 1) = 2 * n + 3 by omega,
      root_pow_two_mul_add_three]
  calc x ^ 2 * (byzovPushkarevPolyQ n - x ^ (n - 1) - x ^ (2 * n + 1))
      = x ^ 2 * byzovPushkarevPolyQ n - x ^ 2 * x ^ (n - 1) - x ^ 2 * x ^ (2 * n + 1) := by ring
    _ = byzovPushkarevPolyQ n - x ^ (n + 1) - 1 := by
        rw [root_pow_mul_byzovPushkarevPolyQ n 2, ha, hb]

/-- Product `x^{n+1} * R(x) = Q(x) - x^{2n} - x^{n-1}` in `ℤ[X] / (X^{2n+3} - 1)`. -/
theorem root_pow_n_add_one_mul_polyR {n : ℕ} (hn : 1 ≤ n) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    x ^ (n + 1) * byzovPushkarevPolyR n = byzovPushkarevPolyQ n - x ^ (2 * n) - x ^ (n - 1) := by
  intro x
  rw [byzovPushkarevPolyR_def]
  have ha : x ^ (n + 1) * x ^ (n - 1) = x ^ (2 * n) := by
    rw [root_pow_mul_pow, show n + 1 + (n - 1) = 2 * n by omega]
  have hb : x ^ (n + 1) * x ^ (2 * n + 1) = x ^ (n - 1) := by
    rw [root_pow_mul_pow, root_pow_mod_eq n (n - 1) (by omega)]
  calc x ^ (n + 1) * (byzovPushkarevPolyQ n - x ^ (n - 1) - x ^ (2 * n + 1))
      = x ^ (n + 1) * byzovPushkarevPolyQ n - x ^ (n + 1) * x ^ (n - 1) -
          x ^ (n + 1) * x ^ (2 * n + 1) := by ring
    _ = byzovPushkarevPolyQ n - x ^ (2 * n) - x ^ (n - 1) := by
        rw [root_pow_mul_byzovPushkarevPolyQ n (n + 1), ha, hb]

/-- Product `x * S(x) = Q(x) - x - x^3 - x^{n+3} - x^{n+4}` in `ℤ[X] / (X^{2n+3} - 1)`. -/
theorem root_mul_polyS (n : ℕ) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    x * byzovPushkarevPolyS n =
      byzovPushkarevPolyQ n - x - x ^ 3 - x ^ (n + 3) - x ^ (n + 4) := by
  intro x
  rw [byzovPushkarevPolyS_def]
  have ha : x * x ^ 2 = x ^ 3 := by ring
  have hb : x * x ^ (n + 2) = x ^ (n + 3) := by rw [root_mul_pow]
  have hc : x * x ^ (n + 3) = x ^ (n + 4) := by rw [root_mul_pow]
  calc x * (byzovPushkarevPolyQ n - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3))
      = x * byzovPushkarevPolyQ n - x - x * x ^ 2 - x * x ^ (n + 2) - x * x ^ (n + 3) := by ring
    _ = byzovPushkarevPolyQ n - x - x ^ 3 - x ^ (n + 3) - x ^ (n + 4) := by
        rw [root_mul_byzovPushkarevPolyQ, ha, hb, hc]

/-- Product `x^2 * S(x) = Q(x) - x^2 - x^4 - x^{n+4} - x^{n+5}` in `ℤ[X] / (X^{2n+3} - 1)`. -/
theorem root_sq_mul_polyS (n : ℕ) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    x ^ 2 * byzovPushkarevPolyS n =
      byzovPushkarevPolyQ n - x ^ 2 - x ^ 4 - x ^ (n + 4) - x ^ (n + 5) := by
  intro x
  rw [byzovPushkarevPolyS_def]
  have ha : x ^ 2 * x ^ 2 = x ^ 4 := by ring
  have hb : x ^ 2 * x ^ (n + 2) = x ^ (n + 4) := by
    rw [root_pow_mul_pow, show 2 + (n + 2) = n + 4 by omega]
  have hc : x ^ 2 * x ^ (n + 3) = x ^ (n + 5) := by
    rw [root_pow_mul_pow, show 2 + (n + 3) = n + 5 by omega]
  calc x ^ 2 * (byzovPushkarevPolyQ n - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3))
      = x ^ 2 * byzovPushkarevPolyQ n - x ^ 2 - x ^ 2 * x ^ 2 - x ^ 2 * x ^ (n + 2) -
          x ^ 2 * x ^ (n + 3) := by ring
    _ = byzovPushkarevPolyQ n - x ^ 2 - x ^ 4 - x ^ (n + 4) - x ^ (n + 5) := by
        rw [root_pow_mul_byzovPushkarevPolyQ n 2, ha, hb, hc]

/-- Product `x^{n+1} * S(x) = Q(x) - x^{n+1} - x^{n+3} - 1 - x` in `ℤ[X] / (X^{2n+3} - 1)`. -/
theorem root_pow_n_add_one_mul_polyS (n : ℕ) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    x ^ (n + 1) * byzovPushkarevPolyS n =
      byzovPushkarevPolyQ n - x ^ (n + 1) - x ^ (n + 3) - 1 - x := by
  intro x
  rw [byzovPushkarevPolyS_def]
  have ha : x ^ (n + 1) * x ^ 2 = x ^ (n + 3) := by
    rw [root_pow_mul_pow, show n + 1 + 2 = n + 3 by omega]
  have hb : x ^ (n + 1) * x ^ (n + 2) = 1 := by
    rw [root_pow_mul_pow, show n + 1 + (n + 2) = 2 * n + 3 by omega, root_pow_two_mul_add_three]
  have hc : x ^ (n + 1) * x ^ (n + 3) = x := by
    rw [root_pow_mul_pow, root_pow_mod_eq n 1 (by omega), pow_one]
  calc x ^ (n + 1) * (byzovPushkarevPolyQ n - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3))
      = x ^ (n + 1) * byzovPushkarevPolyQ n - x ^ (n + 1) - x ^ (n + 1) * x ^ 2 -
          x ^ (n + 1) * x ^ (n + 2) - x ^ (n + 1) * x ^ (n + 3) := by ring
    _ = byzovPushkarevPolyQ n - x ^ (n + 1) - x ^ (n + 3) - 1 - x := by
        rw [root_pow_mul_byzovPushkarevPolyQ n (n + 1), ha, hb, hc]

end MatrixWAndShifts

/-! ### 2. Top-Row Entries `W_n(x)[0, c]` (`c ∈ {0, 1, 5, 6}`) -/

section TopRowEntries

/-- Entry `W_n(x)[0, 0] = (2n + 4) Q(x)` (Equation (15) in `\label{th:main}`). -/
theorem byzovPushkarevMatrixW_zero_zero (n : ℕ) :
    byzovPushkarevMatrixW n 0 0 = (2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n := by
  rw [byzovPushkarevMatrixW_zero_eq]
  simp only [byzovPushkarevCompactRowZero_zero, byzovPushkarevCompactRowSix_zero,
    mul_zero, add_zero, zero_add, smul_zero]
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  set P := byzovPushkarevPolyP n
  set Q := byzovPushkarevPolyQ n
  calc x * (1 + x ^ n) * Q + x ^ 2 * P * Q + x * P * Q
      = x * Q + (x * x ^ n) * Q + x ^ 2 * (P * Q) + x * (P * Q) := by ring
    _ = x * Q + x ^ (n + 1) * Q + x ^ 2 * (P * Q) + x * (P * Q) := by rw [root_mul_pow]
    _ = Q + Q + x ^ 2 * (((n : ℤ) + 1) • Q) + x * (((n : ℤ) + 1) • Q) := by
        rw [root_mul_byzovPushkarevPolyQ, root_pow_mul_byzovPushkarevPolyQ n (n + 1),
          byzovPushkarevPolyP_mul_polyQ]
    _ = Q + Q + ((n : ℤ) + 1) • (x ^ 2 * Q) + ((n : ℤ) + 1) • (x * Q) := by
        rw [mul_smul_comm, mul_smul_comm]
    _ = Q + Q + ((n : ℤ) + 1) • Q + ((n : ℤ) + 1) • Q := by
        rw [root_pow_mul_byzovPushkarevPolyQ n 2, root_mul_byzovPushkarevPolyQ]
    _ = (2 * (n : ℤ) + 4) • Q := by module

/-- Entry `W_n(x)[0, 1] = (2n + 4) Q(x)` for `n ≥ 2` (Equations (16)–(18) in `\label{th:main}`). -/
theorem byzovPushkarevMatrixW_zero_one {n : ℕ} (hn : 2 ≤ n) :
    byzovPushkarevMatrixW n 0 1 = (2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n := by
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  set P := byzovPushkarevPolyP n
  have hx_cyc : x ^ (2 * n + 3) = 1 := root_pow_two_mul_add_three n
  have h1xP : (1 - x) * P = 1 - x ^ (n + 1) := one_sub_root_mul_byzovPushkarevPolyP n
  have hform : byzovPushkarevMatrixW n 0 1 =
      (2 * x ^ (n + 2) + x ^ 3 + x) * P ^ 2 + (2 * x ^ 2 + x + 3) * P + x ^ (n + 1) + x := by
    rw [byzovPushkarevMatrixW_zero_eq]
    simp only [byzovPushkarevCompactRowZero_one, byzovPushkarevCompactRowSix_one, mul_one]
    have hx_3 : x ^ (n - 1) * x ^ 3 = x ^ (n + 2) := by
      rw [root_pow_mul_pow, show n - 1 + 3 = n + 2 by omega]
    have hx_4 : x ^ (n - 2) * x ^ 4 = x ^ (n + 2) := by
      rw [root_pow_mul_pow, show n - 2 + 4 = n + 2 by omega]
    have hx_5 : x ^ (2 * n) * x ^ 5 = x ^ 2 := by
      rw [root_pow_mul_pow, root_pow_mod_eq n 2 (by omega)]
    calc P * (x * P) + x * P * (x ^ 2 * P) + x ^ (n - 1) * P * (x ^ 3 * P) +
            x ^ (n - 2) * P * (x ^ 4 * P) + x ^ (2 * n) * (x ^ 5 * P) + x * (1 + x ^ n) +
            x ^ 2 * P + x * P + (3 : ℤ) • P
        = (x + x ^ 3 + x ^ (n - 1) * x ^ 3 + x ^ (n - 2) * x ^ 4) * P ^ 2 +
            (x ^ (2 * n) * x ^ 5 + x ^ 2 + x + 3) * P + x * x ^ n + x := by
          rw [zsmul_eq_mul]; ring
      _ = (2 * x ^ (n + 2) + x ^ 3 + x) * P ^ 2 + (2 * x ^ 2 + x + 3) * P +
            x ^ (n + 1) + x := by
          rw [hx_3, hx_4, hx_5, root_mul_pow]; ring
  have hann : (1 - x) * byzovPushkarevMatrixW n 0 1 = 0 := by
    have h1xP2 : (1 - x) * P ^ 2 = (1 - x ^ (n + 1)) * P := by
      calc (1 - x) * P ^ 2 = ((1 - x) * P) * P := by ring
        _ = (1 - x ^ (n + 1)) * P := by rw [h1xP]
    calc (1 - x) * byzovPushkarevMatrixW n 0 1
        = (2 * x ^ (n + 2) + x ^ 3 + x) * ((1 - x) * P ^ 2) +
            (2 * x ^ 2 + x + 3) * ((1 - x) * P) + (1 - x) * (x ^ (n + 1) + x) := by
          rw [hform]; ring
      _ = (2 * x ^ (n + 2) + x ^ 3 + x) * ((1 - x ^ (n + 1)) * P) +
            (2 * x ^ 2 + x + 3) * (1 - x ^ (n + 1)) + (1 - x) * (x ^ (n + 1) + x) := by
          rw [h1xP2, h1xP]
      _ = (-2 * x ^ (2 * n + 3) + x ^ (n + 2) - x ^ (n + 4) + x ^ 3 + x) * P +
            (x ^ 2 + 2 * x + 3 - 2 * x ^ (n + 1) - 2 * x ^ (n + 2) - 2 * x ^ (n + 3)) := by
          have he1 : x ^ (n + 2) * x ^ (n + 1) = x ^ (2 * n + 3) := by
            rw [root_pow_mul_pow, show n + 2 + (n + 1) = 2 * n + 3 by omega]
          have he2 : x ^ 3 * x ^ (n + 1) = x ^ (n + 4) := by
            rw [root_pow_mul_pow, show 3 + (n + 1) = n + 4 by omega]
          have he3 : x * x ^ (n + 1) = x ^ (n + 2) := by rw [root_mul_pow]
          have he4 : x ^ 2 * x ^ (n + 1) = x ^ (n + 3) := by
            rw [root_pow_mul_pow, show 2 + (n + 1) = n + 3 by omega]
          linear_combination -2 * P * he1 - P * he2 - (P + 2) * he3 - 2 * he4
      _ = (x ^ (n + 2) - x ^ (n + 4) + x ^ 3 + x - 2) * P +
            (x ^ 2 + 2 * x + 3 - 2 * x ^ (n + 1) - 2 * x ^ (n + 2) - 2 * x ^ (n + 3)) := by
          rw [hx_cyc]; ring
      _ = (x ^ (n + 3) + x ^ (n + 2) - x ^ 2 - x - 2) * ((1 - x) * P) +
            (x ^ 2 + 2 * x + 3 - 2 * x ^ (n + 1) - 2 * x ^ (n + 2) - 2 * x ^ (n + 3)) := by
          have hs1 : x ^ (n + 3) * x = x ^ (n + 4) := by rw [root_pow_mul_self]
          have hs2 : x ^ (n + 2) * x = x ^ (n + 3) := by rw [root_pow_mul_self]
          linear_combination -P * hs1 + P * hs2
      _ = (x ^ (n + 3) + x ^ (n + 2) - x ^ 2 - x - 2) * (1 - x ^ (n + 1)) +
            (x ^ 2 + 2 * x + 3 - 2 * x ^ (n + 1) - 2 * x ^ (n + 2) - 2 * x ^ (n + 3)) := by
          rw [h1xP]
      _ = -x ^ (2 * n + 3) * x - x ^ (2 * n + 3) + x + 1 := by
          have ht1 : x ^ (n + 3) * x ^ (n + 1) = x ^ (2 * n + 3) * x := by
            rw [root_pow_mul_pow, root_pow_mul_self, show n + 3 + (n + 1) = 2 * n + 3 + 1 by omega]
          have ht2 : x ^ (n + 2) * x ^ (n + 1) = x ^ (2 * n + 3) := by
            rw [root_pow_mul_pow, show n + 2 + (n + 1) = 2 * n + 3 by omega]
          have ht3 : x ^ 2 * x ^ (n + 1) = x ^ (n + 3) := by
            rw [root_pow_mul_pow, show 2 + (n + 1) = n + 3 by omega]
          have ht4 : x * x ^ (n + 1) = x ^ (n + 2) := by rw [root_mul_pow]
          linear_combination -ht1 - ht2 + ht3 + ht4
      _ = 0 := by rw [hx_cyc]; ring
  obtain ⟨c, hc⟩ :=
    (Matrix.one_sub_root_mul_eq_zero_iff (R := ℤ) (n := 2 * n + 3) (by omega)
      (byzovPushkarevMatrixW n 0 1)).mp hann
  have hev_W : Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevMatrixW n 0 1) =
      (2 * (n : ℤ) + 4) * (2 * (n : ℤ) + 3) := by
    have hevB := evalOne_byzovPushkarevCompactMatrix n
    have hCn := congrFun (congrFun (byzovPushkarevCandidateMatrix_sq_add_three_smul n) 0) 1
    have hmap : Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevMatrixW n 0 1) =
        ((Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix
            (byzovPushkarevCompactMatrix n) ^ 2 +
          (3 : ℤ) • (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix
            (byzovPushkarevCompactMatrix n)) 0 1 := by
      rw [byzovPushkarevMatrixW_def, Matrix.add_apply, sq, Matrix.mul_apply, Matrix.smul_apply,
        map_add, map_sum, map_zsmul]
      rw [Matrix.add_apply, sq, Matrix.mul_apply, Matrix.smul_apply, zsmul_eq_mul, zsmul_eq_mul,
        Int.cast_id]
      simp only [map_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
    rw [hmap, hevB, hCn, Matrix.smul_apply, allOnes_apply, smul_eq_mul, mul_one]
    ring
  have hev_c :
      Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevMatrixW n 0 1) =
        c * (2 * (n : ℤ) + 3) := by
    rw [hc, map_zsmul, Matrix.adjoinRootEvalOneHom_adjoinRootSumOne, zsmul_eq_mul]
    push_cast
    ring
  have hc_eq : c = 2 * (n : ℤ) + 4 :=
    mul_right_cancel₀ (by omega : (2 * (n : ℤ) + 3) ≠ 0) (hev_c.symm.trans hev_W)
  rw [hc, hc_eq, byzovPushkarevPolyQ_def]

/-- Entry `W_n(x)[0, 5] = (2n + 4) Q(x)` for `n ≥ 2` (Equation (19) in `\label{th:main}`). -/
theorem byzovPushkarevMatrixW_zero_five {n : ℕ} (hn : 2 ≤ n) :
    byzovPushkarevMatrixW n 0 5 = (2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n := by
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  set P := byzovPushkarevPolyP n
  set Q := byzovPushkarevPolyQ n
  set R := byzovPushkarevPolyR n
  have hx_cyc : x ^ (2 * n + 3) = 1 := root_pow_two_mul_add_three n
  have h1xP : (1 - x) * P = 1 - x ^ (n + 1) := one_sub_root_mul_byzovPushkarevPolyP n
  have hPQ : P * Q = ((n : ℤ) + 1) • Q := byzovPushkarevPolyP_mul_polyQ n
  rw [byzovPushkarevMatrixW_zero_eq, byzovPushkarevCompactRowZero_five,
    byzovPushkarevCompactRowSix_five]
  have hx1 : P * (x * x ^ (2 * n)) = x ^ (2 * n + 1) * P := by
    rw [root_mul_pow]; ring
  have hx2 : x * P * (x ^ 2 * x ^ (2 * n)) = P := by
    calc x * P * (x ^ 2 * x ^ (2 * n)) = (x * x ^ 2 * x ^ (2 * n)) * P := by ring
      _ = x ^ (2 * n + 3) * P := by
          rw [show x * x ^ 2 = x ^ 3 by ring, root_pow_mul_pow, show 3 + 2 * n = 2 * n + 3 by omega]
      _ = P := by rw [hx_cyc, one_mul]
  have hx3 : x ^ (n - 1) * P * (x ^ 3 * x ^ (2 * n)) = x ^ (n - 1) * P := by
    calc x ^ (n - 1) * P * (x ^ 3 * x ^ (2 * n))
        = x ^ (n - 1) * (x ^ 3 * x ^ (2 * n)) * P := by ring
      _ = x ^ (n - 1) * x ^ (2 * n + 3) * P := by
          rw [root_pow_mul_pow, show 3 + 2 * n = 2 * n + 3 by omega]
      _ = x ^ (n - 1) * P := by rw [hx_cyc, mul_one]
  have hx4 : x ^ (n - 2) * P * (x ^ 4 * x ^ (2 * n)) = x ^ (n - 1) * P := by
    calc x ^ (n - 2) * P * (x ^ 4 * x ^ (2 * n))
        = (x ^ (n - 2) * (x ^ 4 * x ^ (2 * n))) * P := by ring
      _ = x ^ (2 * n + 3 + (n - 1)) * P := by
          rw [root_pow_mul_pow, root_pow_mul_pow,
            show n - 2 + (4 + 2 * n) = 2 * n + 3 + (n - 1) by omega]
      _ = x ^ (n - 1) * P := by rw [root_pow_mod_eq n (n - 1) rfl]
  have hx5 : x ^ (2 * n) * (x ^ 5 * x ^ (2 * n)) = x ^ (2 * n + 2) := by
    rw [root_pow_mul_pow, root_pow_mul_pow, root_pow_mod_eq n (2 * n + 2) (by omega)]
  rw [hx1, hx2, hx3, hx4, hx5]
  have hR_exp : x * (1 + x ^ n) * R + x ^ 2 * P * R + x * P * R =
      (2 * (n : ℤ) + 4) • Q - x ^ n - x ^ (2 * n + 2) - x ^ (2 * n) - x ^ (n - 1) -
        (x ^ (n + 1) + x ^ n + 1 + x ^ (2 * n + 2)) * P := by
    calc x * (1 + x ^ n) * R + x ^ 2 * P * R + x * P * R
        = x * R + (x * x ^ n) * R + P * (x ^ 2 * R) + P * (x * R) := by ring
      _ = x * R + x ^ (n + 1) * R + P * (x ^ 2 * R) + P * (x * R) := by rw [root_mul_pow]
      _ = (Q - x ^ n - x ^ (2 * n + 2)) + (Q - x ^ (2 * n) - x ^ (n - 1)) +
            P * (Q - x ^ (n + 1) - 1) + P * (Q - x ^ n - x ^ (2 * n + 2)) := by
          rw [root_mul_polyR (by omega), root_pow_n_add_one_mul_polyR (by omega),
            root_sq_mul_polyR (by omega)]
      _ = 2 * Q + 2 * (P * Q) - x ^ n - x ^ (2 * n + 2) - x ^ (2 * n) - x ^ (n - 1) -
            (x ^ (n + 1) + x ^ n + 1 + x ^ (2 * n + 2)) * P := by ring
      _ = (2 * (n : ℤ) + 4) • Q - x ^ n - x ^ (2 * n + 2) - x ^ (2 * n) - x ^ (n - 1) -
            (x ^ (n + 1) + x ^ n + 1 + x ^ (2 * n + 2)) * P := by
          rw [hPQ, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
  calc x ^ (2 * n + 1) * P + P + x ^ (n - 1) * P + x ^ (n - 1) * P + x ^ (2 * n + 2) +
          x * (1 + x ^ n) * R + x ^ 2 * P * R + x * P * R + (3 : ℤ) • x ^ (2 * n)
      = x ^ (2 * n + 1) * P + P + 2 * x ^ (n - 1) * P + x ^ (2 * n + 2) + 3 * x ^ (2 * n) +
          (x * (1 + x ^ n) * R + x ^ 2 * P * R + x * P * R) := by rw [zsmul_eq_mul]; ring
    _ = (2 * (n : ℤ) + 4) • Q +
          (x ^ (2 * n + 1) + 2 * x ^ (n - 1) - x ^ (n + 1) - x ^ n - x ^ (2 * n + 2)) * P +
          (2 * x ^ (2 * n) - x ^ n - x ^ (n - 1)) := by rw [hR_exp]; ring
    _ = (2 * (n : ℤ) + 4) • Q +
          (x ^ (2 * n + 1) + x ^ n + 2 * x ^ (n - 1)) * ((1 - x) * P) +
          (2 * x ^ (2 * n) - x ^ n - x ^ (n - 1)) := by
        have hm3 : x ^ (n - 1) * x = x ^ n := by
          rw [root_pow_mul_self, show n - 1 + 1 = n by omega]
        linear_combination 2 * P * hm3
    _ = (2 * (n : ℤ) + 4) • Q +
          (x ^ (2 * n + 1) + x ^ n + 2 * x ^ (n - 1)) * (1 - x ^ (n + 1)) +
          (2 * x ^ (2 * n) - x ^ n - x ^ (n - 1)) := by rw [h1xP]
    _ = (2 * (n : ℤ) + 4) • Q := by
        have hk1 : x ^ (2 * n + 1) * x ^ (n + 1) = x ^ (n - 1) := by
          rw [root_pow_mul_pow, root_pow_mod_eq n (n - 1) (by omega)]
        have hk2 : x ^ n * x ^ (n + 1) = x ^ (2 * n + 1) := by
          rw [root_pow_mul_pow, show n + (n + 1) = 2 * n + 1 by omega]
        have hk3 : x ^ (n - 1) * x ^ (n + 1) = x ^ (2 * n) := by
          rw [root_pow_mul_pow, show n - 1 + (n + 1) = 2 * n by omega]
        linear_combination -hk1 - hk2 - 2 * hk3

private lemma byzovPushkarevMatrixW_zero_six_sum_S {n : ℕ} :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    let P := byzovPushkarevPolyP n
    let Q := byzovPushkarevPolyQ n
    let S := byzovPushkarevPolyS n
    x * (1 + x ^ n) * S + x ^ 2 * P * S + x * P * S =
      (2 * (n : ℤ) + 4) • Q - x - x ^ 3 - x ^ (n + 3) - x ^ (n + 4) -
        x ^ (n + 1) - x ^ (n + 3) - 1 - x -
        (x ^ 2 + x ^ 4 + x ^ (n + 4) + x ^ (n + 5) + x + x ^ 3 +
          x ^ (n + 3) + x ^ (n + 4)) * P := by
  intro x P Q S
  have hPQ : P * Q = ((n : ℤ) + 1) • Q := byzovPushkarevPolyP_mul_polyQ n
  calc x * (1 + x ^ n) * S + x ^ 2 * P * S + x * P * S
      = x * S + (x * x ^ n) * S + P * (x ^ 2 * S) + P * (x * S) := by ring
    _ = x * S + x ^ (n + 1) * S + P * (x ^ 2 * S) + P * (x * S) := by rw [root_mul_pow]
    _ = (Q - x - x ^ 3 - x ^ (n + 3) - x ^ (n + 4)) +
          (Q - x ^ (n + 1) - x ^ (n + 3) - 1 - x) +
          P * (Q - x ^ 2 - x ^ 4 - x ^ (n + 4) - x ^ (n + 5)) +
          P * (Q - x - x ^ 3 - x ^ (n + 3) - x ^ (n + 4)) := by
        rw [root_mul_polyS, root_pow_n_add_one_mul_polyS, root_sq_mul_polyS]
    _ = 2 * Q + 2 * (P * Q) - x - x ^ 3 - x ^ (n + 3) - x ^ (n + 4) -
          x ^ (n + 1) - x ^ (n + 3) - 1 - x -
          (x ^ 2 + x ^ 4 + x ^ (n + 4) + x ^ (n + 5) + x + x ^ 3 +
            x ^ (n + 3) + x ^ (n + 4)) * P := by ring
    _ = (2 * (n : ℤ) + 4) • Q - x - x ^ 3 - x ^ (n + 3) - x ^ (n + 4) -
          x ^ (n + 1) - x ^ (n + 3) - 1 - x -
          (x ^ 2 + x ^ 4 + x ^ (n + 4) + x ^ (n + 5) + x + x ^ 3 +
            x ^ (n + 3) + x ^ (n + 4)) * P := by
        rw [hPQ, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring

/-- Entry `W_n(x)[0, 6] = (2n + 4) Q(x)` for `n ≥ 2` (Equation (20) in `\label{th:main}`). -/
theorem byzovPushkarevMatrixW_zero_six {n : ℕ} (hn : 2 ≤ n) :
    byzovPushkarevMatrixW n 0 6 = (2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n := by
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  set P := byzovPushkarevPolyP n
  set Q := byzovPushkarevPolyQ n
  set S := byzovPushkarevPolyS n
  have hx_cyc : x ^ (2 * n + 3) = 1 := root_pow_two_mul_add_three n
  have h1xP : (1 - x) * P = 1 - x ^ (n + 1) := one_sub_root_mul_byzovPushkarevPolyP n
  rw [byzovPushkarevMatrixW_zero_eq, byzovPushkarevCompactRowZero_six,
    byzovPushkarevCompactRowSix_six]
  have ht1 : P * (x * (x * (1 + x ^ n))) = (x ^ 2 + x ^ (n + 2)) * P := by
    have ha : x * x * x ^ n = x ^ (n + 2) := by
      rw [mul_assoc, root_mul_pow, root_mul_pow, show n + 1 + 1 = n + 2 by omega]
    linear_combination P * ha
  have ht2 : x * P * (x ^ 2 * (x * (1 + x ^ n))) = (x ^ 4 + x ^ (n + 4)) * P := by
    have ha : x * (x ^ 2 * x) * x ^ n = x ^ (n + 4) := by
      rw [show x * (x ^ 2 * x) = x ^ 4 by ring, root_pow_mul_pow, show 4 + n = n + 4 by omega]
    calc x * P * (x ^ 2 * (x * (1 + x ^ n)))
        = (x * (x ^ 2 * x) + x * (x ^ 2 * x) * x ^ n) * P := by ring
      _ = (x ^ 4 + x ^ (n + 4)) * P := by rw [ha]; ring
  have ht3 : x ^ (n - 1) * P * (x ^ 3 * (x * (1 + x ^ n))) = (x ^ (n + 3) + 1) * P := by
    have ha : x ^ (n - 1) * (x ^ 3 * x) = x ^ (n + 3) := by
      rw [root_pow_mul_self, root_pow_mul_pow, show n - 1 + (3 + 1) = n + 3 by omega]
    have hb : x ^ (n + 3) * x ^ n = 1 := by
      rw [root_pow_mul_pow, show n + 3 + n = 2 * n + 3 by omega, hx_cyc]
    calc x ^ (n - 1) * P * (x ^ 3 * (x * (1 + x ^ n)))
        = (x ^ (n - 1) * (x ^ 3 * x)) * (1 + x ^ n) * P := by ring
      _ = (x ^ (n + 3) + x ^ (n + 3) * x ^ n) * P := by rw [ha]; ring
      _ = (x ^ (n + 3) + 1) * P := by rw [hb]
  have ht4 : x ^ (n - 2) * P * (x ^ 4 * (x * (1 + x ^ n))) = (x ^ (n + 3) + 1) * P := by
    have ha : x ^ (n - 2) * (x ^ 4 * x) = x ^ (n + 3) := by
      rw [root_pow_mul_self, root_pow_mul_pow, show n - 2 + (4 + 1) = n + 3 by omega]
    have hb : x ^ (n + 3) * x ^ n = 1 := by
      rw [root_pow_mul_pow, show n + 3 + n = 2 * n + 3 by omega, hx_cyc]
    calc x ^ (n - 2) * P * (x ^ 4 * (x * (1 + x ^ n)))
        = (x ^ (n - 2) * (x ^ 4 * x)) * (1 + x ^ n) * P := by ring
      _ = (x ^ (n + 3) + x ^ (n + 3) * x ^ n) * P := by rw [ha]; ring
      _ = (x ^ (n + 3) + 1) * P := by rw [hb]
  have ht5 : x ^ (2 * n) * (x ^ 5 * (x * (1 + x ^ n))) = x ^ 3 + x ^ (n + 3) := by
    have ha : x ^ (2 * n) * (x ^ 5 * x) = x ^ 3 := by
      rw [root_pow_mul_self, root_pow_mul_pow, root_pow_mod_eq n 3 (by omega)]
    have hb : x ^ 3 * x ^ n = x ^ (n + 3) := by
      rw [root_pow_mul_pow, show 3 + n = n + 3 by omega]
    calc x ^ (2 * n) * (x ^ 5 * (x * (1 + x ^ n)))
        = (x ^ (2 * n) * (x ^ 5 * x)) * (1 + x ^ n) := by ring
      _ = x ^ 3 + x ^ 3 * x ^ n := by rw [ha]; ring
      _ = x ^ 3 + x ^ (n + 3) := by rw [hb]
  have h3 : (3 : ℤ) • (x * (1 + x ^ n)) = 3 * x + 3 * x ^ (n + 1) := by
    calc (3 : ℤ) • (x * (1 + x ^ n)) = 3 * x + 3 * (x * x ^ n) := by
          rw [zsmul_eq_mul]; ring
      _ = 3 * x + 3 * x ^ (n + 1) := by rw [root_mul_pow]
  rw [ht1, ht2, ht3, ht4, ht5, h3]
  calc (x ^ 2 + x ^ (n + 2)) * P + (x ^ 4 + x ^ (n + 4)) * P + (x ^ (n + 3) + 1) * P +
          (x ^ (n + 3) + 1) * P + (x ^ 3 + x ^ (n + 3)) +
          x * (1 + x ^ n) * S + x ^ 2 * P * S + x * P * S + (3 * x + 3 * x ^ (n + 1))
      = ((x ^ 2 + x ^ (n + 2)) + (x ^ 4 + x ^ (n + 4)) + 2 * (x ^ (n + 3) + 1)) * P +
          (x ^ 3 + x ^ (n + 3) + 3 * x + 3 * x ^ (n + 1)) +
          (x * (1 + x ^ n) * S + x ^ 2 * P * S + x * P * S) := by ring
    _ = (2 * (n : ℤ) + 4) • Q +
          (2 - x - x ^ 3 + x ^ (n + 2) + x ^ (n + 3) - x ^ (n + 4) - x ^ (n + 5)) * P +
          (-1 + x + 2 * x ^ (n + 1) - x ^ (n + 3) - x ^ (n + 4)) := by
        rw [byzovPushkarevMatrixW_zero_six_sum_S]; ring
    _ = (2 * (n : ℤ) + 4) • Q +
          (x ^ (n + 4) + 2 * x ^ (n + 3) + x ^ (n + 2) + x ^ 2 + x + 2) * ((1 - x) * P) +
          (-1 + x + 2 * x ^ (n + 1) - x ^ (n + 3) - x ^ (n + 4)) := by
        have hm1 : x ^ (n + 4) * x = x ^ (n + 5) := by rw [root_pow_mul_self]
        have hm2 : x ^ (n + 3) * x = x ^ (n + 4) := by rw [root_pow_mul_self]
        have hm3 : x ^ (n + 2) * x = x ^ (n + 3) := by rw [root_pow_mul_self]
        linear_combination -P * hm1 - 2 * P * hm2 - P * hm3
    _ = (2 * (n : ℤ) + 4) • Q +
          (x ^ (n + 4) + 2 * x ^ (n + 3) + x ^ (n + 2) + x ^ 2 + x + 2) * (1 - x ^ (n + 1)) +
          (-1 + x + 2 * x ^ (n + 1) - x ^ (n + 3) - x ^ (n + 4)) := by rw [h1xP]
    _ = (2 * (n : ℤ) + 4) • Q := by
        have hk1 : x ^ (n + 4) * x ^ (n + 1) = x ^ 2 := by
          rw [root_pow_mul_pow, root_pow_mod_eq n 2 (by omega)]
        have hk2 : x ^ (n + 3) * x ^ (n + 1) = x := by
          rw [root_pow_mul_pow, root_pow_mod_eq n 1 (by omega), pow_one]
        have hk3 : x ^ (n + 2) * x ^ (n + 1) = 1 := by
          rw [root_pow_mul_pow, show n + 2 + (n + 1) = 2 * n + 3 by omega, hx_cyc]
        have hk4 : x ^ 2 * x ^ (n + 1) = x ^ (n + 3) := by
          rw [root_pow_mul_pow, show 2 + (n + 1) = n + 3 by omega]
        have hk5 : x * x ^ (n + 1) = x ^ (n + 2) := by rw [root_mul_pow]
        linear_combination -hk1 - 2 * hk2 - hk3 - hk4 - hk5

end TopRowEntries

end Papers.arxiv_2603_07707
