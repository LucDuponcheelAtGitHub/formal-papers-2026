module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07707.SearchExperiment

/-!
# Section 4 (Part 1): Quotient Polynomials $P, Q, R, S$ and Compactified Sequence $A_n(x)$

This module formalizes the polynomial algebra and compactified block matrix $A_n(x)$ from
Section 4 of Viktor A. Byzov and Igor A. Pushkarev, *On an infinite sequence of
strongly regular digraphs with parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*,
`arXiv:2603.07707v2`:

1. **Polynomials $P, Q, R, S$ and Lemma 4**:
   - `byzovPushkarevPolyQ`, `byzovPushkarevPolyR`, `byzovPushkarevPolyS` (alongside
     `byzovPushkarevPolyP` from `SearchExperiment`).
   - Lemma 4(1)–(4): `root_pow_mul_byzovPushkarevPolyQ`, `byzovPushkarevPolyP_mul_polyQ`,
     `byzovPushkarevPolyQ_sq`, `one_sub_X_mul_sum_range_P`, `one_sub_X_mul_sum_range_Q`, and
     `one_sub_root_mul_byzovPushkarevPolyP`.
   - Partition identity `root_pow_succ_succ_mul_polyP_add`:
     $x^{n+2} P(x) + x P(x) + 1 = Q(x)$ in $\mathbb{Z}[X]/(X^{2n+3} - 1)$.
2. **Compactified matrix sequence $A_n(x)$ (`\eqref{eq:seq_matrix}`)**:
   - `byzovPushkarevCompactRowZero`, `byzovPushkarevCompactRowSix`, and
     `byzovPushkarevCompactMatrix`: the $9 \times 9$ matrix over $\mathbb{Z}[X]/(X^{2n+3} - 1)$
     defined by `\eqref{eq:seq_matrix}`, together with column shift relations and wrap-around
     identities `byzovPushkarevCompactMatrix_col_five_wraps`.

## Main declarations

- `Papers.arxiv_2603_07707.byzovPushkarevPolyQ`,
  `Papers.arxiv_2603_07707.byzovPushkarevPolyR`,
  `Papers.arxiv_2603_07707.byzovPushkarevPolyS`
- `Papers.arxiv_2603_07707.root_pow_mul_byzovPushkarevPolyQ`,
  `Papers.arxiv_2603_07707.byzovPushkarevPolyP_mul_polyQ`,
  `Papers.arxiv_2603_07707.byzovPushkarevPolyQ_sq`,
  `Papers.arxiv_2603_07707.one_sub_X_mul_sum_range_P`,
  `Papers.arxiv_2603_07707.one_sub_X_mul_sum_range_Q`,
  `Papers.arxiv_2603_07707.one_sub_root_mul_byzovPushkarevPolyP`,
  `Papers.arxiv_2603_07707.root_pow_succ_succ_mul_polyP_add`
- `Papers.arxiv_2603_07707.byzovPushkarevCompactRowZero`,
  `Papers.arxiv_2603_07707.byzovPushkarevCompactRowSix`,
  `Papers.arxiv_2603_07707.byzovPushkarevCompactMatrix`

## Source correspondence

- `article.tex`:
  - Polynomial definitions (`line 268`) and `\label{lemma:PQ}` (`lines 271–287`):
    `byzovPushkarevPolyQ`, `byzovPushkarevPolyR`, `byzovPushkarevPolyS`,
    `root_pow_mul_byzovPushkarevPolyQ`, `byzovPushkarevPolyP_mul_polyQ`,
    `byzovPushkarevPolyQ_sq`, `one_sub_X_mul_sum_range_P`, `one_sub_X_mul_sum_range_Q`,
    `one_sub_root_mul_byzovPushkarevPolyP`.
  - `\eqref{eq:seq_matrix}` (`lines 289–306`): `byzovPushkarevCompactRowZero`,
    `byzovPushkarevCompactRowSix`, `byzovPushkarevCompactMatrix`, and
    `byzovPushkarevCompactMatrix_col_five_wraps`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators Polynomial

namespace Papers.arxiv_2603_07707

/-! ### 1. Polynomials `P, Q, R, S` and Lemma 4 -/

section PolynomialIdentities

/-- The all-ones polynomial `Q(x) = ∑_{i=0}^{2n+2} x^i` in `ℤ[X] / (X^{2n+3} - 1)`. -/
noncomputable def byzovPushkarevPolyQ (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) :=
  Matrix.adjoinRootSumOne ℤ (2 * n + 3)

/-- Definitional unfolding of `byzovPushkarevPolyQ`. -/
theorem byzovPushkarevPolyQ_def (n : ℕ) :
    byzovPushkarevPolyQ n = Matrix.adjoinRootSumOne ℤ (2 * n + 3) := by
  rfl

/-- The polynomial `R(x) = Q(x) - x^{n-1} - x^{2n+1}` in `ℤ[X] / (X^{2n+3} - 1)`. -/
noncomputable def byzovPushkarevPolyR (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) :=
  let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  byzovPushkarevPolyQ n - x ^ (n - 1) - x ^ (2 * n + 1)

/-- Definitional unfolding of `byzovPushkarevPolyR`. -/
theorem byzovPushkarevPolyR_def (n : ℕ) :
    byzovPushkarevPolyR n =
      byzovPushkarevPolyQ n -
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 1) -
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (2 * n + 1) := by
  rfl

/-- The polynomial `S(x) = Q(x) - 1 - x^2 - x^{n+2} - x^{n+3}` in `ℤ[X] / (X^{2n+3} - 1)`. -/
noncomputable def byzovPushkarevPolyS (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) :=
  let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  byzovPushkarevPolyQ n - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3)

/-- Definitional unfolding of `byzovPushkarevPolyS`. -/
theorem byzovPushkarevPolyS_def (n : ℕ) :
    byzovPushkarevPolyS n =
      byzovPushkarevPolyQ n - 1 -
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 -
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n + 2) -
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n + 3) := by
  rfl

@[simp]
theorem adjoinRootEvalOneHom_byzovPushkarevPolyQ (n : ℕ) :
    Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevPolyQ n) = 2 * (n : ℤ) + 3 := by
  rw [byzovPushkarevPolyQ_def, Matrix.adjoinRootEvalOneHom_adjoinRootSumOne]
  push_cast
  ring

@[simp]
theorem adjoinRootEvalOneHom_byzovPushkarevPolyR (n : ℕ) :
    Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevPolyR n) = 2 * (n : ℤ) + 1 := by
  rw [byzovPushkarevPolyR_def, map_sub, map_sub, adjoinRootEvalOneHom_byzovPushkarevPolyQ,
    map_pow, map_pow, Matrix.adjoinRootEvalOneHom_root, one_pow, one_pow]
  ring

@[simp]
theorem adjoinRootEvalOneHom_byzovPushkarevPolyS (n : ℕ) :
    Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevPolyS n) = 2 * (n : ℤ) - 1 := by
  rw [byzovPushkarevPolyS_def]
  simp only [map_sub, map_one, map_pow, adjoinRootEvalOneHom_byzovPushkarevPolyQ,
    Matrix.adjoinRootEvalOneHom_root, one_pow]
  ring

@[simp]
theorem root_pow_two_mul_add_three (n : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (2 * n + 3) = 1 := by
  have h0 : AdjoinRoot.mk (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
      (Polynomial.X ^ (2 * n + 3) - 1) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h0
  exact h0

/-- First statement of `\label{lemma:PQ}`: `x^s Q(x) ≡ Q(x) (mod x^{2n+3} - 1)` for every
`s ≥ 0`. -/
@[simp]
theorem root_pow_mul_byzovPushkarevPolyQ (n s : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ s * byzovPushkarevPolyQ n =
      byzovPushkarevPolyQ n :=
  Matrix.root_pow_mul_adjoinRootSumOne ℤ (2 * n + 3) s

@[simp]
theorem root_mul_byzovPushkarevPolyQ (n : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) * byzovPushkarevPolyQ n =
      byzovPushkarevPolyQ n :=
  Matrix.root_mul_adjoinRootSumOne ℤ (2 * n + 3)

/-- General evaluation-at-`1` absorption against `Q(x)`: `u * Q(x) = u(1) • Q(x)`. -/
theorem mul_byzovPushkarevPolyQ (n : ℕ)
    (u : AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])) :
    u * byzovPushkarevPolyQ n =
      Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) u • byzovPushkarevPolyQ n :=
  Matrix.mul_adjoinRootSumOne ℤ (2 * n + 3) u

/-- Second statement of `\label{lemma:PQ}`: `P(x) · Q(x) ≡ (n + 1) Q(x) (mod x^{2n+3} - 1)`. -/
@[simp]
theorem byzovPushkarevPolyP_mul_polyQ (n : ℕ) :
    byzovPushkarevPolyP n * byzovPushkarevPolyQ n =
      ((n : ℤ) + 1) • byzovPushkarevPolyQ n := by
  rw [mul_byzovPushkarevPolyQ, adjoinRootEvalOneHom_byzovPushkarevPolyP]

/-- Third statement of `\label{lemma:PQ}`: `Q(x)^2 ≡ (2n + 3) Q(x) (mod x^{2n+3} - 1)`. -/
@[simp]
theorem byzovPushkarevPolyQ_sq (n : ℕ) :
    byzovPushkarevPolyQ n ^ 2 = (2 * (n : ℤ) + 3) • byzovPushkarevPolyQ n := by
  rw [byzovPushkarevPolyQ_def, Matrix.adjoinRootSumOne_sq]
  push_cast
  rfl

/-- Fourth statement of `\label{lemma:PQ}`, first polynomial identity:
`(1 - X) ∑_{i=0}^n X^i = 1 - X^{n+1}` in `ℤ[X]`. -/
theorem one_sub_X_mul_sum_range_P (n : ℕ) :
    (1 - (Polynomial.X : ℤ[X])) * (∑ i ∈ Finset.range (n + 1), (Polynomial.X : ℤ[X]) ^ i) =
      1 - Polynomial.X ^ (n + 1) := by
  have h := geom_sum_mul (Polynomial.X : ℤ[X]) (n + 1)
  linear_combination -h

/-- Fourth statement of `\label{lemma:PQ}`, second polynomial identity:
`(1 - X) ∑_{i=0}^{2n+2} X^i = 1 - X^{2n+3}` in `ℤ[X]`. -/
theorem one_sub_X_mul_sum_range_Q (n : ℕ) :
    (1 - (Polynomial.X : ℤ[X])) * (∑ i ∈ Finset.range (2 * n + 3), (Polynomial.X : ℤ[X]) ^ i) =
      1 - Polynomial.X ^ (2 * n + 3) := by
  have h := geom_sum_mul (Polynomial.X : ℤ[X]) (2 * n + 3)
  linear_combination -h

/-- Quotient form of `(1 - X) P(X) = 1 - X^{n+1}` in `ℤ[X] / (X^{2n+3} - 1)`:
`(1 - x) P(x) = 1 - x^{n+1}`. -/
theorem one_sub_root_mul_byzovPushkarevPolyP (n : ℕ) :
    (1 - AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])) * byzovPushkarevPolyP n =
      1 - AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n + 1) := by
  rw [byzovPushkarevPolyP_def, ← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_sub,
    ← map_mul, one_sub_X_mul_sum_range_P, map_sub, map_one, map_pow, AdjoinRoot.mk_X]

/-- Partition identity `x^{n+2} P(x) + x P(x) + 1 = Q(x)` in `ℤ[X] / (X^{2n+3} - 1)`. -/
theorem root_pow_succ_succ_mul_polyP_add (n : ℕ) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    x ^ (n + 2) * byzovPushkarevPolyP n + x * byzovPushkarevPolyP n + 1 =
      byzovPushkarevPolyQ n := by
  intro x
  have hpoly :
      (Polynomial.X : ℤ[X]) ^ (n + 2) * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) +
          Polynomial.X * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) + 1 =
        ∑ i ∈ Finset.range (2 * n + 3), Polynomial.X ^ i := by
    have hsplit1 :
        ∑ i ∈ Finset.range (2 * n + 3), (Polynomial.X : ℤ[X]) ^ i =
          ∑ i ∈ Finset.range (n + 2), Polynomial.X ^ i +
            ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ (n + 2 + i) := by
      have hm : 2 * n + 3 = (n + 2) + (n + 1) := by omega
      rw [hm, Finset.sum_range_add]
    have hsplit2 :
        ∑ i ∈ Finset.range (n + 2), (Polynomial.X : ℤ[X]) ^ i =
          1 + ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ (i + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit1, hsplit2, Finset.mul_sum, Finset.mul_sum]
    have hs1 :
        ∑ i ∈ Finset.range (n + 1), (Polynomial.X : ℤ[X]) ^ (n + 2) * Polynomial.X ^ i =
          ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ (n + 2 + i) :=
      Finset.sum_congr rfl fun i _ ↦ (pow_add _ _ _).symm
    have hs2 :
        ∑ i ∈ Finset.range (n + 1), (Polynomial.X : ℤ[X]) * Polynomial.X ^ i =
          ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']
    rw [hs1, hs2]
    ring
  rw [byzovPushkarevPolyQ_def, Matrix.adjoinRootSumOne_def, Matrix.circulantPoly_const_one,
    ← hpoly, byzovPushkarevPolyP_def]
  simp only [x, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, ← map_add, ← map_one (AdjoinRoot.mk _)]

end PolynomialIdentities

/-! ### 2. Sequence of Compactified Matrices `A_n(x)` (`\eqref{eq:seq_matrix}`) -/

section SequenceMatrix

/-- First row of the compactified matrix `A_n(x)` in `\eqref{eq:seq_matrix}` (`0`-indexed
columns `0..8` corresponding to `1..9`):
`[0, P, x P, x^{n-1} P, x^{n-2} P, x^{2n}, x(1 + x^n), x^2 P, x P]`. -/
noncomputable def byzovPushkarevCompactRowZero (n : ℕ) :
    Fin 9 → AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) :=
  let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  let P := byzovPushkarevPolyP n
  ![0, P, x * P, x ^ (n - 1) * P, x ^ (n - 2) * P, x ^ (2 * n), x * (1 + x ^ n), x ^ 2 * P, x * P]

/-- Definitional unfolding of `byzovPushkarevCompactRowZero`. -/
theorem byzovPushkarevCompactRowZero_def (n : ℕ) :
    byzovPushkarevCompactRowZero n =
      let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
      let P := byzovPushkarevPolyP n
      ![0, P, x * P, x ^ (n - 1) * P, x ^ (n - 2) * P, x ^ (2 * n), x * (1 + x ^ n),
        x ^ 2 * P, x * P] := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_zero (n : ℕ) :
    byzovPushkarevCompactRowZero n 0 = 0 := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_one (n : ℕ) :
    byzovPushkarevCompactRowZero n 1 = byzovPushkarevPolyP n := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_two (n : ℕ) :
    byzovPushkarevCompactRowZero n 2 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) * byzovPushkarevPolyP n := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_three (n : ℕ) :
    byzovPushkarevCompactRowZero n 3 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 1) *
        byzovPushkarevPolyP n := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_four (n : ℕ) :
    byzovPushkarevCompactRowZero n 4 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 2) *
        byzovPushkarevPolyP n := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_five (n : ℕ) :
    byzovPushkarevCompactRowZero n 5 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (2 * n) := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_six (n : ℕ) :
    byzovPushkarevCompactRowZero n 6 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
        (1 + AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ n) := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_seven (n : ℕ) :
    byzovPushkarevCompactRowZero n 7 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 * byzovPushkarevPolyP n := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowZero_eight (n : ℕ) :
    byzovPushkarevCompactRowZero n 8 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) * byzovPushkarevPolyP n := by
  rfl

/-- Seventh row (repeated in rows 7, 8, 9) of `A_n(x)` in `\eqref{eq:seq_matrix}` (`0`-indexed
columns `0..8`): `[Q, 1, x, x^{n-1}, x^{n-2}, R, S, x^2, x]`. -/
noncomputable def byzovPushkarevCompactRowSix (n : ℕ) :
    Fin 9 → AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) :=
  let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  ![byzovPushkarevPolyQ n, 1, x, x ^ (n - 1), x ^ (n - 2),
    byzovPushkarevPolyR n, byzovPushkarevPolyS n, x ^ 2, x]

/-- Definitional unfolding of `byzovPushkarevCompactRowSix`. -/
theorem byzovPushkarevCompactRowSix_def (n : ℕ) :
    byzovPushkarevCompactRowSix n =
      let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
      ![byzovPushkarevPolyQ n, 1, x, x ^ (n - 1), x ^ (n - 2),
        byzovPushkarevPolyR n, byzovPushkarevPolyS n, x ^ 2, x] := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_zero (n : ℕ) :
    byzovPushkarevCompactRowSix n 0 = byzovPushkarevPolyQ n := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_one (n : ℕ) :
    byzovPushkarevCompactRowSix n 1 = 1 := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_two (n : ℕ) :
    byzovPushkarevCompactRowSix n 2 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_three (n : ℕ) :
    byzovPushkarevCompactRowSix n 3 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 1) := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_four (n : ℕ) :
    byzovPushkarevCompactRowSix n 4 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 2) := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_five (n : ℕ) :
    byzovPushkarevCompactRowSix n 5 = byzovPushkarevPolyR n := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_six (n : ℕ) :
    byzovPushkarevCompactRowSix n 6 = byzovPushkarevPolyS n := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_seven (n : ℕ) :
    byzovPushkarevCompactRowSix n 7 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 := by
  rfl

@[simp]
theorem byzovPushkarevCompactRowSix_eight (n : ℕ) :
    byzovPushkarevCompactRowSix n 8 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) := by
  rfl

/-- The `9 × 9` compactified matrix `A_n(x)` over `ℤ[X] / (X^{2n+3} - 1)` defined in
`\eqref{eq:seq_matrix}`. Rows `0..5` equal `x^r · row_0` (noting that for `r = 3, 4, 5` and
`c = 5`, `x^r · x^{2n} = x^{2n + r} = 1, x, x^2` modulo `x^{2n+3} - 1`), and rows `6..8` equal
`row_6`. -/
noncomputable def byzovPushkarevCompactMatrix (n : ℕ) :
    Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])) :=
  let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  let r0 := byzovPushkarevCompactRowZero n
  let r6 := byzovPushkarevCompactRowSix n
  Matrix.of ![
    r0,
    fun c ↦ x ^ 1 * r0 c,
    fun c ↦ x ^ 2 * r0 c,
    fun c ↦ x ^ 3 * r0 c,
    fun c ↦ x ^ 4 * r0 c,
    fun c ↦ x ^ 5 * r0 c,
    r6, r6, r6]

/-- Definitional unfolding of `byzovPushkarevCompactMatrix` in terms of `row_0` and `row_6`. -/
theorem byzovPushkarevCompactMatrix_def (n : ℕ) :
    byzovPushkarevCompactMatrix n =
      Matrix.of fun (r c : Fin 9) ↦
        if (r : ℕ) < 6 then
          AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (r : ℕ) *
            byzovPushkarevCompactRowZero n c
        else
          byzovPushkarevCompactRowSix n c := by
  ext r c
  fin_cases r <;> simp [byzovPushkarevCompactMatrix]

/-- Entry `(r, c)` of `byzovPushkarevCompactMatrix n` for top rows `r < 6`. -/
theorem byzovPushkarevCompactMatrix_apply_top {n : ℕ} {r : Fin 9} (hr : (r : ℕ) < 6)
    (c : Fin 9) :
    byzovPushkarevCompactMatrix n r c =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (r : ℕ) *
        byzovPushkarevCompactRowZero n c := by
  rw [byzovPushkarevCompactMatrix_def, Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Entry `(r, c)` of `byzovPushkarevCompactMatrix n` for bottom rows `r ≥ 6`. -/
theorem byzovPushkarevCompactMatrix_apply_bot {n : ℕ} {r : Fin 9} (hr : ¬ (r : ℕ) < 6)
    (c : Fin 9) :
    byzovPushkarevCompactMatrix n r c = byzovPushkarevCompactRowSix n c := by
  rw [byzovPushkarevCompactMatrix_def, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr]

@[simp]
theorem byzovPushkarevCompactMatrix_zero_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 0 c = byzovPushkarevCompactRowZero n c := by
  rfl

@[simp]
theorem byzovPushkarevCompactMatrix_one_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 1 c =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
        byzovPushkarevCompactRowZero n c := by
  rw [byzovPushkarevCompactMatrix_apply_top (by decide), Fin.val_one, pow_one]

@[simp]
theorem byzovPushkarevCompactMatrix_two_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 2 c =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 *
        byzovPushkarevCompactRowZero n c := by
  rfl

@[simp]
theorem byzovPushkarevCompactMatrix_three_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 3 c =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 3 *
        byzovPushkarevCompactRowZero n c := by
  rfl

@[simp]
theorem byzovPushkarevCompactMatrix_four_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 4 c =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 4 *
        byzovPushkarevCompactRowZero n c := by
  rfl

@[simp]
theorem byzovPushkarevCompactMatrix_five_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 5 c =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 5 *
        byzovPushkarevCompactRowZero n c := by
  rfl

@[simp]
theorem byzovPushkarevCompactMatrix_six_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 6 c = byzovPushkarevCompactRowSix n c := by
  rfl

@[simp]
theorem byzovPushkarevCompactMatrix_seven_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 7 c = byzovPushkarevCompactRowSix n c := by
  rfl

@[simp]
theorem byzovPushkarevCompactMatrix_eight_apply (n : ℕ) (c : Fin 9) :
    byzovPushkarevCompactMatrix n 8 c = byzovPushkarevCompactRowSix n c := by
  rfl

/-- Column `2` of `byzovPushkarevCompactMatrix n` equals `x` times column `1`. -/
theorem byzovPushkarevCompactMatrix_col_two (n : ℕ) (r : Fin 9) :
    byzovPushkarevCompactMatrix n r 2 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
        byzovPushkarevCompactMatrix n r 1 := by
  by_cases hr : (r : ℕ) < 6
  · rw [byzovPushkarevCompactMatrix_apply_top hr, byzovPushkarevCompactMatrix_apply_top hr,
      byzovPushkarevCompactRowZero_two, byzovPushkarevCompactRowZero_one]
    ring
  · rw [byzovPushkarevCompactMatrix_apply_bot hr, byzovPushkarevCompactMatrix_apply_bot hr,
      byzovPushkarevCompactRowSix_two, byzovPushkarevCompactRowSix_one, mul_one]

/-- Column `3` of `byzovPushkarevCompactMatrix n` equals `x^{n-1}` times column `1`. -/
theorem byzovPushkarevCompactMatrix_col_three (n : ℕ) (r : Fin 9) :
    byzovPushkarevCompactMatrix n r 3 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 1) *
        byzovPushkarevCompactMatrix n r 1 := by
  by_cases hr : (r : ℕ) < 6
  · rw [byzovPushkarevCompactMatrix_apply_top hr, byzovPushkarevCompactMatrix_apply_top hr,
      byzovPushkarevCompactRowZero_three, byzovPushkarevCompactRowZero_one]
    ring
  · rw [byzovPushkarevCompactMatrix_apply_bot hr, byzovPushkarevCompactMatrix_apply_bot hr,
      byzovPushkarevCompactRowSix_three, byzovPushkarevCompactRowSix_one, mul_one]

/-- Column `4` of `byzovPushkarevCompactMatrix n` equals `x^{n-2}` times column `1`. -/
theorem byzovPushkarevCompactMatrix_col_four (n : ℕ) (r : Fin 9) :
    byzovPushkarevCompactMatrix n r 4 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (n - 2) *
        byzovPushkarevCompactMatrix n r 1 := by
  by_cases hr : (r : ℕ) < 6
  · rw [byzovPushkarevCompactMatrix_apply_top hr, byzovPushkarevCompactMatrix_apply_top hr,
      byzovPushkarevCompactRowZero_four, byzovPushkarevCompactRowZero_one]
    ring
  · rw [byzovPushkarevCompactMatrix_apply_bot hr, byzovPushkarevCompactMatrix_apply_bot hr,
      byzovPushkarevCompactRowSix_four, byzovPushkarevCompactRowSix_one, mul_one]

/-- Column `7` of `byzovPushkarevCompactMatrix n` equals `x^2` times column `1`. -/
theorem byzovPushkarevCompactMatrix_col_seven (n : ℕ) (r : Fin 9) :
    byzovPushkarevCompactMatrix n r 7 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ 2 *
        byzovPushkarevCompactMatrix n r 1 := by
  by_cases hr : (r : ℕ) < 6
  · rw [byzovPushkarevCompactMatrix_apply_top hr, byzovPushkarevCompactMatrix_apply_top hr,
      byzovPushkarevCompactRowZero_seven, byzovPushkarevCompactRowZero_one]
    ring
  · rw [byzovPushkarevCompactMatrix_apply_bot hr, byzovPushkarevCompactMatrix_apply_bot hr,
      byzovPushkarevCompactRowSix_seven, byzovPushkarevCompactRowSix_one, mul_one]

/-- Column `8` of `byzovPushkarevCompactMatrix n` equals `x` times column `1`. -/
theorem byzovPushkarevCompactMatrix_col_eight (n : ℕ) (r : Fin 9) :
    byzovPushkarevCompactMatrix n r 8 =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
        byzovPushkarevCompactMatrix n r 1 := by
  by_cases hr : (r : ℕ) < 6
  · rw [byzovPushkarevCompactMatrix_apply_top hr, byzovPushkarevCompactMatrix_apply_top hr,
      byzovPushkarevCompactRowZero_eight, byzovPushkarevCompactRowZero_one]
    ring
  · rw [byzovPushkarevCompactMatrix_apply_bot hr, byzovPushkarevCompactMatrix_apply_bot hr,
      byzovPushkarevCompactRowSix_eight, byzovPushkarevCompactRowSix_one, mul_one]

/-- Explicit check that entries `(3, 5), (4, 5), (5, 5)` (`1`-indexed `(4, 6), (5, 6), (6, 6)`) of
`byzovPushkarevCompactMatrix n` coincide with `1, x, x^2` as printed in `\eqref{eq:seq_matrix}`. -/
theorem byzovPushkarevCompactMatrix_col_five_wraps (n : ℕ) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    byzovPushkarevCompactMatrix n 3 5 = 1 ∧
      byzovPushkarevCompactMatrix n 4 5 = x ∧
      byzovPushkarevCompactMatrix n 5 5 = x ^ 2 := by
  intro x
  have hx0 : x ^ (2 * n + 3) = 1 := root_pow_two_mul_add_three n
  refine ⟨?_, ?_, ?_⟩
  · change x ^ 3 * x ^ (2 * n) = 1
    calc x ^ 3 * x ^ (2 * n) = x ^ (3 + 2 * n) := (pow_add _ _ _).symm
      _ = x ^ (2 * n + 3) := by congr 1; omega
      _ = 1 := hx0
  · change x ^ 4 * x ^ (2 * n) = x
    calc x ^ 4 * x ^ (2 * n) = x ^ (4 + 2 * n) := (pow_add x _ _).symm
      _ = x ^ ((2 * n + 3) + 1) := by congr 1; omega
      _ = x := by rw [pow_add x, hx0, one_mul, pow_one]
  · change x ^ 5 * x ^ (2 * n) = x ^ 2
    calc x ^ 5 * x ^ (2 * n) = x ^ (5 + 2 * n) := (pow_add x _ _).symm
      _ = x ^ ((2 * n + 3) + 2) := by congr 1; omega
      _ = x ^ 2 := by rw [pow_add x, hx0, one_mul]

end SequenceMatrix

end Papers.arxiv_2603_07707
