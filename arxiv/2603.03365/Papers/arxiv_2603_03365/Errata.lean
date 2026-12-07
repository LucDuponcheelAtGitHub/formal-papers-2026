module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Pell-Padovan tetranacci
   numbers and their Hadamard product with classical sequences", arXiv:2603.03365v1,
   https://arxiv.org/abs/2603.03365v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03365.ClassicalInstances

import Mathlib.Tactic.Ring

/-!
# Source Statement Discrepancies and Sharp Counterexamples (`arXiv:2603.03365`)

This module records formal counterexamples and sharp corrected identities for two typographical
and indexing discrepancies in Helmut Prodinger's note *Pell-Padovan tetranacci numbers and their
Hadamard product with classical sequences* (`arXiv:2603.03365`,
`hadamard2026.tex`):

1. **Typographical denominator `1 + cd + dz^2` (lines 122, 126, 165):**
   The TeX writes `(a + bz) / (1 + cd + dz^2)` instead of `(a + bz) / (1 + cz + dz^2)`.
   We prove both a general obstruction lemma (`verbatim_denom_mul_mk_seqX_ne`) and a concrete
   Table 1 Fibonacci witness (`erratum1_fib_counterexample`) showing that over `ℤ⟦X⟧`,
   `(1 + (-1)*(-1) + (-1)*X^2) * mk (fun n ↦ (Nat.fib (n + 1) : ℤ)) ≠ 1` (already at the
   constant coefficient, `(1 + 1) * 1 = 2 ≠ 1`), whereas replacing `1 + cd + dz^2` by
   `1 + cz + dz^2` (`seqDenomPoly_mul_mk_seqX`) restores exact equality.

2. **Omitted factor `z` on `mathscrN` (lines 126, 165--166):**
   The TeX writes `∑_{n ≥ 0} 𝒫_n z^n ⊙ (a + bz)/(1 + cz + dz^2) = 𝒩 / 𝒟`, omitting the
   factor `z` multiplying `𝒩`. Because `𝒫_0 = 0`, the constant coefficient of the left-hand side
   is `0`, while the constant coefficient of `𝒩 / 𝒟` is `𝒩(0) / 𝒟(0) = b - a*c = X_1`. Whenever
   `b - a*c ≠ 0` (including all 8 Table 1 instances over nontrivial rings for generic `x`),
   `mathscrD c d * hadamard ≠ mathscrN a b c d`. We prove the general obstruction lemma
   (`erratum2_mathscrD_mul_hadamard_ne_of_sub_ne_zero`), concrete Table 1 Fibonacci and Pell
   counterexamples (`erratum2_fib_counterexample`, `erratum2_pell_counterexample`), and the
   sharp repaired forms (`erratum2_repaired_unshifted` with numerator `X * mathscrN`, and
   `erratum2_repaired_shifted` for `n ↦ 𝒫_{n+1} X_{n+1}` with numerator `mathscrN`).

## Main declarations

* `Papers.«arxiv-2603.03365».verbatimDenomPoly`: the literal polynomial `1 + C(c*d) + C d * X^2`.
* `Papers.«arxiv-2603.03365».verbatim_denom_mul_mk_seqX_ne`: general obstruction showing
  `(verbatimDenomPoly c d : R⟦X⟧) * mk (seqX a b c d) ≠ seqNumerPoly a b` when `a * c * d ≠ 0`.
* `Papers.«arxiv-2603.03365».erratum1_fib_counterexample`,
  `Papers.«arxiv-2603.03365».erratum1_repaired_fib`: Table 1 Fibonacci counterexample and sharp
  repair for `1 + c * X + d * X ^ 2`.
* `Papers.«arxiv-2603.03365».erratum2_mathscrD_mul_hadamard_ne_of_sub_ne_zero`: general
  constant-term obstruction when `b - a * c ≠ 0`.
* `Papers.«arxiv-2603.03365».erratum2_fib_counterexample`,
  `Papers.«arxiv-2603.03365».erratum2_pell_counterexample`: concrete `ℤ⟦X⟧` counterexamples.
* `Papers.«arxiv-2603.03365».erratum2_repaired_unshifted`,
  `Papers.«arxiv-2603.03365».erratum2_repaired_shifted`: sharp repaired statements.

## Source correspondence

* `hadamard2026.tex`, lines 122, 126, 165--166:
  * Typo $1 + cd + dz^2$ vs $1 + cz + dz^2$: `verbatimDenomPoly`,
    `verbatim_denom_mul_mk_seqX_ne`, `erratum1_fib_counterexample`, `erratum1_repaired_fib`.
  * Missing factor $z$ on $\mathscr{N}$: `erratum2_mathscrD_mul_hadamard_ne_of_sub_ne_zero`,
    `erratum2_fib_counterexample`, `erratum2_pell_counterexample`,
    `erratum2_repaired_unshifted`, `erratum2_repaired_shifted`.
-/

@[expose] public section

open PowerSeries
open scoped Polynomial

namespace Papers.arxiv_2603_03365

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Erratum 1: Literal Denominator `1 + c * d + d * X ^ 2` vs `1 + c * X + d * X ^ 2` -/

/-- The literal polynomial `1 + c * d + d * X ^ 2` printed in `hadamard2026.tex`, lines 122,
126, 165 (`1 + cd + dz^2` in place of `1 + cz + dz^2`). -/
noncomputable def verbatimDenomPoly (c d : R) : R[X] :=
  1 + Polynomial.C (c * d) + Polynomial.C d * Polynomial.X ^ 2

/-- Definitional unfolding of `verbatimDenomPoly`. -/
theorem verbatimDenomPoly_def (c d : R) :
    verbatimDenomPoly c d = 1 + Polynomial.C (c * d) + Polynomial.C d * Polynomial.X ^ 2 :=
  rfl

/-- Constant-coefficient obstruction: `(verbatimDenomPoly c d : R⟦X⟧) * mk (seqX a b c d)` has
constant term `(1 + c * d) * a`, so it differs from `(seqNumerPoly a b : R⟦X⟧)` (constant term
`a`) whenever `a * c * d ≠ 0`. -/
theorem verbatim_denom_mul_mk_seqX_ne {a b c d : R} (h : a * c * d ≠ 0) :
    (verbatimDenomPoly c d : R⟦X⟧) * PowerSeries.mk (seqX a b c d) ≠
      (seqNumerPoly a b : R⟦X⟧) := by
  intro heq
  have h0 := congrArg (PowerSeries.coeff 0) heq
  rw [verbatimDenomPoly_def, seqNumerPoly_def] at h0
  simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_pow, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    map_add, map_one, map_pow, constantCoeff_C, constantCoeff_X, constantCoeff_mk,
    seqX_zero] at h0
  apply h
  linear_combination h0

/-- Concrete Table 1 counterexample (`ℤ⟦X⟧`, row 1 Fibonacci `(a, b, c, d) = (1, 0, -1, -1)`):
the literal printed denominator `1 + (-1)*(-1) + (-1)*X^2 = 2 - X^2` does not clear the denominator
of `∑ n, (Nat.fib (n + 1) : ℤ) * X ^ n`, giving constant coefficient `2 ≠ 1`. -/
theorem erratum1_fib_counterexample :
    (verbatimDenomPoly (-1 : ℤ) (-1) : ℤ⟦X⟧) *
        PowerSeries.mk (fun n ↦ (Nat.fib (n + 1) : ℤ)) ≠
      (seqNumerPoly (1 : ℤ) 0 : ℤ⟦X⟧) := by
  have hseq : PowerSeries.mk (fun n ↦ (Nat.fib (n + 1) : ℤ)) =
      PowerSeries.mk (seqX (1 : ℤ) 0 (-1) (-1)) := by
    ext n
    simp only [coeff_mk, ← kFibSeq_one_eq_fib_succ, kFibSeq_eq_seqX]
  rw [hseq]
  exact verbatim_denom_mul_mk_seqX_ne (by decide)

/-- Sharp repair for Erratum 1: replacing `1 + c * d + d * X ^ 2` by `1 + c * X + d * X ^ 2`
(`seqDenomPoly c d`) yields exact generating-function equality for Table 1 Fibonacci (and for all
`a b c d : R` via `seqDenomPoly_mul_mk_seqX`). -/
theorem erratum1_repaired_fib :
    (seqDenomPoly (-1 : ℤ) (-1) : ℤ⟦X⟧) *
        PowerSeries.mk (fun n ↦ (Nat.fib (n + 1) : ℤ)) =
      (seqNumerPoly (1 : ℤ) 0 : ℤ⟦X⟧) := by
  have hseq : PowerSeries.mk (fun n ↦ (Nat.fib (n + 1) : ℤ)) =
      PowerSeries.mk (seqX (1 : ℤ) 0 (-1) (-1)) := by
    ext n
    simp only [coeff_mk, ← kFibSeq_one_eq_fib_succ, kFibSeq_eq_seqX]
  rw [hseq]
  exact seqDenomPoly_mul_mk_seqX 1 0 (-1) (-1)

/-! ### Erratum 2: Missing Factor `X` on `mathscrN` (`hadamard2026.tex`, lines 126, 165--166) -/

/-- Because `pellPadovan R 0 = 0`, the constant coefficient of
`(mathscrD c d : R⟦X⟧) * (mk (pellPadovan R)).hadamard (mk (seqX a b c d))` is `0`, whereas the
constant coefficient of `mathscrN a b c d` is `b - a * c`. Hence the unshifted formula without `X`
fails whenever `b - a * c ≠ 0`. -/
theorem erratum2_mathscrD_mul_hadamard_ne_of_sub_ne_zero {a b c d : R} (h : b - a * c ≠ 0) :
    (mathscrD c d : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (seqX a b c d)) ≠
      (mathscrN a b c d : R⟦X⟧) := by
  intro heq
  have h0 := congrArg (PowerSeries.coeff 0) heq
  rw [Polynomial.coeff_coe, coeff_mathscrN] at h0
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_hadamard,
    constantCoeff_mk, pellPadovan_zero, zero_mul, mul_zero] at h0
  exact h h0.symm

/-- Concrete Table 1 counterexample (`ℤ⟦X⟧`, row 1 Fibonacci `(a, b, c, d) = (1, 0, -1, -1)`):
`∑ n, 𝒫_n * F_{n + 1} * X ^ n` multiplied by `mathscrD (-1) (-1)` equals `X * mathscrN`, not
`mathscrN` (`constantCoeff` is `0 ≠ 1`). -/
theorem erratum2_fib_counterexample :
    (mathscrD (-1 : ℤ) (-1) : ℤ⟦X⟧) *
        (PowerSeries.mk (pellPadovan ℤ)).hadamard
          (PowerSeries.mk fun n ↦ (Nat.fib (n + 1) : ℤ)) ≠
      (mathscrN (1 : ℤ) 0 (-1) (-1) : ℤ⟦X⟧) := by
  have hseq : PowerSeries.mk (fun n ↦ (Nat.fib (n + 1) : ℤ)) =
      PowerSeries.mk (seqX (1 : ℤ) 0 (-1) (-1)) := by
    ext n
    simp only [coeff_mk, ← kFibSeq_one_eq_fib_succ, kFibSeq_eq_seqX]
  rw [hseq]
  exact erratum2_mathscrD_mul_hadamard_ne_of_sub_ne_zero (by decide)

/-- Concrete Table 1 counterexample (`ℤ⟦X⟧`, row 2 Pell `(a, b, c, d) = (0, 1, -2, -1)`):
`mathscrD (-2) (-1) * (mk (pellPadovan ℤ)).hadamard (mk (Nat.pell ·)) ≠ mathscrN 0 1 (-2) (-1)`
(`constantCoeff` is `0 ≠ 1`). -/
theorem erratum2_pell_counterexample :
    (mathscrD (-2 : ℤ) (-1) : ℤ⟦X⟧) *
        (PowerSeries.mk (pellPadovan ℤ)).hadamard
          (PowerSeries.mk fun n ↦ (Nat.pell n : ℤ)) ≠
      (mathscrN (0 : ℤ) 1 (-2) (-1) : ℤ⟦X⟧) := by
  have hseq : PowerSeries.mk (fun n ↦ (Nat.pell n : ℤ)) =
      PowerSeries.mk (seqX (0 : ℤ) 1 (-2) (-1)) := by
    ext n
    simp only [coeff_mk, ← kPellSeq_one_eq_pell, kPellSeq_eq_seqX]
  rw [hseq]
  exact erratum2_mathscrD_mul_hadamard_ne_of_sub_ne_zero (by decide)

/-- Sharp repair 1 for Erratum 2 (including `X` on the numerator):
`(mathscrD c d : R⟦X⟧) * (mk (pellPadovan R)).hadamard (mk (seqX a b c d)) = X * mathscrN a b c d`.
-/
theorem erratum2_repaired_unshifted (a b c d : R) :
    (mathscrD c d : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (seqX a b c d)) =
      (X : R⟦X⟧) * (mathscrN a b c d : R⟦X⟧) :=
  mathscrD_mul_hadamard a b c d

/-- Sharp repair 2 for Erratum 2 (indexing the Hadamard product from `n + 1`,
i.e., `𝒫_{n+1} X_{n+1}`):
`(mathscrD c d : R⟦X⟧) * mk (fun n ↦ pellPadovan R (n + 1) * seqX a b c d (n + 1)) =`
`mathscrN a b c d`. -/
theorem erratum2_repaired_shifted (a b c d : R) :
    (mathscrD c d : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ pellPadovan R (n + 1) * seqX a b c d (n + 1)) =
      (mathscrN a b c d : R⟦X⟧) :=
  mathscrD_mul_hadamard_succ a b c d

end CommRing

end Papers.arxiv_2603_03365
