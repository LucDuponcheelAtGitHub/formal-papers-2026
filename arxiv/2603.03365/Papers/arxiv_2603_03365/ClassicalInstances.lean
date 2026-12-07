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

public import PaperLib.Algebra.LinearRecurrence.MetallicPell
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2603_03365.GeneralHadamard

import Mathlib.Tactic.Ring

/-!
# Table 1 Classical Sequence Instances and Their Hadamard Products with Pell--Padovan Numbers

This module specializes the general parametric formula
`Papers.«arxiv-2603.03365».mathscrD_mul_hadamard` (and its shifted and rational-inverse forms)
to all eight classical second-order sequences listed
in Table 1 of Helmut Prodinger's note *Pell-Padovan tetranacci numbers and their Hadamard product
with classical sequences* (`arXiv:2603.03365`, lines 143--161), over an arbitrary commutative ring
`R`:

1. **`k`-Fibonacci numbers** (`(a, b, c, d) = (1, 0, -k, -1)`): shifted `k`-Fibonacci sequence
   `n ↦ LinearRecurrence.kFib k (n + 1)` (`1, k, k^2 + 1, ...`), specializing at `k = 1` to
   `n ↦ (Nat.fib (n + 1) : R)`.
2. **`k`-Pell numbers** (`(a, b, c, d) = (0, 1, -2, -k)`): generalized `k`-Pell sequence
   `kPellSeq k` (`0, 1, 2, 4 + k, ...`), specializing at `k = 1` to `n ↦ (Nat.pell n : R)`.
3. **`k`-Jacobsthal numbers** (`(a, b, c, d) = (0, 1, -k, -2)`): generalized `k`-Jacobsthal
   sequence `kJacobsthalSeq k` (`0, 1, k, k^2 + 2, ...`), specializing at `k = 1` to
   `n ↦ (Nat.jacobsthal n : R)`.
4. **`k`-Mersenne numbers** (`(a, b, c, d) = (0, 1, -3 * k, 2)`): generalized `k`-Mersenne
   sequence `kMersenneSeq k` (`0, 1, 3k, 9k^2 - 2, ...`), specializing at `k = 1` to
   `n ↦ ((2 ^ n - 1 : ℕ) : R)`.
5. **Chebyshev polynomials of the first kind** (`(a, b, c, d) = (1, -x, -2 * x, 1)`):
   `chebyshevFirstSeq x n` = `(Polynomial.Chebyshev.T R n).eval x` (`1, x, 2x^2 - 1, ...`).
6. **Chebyshev polynomials of the second kind** (`(a, b, c, d) = (1, 0, -2 * x, 1)`):
   `chebyshevSecondSeq x n` = `(Polynomial.Chebyshev.U R n).eval x` (`1, 2x, 4x^2 - 1, ...`).
7. **Chebyshev polynomials of the third kind** (`(a, b, c, d) = (1, -1, -2 * x, 1)`):
   `chebyshevThirdSeq x n` =
   `(Polynomial.Chebyshev.U R n - Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval x`
   (`1, 2x - 1, 4x^2 - 2x - 1, ...`).
8. **Chebyshev polynomials of the fourth kind** (`(a, b, c, d) = (1, 1, -2 * x, 1)`):
   `chebyshevFourthSeq x n` =
   `(Polynomial.Chebyshev.U R n + Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval x`
   (`1, 2x + 1, 4x^2 + 2x - 1, ...`).

## Main declarations

* `Papers.«arxiv-2603.03365».kFibSeq`, `kPellSeq`, `kJacobsthalSeq`, `kMersenneSeq`,
  `chebyshevFirstSeq`, `chebyshevSecondSeq`, `chebyshevThirdSeq`, `chebyshevFourthSeq`:
  canonical definitions matching Table 1 and verified equal to `seqX` for each parameter tuple
  `(a, b, c, d)` and to canonical Mathlib/`PaperLib` sequences (`LinearRecurrence.kFib`,
  `Nat.fib`, `Nat.pell`, `Nat.jacobsthal`, `2 ^ n - 1`, `Polynomial.Chebyshev.T`,
  `Polynomial.Chebyshev.U`).
* `Papers.«arxiv-2603.03365».mathscrD_mul_hadamard_kFib`, `mathscrD_mul_hadamard_kPell`,
  `mathscrD_mul_hadamard_kJacobsthal`, `mathscrD_mul_hadamard_kMersenne`,
  `mathscrD_mul_hadamard_chebyshevFirst`, `mathscrD_mul_hadamard_chebyshevSecond`,
  `mathscrD_mul_hadamard_chebyshevThird`, `mathscrD_mul_hadamard_chebyshevFourth`:
  the eight cleared-denominator Hadamard generating function formulas.
* Rational inverse generating functions `hadamard_pellPadovan_kFib_eq_mul_inv`,
  `hadamard_pellPadovan_kPell_eq_mul_inv`, `hadamard_pellPadovan_kJacobsthal_eq_mul_inv`,
  `hadamard_pellPadovan_kMersenne_eq_mul_inv`, `hadamard_pellPadovan_chebyshevFirst_eq_mul_inv`,
  `hadamard_pellPadovan_chebyshevSecond_eq_mul_inv`,
  `hadamard_pellPadovan_chebyshevThird_eq_mul_inv`,
  `hadamard_pellPadovan_chebyshevFourth_eq_mul_inv`, together with `k = 1` specializations
  (`mathscrD_mul_hadamard_fib_succ`, `mathscrD_mul_hadamard_pell`,
  `mathscrD_mul_hadamard_jacobsthal`, `mathscrD_mul_hadamard_mersenne`) and `ℤ` witnesses.

## Source correspondence

* `hadamard2026.tex`, Table 1 (lines 143--161):
  * Row 1 ($k$-Fibonacci): `kFibSeq_eq_seqX`, `mathscrD_mul_hadamard_kFib`,
    `hadamard_pellPadovan_kFib_eq_mul_inv`, `mathscrD_mul_hadamard_fib_succ`.
  * Row 2 ($k$-Pell): `kPellSeq_eq_seqX`, `mathscrD_mul_hadamard_kPell`,
    `hadamard_pellPadovan_kPell_eq_mul_inv`, `mathscrD_mul_hadamard_pell`.
  * Row 3 ($k$-Jacobsthal): `kJacobsthalSeq_eq_seqX`, `mathscrD_mul_hadamard_kJacobsthal`,
    `hadamard_pellPadovan_kJacobsthal_eq_mul_inv`, `mathscrD_mul_hadamard_jacobsthal`.
  * Row 4 ($k$-Mersenne): `kMersenneSeq_eq_seqX`, `mathscrD_mul_hadamard_kMersenne`,
    `hadamard_pellPadovan_kMersenne_eq_mul_inv`, `mathscrD_mul_hadamard_mersenne`.
  * Row 5 (Chebyshev first kind $T_n(x)$): `chebyshevFirstSeq_eq_seqX`,
    `mathscrD_mul_hadamard_chebyshevFirst`.
  * Row 6 (Chebyshev second kind $U_n(x)$): `chebyshevSecondSeq_eq_seqX`,
    `mathscrD_mul_hadamard_chebyshevSecond`.
  * Row 7 (Chebyshev third kind $V_n(x)$): `chebyshevThirdSeq_eq_seqX`,
    `mathscrD_mul_hadamard_chebyshevThird`.
  * Row 8 (Chebyshev fourth kind $W_n(x)$): `chebyshevFourthSeq_eq_seqX`,
    `mathscrD_mul_hadamard_chebyshevFourth`.
-/

@[expose] public section

open PowerSeries
open scoped Polynomial

namespace Papers.arxiv_2603_03365

section SharedHelpers

variable {R : Type*} [CommRing R]

/-- Shared bridge proving both cleared-denominator and rational-inverse Hadamard GF identities for
any sequence `u : ℕ → R` known to equal `seqX a b c d`. -/
private lemma mathscrD_mul_hadamard_of_eq_seqX {u : ℕ → R} {a b c d : R}
    (hu : ∀ n, u n = seqX a b c d n) :
    (mathscrD c d : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk u) =
      (X : R⟦X⟧) * (mathscrN a b c d : R⟦X⟧) := by
  have hmk : PowerSeries.mk u = PowerSeries.mk (seqX a b c d) := by
    ext n
    simp [hu n]
  rw [hmk]
  exact mathscrD_mul_hadamard a b c d

/-- Shared bridge proving the rational inverse Hadamard GF identity from `u = seqX a b c d`. -/
private lemma hadamard_eq_mul_inv_of_eq_seqX {u : ℕ → R} {a b c d : R}
    (hu : ∀ n, u n = seqX a b c d n) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk u) =
      ((X : R⟦X⟧) * (mathscrN a b c d : R⟦X⟧)) *
        (((isUnit_coe_mathscrD c d).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  have hmk : PowerSeries.mk u = PowerSeries.mk (seqX a b c d) := by
    ext n
    simp [hu n]
  rw [hmk]
  exact hadamard_pellPadovan_seqX_eq_mul_inv a b c d

end SharedHelpers

section ClassicalInstances

variable {R : Type*} [CommRing R]

/-! ### 1. `k`-Fibonacci Numbers (`(a, b, c, d) = (1, 0, -k, -1)`) -/

/-- Shifted `k`-Fibonacci sequence `n ↦ LinearRecurrence.kFib k (n + 1)` over `R`, starting at
`1, k, k ^ 2 + 1, ...` (`arXiv:2603.03365`, Table 1 row 1). -/
def kFibSeq (k : R) (n : ℕ) : R :=
  LinearRecurrence.kFib k (n + 1)

/-- Definitional unfolding of `kFibSeq`. -/
theorem kFibSeq_def (k : R) (n : ℕ) :
    kFibSeq k n = LinearRecurrence.kFib k (n + 1) :=
  rfl

@[simp, grind =] theorem kFibSeq_zero (k : R) : kFibSeq k 0 = 1 := by simp [kFibSeq_def]
@[simp, grind =] theorem kFibSeq_one (k : R) : kFibSeq k 1 = k := by simp [kFibSeq_def]

/-- Second-order recurrence `kFibSeq k (n + 2) = k * kFibSeq k (n + 1) + kFibSeq k n`. -/
@[simp, grind =]
theorem kFibSeq_add_two (k : R) (n : ℕ) :
    kFibSeq k (n + 2) = k * kFibSeq k (n + 1) + kFibSeq k n := by
  simp only [kFibSeq_def]
  rw [show n + 2 + 1 = (n + 1) + 2 from rfl, LinearRecurrence.kFib_add_two]

/-- At `k = 1`, `kFibSeq 1 n` equals `(Nat.fib (n + 1) : R)`. -/
@[simp]
theorem kFibSeq_one_eq_fib_succ (n : ℕ) : kFibSeq (1 : R) n = (Nat.fib (n + 1) : R) := by
  rw [kFibSeq_def, LinearRecurrence.kFib_one_eq_fib]

/-- `kFibSeq k` coincides with `seqX 1 0 (-k) (-1)`. -/
theorem kFibSeq_eq_seqX (k : R) (n : ℕ) :
    kFibSeq k n = seqX 1 0 (-k) (-1) n := by
  refine (seqX_eq_of_isSolution ?_ ?_ ?_ n).symm
  · rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    rw [kFibSeq_add_two]
    ring
  · simp
  · simp

/-- Cleared-denominator Hadamard GF for Pell--Padovan numbers and `kFibSeq k`. -/
theorem mathscrD_mul_hadamard_kFib (k : R) :
    (mathscrD (-k) (-1) : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (kFibSeq k)) =
      (X : R⟦X⟧) * (mathscrN 1 0 (-k) (-1) : R⟦X⟧) :=
  mathscrD_mul_hadamard_of_eq_seqX (kFibSeq_eq_seqX k)

/-- Rational inverse Hadamard GF for Pell--Padovan numbers and `kFibSeq k`. -/
theorem hadamard_pellPadovan_kFib_eq_mul_inv (k : R) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (kFibSeq k)) =
      ((X : R⟦X⟧) * (mathscrN 1 0 (-k) (-1) : R⟦X⟧)) *
        (((isUnit_coe_mathscrD (-k) (-1)).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hadamard_eq_mul_inv_of_eq_seqX (kFibSeq_eq_seqX k)

/-- Specialization at `k = 1`: rational generating function for
`∑ n, 𝒫_n * F_{n + 1} * X ^ n`. -/
theorem mathscrD_mul_hadamard_fib_succ :
    (mathscrD (-1 : R) (-1) : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk fun n ↦ (Nat.fib (n + 1) : R)) =
      (X : R⟦X⟧) * (mathscrN (1 : R) 0 (-1) (-1) : R⟦X⟧) := by
  have h := mathscrD_mul_hadamard_kFib (1 : R)
  have hseq : kFibSeq (1 : R) = fun n ↦ (Nat.fib (n + 1) : R) := funext kFibSeq_one_eq_fib_succ
  rwa [hseq] at h

/-! ### 2. `k`-Pell Numbers (`(a, b, c, d) = (0, 1, -2, -k)`) -/

/-- Generalized `k`-Pell sequence over `R`, defined by `P_0 = 0`, `P_1 = 1`, and
`P_{n + 2} = 2 * P_{n + 1} + k * P_n` (`arXiv:2603.03365`, Table 1 row 2). -/
def kPellSeq (k : R) (n : ℕ) : R :=
  LinearRecurrence.horadam 0 1 2 k n

/-- Definitional unfolding of `kPellSeq`. -/
theorem kPellSeq_def (k : R) (n : ℕ) :
    kPellSeq k n = LinearRecurrence.horadam 0 1 2 k n :=
  rfl

@[simp, grind =] theorem kPellSeq_zero (k : R) : kPellSeq k 0 = 0 := rfl
@[simp, grind =] theorem kPellSeq_one (k : R) : kPellSeq k 1 = 1 := rfl
@[simp, grind =]
theorem kPellSeq_add_two (k : R) (n : ℕ) :
    kPellSeq k (n + 2) = 2 * kPellSeq k (n + 1) + k * kPellSeq k n :=
  rfl

/-- At `k = 1`, `kPellSeq 1 n` coincides with `(Nat.pell n : R)`. -/
@[simp]
theorem kPellSeq_one_eq_pell (n : ℕ) : kPellSeq (1 : R) n = (Nat.pell n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kPellSeq_add_two, Nat.pell_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih0, ih1]
    ring

/-- `kPellSeq k` coincides with `seqX 0 1 (-2) (-k)`. -/
theorem kPellSeq_eq_seqX (k : R) (n : ℕ) :
    kPellSeq k n = seqX 0 1 (-2) (-k) n := by
  refine (seqX_eq_of_isSolution ?_ ?_ ?_ n).symm
  · rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    rw [kPellSeq_add_two]
    ring
  · simp
  · simp

/-- Cleared-denominator Hadamard GF for Pell--Padovan numbers and `kPellSeq k`. -/
theorem mathscrD_mul_hadamard_kPell (k : R) :
    (mathscrD (-2) (-k) : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (kPellSeq k)) =
      (X : R⟦X⟧) * (mathscrN 0 1 (-2) (-k) : R⟦X⟧) :=
  mathscrD_mul_hadamard_of_eq_seqX (kPellSeq_eq_seqX k)

/-- Rational inverse Hadamard GF for Pell--Padovan numbers and `kPellSeq k`. -/
theorem hadamard_pellPadovan_kPell_eq_mul_inv (k : R) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (kPellSeq k)) =
      ((X : R⟦X⟧) * (mathscrN 0 1 (-2) (-k) : R⟦X⟧)) *
        (((isUnit_coe_mathscrD (-2) (-k)).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hadamard_eq_mul_inv_of_eq_seqX (kPellSeq_eq_seqX k)

/-- Specialization at `k = 1`, rational generating function for
`∑ n, 𝒫_n * Nat.pell n * X ^ n`. -/
theorem mathscrD_mul_hadamard_pell :
    (mathscrD (-2 : R) (-1) : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk fun n ↦ (Nat.pell n : R)) =
      (X : R⟦X⟧) * (mathscrN (0 : R) 1 (-2) (-1) : R⟦X⟧) := by
  have h := mathscrD_mul_hadamard_kPell (1 : R)
  have hseq : kPellSeq (1 : R) = fun n ↦ (Nat.pell n : R) := funext kPellSeq_one_eq_pell
  rwa [hseq] at h

/-! ### 3. `k`-Jacobsthal Numbers (`(a, b, c, d) = (0, 1, -k, -2)`) -/

/-- Generalized `k`-Jacobsthal sequence over `R`, defined by `J_0 = 0`, `J_1 = 1`, and
`J_{n + 2} = k * J_{n + 1} + 2 * J_n` (`arXiv:2603.03365`, Table 1 row 3). -/
def kJacobsthalSeq (k : R) (n : ℕ) : R :=
  LinearRecurrence.horadam 0 1 k 2 n

/-- Definitional unfolding of `kJacobsthalSeq`. -/
theorem kJacobsthalSeq_def (k : R) (n : ℕ) :
    kJacobsthalSeq k n = LinearRecurrence.horadam 0 1 k 2 n :=
  rfl

@[simp, grind =] theorem kJacobsthalSeq_zero (k : R) : kJacobsthalSeq k 0 = 0 := rfl
@[simp, grind =] theorem kJacobsthalSeq_one (k : R) : kJacobsthalSeq k 1 = 1 := rfl
@[simp, grind =]
theorem kJacobsthalSeq_add_two (k : R) (n : ℕ) :
    kJacobsthalSeq k (n + 2) = k * kJacobsthalSeq k (n + 1) + 2 * kJacobsthalSeq k n :=
  rfl

/-- At `k = 1`, `kJacobsthalSeq 1 n` coincides with `(Nat.jacobsthal n : R)`. -/
@[simp]
theorem kJacobsthalSeq_one_eq_jacobsthal (n : ℕ) :
    kJacobsthalSeq (1 : R) n = (Nat.jacobsthal n : R) := by
  rw [kJacobsthalSeq_def, Nat.cast_jacobsthal_eq_lucasU,
    ← LinearRecurrence.horadam_zero_one_eq_lucasU]

/-- `kJacobsthalSeq k` coincides with `seqX 0 1 (-k) (-2)`. -/
theorem kJacobsthalSeq_eq_seqX (k : R) (n : ℕ) :
    kJacobsthalSeq k n = seqX 0 1 (-k) (-2) n := by
  refine (seqX_eq_of_isSolution ?_ ?_ ?_ n).symm
  · rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    rw [kJacobsthalSeq_add_two]
    ring
  · simp
  · simp

/-- Cleared-denominator Hadamard GF for Pell--Padovan numbers and `kJacobsthalSeq k`. -/
theorem mathscrD_mul_hadamard_kJacobsthal (k : R) :
    (mathscrD (-k) (-2) : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (kJacobsthalSeq k)) =
      (X : R⟦X⟧) * (mathscrN 0 1 (-k) (-2) : R⟦X⟧) :=
  mathscrD_mul_hadamard_of_eq_seqX (kJacobsthalSeq_eq_seqX k)

/-- Rational inverse Hadamard GF for Pell--Padovan numbers and `kJacobsthalSeq k`. -/
theorem hadamard_pellPadovan_kJacobsthal_eq_mul_inv (k : R) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (kJacobsthalSeq k)) =
      ((X : R⟦X⟧) * (mathscrN 0 1 (-k) (-2) : R⟦X⟧)) *
        (((isUnit_coe_mathscrD (-k) (-2)).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hadamard_eq_mul_inv_of_eq_seqX (kJacobsthalSeq_eq_seqX k)

/-- Specialization at `k = 1`: rational generating function for
`∑ n, 𝒫_n * Nat.jacobsthal n * X ^ n`. -/
theorem mathscrD_mul_hadamard_jacobsthal :
    (mathscrD (-1 : R) (-2) : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard
          (PowerSeries.mk fun n ↦ (Nat.jacobsthal n : R)) =
      (X : R⟦X⟧) * (mathscrN (0 : R) 1 (-1) (-2) : R⟦X⟧) := by
  have h := mathscrD_mul_hadamard_kJacobsthal (1 : R)
  have hseq : kJacobsthalSeq (1 : R) = fun n ↦ (Nat.jacobsthal n : R) :=
    funext kJacobsthalSeq_one_eq_jacobsthal
  rwa [hseq] at h

/-! ### 4. `k`-Mersenne Numbers (`(a, b, c, d) = (0, 1, -3 * k, 2)`) -/

/-- Generalized `k`-Mersenne sequence over `R`, defined by `M_0 = 0`, `M_1 = 1`, and
`M_{n + 2} = 3 * k * M_{n + 1} - 2 * M_n` (`arXiv:2603.03365`, Table 1 row 4). -/
def kMersenneSeq (k : R) (n : ℕ) : R :=
  LinearRecurrence.horadam 0 1 (3 * k) (-2) n

/-- Definitional unfolding of `kMersenneSeq`. -/
theorem kMersenneSeq_def (k : R) (n : ℕ) :
    kMersenneSeq k n = LinearRecurrence.horadam 0 1 (3 * k) (-2) n :=
  rfl

@[simp, grind =] theorem kMersenneSeq_zero (k : R) : kMersenneSeq k 0 = 0 := rfl
@[simp, grind =] theorem kMersenneSeq_one (k : R) : kMersenneSeq k 1 = 1 := rfl
@[simp, grind =]
theorem kMersenneSeq_add_two (k : R) (n : ℕ) :
    kMersenneSeq k (n + 2) = 3 * k * kMersenneSeq k (n + 1) - 2 * kMersenneSeq k n := by
  rw [kMersenneSeq_def, LinearRecurrence.horadam_add_two]
  simp only [kMersenneSeq_def]
  ring

/-- At `k = 1`, `kMersenneSeq 1 n` equals the classical Mersenne number `((2 ^ n - 1 : ℕ) : R)`
(equivalently `(2 : R) ^ n - 1`). -/
@[simp]
theorem kMersenneSeq_one_eq_two_pow_sub_one (n : ℕ) :
    kMersenneSeq (1 : R) n = (2 : R) ^ n - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [kMersenneSeq_def]
  | more m ih0 ih1 =>
    rw [kMersenneSeq_add_two, ih0, ih1]
    ring

/-- Casting `((2 ^ n - 1 : ℕ) : R)` agrees with `kMersenneSeq 1 n`. -/
theorem kMersenneSeq_one_eq_natCast (n : ℕ) :
    kMersenneSeq (1 : R) n = ((2 ^ n - 1 : ℕ) : R) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rw [kMersenneSeq_one_eq_two_pow_sub_one, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]

/-- `kMersenneSeq k` coincides with `seqX 0 1 (-3 * k) 2`. -/
theorem kMersenneSeq_eq_seqX (k : R) (n : ℕ) :
    kMersenneSeq k n = seqX 0 1 (-3 * k) 2 n := by
  refine (seqX_eq_of_isSolution ?_ ?_ ?_ n).symm
  · rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    rw [kMersenneSeq_add_two]
    ring
  · simp
  · simp

/-- Cleared-denominator Hadamard GF for Pell--Padovan numbers and `kMersenneSeq k`. -/
theorem mathscrD_mul_hadamard_kMersenne (k : R) :
    (mathscrD (-3 * k) 2 : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (kMersenneSeq k)) =
      (X : R⟦X⟧) * (mathscrN 0 1 (-3 * k) 2 : R⟦X⟧) :=
  mathscrD_mul_hadamard_of_eq_seqX (kMersenneSeq_eq_seqX k)

/-- Rational inverse Hadamard GF for Pell--Padovan numbers and `kMersenneSeq k`. -/
theorem hadamard_pellPadovan_kMersenne_eq_mul_inv (k : R) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (kMersenneSeq k)) =
      ((X : R⟦X⟧) * (mathscrN 0 1 (-3 * k) 2 : R⟦X⟧)) *
        (((isUnit_coe_mathscrD (-3 * k) 2).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hadamard_eq_mul_inv_of_eq_seqX (kMersenneSeq_eq_seqX k)

/-- Specialization at `k = 1`: rational generating function for
`∑ n, 𝒫_n * (2 ^ n - 1) * X ^ n`. -/
theorem mathscrD_mul_hadamard_mersenne :
    (mathscrD (-3 : R) 2 : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk fun n ↦ ((2 ^ n - 1 : ℕ) : R)) =
      (X : R⟦X⟧) * (mathscrN (0 : R) 1 (-3) 2 : R⟦X⟧) := by
  have h := mathscrD_mul_hadamard_kMersenne (1 : R)
  have hseq : (kMersenneSeq (1 : R)) = fun n ↦ ((2 ^ n - 1 : ℕ) : R) := by
    ext n
    exact kMersenneSeq_one_eq_natCast n
  rw [hseq] at h
  simpa using h

/-! ### 5. Chebyshev First Kind `T_n(x)` (`(a, b, c, d) = (1, -x, -2 * x, 1)`) -/

/-- Chebyshev polynomials of the first kind evaluated at `x : R`: `n ↦ (Chebyshev.T R n).eval x`
(`arXiv:2603.03365`, Table 1 row 5). -/
noncomputable def chebyshevFirstSeq (x : R) (n : ℕ) : R :=
  (Polynomial.Chebyshev.T R n).eval x

/-- Definitional unfolding of `chebyshevFirstSeq`. -/
theorem chebyshevFirstSeq_def (x : R) (n : ℕ) :
    chebyshevFirstSeq x n = (Polynomial.Chebyshev.T R n).eval x :=
  rfl

@[simp]
theorem chebyshevFirstSeq_zero (x : R) : chebyshevFirstSeq x 0 = 1 := by
  simp [chebyshevFirstSeq_def]

@[simp]
theorem chebyshevFirstSeq_one (x : R) : chebyshevFirstSeq x 1 = x := by
  simp [chebyshevFirstSeq_def]

/-- Three-term recurrence `T_{n + 2}(x) = 2 * x * T_{n + 1}(x) - T_n(x)`. -/
@[simp]
theorem chebyshevFirstSeq_add_two (x : R) (n : ℕ) :
    chebyshevFirstSeq x (n + 2) =
      2 * x * chebyshevFirstSeq x (n + 1) - chebyshevFirstSeq x n := by
  simp only [chebyshevFirstSeq_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Polynomial.Chebyshev.T_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]

/-- `chebyshevFirstSeq x` coincides with `seqX 1 (-x) (-2 * x) 1`. -/
theorem chebyshevFirstSeq_eq_seqX (x : R) (n : ℕ) :
    chebyshevFirstSeq x n = seqX 1 (-x) (-2 * x) 1 n := by
  refine (seqX_eq_of_isSolution ?_ ?_ ?_ n).symm
  · rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    rw [chebyshevFirstSeq_add_two]
    ring
  · simp
  · simp [chebyshevFirstSeq_one]; ring

/-- Cleared-denominator Hadamard GF for Pell--Padovan numbers and `T_n(x)`. -/
theorem mathscrD_mul_hadamard_chebyshevFirst (x : R) :
    (mathscrD (-2 * x) 1 : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (chebyshevFirstSeq x)) =
      (X : R⟦X⟧) * (mathscrN 1 (-x) (-2 * x) 1 : R⟦X⟧) :=
  mathscrD_mul_hadamard_of_eq_seqX (chebyshevFirstSeq_eq_seqX x)

/-- Rational inverse Hadamard GF for Pell--Padovan numbers and `T_n(x)`. -/
theorem hadamard_pellPadovan_chebyshevFirst_eq_mul_inv (x : R) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (chebyshevFirstSeq x)) =
      ((X : R⟦X⟧) * (mathscrN 1 (-x) (-2 * x) 1 : R⟦X⟧)) *
        (((isUnit_coe_mathscrD (-2 * x) 1).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hadamard_eq_mul_inv_of_eq_seqX (chebyshevFirstSeq_eq_seqX x)

/-! ### 6. Chebyshev Second Kind `U_n(x)` (`(a, b, c, d) = (1, 0, -2 * x, 1)`) -/

/-- Chebyshev polynomials of the second kind evaluated at `x : R`: `n ↦ (Chebyshev.U R n).eval x`
(`arXiv:2603.03365`, Table 1 row 6). -/
noncomputable def chebyshevSecondSeq (x : R) (n : ℕ) : R :=
  (Polynomial.Chebyshev.U R n).eval x

/-- Definitional unfolding of `chebyshevSecondSeq`. -/
theorem chebyshevSecondSeq_def (x : R) (n : ℕ) :
    chebyshevSecondSeq x n = (Polynomial.Chebyshev.U R n).eval x :=
  rfl

@[simp]
theorem chebyshevSecondSeq_zero (x : R) : chebyshevSecondSeq x 0 = 1 := by
  simp [chebyshevSecondSeq_def]

@[simp]
theorem chebyshevSecondSeq_one (x : R) : chebyshevSecondSeq x 1 = 2 * x := by
  simp [chebyshevSecondSeq_def]

/-- Three-term recurrence `U_{n + 2}(x) = 2 * x * U_{n + 1}(x) - U_n(x)`. -/
@[simp]
theorem chebyshevSecondSeq_add_two (x : R) (n : ℕ) :
    chebyshevSecondSeq x (n + 2) =
      2 * x * chebyshevSecondSeq x (n + 1) - chebyshevSecondSeq x n := by
  simp only [chebyshevSecondSeq_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]

/-- `chebyshevSecondSeq x` coincides with `seqX 1 0 (-2 * x) 1`. -/
theorem chebyshevSecondSeq_eq_seqX (x : R) (n : ℕ) :
    chebyshevSecondSeq x n = seqX 1 0 (-2 * x) 1 n := by
  refine (seqX_eq_of_isSolution ?_ ?_ ?_ n).symm
  · rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    rw [chebyshevSecondSeq_add_two]
    ring
  · simp
  · simp [chebyshevSecondSeq_one]

/-- Cleared-denominator Hadamard GF for Pell--Padovan numbers and `U_n(x)`. -/
theorem mathscrD_mul_hadamard_chebyshevSecond (x : R) :
    (mathscrD (-2 * x) 1 : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (chebyshevSecondSeq x)) =
      (X : R⟦X⟧) * (mathscrN 1 0 (-2 * x) 1 : R⟦X⟧) :=
  mathscrD_mul_hadamard_of_eq_seqX (chebyshevSecondSeq_eq_seqX x)

/-- Rational inverse Hadamard GF for Pell--Padovan numbers and `U_n(x)`. -/
theorem hadamard_pellPadovan_chebyshevSecond_eq_mul_inv (x : R) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (chebyshevSecondSeq x)) =
      ((X : R⟦X⟧) * (mathscrN 1 0 (-2 * x) 1 : R⟦X⟧)) *
        (((isUnit_coe_mathscrD (-2 * x) 1).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hadamard_eq_mul_inv_of_eq_seqX (chebyshevSecondSeq_eq_seqX x)

/-! ### 7. Chebyshev Third Kind `V_n(x)` (`(a, b, c, d) = (1, -1, -2 * x, 1)`) -/

/-- Chebyshev polynomials of the third kind `V_n(x) = U_n(x) - U_{n - 1}(x)` evaluated at `x : R`
(`arXiv:2603.03365`, Table 1 row 7). -/
noncomputable def chebyshevThirdSeq (x : R) (n : ℕ) : R :=
  (Polynomial.Chebyshev.U R n - Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval x

/-- Definitional unfolding of `chebyshevThirdSeq`. -/
theorem chebyshevThirdSeq_def (x : R) (n : ℕ) :
    chebyshevThirdSeq x n =
      (Polynomial.Chebyshev.U R n - Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval x :=
  rfl

@[simp]
theorem chebyshevThirdSeq_zero (x : R) : chebyshevThirdSeq x 0 = 1 := by
  simp [chebyshevThirdSeq_def]

@[simp]
theorem chebyshevThirdSeq_one (x : R) : chebyshevThirdSeq x 1 = 2 * x - 1 := by
  simp [chebyshevThirdSeq_def]

/-- Three-term recurrence `V_{n + 2}(x) = 2 * x * V_{n + 1}(x) - V_n(x)`. -/
@[simp]
theorem chebyshevThirdSeq_add_two (x : R) (n : ℕ) :
    chebyshevThirdSeq x (n + 2) =
      2 * x * chebyshevThirdSeq x (n + 1) - chebyshevThirdSeq x n := by
  simp only [chebyshevThirdSeq_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have h1 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two R n)
  have h2 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two R ((n : ℤ) - 1))
  rw [show (n : ℤ) - 1 + 2 = n + 1 by omega, show (n : ℤ) - 1 + 1 = n by omega] at h2
  rw [show (n : ℤ) + 2 - 1 = n + 1 by omega, show (n : ℤ) + 1 - 1 = n by omega]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    at h1 h2 ⊢
  linear_combination h1 - h2

/-- `chebyshevThirdSeq x` coincides with `seqX 1 (-1) (-2 * x) 1`. -/
theorem chebyshevThirdSeq_eq_seqX (x : R) (n : ℕ) :
    chebyshevThirdSeq x n = seqX 1 (-1) (-2 * x) 1 n := by
  refine (seqX_eq_of_isSolution ?_ ?_ ?_ n).symm
  · rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    rw [chebyshevThirdSeq_add_two]
    ring
  · simp
  · simp [chebyshevThirdSeq_one]; ring

/-- Cleared-denominator Hadamard GF for Pell--Padovan numbers and `V_n(x)`. -/
theorem mathscrD_mul_hadamard_chebyshevThird (x : R) :
    (mathscrD (-2 * x) 1 : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (chebyshevThirdSeq x)) =
      (X : R⟦X⟧) * (mathscrN 1 (-1) (-2 * x) 1 : R⟦X⟧) :=
  mathscrD_mul_hadamard_of_eq_seqX (chebyshevThirdSeq_eq_seqX x)

/-- Rational inverse Hadamard GF for Pell--Padovan numbers and `V_n(x)`. -/
theorem hadamard_pellPadovan_chebyshevThird_eq_mul_inv (x : R) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (chebyshevThirdSeq x)) =
      ((X : R⟦X⟧) * (mathscrN 1 (-1) (-2 * x) 1 : R⟦X⟧)) *
        (((isUnit_coe_mathscrD (-2 * x) 1).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hadamard_eq_mul_inv_of_eq_seqX (chebyshevThirdSeq_eq_seqX x)

/-! ### 8. Chebyshev Fourth Kind `W_n(x)` (`(a, b, c, d) = (1, 1, -2 * x, 1)`) -/

/-- Chebyshev polynomials of the fourth kind `W_n(x) = U_n(x) + U_{n - 1}(x)` evaluated at `x : R`
(`arXiv:2603.03365`, Table 1 row 8). -/
noncomputable def chebyshevFourthSeq (x : R) (n : ℕ) : R :=
  (Polynomial.Chebyshev.U R n + Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval x

/-- Definitional unfolding of `chebyshevFourthSeq`. -/
theorem chebyshevFourthSeq_def (x : R) (n : ℕ) :
    chebyshevFourthSeq x n =
      (Polynomial.Chebyshev.U R n + Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval x :=
  rfl

@[simp]
theorem chebyshevFourthSeq_zero (x : R) : chebyshevFourthSeq x 0 = 1 := by
  simp [chebyshevFourthSeq_def]

@[simp]
theorem chebyshevFourthSeq_one (x : R) : chebyshevFourthSeq x 1 = 2 * x + 1 := by
  simp [chebyshevFourthSeq_def]

/-- Three-term recurrence `W_{n + 2}(x) = 2 * x * W_{n + 1}(x) - W_n(x)`. -/
@[simp]
theorem chebyshevFourthSeq_add_two (x : R) (n : ℕ) :
    chebyshevFourthSeq x (n + 2) =
      2 * x * chebyshevFourthSeq x (n + 1) - chebyshevFourthSeq x n := by
  simp only [chebyshevFourthSeq_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have h1 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two R n)
  have h2 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two R ((n : ℤ) - 1))
  rw [show (n : ℤ) - 1 + 2 = n + 1 by omega, show (n : ℤ) - 1 + 1 = n by omega] at h2
  rw [show (n : ℤ) + 2 - 1 = n + 1 by omega, show (n : ℤ) + 1 - 1 = n by omega]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h1 h2 ⊢
  linear_combination h1 + h2

/-- `chebyshevFourthSeq x` coincides with `seqX 1 1 (-2 * x) 1`. -/
theorem chebyshevFourthSeq_eq_seqX (x : R) (n : ℕ) :
    chebyshevFourthSeq x n = seqX 1 1 (-2 * x) 1 n := by
  refine (seqX_eq_of_isSolution ?_ ?_ ?_ n).symm
  · rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    rw [chebyshevFourthSeq_add_two]
    ring
  · simp
  · simp [chebyshevFourthSeq_one]; ring

/-- Cleared-denominator Hadamard GF for Pell--Padovan numbers and `W_n(x)`. -/
theorem mathscrD_mul_hadamard_chebyshevFourth (x : R) :
    (mathscrD (-2 * x) 1 : R⟦X⟧) *
        (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (chebyshevFourthSeq x)) =
      (X : R⟦X⟧) * (mathscrN 1 1 (-2 * x) 1 : R⟦X⟧) :=
  mathscrD_mul_hadamard_of_eq_seqX (chebyshevFourthSeq_eq_seqX x)

/-- Rational inverse Hadamard GF for Pell--Padovan numbers and `W_n(x)`. -/
theorem hadamard_pellPadovan_chebyshevFourth_eq_mul_inv (x : R) :
    (PowerSeries.mk (pellPadovan R)).hadamard (PowerSeries.mk (chebyshevFourthSeq x)) =
      ((X : R⟦X⟧) * (mathscrN 1 1 (-2 * x) 1 : R⟦X⟧)) *
        (((isUnit_coe_mathscrD (-2 * x) 1).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hadamard_eq_mul_inv_of_eq_seqX (chebyshevFourthSeq_eq_seqX x)

end ClassicalInstances

section Witnesses

/-- Concrete integer witness for Fibonacci (`k = 1`, row 1): direct evaluation of the first six
coefficients `0, 1, 2, 3, 15, 32` of `∑ n, 𝒫_n * F_{n + 1} * X ^ n` over `ℤ`. -/
theorem witness_fib_hadamard_coeffs :
    [pellPadovan ℤ 0 * Nat.fib 1, pellPadovan ℤ 1 * Nat.fib 2, pellPadovan ℤ 2 * Nat.fib 3,
      pellPadovan ℤ 3 * Nat.fib 4, pellPadovan ℤ 4 * Nat.fib 5, pellPadovan ℤ 5 * Nat.fib 6] =
      [0, 1, 2, 3, 15, 32] := by
  decide

/-- Concrete polynomial witness for row 1 (`k`-Fibonacci) specialization of `mathscrN`
over `ℤ`: for `(a, b, c, d) = (1, 0, -1, -1)`,
`mathscrN 1 0 (-1) (-1) = 1 + 2*X + X^3 + X^4 - X^5`. -/
theorem witness_fib_mathscrN_coeffs :
    [(mathscrN (1 : ℤ) 0 (-1) (-1)).coeff 0, (mathscrN (1 : ℤ) 0 (-1) (-1)).coeff 1,
      (mathscrN (1 : ℤ) 0 (-1) (-1)).coeff 2, (mathscrN (1 : ℤ) 0 (-1) (-1)).coeff 3,
      (mathscrN (1 : ℤ) 0 (-1) (-1)).coeff 4, (mathscrN (1 : ℤ) 0 (-1) (-1)).coeff 5] =
      [1, 2, 0, 1, 1, -1] := by
  simp only [coeff_mathscrN]
  norm_num

end Witnesses

end Papers.arxiv_2603_03365
