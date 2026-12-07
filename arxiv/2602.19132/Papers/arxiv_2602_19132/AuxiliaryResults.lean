module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Auxiliary Results: Chebyshev-II Derivatives and Positive Zero Factorizations

This module formalizes the Chebyshev-II derivative expansions, root simplicity, and paired
quadratic factorizations from Section 2 ("Auxiliary results") of Dmitrishin, Gray, and Stokolos,
*Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of
the Second Kind* (`arXiv:2602.19132v2`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2602_19132.factorial_sub_eq_mul_choose`,
  `Papers.arxiv_2602_19132.chebyshevU_eq_sum`,
  `Papers.arxiv_2602_19132.eval_chebyshevU_eq_sum`,
  `Papers.arxiv_2602_19132.chebyshevU_neg`: alternating binomial power-basis expansion and
  negative-index reflection identity for Chebyshev polynomials of the second kind.
* `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_sum`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_self`,
  `Papers.arxiv_2602_19132.coeff_iterate_derivative_chebyshevU_sub_two_mul`,
  `Papers.arxiv_2602_19132.coeff_iterate_derivative_chebyshevU_eq_zero_of_odd`,
  `Papers.arxiv_2602_19132.natDegree_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_ne_zero`,
  `Papers.arxiv_2602_19132.leadingCoeff_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_comp_neg_X`: explicit power-basis sum,
  degree, nonvanishing, leading coefficient, and reflection parity of `U_N^{(s)}`.
* `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_add_two_sub`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_sum_prodinger`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_sum_prodinger_real`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_sum_prodinger_complex`:
  iterated-derivative recurrence step and Prodinger's expansion of `U_N^{(s)}` (`1 ≤ s ≤ N`) in
  the Chebyshev-II basis.
* `Papers.arxiv_2602_19132.card_roots_toFinset_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.card_roots_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.splits_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.nodup_roots_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.separable_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.mem_Ioo_of_mem_roots_iterate_derivative_chebyshevU`,
  `Papers.arxiv_2602_19132.chebyshevDerivPosRoots`,
  `Papers.arxiv_2602_19132.chebyshevDerivPosRoot`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_prod`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_prod_of_even`,
  `Papers.arxiv_2602_19132.iterate_derivative_chebyshevU_eq_prod_of_odd`: simple real zeros of
  `U_N^{(s)}` in `(-1, 1)`, strictly increasing positive zero enumeration, and paired quadratic
  factorizations.

## Source correspondence

* `main.tex`, Section 2 (lines 122–168):
  - Eq. `\label{cheby-eq}` and line 136: `chebyshevU_eq_sum`, `eval_chebyshevU_eq_sum`,
    `factorial_sub_eq_mul_choose`, `chebyshevU_neg`.
  - Eq. `\label{cheby-der-eqn1}` and lines 148, 161: `iterate_derivative_chebyshevU_eq_sum`,
    `iterate_derivative_chebyshevU_self`, `natDegree_iterate_derivative_chebyshevU`,
    `leadingCoeff_iterate_derivative_chebyshevU`.
  - Eq. `\label{cheby-der-eqn2}`: `iterate_derivative_chebyshevU_eq_sum_prodinger`,
    `iterate_derivative_chebyshevU_eq_sum_prodinger_real`,
    `iterate_derivative_chebyshevU_eq_sum_prodinger_complex`.
  - Positive zeros `ν_j^{(s)}` and paired quadratic factorizations (lines 151, 160–167):
    `splits_iterate_derivative_chebyshevU`, `nodup_roots_iterate_derivative_chebyshevU`,
    `mem_Ioo_of_mem_roots_iterate_derivative_chebyshevU`, `chebyshevDerivPosRoots`,
    `chebyshevDerivPosRoot`, `iterate_derivative_chebyshevU_eq_prod`,
    `iterate_derivative_chebyshevU_eq_prod_of_even`,
    `iterate_derivative_chebyshevU_eq_prod_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19132

open Finset Polynomial
open scoped Nat Polynomial

/-! ### 1. Explicit Monomial Expansion and Negative-Index Formula for $U_N$ -/

/-- Factorial representation `(N - j)! = j! * (N - 2 * j)! * (N - j).choose j` for `2 * j ≤ N`. -/
theorem factorial_sub_eq_mul_choose {N j : ℕ} (hj : 2 * j ≤ N) :
    (N - j)! = j ! * (N - 2 * j)! * (N - j).choose j := by
  have hle : j ≤ N - j := by omega
  have hsub : N - j - j = N - 2 * j := by omega
  have h := (Nat.choose_mul_factorial_mul_factorial hle).symm
  rw [hsub] at h
  linarith

/-- Explicit alternating binomial expansion of the Chebyshev polynomial of the second kind
`U_N(X)` over any commutative ring `R`:
`U_N(X) = ∑ j ∈ range (N / 2 + 1), (-1)^j * (N - j).choose j * (2 * X)^(N - 2 * j)`. -/
theorem chebyshevU_eq_sum (R : Type*) [CommRing R] (N : ℕ) :
    Polynomial.Chebyshev.U R (N : ℤ) =
      ∑ j ∈ Finset.range (N / 2 + 1),
        (-1 : R[X]) ^ j * ((N - j).choose j : R[X]) * (2 * X) ^ (N - 2 * j) := by
  induction N using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hrec : Polynomial.Chebyshev.U R ((n + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.U R ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.U R (n : ℤ) := by
      simp [Nat.cast_add]
    rw [hrec, ih1, ih0]
    have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
    rw [hdiv]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_zero]
    have hmul : 2 * X * ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
        (-1 : R[X]) ^ j * ((n + 1 - j).choose j : R[X]) * (2 * X) ^ (n + 1 - 2 * j) =
        (2 * X) ^ (n + 2) + ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : R[X]) ^ (k + 1) * ((n - k).choose (k + 1) : R[X]) * (2 * X) ^ (n - 2 * k) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_zero]
      have hlead : (2 * X : R[X]) * (2 * X) ^ (n + 1) = (2 * X) ^ (n + 2) :=
        (pow_succ' (2 * X : R[X]) (n + 1)).symm
      rw [hlead, add_comm]
      congr 1
      have hsub_le : (n + 1) / 2 ≤ n / 2 + 1 := by omega
      symm
      rw [← Finset.sum_subset (Finset.range_mono hsub_le)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hexp : n - 2 * k = n + 1 - 2 * (k + 1) + 1 := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub1, hexp, pow_succ]
        ring
      · intro k hk1 hk2
        rw [Finset.mem_range] at hk1 hk2
        have hlt : n - k < k + 1 := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [hmul]
    have hcomb : ∀ k ∈ Finset.range (n / 2 + 1),
        (-1 : R[X]) ^ (k + 1) * ((n - k).choose (k + 1) : R[X]) * (2 * X) ^ (n - 2 * k) -
          (-1 : R[X]) ^ k * ((n - k).choose k : R[X]) * (2 * X) ^ (n - 2 * k) =
        (-1 : R[X]) ^ (k + 1) * ((n + 2 - (k + 1)).choose (k + 1) : R[X]) *
          (2 * X) ^ (n + 2 - 2 * (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
      have h2 : n + 2 - 2 * (k + 1) = n - 2 * k := by omega
      rw [h1, h2, Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : R[X])]
      ring
    calc ((2 * X : R[X]) ^ (n + 2) + ∑ k ∈ Finset.range (n / 2 + 1),
            (-1 : R[X]) ^ (k + 1) * ((n - k).choose (k + 1) : R[X]) * (2 * X) ^ (n - 2 * k)) -
          ∑ j ∈ Finset.range (n / 2 + 1),
            (-1 : R[X]) ^ j * ((n - j).choose j : R[X]) * (2 * X) ^ (n - 2 * j)
        = (∑ k ∈ Finset.range (n / 2 + 1),
            ((-1 : R[X]) ^ (k + 1) * ((n - k).choose (k + 1) : R[X]) * (2 * X) ^ (n - 2 * k) -
              (-1 : R[X]) ^ k * ((n - k).choose k : R[X]) * (2 * X) ^ (n - 2 * k))) +
          (2 * X) ^ (n + 2) := by rw [Finset.sum_sub_distrib]; ring
      _ = (∑ k ∈ Finset.range (n / 2 + 1),
            (-1 : R[X]) ^ (k + 1) * ((n + 2 - (k + 1)).choose (k + 1) : R[X]) *
              (2 * X) ^ (n + 2 - 2 * (k + 1))) +
          (2 * X) ^ (n + 2) := by rw [Finset.sum_congr rfl hcomb]

/-- Pointwise evaluation of `U_N(z)` over `ℂ` via its explicit binomial sum. -/
theorem eval_chebyshevU_eq_sum (N : ℕ) (z : ℂ) :
    (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval z =
      ∑ j ∈ Finset.range (N / 2 + 1),
        (-1 : ℂ) ^ j * ((N - j).choose j : ℂ) * (2 * z) ^ (N - 2 * j) := by
  rw [chebyshevU_eq_sum ℂ N, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Negative-index reflection identity `U_{-N} = -U_{N - 2}` for Chebyshev polynomials of the
second kind over any commutative ring `R`. -/
theorem chebyshevU_neg (R : Type*) [CommRing R] (N : ℕ) :
    Polynomial.Chebyshev.U R (-(N : ℤ)) = -Polynomial.Chebyshev.U R ((N : ℤ) - 2) :=
  Polynomial.Chebyshev.U_neg R (N : ℤ)

/-! ### 2. Explicit Power-Basis Formula and Degree/Parity Properties of $U_N^{(s)}$ -/

private lemma iterate_derivative_sum {R : Type*} [CommRing R] {ι : Type*} (s : ℕ)
    (S : Finset ι) (f : ι → R[X]) :
    Polynomial.derivative^[s] (∑ i ∈ S, f i) = ∑ i ∈ S, Polynomial.derivative^[s] (f i) := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.iterate_succ_apply']

private lemma iterate_derivative_C_mul {R : Type*} [CommRing R] (s : ℕ) (c : R) (p : R[X]) :
    Polynomial.derivative^[s] (C c * p) = C c * Polynomial.derivative^[s] p := by
  induction s generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, derivative_C_mul, ih, Function.iterate_succ_apply]

/-- Explicit power-basis expansion of the `s`-th formal derivative `U_N^{(s)}(X)` (`s ≤ N`) over
any commutative ring `R`:
`U_N^{(s)}(X) = s! * ∑ j ∈ range ((N - s) / 2 + 1),
  (-1)^j * (N - j).choose j * (N - 2 * j).choose s * 2^(N - 2 * j) * X^(N - 2 * j - s)`. -/
theorem iterate_derivative_chebyshevU_eq_sum (R : Type*) [CommRing R] {N s : ℕ} (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ)) =
      (s ! : R[X]) *
        ∑ j ∈ Finset.range ((N - s) / 2 + 1),
          (-1 : R[X]) ^ j * ((N - j).choose j : R[X]) * ((N - 2 * j).choose s : R[X]) *
            (2 : R[X]) ^ (N - 2 * j) * X ^ (N - 2 * j - s) := by
  rw [chebyshevU_eq_sum R N, iterate_derivative_sum, Finset.mul_sum]
  have hterm : ∀ j : ℕ,
      Polynomial.derivative^[s]
          ((-1 : R[X]) ^ j * ((N - j).choose j : R[X]) * (2 * X) ^ (N - 2 * j)) =
        (s ! : R[X]) * ((-1 : R[X]) ^ j * ((N - j).choose j : R[X]) *
          ((N - 2 * j).choose s : R[X]) * (2 : R[X]) ^ (N - 2 * j) * X ^ (N - 2 * j - s)) := by
    intro j
    have hc : (-1 : R[X]) ^ j * ((N - j).choose j : R[X]) * (2 * X) ^ (N - 2 * j) =
        C ((-1 : R) ^ j * ((N - j).choose j : R) * (2 : R) ^ (N - 2 * j)) *
          X ^ (N - 2 * j) := by
      rw [mul_pow]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]
      ring
    rw [hc, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]
    ring
  simp_rw [hterm]
  have hle : (N - s) / 2 + 1 ≤ N / 2 + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hle)]
  intro j hj1 hj2
  rw [Finset.mem_range] at hj1 hj2
  have hlt : N - 2 * j < s := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- At `s = N`, the `N`-th formal derivative of `U_N` equals the constant `2^N * N!`. -/
theorem iterate_derivative_chebyshevU_self (R : Type*) [CommRing R] (N : ℕ) :
    Polynomial.derivative^[N] (Polynomial.Chebyshev.U R (N : ℤ)) =
      C ((2 : R) ^ N * (N ! : R)) := by
  rw [iterate_derivative_chebyshevU_eq_sum R (le_refl N)]
  simp only [Nat.sub_self, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
    pow_zero, mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    one_mul, mul_one, map_mul, map_pow, map_ofNat, map_natCast]
  ring

/-- Coefficient formula for `U_N^{(s)}` (`s ≤ N`) over any commutative ring `R`:
for `k = N - s - 2 * j` (`j ≤ (N - s) / 2`), the `k`-th coefficient is
`s! * (-1)^j * (N - j).choose j * (N - 2 * j).choose s * 2^(N - 2 * j)`. -/
theorem coeff_iterate_derivative_chebyshevU_sub_two_mul (R : Type*) [CommRing R] {N s j : ℕ}
    (hs : s ≤ N) (hj : j ≤ (N - s) / 2) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).coeff (N - s - 2 * j) =
      (s ! : R) * (-1 : R) ^ j * ((N - j).choose j : R) * ((N - 2 * j).choose s : R) *
        (2 : R) ^ (N - 2 * j) := by
  rw [iterate_derivative_chebyshevU_eq_sum R hs, Finset.mul_sum, finsetSum_coeff]
  have hj_mem : j ∈ Finset.range ((N - s) / 2 + 1) := Finset.mem_range.mpr (by omega)
  have hterm : ∀ i : ℕ,
      ((s ! : R[X]) * ((-1 : R[X]) ^ i * ((N - i).choose i : R[X]) *
        ((N - 2 * i).choose s : R[X]) * (2 : R[X]) ^ (N - 2 * i) * X ^ (N - 2 * i - s))).coeff
        (N - s - 2 * j) =
      if N - s - 2 * j = N - 2 * i - s then
        (s ! : R) * (-1 : R) ^ i * ((N - i).choose i : R) * ((N - 2 * i).choose s : R) *
          (2 : R) ^ (N - 2 * i)
      else 0 := by
    intro i
    have hc : (s ! : R[X]) * ((-1 : R[X]) ^ i * ((N - i).choose i : R[X]) *
        ((N - 2 * i).choose s : R[X]) * (2 : R[X]) ^ (N - 2 * i) * X ^ (N - 2 * i - s)) =
      C ((s ! : R) * (-1 : R) ^ i * ((N - i).choose i : R) * ((N - 2 * i).choose s : R) *
        (2 : R) ^ (N - 2 * i)) * X ^ (N - 2 * i - s) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]
      ring
    rw [hc, coeff_C_mul_X_pow]
  simp_rw [hterm]
  rw [Finset.sum_eq_single j]
  · have heq : N - s - 2 * j = N - 2 * j - s := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : i = j) hne
  · intro hnot
    exact absurd hj_mem hnot

/-- Vanishing of off-parity (and above-degree) coefficients of `U_N^{(s)}` (`s ≤ N`):
if `N - s < k` or `Odd (N - s - k)`, then `(U_N^{(s)}).coeff k = 0`. -/
theorem coeff_iterate_derivative_chebyshevU_eq_zero_of_odd {R : Type*} [CommRing R] {N s k : ℕ}
    (hs : s ≤ N) (hk : N - s < k ∨ Odd (N - s - k)) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).coeff k = 0 := by
  rw [iterate_derivative_chebyshevU_eq_sum R hs, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hc : (s ! : R[X]) * ((-1 : R[X]) ^ i * ((N - i).choose i : R[X]) *
      ((N - 2 * i).choose s : R[X]) * (2 : R[X]) ^ (N - 2 * i) * X ^ (N - 2 * i - s)) =
    C ((s ! : R) * (-1 : R) ^ i * ((N - i).choose i : R) * ((N - 2 * i).choose s : R) *
      (2 : R) ^ (N - 2 * i)) * X ^ (N - 2 * i - s) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]
    ring
  rw [hc, coeff_C_mul_X_pow]
  refine ite_eq_right_iff.mpr fun heq ↦ ?_
  rcases hk with hgt | ⟨m, hm⟩ <;> omega

/-- Exact degree `(U_N^{(s)}).natDegree = N - s` for `s ≤ N` over any domain of characteristic
zero. -/
theorem natDegree_iterate_derivative_chebyshevU (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).natDegree = N - s := by
  have htop : (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).coeff (N - s) =
      (s ! : R) * (N.choose s : R) * (2 : R) ^ N := by
    have h := coeff_iterate_derivative_chebyshevU_sub_two_mul R hs (Nat.zero_le ((N - s) / 2))
    simpa using h
  have hne : (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).coeff (N - s) ≠ 0 := by
    rw [htop]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ two_ne_zero)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    · exact Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hne)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact coeff_iterate_derivative_chebyshevU_eq_zero_of_odd hs (Or.inl hk)

/-- Nonvanishing of `U_N^{(s)}` for `s ≤ N` over any domain of characteristic zero. -/
theorem iterate_derivative_chebyshevU_ne_zero (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    {N s : ℕ} (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ)) ≠ 0 := by
  intro hz
  have h := coeff_iterate_derivative_chebyshevU_sub_two_mul R hs (Nat.zero_le ((N - s) / 2))
  rw [hz, coeff_zero] at h
  simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one] at h
  have hne : (s ! : R) * (N.choose s : R) * (2 : R) ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne')) (pow_ne_zero _ two_ne_zero)
  exact hne h.symm

/-- Leading coefficient `(U_N^{(s)}).leadingCoeff = (N! / (N - s)!) * 2^N` over any field of
characteristic zero for `s ≤ N`. -/
theorem leadingCoeff_iterate_derivative_chebyshevU (K : Type*) [Field K] [CharZero K] {N s : ℕ}
    (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (N : ℤ))).leadingCoeff =
      ((N ! : K) / ((N - s)! : K)) * (2 : K) ^ N := by
  rw [leadingCoeff, natDegree_iterate_derivative_chebyshevU K hs]
  have h := coeff_iterate_derivative_chebyshevU_sub_two_mul K hs (Nat.zero_le ((N - s) / 2))
  simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one] at h
  rw [h]
  have hfac : (s ! : K) * (N.choose s : K) * ((N - s)! : K) = (N ! : K) := by
    have hn := Nat.choose_mul_factorial_mul_factorial hs
    have hc : (N.choose s : K) * (s ! : K) * ((N - s)! : K) = (N ! : K) := by exact_mod_cast hn
    linear_combination hc
  have hns : ((N - s)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv : (s ! : K) * (N.choose s : K) = (N ! : K) / ((N - s)! : K) :=
    (eq_div_iff hns).mpr hfac
  rw [hdiv]

/-- Reflection parity of `U_N^{(s)}` over any commutative ring `R` (`s ≤ N`):
`(U_N^{(s)}).comp (-X) = (-1)^(N - s) * U_N^{(s)}`. -/
theorem iterate_derivative_chebyshevU_comp_neg_X (R : Type*) [CommRing R] {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).comp (-X) =
      C ((-1 : R) ^ (N - s)) * Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ)) := by
  have h1 := Polynomial.iterate_derivative_comp_neg_X (Polynomial.Chebyshev.U R (N : ℤ)) s
  rw [Polynomial.Chebyshev.U_comp_neg_X R N, iterate_derivative_C_mul] at h1
  have hmul : C ((-1 : R) ^ s) *
      (C ((-1 : R) ^ s) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).comp (-X)) =
      (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).comp (-X) := by
    rw [← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one,
      one_mul]
  rw [← hmul, ← h1, ← mul_assoc, ← map_mul]
  congr 2
  have hpow : (-1 : R) ^ s * (-1 : R) ^ N = (-1 : R) ^ (N - s) := by
    have hN : s + N = (N - s) + 2 * s := by omega
    rw [← pow_add, hN, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hpow]

/-! ### 3. Prodinger's Chebyshev-II Expansion of $U_N^{(s)}$ -/

private lemma derivative_chebyshevU_sub (R : Type*) [CommRing R] (k : ℤ) :
    (Polynomial.Chebyshev.U R (k + 2)).derivative - (Polynomial.Chebyshev.U R k).derivative =
      2 * (k + 2 : R[X]) * Polynomial.Chebyshev.U R (k + 1) := by
  have h := congrArg Polynomial.derivative (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U R k)
  rw [derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_sub,
    Polynomial.Chebyshev.T_derivative_eq_U] at h
  have hsub : k + 2 - 1 = k + 1 := by ring
  rw [hsub] at h
  linear_combination (norm := (push_cast; ring_nf)) -h

/-- Iterated-derivative recurrence step for Chebyshev polynomials of the second kind (`1 ≤ s`):
`(U_{N+2})^{(s)} - (U_N)^{(s)} = 2 * (N + 2) * (U_{N+1})^{(s - 1)}`. -/
theorem iterate_derivative_chebyshevU_add_two_sub (R : Type*) [CommRing R] (N : ℕ)
    {s : ℕ} (hs : 1 ≤ s) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U R ((N + 2 : ℕ) : ℤ)) -
        Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ)) =
      C (2 * ((N + 2 : ℕ) : R)) *
        Polynomial.derivative^[s - 1] (Polynomial.Chebyshev.U R ((N + 1 : ℕ) : ℤ)) := by
  cases s with
  | zero => omega
  | succ d =>
    rw [Nat.add_sub_cancel, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← iterate_derivative_sub]
    have hstep : Polynomial.derivative (Polynomial.Chebyshev.U R ((N + 2 : ℕ) : ℤ)) -
        Polynomial.derivative (Polynomial.Chebyshev.U R (N : ℤ)) =
        C (2 * ((N + 2 : ℕ) : R)) * Polynomial.Chebyshev.U R ((N + 1 : ℕ) : ℤ) := by
      have h := derivative_chebyshevU_sub R (N : ℤ)
      have h1 : (N : ℤ) + 2 = ((N + 2 : ℕ) : ℤ) := by omega
      have h2 : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2] at h
      rw [h]
      simp only [map_mul, map_ofNat, map_natCast]
      push_cast
      ring
    rw [hstep, iterate_derivative_C_mul]

private lemma prodinger_coeff_step (K : Type*) [Field K] [CharZero K] (r m j : ℕ)
    (hj : j ≤ m / 2) :
    let s := r + 1
    let N := s + 1 + m
    ((2 : K) ^ (s + 1) / ((s ! : ℕ) : K)) *
        ((((N - j)! * (j + s)! : ℕ) : K) / (((j ! * (m - j + 1)! : ℕ) : K))) *
        ((m - 2 * j + 1 : ℕ) : K) +
      (2 * ((N + 2 : ℕ) : K)) * (((2 : K) ^ s / ((r ! : ℕ) : K))) *
        ((((N - j)! * (j + 1 + r)! : ℕ) : K) / ((((j + 1)! * (m - j + 2)! : ℕ) : K))) *
        ((m - 2 * j + 1 : ℕ) : K) =
    ((2 : K) ^ (s + 1) / ((s ! : ℕ) : K)) *
      ((((N - j + 1)! * (j + s + 1)! : ℕ) : K) / ((((j + 1)! * (m - j + 2)! : ℕ) : K))) *
      ((m - 2 * j + 1 : ℕ) : K) := by
  intro s N
  have hjs : j + 1 + r = j + s := by omega
  rw [hjs]
  have hfac1 : ((N - j + 1)! : ℕ) = (N - j + 1) * (N - j)! := Nat.factorial_succ (N - j)
  have hfac2 : ((j + s + 1)! : ℕ) = (j + s + 1) * (j + s)! := Nat.factorial_succ (j + s)
  have hfac3 : ((j + 1)! : ℕ) = (j + 1) * j ! := Nat.factorial_succ j
  have hfac4 : ((m - j + 2)! : ℕ) = (m - j + 2) * (m - j + 1)! := Nat.factorial_succ (m - j + 1)
  have hfacs : (s ! : ℕ) = s * r ! := Nat.factorial_succ r
  rw [hfac1, hfac2, hfac3, hfac4, hfacs]
  have hr_ne : ((r ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs_ne : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_ne : ((j ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj1_ne : (j : K) + 1 ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
  have hmj1f_ne : (((m - j + 1)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmj2_ne : ((m - j : ℕ) : K) + 2 ≠ 0 := by exact_mod_cast (by omega : m - j + 2 ≠ 0)
  have hNj_eq : ((N - j : ℕ) : K) = (s : K) + 1 + (m : K) - (j : K) := by
    have hle1 : j ≤ N := by omega
    have hNdef : (N : K) = (s : K) + 1 + (m : K) := by simp only [N]; push_cast; ring
    rw [Nat.cast_sub hle1, hNdef]
  have hmj_eq : ((m - j : ℕ) : K) = (m : K) - (j : K) := Nat.cast_sub (by omega)
  have hNdef : (N : K) = (s : K) + 1 + (m : K) := by simp only [N]; push_cast; ring
  have hsdef : (s : K) = (r : K) + 1 := by simp only [s]; push_cast; ring
  push_cast
  rw [pow_succ (2 : K) s]
  field_simp [hr_ne, hs_ne, hj_ne, hj1_ne, hmj1f_ne, hmj2_ne]
  rw [hNj_eq, hmj_eq, hNdef, hsdef]
  ring

/-- Prodinger's formula for the `s`-th formal derivative of `U_N` (`1 ≤ s ≤ N`) expanded in the
Chebyshev-II basis over any field `K` of characteristic zero. -/
theorem iterate_derivative_chebyshevU_eq_sum_prodinger (K : Type*) [Field K] [CharZero K]
    {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (N : ℤ)) =
      C ((2 : K) ^ s / ((s - 1)! : K)) *
        ∑ j ∈ Finset.range ((N - s) / 2 + 1),
          C ((((N - j)! * (j + s - 1)! : ℕ) : K) / (((j ! * (N - j - s + 1)! : ℕ) : K)) *
              ((N - s - 2 * j + 1 : ℕ) : K)) *
            Polynomial.Chebyshev.U K ((N - s - 2 * j : ℕ) : ℤ) := by
  cases s with
  | zero => omega
  | succ r =>
    clear hs1
    revert N
    induction r with
    | zero =>
      intro N hN
      have hN1 : 1 ≤ N := hN
      clear hN
      change Polynomial.derivative^[1] (Polynomial.Chebyshev.U K (N : ℤ)) =
        C ((2 : K) ^ 1 / ((1 - 1)! : K)) *
          ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
            C ((((N - j)! * (j + 1 - 1)! : ℕ) : K) / (((j ! * (N - j - 1 + 1)! : ℕ) : K)) *
                ((N - 1 - 2 * j + 1 : ℕ) : K)) *
              Polynomial.Chebyshev.U K ((N - 1 - 2 * j : ℕ) : ℤ)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN1
      clear hN1
      induction m using Nat.twoStepInduction with
      | zero =>
        have h := iterate_derivative_chebyshevU_self K 1
        simpa using h
      | one =>
        change Polynomial.derivative (Polynomial.Chebyshev.U K 2) =
          C ((2 : K) ^ 1 / ((0 ! : ℕ) : K)) *
            ∑ j ∈ Finset.range (1 / 2 + 1),
              C ((((2 - j)! * (j + 0)! : ℕ) : K) / (((j ! * (2 - j)! : ℕ) : K)) *
                  ((1 - 2 * j + 1 : ℕ) : K)) *
                Polynomial.Chebyshev.U K ((1 - 2 * j : ℕ) : ℤ)
        simp only [Nat.reduceDiv, zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, mul_zero,
          Polynomial.Chebyshev.U_two, Polynomial.Chebyshev.U_one]
        simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add,
          derivative_X_pow, C_ofNat, derivative_one, sub_zero]
        norm_num
        ring
      | more m ih0 _ =>
        have hN2 : 1 + (m + 2) = 1 + m + 2 := by omega
        rw [hN2]
        have hdiff := iterate_derivative_chebyshevU_add_two_sub K (1 + m) (le_refl 1)
        have hstep : Polynomial.derivative^[1] (Polynomial.Chebyshev.U K ((1 + m + 2 : ℕ) : ℤ)) =
            Polynomial.derivative^[1] (Polynomial.Chebyshev.U K ((1 + m : ℕ) : ℤ)) +
              C (2 * ((1 + m + 2 : ℕ) : K)) * Polynomial.Chebyshev.U K ((1 + m + 1 : ℕ) : ℤ) := by
          rw [Nat.sub_self, Function.iterate_zero_apply] at hdiff
          linear_combination hdiff
        rw [hstep, ih0]
        have hsubA : 1 + m + 2 - 1 = m + 2 := by omega
        have hsubB : 1 + m - 1 = m := by omega
        rw [hsubA, hsubB]
        have hdiv : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
        rw [hdiv]
        conv_rhs => rw [Finset.sum_range_succ', mul_add]
        have hj0 : C ((((1 + m + 2 - 0)! * (0 + 1 - 1)! : ℕ) : K) /
              (((0 ! * (1 + m + 2 - 0 - 1 + 1)! : ℕ) : K)) * ((m + 2 - 2 * 0 + 1 : ℕ) : K)) *
            Polynomial.Chebyshev.U K ((m + 2 - 2 * 0 : ℕ) : ℤ) =
            C (((1 + m + 2 : ℕ) : K)) * Polynomial.Chebyshev.U K ((1 + m + 1 : ℕ) : ℤ) := by
          have hm1 : m + 2 - 2 * 0 = 1 + m + 1 := by omega
          have hm2 : 1 + m + 2 - 0 - 1 + 1 = 1 + m + 2 := by omega
          have hm3 : m + 2 - 2 * 0 + 1 = 1 + m + 2 := by omega
          have hm4 : 0 + 1 - 1 = 0 := rfl
          rw [hm3, hm2, hm1, hm4]
          simp only [Nat.sub_zero, Nat.factorial_zero, mul_one, one_mul]
          have hne : (((1 + m + 2)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [div_self hne, one_mul]
        rw [hj0]
        have hsum_eq : ∑ k ∈ Finset.range (m / 2 + 1),
            C ((((1 + m + 2 - (k + 1))! * (k + 1 + 1 - 1)! : ℕ) : K) /
                ((((k + 1)! * (1 + m + 2 - (k + 1) - 1 + 1)! : ℕ) : K)) *
                ((m + 2 - 2 * (k + 1) + 1 : ℕ) : K)) *
              Polynomial.Chebyshev.U K ((m + 2 - 2 * (k + 1) : ℕ) : ℤ) =
            ∑ j ∈ Finset.range (m / 2 + 1),
              C ((((1 + m - j)! * (j + 1 - 1)! : ℕ) : K) /
                  (((j ! * (1 + m - j - 1 + 1)! : ℕ) : K)) * ((m - 2 * j + 1 : ℕ) : K)) *
                Polynomial.Chebyshev.U K ((m - 2 * j : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have ha1 : 1 + m + 2 - (j + 1) = 1 + m + 1 - j := by omega
          have ha2 : 1 + m + 2 - (j + 1) - 1 + 1 = 1 + m + 1 - j := by omega
          have ha3 : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
          have ha4 : 1 + m - j - 1 + 1 = 1 + m - j := by omega
          have ha5 : j + 1 - 1 = j := by omega
          rw [ha2, ha1, ha3, ha4, Nat.add_sub_cancel, ha5]
          have hden1 : (((j + 1)! * (1 + m + 1 - j)! : ℕ) : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          have hden2 : ((j ! * (1 + m - j)! : ℕ) : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          have h1 : (((1 + m + 1 - j)! * (j + 1)! : ℕ) : K) =
              (((j + 1)! * (1 + m + 1 - j)! : ℕ) : K) := by rw [mul_comm]
          have h2 : (((1 + m - j)! * j ! : ℕ) : K) = ((j ! * (1 + m - j)! : ℕ) : K) := by
            rw [mul_comm]
          rw [h1, div_self hden1, h2, div_self hden2]
        rw [hsum_eq]
        have hc2 : C ((2 : K) ^ 1 / ((1 - 1)! : K)) = C (2 : K) := by simp
        rw [hc2, ← mul_assoc, ← C_mul, add_comm]
    | succ r ihr =>
      intro N hN
      set s := r + 1
      have hNs : s + 1 ≤ N := hN
      clear hN
      change Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U K (N : ℤ)) =
        C ((2 : K) ^ (s + 1) / (((s + 1 - 1)! : ℕ) : K)) *
          ∑ j ∈ Finset.range ((N - (s + 1)) / 2 + 1),
            C ((((N - j)! * (j + (s + 1) - 1)! : ℕ) : K) /
                (((j ! * (N - j - (s + 1) + 1)! : ℕ) : K)) *
                ((N - (s + 1) - 2 * j + 1 : ℕ) : K)) *
              Polynomial.Chebyshev.U K ((N - (s + 1) - 2 * j : ℕ) : ℤ)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNs
      clear hNs
      induction m using Nat.twoStepInduction with
      | zero =>
        rw [add_zero, iterate_derivative_chebyshevU_self K (s + 1)]
        simp only [Nat.sub_self, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.add_sub_cancel, mul_zero, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one,
          mul_one, Nat.cast_one, div_one]
        have hU0 : Polynomial.Chebyshev.U K ((0 : ℕ) : ℤ) = 1 := by simp
        rw [hU0, mul_one, ← C_mul]
        congr 1
        have hsf : ((s ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp [hsf]
      | one =>
        have h1 := iterate_derivative_chebyshevU_eq_sum K (N := s + 1 + 1) (s := s + 1) (by omega)
        rw [h1]
        have hsub : s + 1 + 1 - (s + 1) = 1 := by omega
        have hsub2 : s + 1 + 1 - 2 * 0 - (s + 1) = 1 := by omega
        simp only [Finset.sum_singleton, Finset.range_one, Nat.reduceDiv, zero_add, hsub]
        rw [hsub2, pow_one]
        simp only [pow_zero, mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
          Nat.add_sub_cancel, Nat.factorial_zero, Polynomial.Chebyshev.U_one]
        have hch : (s + 1 + 1).choose (s + 1) = s + 1 + 1 := Nat.choose_succ_self_right (s + 1)
        have hfac2 : ((1 + 1)! : ℕ) = 2 := rfl
        have hfac_succ : ((s + 1 + 1)! : ℕ) = (s + 1 + 1) * (s + 1)! := Nat.factorial_succ (s + 1)
        rw [hch, hfac2, hfac_succ]
        have hcast1 : (((s + 1)! : ℕ) : K[X]) = C (((s + 1)! : ℕ) : K) := (C_eq_natCast _).symm
        have hcast2 : ((s + 1 + 1 : ℕ) : K[X]) = C ((s + 1 + 1 : ℕ) : K) := (C_eq_natCast _).symm
        have hpow2 : (2 : K[X]) ^ (s + 1 + 1) = C ((2 : K) ^ (s + 1 + 1)) := by
          simp [C_ofNat]
        have h2X : (2 : K[X]) * X = C 2 * X := by simp [C_ofNat]
        rw [h2X, hcast1, hcast2, hpow2]
        simp only [← mul_assoc, ← C_mul]
        congr 2
        have hsf : ((s ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        rw [pow_succ (2 : K) (s + 1)]
        field_simp [hsf]
      | more m ih0 _ =>
        have hs1 : 1 ≤ s + 1 := by omega
        have hN2 : s + 1 + (m + 2) = (s + 1 + m) + 2 := by omega
        rw [hN2]
        have hdiff := iterate_derivative_chebyshevU_add_two_sub K (s + 1 + m) hs1
        have hstep : Polynomial.derivative^[s + 1]
              (Polynomial.Chebyshev.U K ((s + 1 + m + 2 : ℕ) : ℤ)) =
            Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U K ((s + 1 + m : ℕ) : ℤ)) +
              C (2 * ((s + 1 + m + 2 : ℕ) : K)) *
                Polynomial.derivative^[s]
                  (Polynomial.Chebyshev.U K ((s + 1 + m + 1 : ℕ) : ℤ)) := by
          rw [Nat.add_sub_cancel] at hdiff
          linear_combination hdiff
        have hihr : Polynomial.derivative^[s]
              (Polynomial.Chebyshev.U K ((s + 1 + m + 1 : ℕ) : ℤ)) =
            C ((2 : K) ^ s / (((s - 1)! : ℕ) : K)) *
              ∑ j ∈ Finset.range ((s + 1 + m + 1 - s) / 2 + 1),
                C ((((s + 1 + m + 1 - j)! * (j + s - 1)! : ℕ) : K) /
                    (((j ! * (s + 1 + m + 1 - j - s + 1)! : ℕ) : K)) *
                    ((s + 1 + m + 1 - s - 2 * j + 1 : ℕ) : K)) *
                  Polynomial.Chebyshev.U K ((s + 1 + m + 1 - s - 2 * j : ℕ) : ℤ) :=
          ihr (N := s + 1 + m + 1) (by omega)
        rw [hstep, ih0, hihr]
        set N := s + 1 + m with hN_def
        have hsubA : N + 2 - (s + 1) = m + 2 := by omega
        have hsubB : N - (s + 1) = m := by omega
        have hsubC : N + 1 - s = m + 2 := by omega
        have hsubS : s + 1 - 1 = s := by omega
        rw [hsubA, hsubB, hsubC, hsubS]
        have hdiv : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
        rw [hdiv]
        conv_rhs => rw [Finset.sum_range_succ', mul_add]
        conv in (∑ j ∈ Finset.range ((m / 2 + 1) + 1), _) => rw [Finset.sum_range_succ']
        rw [mul_add, mul_add]
        have hj0 : C (2 * ((N + 2 : ℕ) : K)) *
            (C ((2 : K) ^ s / (((s - 1)! : ℕ) : K)) *
              (C ((((N + 1 - 0)! * (0 + s - 1)! : ℕ) : K) /
                  (((0 ! * (N + 1 - 0 - s + 1)! : ℕ) : K)) * ((m + 2 - 2 * 0 + 1 : ℕ) : K)) *
                Polynomial.Chebyshev.U K ((m + 2 - 2 * 0 : ℕ) : ℤ))) =
            C ((2 : K) ^ (s + 1) / ((s ! : ℕ) : K)) *
              (C ((((N + 2 - 0)! * (0 + (s + 1) - 1)! : ℕ) : K) /
                  (((0 ! * (N + 2 - 0 - (s + 1) + 1)! : ℕ) : K)) *
                  ((m + 2 - 2 * 0 + 1 : ℕ) : K)) *
                Polynomial.Chebyshev.U K ((m + 2 - 2 * 0 : ℕ) : ℤ)) := by
          have he1 : N + 1 - 0 - s + 1 = m + 3 := by omega
          have he2 : N + 2 - 0 - (s + 1) + 1 = m + 3 := by omega
          have he3 : 0 + s - 1 = r := by omega
          have he4 : 0 + (s + 1) - 1 = s := by omega
          rw [he1, he2, he3, he4]
          simp only [Nat.sub_zero, Nat.factorial_zero, one_mul, mul_zero, ← mul_assoc, ← C_mul]
          congr 2
          have hs_eq : s - 1 = r := by omega
          rw [hs_eq]
          have hfacN : ((N + 2)! : ℕ) = (N + 2) * (N + 1)! := Nat.factorial_succ (N + 1)
          have hfacs : (s ! : ℕ) = s * r ! := Nat.factorial_succ r
          rw [hfacN, hfacs]
          have hr_ne : ((r ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hs_ne : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hm_ne : (((m + 3)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          push_cast
          rw [pow_succ (2 : K) s]
          field_simp [hr_ne, hs_ne, hm_ne]
        have hsum_step : C ((2 : K) ^ (s + 1) / ((s ! : ℕ) : K)) *
              (∑ j ∈ Finset.range (m / 2 + 1),
                C ((((N - j)! * (j + (s + 1) - 1)! : ℕ) : K) /
                    (((j ! * (N - j - (s + 1) + 1)! : ℕ) : K)) * ((m - 2 * j + 1 : ℕ) : K)) *
                  Polynomial.Chebyshev.U K ((m - 2 * j : ℕ) : ℤ)) +
            C (2 * ((N + 2 : ℕ) : K)) *
              (C ((2 : K) ^ s / (((s - 1)! : ℕ) : K)) *
                ∑ j ∈ Finset.range (m / 2 + 1),
                  C ((((N + 1 - (j + 1))! * (j + 1 + s - 1)! : ℕ) : K) /
                      ((((j + 1)! * (N + 1 - (j + 1) - s + 1)! : ℕ) : K)) *
                      ((m + 2 - 2 * (j + 1) + 1 : ℕ) : K)) *
                    Polynomial.Chebyshev.U K ((m + 2 - 2 * (j + 1) : ℕ) : ℤ)) =
            C ((2 : K) ^ (s + 1) / ((s ! : ℕ) : K)) *
              ∑ j ∈ Finset.range (m / 2 + 1),
                C ((((N + 2 - (j + 1))! * (j + 1 + (s + 1) - 1)! : ℕ) : K) /
                    ((((j + 1)! * (N + 2 - (j + 1) - (s + 1) + 1)! : ℕ) : K)) *
                    ((m + 2 - 2 * (j + 1) + 1 : ℕ) : K)) *
                  Polynomial.Chebyshev.U K ((m + 2 - 2 * (j + 1) : ℕ) : ℤ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hj_le : j ≤ m / 2 := by omega
          have hb1 : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
          have hb2 : N + 1 - (j + 1) = N - j := by omega
          have hb3 : N + 2 - (j + 1) = N - j + 1 := by omega
          have hb4 : N - j - (s + 1) + 1 = m - j + 1 := by omega
          have hb5 : N + 1 - (j + 1) - s + 1 = m - j + 2 := by omega
          have hb6 : N + 2 - (j + 1) - (s + 1) + 1 = m - j + 2 := by omega
          have hb7 : j + (s + 1) - 1 = j + s := by omega
          have hb8 : j + 1 + s - 1 = j + 1 + r := by omega
          have hb9 : j + 1 + (s + 1) - 1 = j + s + 1 := by omega
          have hs_eq : s - 1 = r := by omega
          rw [hb5, hb6, hb1, hb2, hb3, hb4, hb7, hb8, hb9, hs_eq]
          simp only [← mul_assoc, ← C_mul]
          rw [← add_mul, ← C_add]
          congr 2
          exact prodinger_coeff_step K r m j hj_le
        linear_combination hj0 + hsum_step

/-- Real specialization of Prodinger's Chebyshev-II derivative expansion (`1 ≤ s ≤ N`). -/
theorem iterate_derivative_chebyshevU_eq_sum_prodinger_real {N s : ℕ} (hs1 : 1 ≤ s)
    (hsN : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((2 : ℝ) ^ s / ((s - 1)! : ℝ)) *
        ∑ j ∈ Finset.range ((N - s) / 2 + 1),
          C ((((N - j)! * (j + s - 1)! : ℕ) : ℝ) / (((j ! * (N - j - s + 1)! : ℕ) : ℝ)) *
              ((N - s - 2 * j + 1 : ℕ) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((N - s - 2 * j : ℕ) : ℤ) :=
  iterate_derivative_chebyshevU_eq_sum_prodinger ℝ hs1 hsN

/-- Complex specialization of Prodinger's Chebyshev-II derivative expansion (`1 ≤ s ≤ N`). -/
theorem iterate_derivative_chebyshevU_eq_sum_prodinger_complex {N s : ℕ} (hs1 : 1 ≤ s)
    (hsN : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (N : ℤ)) =
      C ((2 : ℂ) ^ s / ((s - 1)! : ℂ)) *
        ∑ j ∈ Finset.range ((N - s) / 2 + 1),
          C ((((N - j)! * (j + s - 1)! : ℕ) : ℂ) / (((j ! * (N - j - s + 1)! : ℕ) : ℂ)) *
              ((N - s - 2 * j + 1 : ℕ) : ℂ)) *
            Polynomial.Chebyshev.U ℂ ((N - s - 2 * j : ℕ) : ℤ) :=
  iterate_derivative_chebyshevU_eq_sum_prodinger ℂ hs1 hsN

/-! ### 4. Simple Real Zeros of $U_N^{(s)}$ in $(-1, 1)$ and Positive Zero Factorization -/

private lemma exists_strictMono_roots_chebyshevU (N : ℕ) :
    ∃ x : Fin N → ℝ, StrictMono x ∧ (∀ i, -1 < x i ∧ x i < 1) ∧
      (∀ i, (Polynomial.Chebyshev.U ℝ (N : ℤ)).eval (x i) = 0) := by
  let x : Fin N → ℝ := fun i ↦ Real.cos (((N - i.val : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : ((N - j.val : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) <
        ((N - i.val : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) := by
      have hsub : N - j.val < N - i.val := by omega
      have h1 : ((N - j.val : ℕ) : ℝ) < ((N - i.val : ℕ) : ℝ) := Nat.cast_lt.mpr hsub
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 Real.pi_pos) (by positivity)
    refine Real.strictAntiOn_cos ?_ ?_ hlt
    · constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]
        have hle : ((N - j.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N j.val
        nlinarith [Real.pi_pos]
    · constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]
        have hle : ((N - i.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N i.val
        nlinarith [Real.pi_pos]
  · intro i
    set θ := ((N - i.val : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)
    have hθ0 : 0 < θ := by
      have hpos : 0 < N - i.val := by omega
      exact div_pos (mul_pos (Nat.cast_pos.mpr hpos) Real.pi_pos) (by positivity)
    have hθpi : θ < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have hle : ((N - i.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N i.val
      nlinarith [Real.pi_pos]
    constructor
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ ⟨Real.pi_pos.le, le_refl _⟩ hθpi
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl _, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
  · intro i
    set θ := ((N - i.val : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)
    have hθ0 : 0 < θ := by
      have hpos : 0 < N - i.val := by omega
      exact div_pos (mul_pos (Nat.cast_pos.mpr hpos) Real.pi_pos) (by positivity)
    have hθpi : θ < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have hle : ((N - i.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N i.val
      nlinarith [Real.pi_pos]
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
    have hmul := Polynomial.Chebyshev.U_real_cos θ (N : ℤ)
    have harg : ((N : ℤ) + 1 : ℝ) * θ = ((N - i.val : ℕ) : ℝ) * Real.pi := by
      have hden : (N : ℝ) + 1 ≠ 0 := by positivity
      simp only [θ, Int.cast_natCast]
      field_simp [hden]
    rw [harg, Real.sin_nat_mul_pi] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hsin

private lemma exists_strictMono_roots_iterate_derivative_chebyshevU {N s : ℕ} (hs : s ≤ N) :
    ∃ x : Fin (N - s) → ℝ, StrictMono x ∧ (∀ i, -1 < x i ∧ x i < 1) ∧
      (∀ i, (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval (x i) = 0) := by
  induction s with
  | zero =>
    simpa using exists_strictMono_roots_chebyshevU N
  | succ s ih =>
    obtain ⟨x, hx_mono, hx_Ioo, hx_root⟩ := ih (Nat.le_of_succ_le hs)
    have hcast : N - s = (N - (s + 1)) + 1 := by omega
    let x' : Fin ((N - (s + 1)) + 1) → ℝ := fun i ↦ x (i.cast hcast.symm)
    have hx'_mono : StrictMono x' := fun i j hij ↦ hx_mono hij
    let P := Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))
    have hrolle : ∀ i : Fin (N - (s + 1)),
        ∃ y ∈ Set.Ioo (x' i.castSucc) (x' i.succ), P.derivative.eval y = 0 := by
      intro i
      have hlt : x' i.castSucc < x' i.succ := hx'_mono i.castSucc_lt_succ
      have heq : P.eval (x' i.castSucc) = P.eval (x' i.succ) := by
        simp [P, x', hx_root]
      obtain ⟨y, hy_mem, hy_deriv⟩ := exists_deriv_eq_zero (f := fun t ↦ P.eval t)
        hlt P.continuous.continuousOn heq
      exact ⟨y, hy_mem, by rwa [(P.hasDerivAt y).deriv] at hy_deriv⟩
    choose y hy_mem hy_root using hrolle
    refine ⟨y, ?_, ?_, ?_⟩
    · intro i j hij
      exact (hy_mem i).2.trans
        ((hx'_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
    · intro i
      exact ⟨lt_of_lt_of_le (hx_Ioo (i.castSucc.cast hcast.symm)).1 (hy_mem i).1.le,
        lt_of_le_of_lt (hy_mem i).2.le (hx_Ioo (i.succ.cast hcast.symm)).2⟩
    · intro i
      rw [Function.iterate_succ_apply']
      exact hy_root i

/-- Exact distinct real root count of `U_N^{(s)}` (`s ≤ N`):
`((derivative^[s] (U ℝ N)).roots.toFinset).card = N - s`. -/
theorem card_roots_toFinset_iterate_derivative_chebyshevU {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).roots.toFinset.card =
      N - s := by
  classical
  set Q := Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))
  have hQ0 : Q ≠ 0 := iterate_derivative_chebyshevU_ne_zero ℝ hs
  have hdeg : Q.natDegree = N - s := natDegree_iterate_derivative_chebyshevU ℝ hs
  obtain ⟨x, hx_mono, _, hx_root⟩ := exists_strictMono_roots_iterate_derivative_chebyshevU hs
  have hsub : Finset.univ.image x ⊆ Q.roots.toFinset := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr ((mem_roots hQ0).mpr (hx_root i))
  have hle : Q.roots.toFinset.card ≤ N - s :=
    (Multiset.toFinset_card_le Q.roots).trans ((card_roots' Q).trans hdeg.le)
  have hge : N - s ≤ Q.roots.toFinset.card := by
    calc N - s = (Finset.univ.image x).card := by
          rw [Finset.card_image_of_injective _ hx_mono.injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
  exact le_antisymm hle hge

/-- Exact root multiplicity count `(derivative^[s] (U ℝ N)).roots.card = N - s` for `s ≤ N`. -/
theorem card_roots_iterate_derivative_chebyshevU {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).roots.card = N - s := by
  classical
  set Q := Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))
  have hdeg : Q.natDegree = N - s := natDegree_iterate_derivative_chebyshevU ℝ hs
  have hle : Q.roots.card ≤ N - s := (card_roots' Q).trans hdeg.le
  have hge : N - s ≤ Q.roots.card := by
    rw [← card_roots_toFinset_iterate_derivative_chebyshevU hs]
    exact Multiset.toFinset_card_le Q.roots
  exact le_antisymm hle hge

/-- For `s ≤ N`, `derivative^[s] (U ℝ N)` splits completely over `ℝ`. -/
theorem splits_iterate_derivative_chebyshevU {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).Splits := by
  rw [splits_iff_card_roots, card_roots_iterate_derivative_chebyshevU hs,
    natDegree_iterate_derivative_chebyshevU ℝ hs]

/-- All real roots of `derivative^[s] (U ℝ N)` (`s ≤ N`) are simple (`Nodup`). -/
theorem nodup_roots_iterate_derivative_chebyshevU {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).roots.Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup,
    card_roots_toFinset_iterate_derivative_chebyshevU hs,
    card_roots_iterate_derivative_chebyshevU hs]

/-- For `s ≤ N`, `derivative^[s] (U ℝ N)` is separable over `ℝ`. -/
theorem separable_iterate_derivative_chebyshevU {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).Separable :=
  (nodup_roots_iff_of_splits (iterate_derivative_chebyshevU_ne_zero ℝ hs)
    (splits_iterate_derivative_chebyshevU hs)).mp
    (nodup_roots_iterate_derivative_chebyshevU hs)

/-- Every real root of `derivative^[s] (U ℝ N)` (`s ≤ N`) lies strictly in `(-1, 1)`. -/
theorem mem_Ioo_of_mem_roots_iterate_derivative_chebyshevU {N s : ℕ} (hs : s ≤ N) {r : ℝ}
    (hr : r ∈ (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).roots) :
    -1 < r ∧ r < 1 := by
  classical
  set Q := Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))
  have hQ0 : Q ≠ 0 := iterate_derivative_chebyshevU_ne_zero ℝ hs
  obtain ⟨x, hx_mono, hx_Ioo, hx_root⟩ := exists_strictMono_roots_iterate_derivative_chebyshevU hs
  have hsub : Finset.univ.image x ⊆ Q.roots.toFinset := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hQ0).mpr (hx_root i))
  have hcard : Q.roots.toFinset.card ≤ (Finset.univ.image x).card := by
    rw [card_roots_toFinset_iterate_derivative_chebyshevU hs,
      Finset.card_image_of_injective _ hx_mono.injective, Finset.card_univ, Fintype.card_fin]
  have heq : Finset.univ.image x = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hr_img : r ∈ Finset.univ.image x := by
    rw [heq]
    exact Multiset.mem_toFinset.mpr hr
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr_img
  exact hx_Ioo i

/-- Finite set of strictly positive real zeros of `derivative^[s] (U ℝ N)`. -/
noncomputable def chebyshevDerivPosRoots (N s : ℕ) : Finset ℝ :=
  (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).roots.toFinset.filter (0 < ·)

/-- Unfolding lemma for `chebyshevDerivPosRoots`. -/
theorem chebyshevDerivPosRoots_def (N s : ℕ) :
    chebyshevDerivPosRoots N s =
      (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).roots.toFinset.filter
        (0 < ·) :=
  rfl

/-- Membership characterization for `chebyshevDerivPosRoots` when `s ≤ N`. -/
@[simp, grind =]
theorem mem_chebyshevDerivPosRoots_iff {N s : ℕ} (hs : s ≤ N) {x : ℝ} :
    x ∈ chebyshevDerivPosRoots N s ↔
      0 < x ∧ (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).IsRoot x := by
  rw [chebyshevDerivPosRoots_def, Finset.mem_filter, Multiset.mem_toFinset,
    mem_roots (iterate_derivative_chebyshevU_ne_zero ℝ hs), and_comm]

private lemma eval_neg_iterate_derivative_chebyshevU {R : Type*} [CommRing R] {N s : ℕ}
    (hs : s ≤ N) (x : R) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).eval (-x) =
      (-1 : R) ^ (N - s) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (N : ℤ))).eval x := by
  have h := congrArg (Polynomial.eval x) (iterate_derivative_chebyshevU_comp_neg_X R hs)
  simpa [eval_comp] using h

private lemma isRoot_zero_iterate_derivative_chebyshevU_iff {N s : ℕ} (hs : s ≤ N) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).IsRoot 0 ↔ Odd (N - s) := by
  rw [IsRoot.def, ← coeff_zero_eq_eval_zero]
  constructor
  · intro h0
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨m, hm⟩ := hnot
    have hj : m ≤ (N - s) / 2 := by omega
    have hcoeff := coeff_iterate_derivative_chebyshevU_sub_two_mul ℝ hs hj
    have hsub : N - s - 2 * m = 0 := by omega
    rw [hsub] at hcoeff
    rw [h0] at hcoeff
    have hne : ((s ! : ℝ) * (-1 : ℝ) ^ m * ((N - m).choose m : ℝ) *
        ((N - 2 * m).choose s : ℝ) * (2 : ℝ) ^ (N - 2 * m)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) (by positivity)
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      · exact pow_ne_zero m (by norm_num)
      · exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      · exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact hne hcoeff.symm
  · intro hodd
    exact coeff_iterate_derivative_chebyshevU_eq_zero_of_odd hs (Or.inr (by simpa using hodd))

/-- Exact cardinality `(chebyshevDerivPosRoots N s).card = (N - s) / 2` for `s ≤ N`. -/
theorem card_chebyshevDerivPosRoots {N s : ℕ} (hs : s ≤ N) :
    (chebyshevDerivPosRoots N s).card = (N - s) / 2 := by
  classical
  set Q := Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))
  have hQ0 : Q ≠ 0 := iterate_derivative_chebyshevU_ne_zero ℝ hs
  set R := Q.roots.toFinset
  set P := R.filter (0 < ·)
  set M := R.filter (· < 0)
  set Z := R.filter (· = 0)
  have hMP_card : M.card = P.card := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ0] at hx ⊢
      refine ⟨?_, neg_pos.mpr hx.2⟩
      rw [IsRoot.def, eval_neg_iterate_derivative_chebyshevU hs, hx.1, mul_zero]
    · intro a _ b _ hab
      exact neg_inj.mp hab
    · intro y hy
      refine ⟨-y, ?_, neg_neg y⟩
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ0] at hy ⊢
      refine ⟨?_, neg_lt_zero.mpr hy.2⟩
      rw [IsRoot.def, eval_neg_iterate_derivative_chebyshevU hs, hy.1, mul_zero]
  have hdisj_PM : Disjoint P M := by
    rw [Finset.disjoint_filter]
    intro x _ hx1 hx2
    linarith
  have hdisj_PMZ : Disjoint (P ∪ M) Z := by
    rw [Finset.disjoint_left]
    intro x hx hz
    rw [Finset.mem_filter] at hz
    rcases Finset.mem_union.mp hx with hxp | hxm
    · rw [Finset.mem_filter] at hxp; linarith [hxp.2, hz.2]
    · rw [Finset.mem_filter] at hxm; linarith [hxm.2, hz.2]
  have hunion : P ∪ M ∪ Z = R := by
    ext x
    simp only [P, M, Z, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl (Or.inl ⟨hx, hgt⟩)
  have hcard_R : R.card = P.card + M.card + Z.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj_PMZ,
      Finset.card_union_of_disjoint hdisj_PM]
  rw [card_roots_toFinset_iterate_derivative_chebyshevU hs, hMP_card] at hcard_R
  rcases Nat.even_or_odd (N - s) with hev | hodd
  · have hZ0 : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ0] at hx
      rcases hx with ⟨hroot, rfl⟩
      have hodd' := (isRoot_zero_iterate_derivative_chebyshevU_iff hs).mp hroot
      exact (Nat.not_odd_iff_even.mpr hev) hodd'
    rw [hZ0, Finset.card_empty, add_zero] at hcard_R
    change P.card = (N - s) / 2
    omega
  · have hZ1 : Z = {0} := by
      ext x
      rw [Finset.mem_singleton, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ0]
      constructor
      · exact And.right
      · rintro rfl
        exact ⟨(isRoot_zero_iterate_derivative_chebyshevU_iff hs).mpr hodd, rfl⟩
    rw [hZ1, Finset.card_singleton] at hcard_R
    change P.card = (N - s) / 2
    omega

/-- Strictly increasing enumeration `ν_j^{(s)}` (`j : Fin ((N - s) / 2)`) of the positive zeros of
`derivative^[s] (U ℝ N)`. Totalized without extra proof binders (for `N < s`, `Fin 0` is empty). -/
noncomputable def chebyshevDerivPosRoot (N s : ℕ) (j : Fin ((N - s) / 2)) : ℝ :=
  if h : (chebyshevDerivPosRoots N s).card = (N - s) / 2 then
    (chebyshevDerivPosRoots N s).orderEmbOfFin h j
  else 0

/-- Definitional unfolding of `chebyshevDerivPosRoot`. -/
theorem chebyshevDerivPosRoot_def (N s : ℕ) (j : Fin ((N - s) / 2)) :
    chebyshevDerivPosRoot N s j =
      if h : (chebyshevDerivPosRoots N s).card = (N - s) / 2 then
        (chebyshevDerivPosRoots N s).orderEmbOfFin h j
      else 0 :=
  rfl

private lemma chebyshevDerivPosRoot_eq_orderEmbOfFin {N s : ℕ} (hs : s ≤ N)
    (j : Fin ((N - s) / 2)) :
    chebyshevDerivPosRoot N s j =
      (chebyshevDerivPosRoots N s).orderEmbOfFin (card_chebyshevDerivPosRoots hs) j := by
  simp [chebyshevDerivPosRoot_def, card_chebyshevDerivPosRoots hs]

/-- For `s ≤ N`, `chebyshevDerivPosRoot N s` is strictly increasing. -/
theorem strictMono_chebyshevDerivPosRoot {N s : ℕ} (hs : s ≤ N) :
    StrictMono (chebyshevDerivPosRoot N s) := by
  intro i j hij
  rw [chebyshevDerivPosRoot_eq_orderEmbOfFin hs i, chebyshevDerivPosRoot_eq_orderEmbOfFin hs j]
  exact ((chebyshevDerivPosRoots N s).orderEmbOfFin
    (card_chebyshevDerivPosRoots hs)).strictMono hij

/-- Every `chebyshevDerivPosRoot N s j` (`s ≤ N`) belongs to `chebyshevDerivPosRoots N s`. -/
theorem chebyshevDerivPosRoot_mem {N s : ℕ} (hs : s ≤ N) (j : Fin ((N - s) / 2)) :
    chebyshevDerivPosRoot N s j ∈ chebyshevDerivPosRoots N s := by
  rw [chebyshevDerivPosRoot_eq_orderEmbOfFin hs j]
  exact Finset.orderEmbOfFin_mem _ _ j

/-- Every positive zero `ν_j^{(s)}` (`s ≤ N`) is a root of `derivative^[s] (U ℝ N)`. -/
@[simp, grind =]
theorem eval_chebyshevDerivPosRoot {N s : ℕ} (hs : s ≤ N) (j : Fin ((N - s) / 2)) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).eval
        (chebyshevDerivPosRoot N s j) = 0 :=
  ((mem_chebyshevDerivPosRoots_iff hs).mp (chebyshevDerivPosRoot_mem hs j)).2

/-- Every positive zero `ν_j^{(s)}` (`s ≤ N`) satisfies `0 < ν_j^{(s)} < 1`. -/
theorem chebyshevDerivPosRoot_mem_Ioo {N s : ℕ} (hs : s ≤ N) (j : Fin ((N - s) / 2)) :
    0 < chebyshevDerivPosRoot N s j ∧ chebyshevDerivPosRoot N s j < 1 := by
  have hmem := chebyshevDerivPosRoot_mem hs j
  have hpos := ((mem_chebyshevDerivPosRoots_iff hs).mp hmem).1
  have hr : chebyshevDerivPosRoot N s j ∈
      (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).roots := by
    rw [chebyshevDerivPosRoots_def, Finset.mem_filter, Multiset.mem_toFinset] at hmem
    exact hmem.1
  exact ⟨hpos, (mem_Ioo_of_mem_roots_iterate_derivative_chebyshevU hs hr).2⟩

/-- Image of `chebyshevDerivPosRoot N s` as a `Finset` equals `chebyshevDerivPosRoots N s`. -/
theorem image_chebyshevDerivPosRoot {N s : ℕ} (hs : s ≤ N) :
    Finset.univ.image (chebyshevDerivPosRoot N s) = chebyshevDerivPosRoots N s := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact chebyshevDerivPosRoot_mem hs j
  · rw [card_chebyshevDerivPosRoots hs,
      Finset.card_image_of_injective _ (strictMono_chebyshevDerivPosRoot hs).injective,
      Finset.card_univ, Fintype.card_fin]

/-- Set range of `chebyshevDerivPosRoot N s` (`s ≤ N`) is the set of positive real roots of
`derivative^[s] (U ℝ N)`. -/
theorem range_chebyshevDerivPosRoot {N s : ℕ} (hs : s ≤ N) :
    Set.range (chebyshevDerivPosRoot N s) =
      {x : ℝ | 0 < x ∧
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))).IsRoot x} := by
  ext x
  have himg := congrArg (fun S : Finset ℝ ↦ x ∈ S) (image_chebyshevDerivPosRoot hs)
  simpa [Finset.mem_image, mem_chebyshevDerivPosRoots_iff hs] using himg

/-- Paired quadratic factorization of `U_N^{(s)}` (`s ≤ N`) over `ℝ`:
unifies the even and odd cases of `N - s` via `(if Odd (N - s) then X else 1)`. -/
theorem iterate_derivative_chebyshevU_eq_prod {N s : ℕ} (hs : s ≤ N) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((N ! : ℝ) * (2 : ℝ) ^ N / ((N - s)! : ℝ)) *
        (if Odd (N - s) then X else 1) *
        ∏ j : Fin ((N - s) / 2), (X ^ 2 - C (chebyshevDerivPosRoot N s j ^ 2)) := by
  classical
  set Q := Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ))
  have hQ0 : Q ≠ 0 := iterate_derivative_chebyshevU_ne_zero ℝ hs
  have hsplit : Q.Splits := splits_iterate_derivative_chebyshevU hs
  have hnodup : Q.roots.Nodup := nodup_roots_iterate_derivative_chebyshevU hs
  have hfac_roots := hsplit.eq_prod_roots
  have hmset : (Multiset.map (fun a : ℝ ↦ X - C a) Q.roots).prod =
      ∏ a ∈ Q.roots.toFinset, (X - C a) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
  rw [hmset] at hfac_roots
  set R := Q.roots.toFinset
  let P : Finset ℝ := R.filter (0 < ·)
  let M : Finset ℝ := R.filter (· < 0)
  let Z : Finset ℝ := R.filter (· = 0)
  have hP_eq : P = chebyshevDerivPosRoots N s := rfl
  have hdisj_PM : Disjoint P M := by
    rw [Finset.disjoint_filter]
    intro x _ hx1 hx2; linarith
  have hdisj_PMZ : Disjoint (P ∪ M) Z := by
    rw [Finset.disjoint_left]
    intro x hx hz
    rw [Finset.mem_filter] at hz
    rcases Finset.mem_union.mp hx with hxp | hxm
    · rw [Finset.mem_filter] at hxp; linarith [hxp.2, hz.2]
    · rw [Finset.mem_filter] at hxm; linarith [hxm.2, hz.2]
  have hunion : P ∪ M ∪ Z = R := by
    ext x
    simp only [P, M, Z, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl (Or.inl ⟨hx, hgt⟩)
  rw [← hunion, Finset.prod_union hdisj_PMZ, Finset.prod_union hdisj_PM] at hfac_roots
  have hM_eq : M = P.image Neg.neg := by
    ext x
    simp only [M, P, R, Finset.mem_filter, Finset.mem_image, Multiset.mem_toFinset,
      mem_roots hQ0]
    constructor
    · intro ⟨hroot, hneg⟩
      refine ⟨-x, ⟨?_, neg_pos.mpr hneg⟩, neg_neg x⟩
      rw [IsRoot.def, eval_neg_iterate_derivative_chebyshevU hs, hroot, mul_zero]
    · rintro ⟨y, ⟨hroot, hpos⟩, rfl⟩
      refine ⟨?_, neg_lt_zero.mpr hpos⟩
      rw [IsRoot.def, eval_neg_iterate_derivative_chebyshevU hs, hroot, mul_zero]
  have hPM_prod : (∏ a ∈ P, (X - C a)) * (∏ a ∈ M, (X - C a)) =
      ∏ j : Fin ((N - s) / 2), (X ^ 2 - C (chebyshevDerivPosRoot N s j ^ 2)) := by
    rw [hM_eq, Finset.prod_image (fun a _ b _ hab ↦ neg_inj.mp hab), ← Finset.prod_mul_distrib]
    have hquad : ∀ a ∈ P, (X - C a) * (X - C (-a)) = X ^ 2 - C (a ^ 2) := by
      intro a _
      rw [C_neg, C_pow]
      ring
    rw [Finset.prod_congr rfl hquad, hP_eq, ← image_chebyshevDerivPosRoot hs,
      Finset.prod_image (fun i _ j _ hij ↦ (strictMono_chebyshevDerivPosRoot hs).injective hij)]
  have hZ_prod : (∏ a ∈ Z, (X - C a)) = if Odd (N - s) then X else 1 := by
    rcases Nat.even_or_odd (N - s) with hev | hodd
    · have hnot : ¬Odd (N - s) := Nat.not_odd_iff_even.mpr hev
      have hZ0 : Z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ0] at hx
        rcases hx with ⟨hroot, rfl⟩
        exact hnot ((isRoot_zero_iterate_derivative_chebyshevU_iff hs).mp hroot)
      simp [hZ0, hnot]
    · have hZ1 : Z = {0} := by
        ext x
        rw [Finset.mem_singleton, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ0]
        constructor
        · exact And.right
        · rintro rfl
          exact ⟨(isRoot_zero_iterate_derivative_chebyshevU_iff hs).mpr hodd, rfl⟩
      simp [hZ1, hodd]
  rw [hPM_prod, hZ_prod] at hfac_roots
  have hlead := leadingCoeff_iterate_derivative_chebyshevU ℝ hs
  have hlead' : Q.leadingCoeff = (N ! : ℝ) * (2 : ℝ) ^ N / ((N - s)! : ℝ) := by
    rw [hlead, div_mul_eq_mul_div]
  rw [hlead'] at hfac_roots
  linear_combination hfac_roots

/-- Even-degree-difference quadratic factorization of `U_N^{(s)}` (`s ≤ N`, `Even (N - s)`). -/
theorem iterate_derivative_chebyshevU_eq_prod_of_even {N s : ℕ} (hs : s ≤ N)
    (hev : Even (N - s)) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((N ! : ℝ) * (2 : ℝ) ^ N / ((N - s)! : ℝ)) *
        ∏ j : Fin ((N - s) / 2), (X ^ 2 - C (chebyshevDerivPosRoot N s j ^ 2)) := by
  rw [iterate_derivative_chebyshevU_eq_prod hs,
    ite_eq_right_iff.mpr fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hev), mul_one]

/-- Odd-degree-difference quadratic factorization of `U_N^{(s)}` (`s ≤ N`, `Odd (N - s)`). -/
theorem iterate_derivative_chebyshevU_eq_prod_of_odd {N s : ℕ} (hs : s ≤ N)
    (hodd : Odd (N - s)) :
    Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((N ! : ℝ) * (2 : ℝ) ^ N / ((N - s)! : ℝ)) * X *
        ∏ j : Fin ((N - s) / 2), (X ^ 2 - C (chebyshevDerivPosRoot N s j ^ 2)) := by
  rw [iterate_derivative_chebyshevU_eq_prod hs, ite_eq_left_iff.mpr fun h ↦ absurd hodd h]

end Papers.arxiv_2602_19132
