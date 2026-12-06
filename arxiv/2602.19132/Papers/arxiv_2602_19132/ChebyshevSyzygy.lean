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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2602_19132.ChebyshevExpansions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Top-Order Chebyshev-II Expansions, Odd–Even Relations, and Polynomial Syzygy

This module formalizes the second half of Section 6 (top-order specializations
$s = N - 2, N - 1, N$, Corollary `\label{cor:2}`, and the Bedratyuk–Lunio multivariate polynomial
syzygy) of Dmitrishin, Gray, and Stokolos, *Reciprocal Polynomials with Zeros on the Unit Circle
and Derivatives of Chebyshev Polynomials of the Second Kind* (`arXiv:2602.19132v1`), in Lean with
standard axioms:

1. **Top-order derivative specializations ($s = N - 2, N - 1, N$)**: closed-form evaluations of
   alternating binomial sums of $U_{2j - 2}(z)$, $U_{2j - 1}(z)$, and $U_{2j}(z)$ in terms of
   powers of $1 - z^2$.
2. **Odd–even Chebyshev-II relations**: three equivalent identities relating linear combinations of
   odd-index Chebyshev polynomials $U_{2j + 1}(z)$ (or $U_{2j - 1}(z)$) to $z$ times linear
   combinations of even-index Chebyshev polynomials $U_{2j}(z)$.
3. **Bedratyuk–Lunio multivariate polynomial syzygy**: explicit nontrivial multivariate polynomial
   $\Psi_N(\xi_0, \ldots, \xi_{2N + 1}) \in \mathbb{R}[\xi_0, \ldots, \xi_{2N + 1}]$ decomposed into
   an odd-index linear form minus $(N + 1) \xi_1$ times an even-index linear form, proved nonzero
   for all $N \in \mathbb{N}$ and shown to vanish identically upon substituting $\xi_k = U_k(z)$.

## Main declarations

* `Papers.arxiv_2602_19132.sum_choose_mul_chebyshevU_two_mul_sub_two`,
  `Papers.arxiv_2602_19132.eval_sum_choose_mul_chebyshevU_two_mul_sub_two`,
  `Papers.arxiv_2602_19132.sum_choose_mul_chebyshevU_two_mul_sub_one`,
  `Papers.arxiv_2602_19132.eval_sum_choose_mul_chebyshevU_two_mul_sub_one`,
  `Papers.arxiv_2602_19132.sum_choose_mul_chebyshevU_two_mul`,
  `Papers.arxiv_2602_19132.eval_sum_choose_mul_chebyshevU_two_mul`
* `Papers.arxiv_2602_19132.sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU`,
  `Papers.arxiv_2602_19132.one_div_mul_eval_sum_odd_chebyshevU_eq_sum_even`,
  `Papers.arxiv_2602_19132.sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero`,
  `Papers.arxiv_2602_19132.sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero`
* `Papers.arxiv_2602_19132.chebyshevSyzygyMvPoly`,
  `Papers.arxiv_2602_19132.chebyshevSyzygyOddPart`,
  `Papers.arxiv_2602_19132.chebyshevSyzygyEvenPart`,
  `Papers.arxiv_2602_19132.chebyshevSyzygyMvPoly_ne_zero`,
  `Papers.arxiv_2602_19132.aeval_chebyshevU_chebyshevSyzygyMvPoly`,
  `Papers.arxiv_2602_19132.aeval_eval_chebyshevU_chebyshevSyzygyMvPoly`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v1`), Section 6 (lines 657–688):
  - Specializations 4–6 ($s = N - 2, N - 1, N$, lines 657–674):
    `iterate_derivative_sub_one_chebyshevU`, `iterate_derivative_sub_two_chebyshevU`,
    `sum_choose_mul_chebyshevU_two_mul_sub_two`,
    `sum_choose_mul_chebyshevU_two_mul_sub_two_complex`,
    `eval_sum_choose_mul_chebyshevU_two_mul_sub_two`,
    `eval_real_sum_choose_mul_chebyshevU_two_mul_sub_two`,
    `sum_choose_mul_chebyshevU_two_mul_sub_one`,
    `sum_choose_mul_chebyshevU_two_mul_sub_one_complex`,
    `eval_sum_choose_mul_chebyshevU_two_mul_sub_one`,
    `eval_real_sum_choose_mul_chebyshevU_two_mul_sub_one`,
    `sum_choose_mul_chebyshevU_two_mul`,
    `sum_choose_mul_chebyshevU_two_mul_complex`,
    `eval_sum_choose_mul_chebyshevU_two_mul`,
    `eval_real_sum_choose_mul_chebyshevU_two_mul`.
  - `\label{cor:2}` (lines 678–684):
    `sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU`,
    `sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU_complex`,
    `one_div_mul_eval_sum_odd_chebyshevU_eq_sum_even`,
    `one_div_mul_eval_real_sum_odd_chebyshevU_eq_sum_even`,
    `sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero`,
    `sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero_complex`,
    `eval_sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero`,
    `eval_real_sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero`,
    `sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero`,
    `sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero_complex`,
    `eval_sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero`,
    `eval_real_sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero`.
  - Bedratyuk–Lunio polynomial syzygy (lines 686–688):
    `chebyshevSyzygyMvPoly`, `chebyshevSyzygyOddPart`, `chebyshevSyzygyEvenPart`,
    `chebyshevSyzygyMvPoly_eq_odd_sub_X_one_mul_even`, `chebyshevSyzygyMvPoly_ne_zero`,
    `aeval_chebyshevU_chebyshevSyzygyMvPoly`,
    `aeval_chebyshevU_complex_chebyshevSyzygyMvPoly`,
    `aeval_eval_chebyshevU_chebyshevSyzygyMvPoly`,
    `eval_chebyshevU_real_chebyshevSyzygyMvPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19132

open Finset Polynomial
open scoped Nat Polynomial

private lemma cast_fac_ne_zero_real' (n : ℕ) : ((n ! : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma neg_one_pow_eq_of_even_add' {R : Type*} [CommRing R] {a b : ℕ} (h : Even (a + b)) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rcases h with ⟨k, hk⟩
  have hmul : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
    rw [← pow_add, hk, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hb2 : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : R) ^ b * hmul - (-1 : R) ^ a * hb2

private lemma two_mul_choose_two' (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num [Nat.choose]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hf := Nat.choose_mul_factorial_mul_factorial hn
    have hfac : (2 + k)! = (2 + k) * (2 + k - 1) * (2 + k - 2)! := by
      rw [show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega,
        show 2 + k = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [show 2! = 2 by decide, hfac] at hf
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _)
      (by linarith : (2 * (2 + k).choose 2) * (2 + k - 2)! = ((2 + k) * (2 + k - 1)) * (2 + k - 2)!)

/-! ### 1. Top-Order Derivative Specializations ($s = N - 2, N - 1, N$) -/

/-- Closed form of the `(N - 1)`-st formal derivative of `U_N` (`1 ≤ N`):
$$U_N^{(N - 1)}(X) = (N - 1)! N 2^N X.$$ -/
theorem iterate_derivative_sub_one_chebyshevU {N : ℕ} (hN : 1 ≤ N) :
    Polynomial.derivative^[N - 1] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((((N - 1)! : ℕ) : ℝ) * (N : ℝ) * (2 : ℝ) ^ N) * X := by
  rw [iterate_derivative_chebyshevU_eq_sum ℝ (Nat.sub_le N 1),
    show (N - (N - 1)) / 2 + 1 = 1 by omega, Finset.sum_range_one]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, mul_zero, one_mul,
    show N - (N - 1) = 1 by omega, pow_one, Nat.cast_one]
  rw [← Nat.choose_symm (Nat.sub_le N 1), show N - (N - 1) = 1 by omega, Nat.choose_one_right]
  simp only [← C_eq_natCast, C_mul, C_pow, C_ofNat]
  ring

/-- Closed form of the `(N - 2)`-nd formal derivative of `U_N` (`2 ≤ N`):
$$U_N^{(N - 2)}(X) = (N - 2)! (N - 1) 2^{N - 2} (2 N X^2 - 1).$$ -/
theorem iterate_derivative_sub_two_chebyshevU {N : ℕ} (hN : 2 ≤ N) :
    Polynomial.derivative^[N - 2] (Polynomial.Chebyshev.U ℝ (N : ℤ)) =
      C ((((N - 2)! : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N - 2)) *
        (C (2 * (N : ℝ)) * X ^ 2 - 1) := by
  rw [iterate_derivative_chebyshevU_eq_sum ℝ (Nat.sub_le N 2),
    show (N - (N - 2)) / 2 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right, mul_zero, mul_one, one_mul,
    Nat.choose_one_right, show N - 2 - (N - 2) = 0 by omega, Nat.choose_self,
    show N - (N - 2) = 2 by omega, Nat.cast_one]
  have hch4 : (N.choose (N - 2) : ℝ) * 4 = 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    rw [← Nat.choose_symm (Nat.sub_le N 2), show N - (N - 2) = 2 by omega]
    have h2 : (2 : ℝ) * (N.choose 2 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two' N
    linarith
  have hpowX : (2 : ℝ[X]) ^ N = (2 : ℝ[X]) ^ (N - 2) * C 4 := by
    rw [show N = (N - 2) + 2 by omega, pow_add, C_ofNat]; norm_num
  have hfac : C (N.choose (N - 2) : ℝ) * C 4 = C (2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
    rw [← C_mul, hch4]
  rw [hpowX]
  simp only [← C_eq_natCast]
  rw [show C ((N.choose (N - 2) : ℕ) : ℝ) * ((2 : ℝ[X]) ^ (N - 2) * C 4) * X ^ 2 =
    (C ((N.choose (N - 2) : ℕ) : ℝ) * C 4) * (2 : ℝ[X]) ^ (N - 2) * X ^ 2 by ring, hfac]
  simp only [C_mul, C_pow, C_ofNat]
  ring

private lemma sum_range_reflect_Icc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range N, f k = ∑ j ∈ Finset.Icc 1 N, f (N - j) := by
  refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨N - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk; rw [Finset.mem_range] at hk
    rw [show N - (N - k) = k by omega]

/-- Specialization `s = N - 2` (`2 ≤ N`) of the Chebyshev-II derivative expansion in `ℝ[X]`:
$$\sum_{j = 1}^N (-1)^j j (j - 1) \binom{2N - 1}{N - j} U_{2j - 2}(X)
  = (N - 1) 2^{2N - 3} (2 N X^2 - 1) (1 - X^2)^{N - 2}.$$ -/
theorem sum_choose_mul_chebyshevU_two_mul_sub_two {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N,
        C ((-1 : ℝ) ^ j * ((j * (j - 1) * (2 * N - 1).choose (N - j) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j - 2 : ℕ) : ℤ) =
      C (((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N - 3)) * (C (2 * (N : ℝ)) * X ^ 2 - 1) *
        (1 - X ^ 2) ^ (N - 2) := by
  have h := congrArg (fun P : ℝ[X] ↦ (2 : ℝ[X]) * P)
    (one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU (N := N) (s := N - 2) (Nat.sub_le N 2))
  rw [iterate_derivative_sub_two_chebyshevU hN, show N - (N - 2) = 2 by omega,
    show N + (N - 2) + 1 = 2 * N - 1 by omega, show N - 2 + 1 = N - 1 by omega] at h
  have hlhs : (2 : ℝ[X]) *
        (C ((2 : ℝ) ^ (N - 2) / (((N - 2)! : ℕ) : ℝ)) * (1 - X ^ 2) ^ (N - 2) *
          (C ((((N - 2)! : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N - 2)) *
            (C (2 * (N : ℝ)) * X ^ 2 - 1))) =
      C (((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N - 3)) * (C (2 * (N : ℝ)) * X ^ 2 - 1) *
        (1 - X ^ 2) ^ (N - 2) := by
    have hconst : (2 : ℝ) * ((2 : ℝ) ^ (N - 2) / (((N - 2)! : ℕ) : ℝ)) *
          ((((N - 2)! : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N - 2)) =
        ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N - 3) := by
      have hp : (2 : ℝ) * (2 : ℝ) ^ (N - 2) * (2 : ℝ) ^ (N - 2) = (2 : ℝ) ^ (2 * N - 3) := by
        rw [← pow_succ', ← pow_add, show N - 2 + 1 + (N - 2) = 2 * N - 3 by omega]
      calc (2 : ℝ) * ((2 : ℝ) ^ (N - 2) / (((N - 2)! : ℕ) : ℝ)) *
              ((((N - 2)! : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N - 2))
          = ((((N - 2)! : ℕ) : ℝ) / (((N - 2)! : ℕ) : ℝ)) *
              (((N - 1 : ℕ) : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ (N - 2) * (2 : ℝ) ^ (N - 2))) := by ring
        _ = ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N - 3) := by
            rw [div_self (cast_fac_ne_zero_real' (N - 2)), hp, one_mul]
    calc (2 : ℝ[X]) *
            (C ((2 : ℝ) ^ (N - 2) / (((N - 2)! : ℕ) : ℝ)) * (1 - X ^ 2) ^ (N - 2) *
              (C ((((N - 2)! : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N - 2)) *
                (C (2 * (N : ℝ)) * X ^ 2 - 1)))
        = (C 2 * C ((2 : ℝ) ^ (N - 2) / (((N - 2)! : ℕ) : ℝ)) *
            C ((((N - 2)! : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N - 2))) *
            (C (2 * (N : ℝ)) * X ^ 2 - 1) * (1 - X ^ 2) ^ (N - 2) := by
          rw [C_ofNat]; ring
      _ = C (((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N - 3)) * (C (2 * (N : ℝ)) * X ^ 2 - 1) *
            (1 - X ^ 2) ^ (N - 2) := by rw [← C_mul, ← C_mul, hconst]
  have hrhs : (2 : ℝ[X]) *
        (C ((-1 : ℝ) ^ (N - 2)) *
          ∑ k ∈ Finset.range (N - 1),
            C ((-1 : ℝ) ^ k * (((N - k).choose 2 * (2 * N - 1).choose k : ℕ) : ℝ)) *
              Polynomial.Chebyshev.U ℝ ((N + (N - 2) - 2 * k : ℕ) : ℤ)) =
      ∑ j ∈ Finset.Icc 1 N,
        C ((-1 : ℝ) ^ j * ((j * (j - 1) * (2 * N - 1).choose (N - j) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j - 2 : ℕ) : ℤ) := by
    have hext : ∑ k ∈ Finset.range (N - 1),
          C ((-1 : ℝ) ^ k * (((N - k).choose 2 * (2 * N - 1).choose k : ℕ) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((N + (N - 2) - 2 * k : ℕ) : ℤ) =
        ∑ k ∈ Finset.range N,
          C ((-1 : ℝ) ^ k * (((N - k).choose 2 * (2 * N - 1).choose k : ℕ) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((N + (N - 2) - 2 * k : ℕ) : ℤ) := by
      conv_rhs => rw [show N = (N - 1) + 1 by omega]
      rw [Finset.sum_range_succ]
      simp only [show (N - 1 + 1 - (N - 1)) = 1 by omega, show (1 : ℕ).choose 2 = 0 by decide,
        zero_mul, Nat.cast_zero, mul_zero, C_0, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show N - 1 + 1 = N by omega]
    rw [hext, sum_range_reflect_Icc N, ← mul_assoc, ← C_ofNat, ← C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [← mul_assoc, ← C_mul, show N - (N - j) = j by omega,
      show N + (N - 2) - 2 * (N - j) = 2 * j - 2 by omega]
    congr 2
    have hsign : (-1 : ℝ) ^ (N - 2) * (-1 : ℝ) ^ (N - j) = (-1 : ℝ) ^ j := by
      rw [← pow_add]
      exact neg_one_pow_eq_of_even_add' ⟨N - 1, by omega⟩
    have hch2 : (2 : ℝ) * (j.choose 2 : ℝ) = ((j * (j - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two' j
    push_cast
    calc 2 * (-1 : ℝ) ^ (N - 2) *
            ((-1 : ℝ) ^ (N - j) * ((j.choose 2 : ℝ) * (((2 * N - 1).choose (N - j) : ℕ) : ℝ)))
        = ((-1 : ℝ) ^ (N - 2) * (-1 : ℝ) ^ (N - j)) *
            ((2 * (j.choose 2 : ℝ)) * (((2 * N - 1).choose (N - j) : ℕ) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ j *
            ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * (((2 * N - 1).choose (N - j) : ℕ) : ℝ)) := by
          rw [hsign, hch2]; push_cast; ring
  rw [hlhs, hrhs] at h
  exact h.symm

/-- Complex polynomial version of the `s = N - 2` Chebyshev-II expansion (`2 ≤ N`). -/
theorem sum_choose_mul_chebyshevU_two_mul_sub_two_complex {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N,
        C ((-1 : ℂ) ^ j * ((j * (j - 1) * (2 * N - 1).choose (N - j) : ℕ) : ℂ)) *
          Polynomial.Chebyshev.U ℂ ((2 * j - 2 : ℕ) : ℤ) =
      C (((N - 1 : ℕ) : ℂ) * (2 : ℂ) ^ (2 * N - 3)) * (C (2 * (N : ℂ)) * X ^ 2 - 1) *
        (1 - X ^ 2) ^ (N - 2) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (sum_choose_mul_chebyshevU_two_mul_sub_two hN)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.Chebyshev.map_U,
    Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise evaluation over `ℂ` of the `s = N - 2` Chebyshev-II identity (`2 ≤ N`). -/
theorem eval_sum_choose_mul_chebyshevU_two_mul_sub_two {N : ℕ} (hN : 2 ≤ N) (z : ℂ) :
    ∑ j ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ j * ((j * (j - 1) * (2 * N - 1).choose (N - j) : ℕ) : ℂ) *
          (Polynomial.Chebyshev.U ℂ ((2 * j - 2 : ℕ) : ℤ)).eval z =
      ((N - 1 : ℕ) : ℂ) * (2 : ℂ) ^ (2 * N - 3) * (2 * (N : ℂ) * z ^ 2 - 1) *
        (1 - z ^ 2) ^ (N - 2) := by
  have hev := congrArg (Polynomial.eval z)
    (sum_choose_mul_chebyshevU_two_mul_sub_two_complex hN)
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C] at hev
  exact hev

/-- Pointwise evaluation over `ℝ` of the `s = N - 2` Chebyshev-II identity (`2 ≤ N`). -/
theorem eval_real_sum_choose_mul_chebyshevU_two_mul_sub_two {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ j * ((j * (j - 1) * (2 * N - 1).choose (N - j) : ℕ) : ℝ) *
          (Polynomial.Chebyshev.U ℝ ((2 * j - 2 : ℕ) : ℤ)).eval x =
      ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N - 3) * (2 * (N : ℝ) * x ^ 2 - 1) *
        (1 - x ^ 2) ^ (N - 2) := by
  have hev := congrArg (Polynomial.eval x) (sum_choose_mul_chebyshevU_two_mul_sub_two hN)
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C] at hev
  exact hev

/-- Specialization `s = N - 1` (`1 ≤ N`) of the Chebyshev-II derivative expansion in `ℝ[X]`:
$$\sum_{j = 1}^N (-1)^{j - 1} j \binom{2N}{N - j} U_{2j - 1}(X)
  = N 2^{2N - 1} X (1 - X^2)^{N - 1}.$$ -/
theorem sum_choose_mul_chebyshevU_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N,
        C ((-1 : ℝ) ^ (j - 1) * ((j * (2 * N).choose (N - j) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j - 1 : ℕ) : ℤ) =
      C ((N : ℝ) * (2 : ℝ) ^ (2 * N - 1)) * X * (1 - X ^ 2) ^ (N - 1) := by
  have h := one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU (N := N) (s := N - 1)
    (Nat.sub_le N 1)
  rw [iterate_derivative_sub_one_chebyshevU hN, show N - (N - 1) = 1 by omega,
    show N + (N - 1) + 1 = 2 * N by omega, show N - 1 + 1 = N by omega] at h
  have hlhs : C ((2 : ℝ) ^ (N - 1) / (((N - 1)! : ℕ) : ℝ)) * (1 - X ^ 2) ^ (N - 1) *
        (C ((((N - 1)! : ℕ) : ℝ) * (N : ℝ) * (2 : ℝ) ^ N) * X) =
      C ((N : ℝ) * (2 : ℝ) ^ (2 * N - 1)) * X * (1 - X ^ 2) ^ (N - 1) := by
    have hconst : ((2 : ℝ) ^ (N - 1) / (((N - 1)! : ℕ) : ℝ)) *
          ((((N - 1)! : ℕ) : ℝ) * (N : ℝ) * (2 : ℝ) ^ N) =
        (N : ℝ) * (2 : ℝ) ^ (2 * N - 1) := by
      have hp : (2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ N = (2 : ℝ) ^ (2 * N - 1) := by
        rw [← pow_add, show N - 1 + N = 2 * N - 1 by omega]
      calc ((2 : ℝ) ^ (N - 1) / (((N - 1)! : ℕ) : ℝ)) *
              ((((N - 1)! : ℕ) : ℝ) * (N : ℝ) * (2 : ℝ) ^ N)
          = ((((N - 1)! : ℕ) : ℝ) / (((N - 1)! : ℕ) : ℝ)) *
              ((N : ℝ) * ((2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ N)) := by ring
        _ = (N : ℝ) * (2 : ℝ) ^ (2 * N - 1) := by
            rw [div_self (cast_fac_ne_zero_real' (N - 1)), hp, one_mul]
    calc C ((2 : ℝ) ^ (N - 1) / (((N - 1)! : ℕ) : ℝ)) * (1 - X ^ 2) ^ (N - 1) *
            (C ((((N - 1)! : ℕ) : ℝ) * (N : ℝ) * (2 : ℝ) ^ N) * X)
        = (C ((2 : ℝ) ^ (N - 1) / (((N - 1)! : ℕ) : ℝ)) *
            C ((((N - 1)! : ℕ) : ℝ) * (N : ℝ) * (2 : ℝ) ^ N)) * X * (1 - X ^ 2) ^ (N - 1) := by
          ring
      _ = C ((N : ℝ) * (2 : ℝ) ^ (2 * N - 1)) * X * (1 - X ^ 2) ^ (N - 1) := by
          rw [← C_mul, hconst]
  have hrhs : C ((-1 : ℝ) ^ (N - 1)) *
        ∑ k ∈ Finset.range N,
          C ((-1 : ℝ) ^ k * (((N - k).choose 1 * (2 * N).choose k : ℕ) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((N + (N - 1) - 2 * k : ℕ) : ℤ) =
      ∑ j ∈ Finset.Icc 1 N,
        C ((-1 : ℝ) ^ (j - 1) * ((j * (2 * N).choose (N - j) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j - 1 : ℕ) : ℤ) := by
    rw [sum_range_reflect_Icc N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [← mul_assoc, ← C_mul, show N - (N - j) = j by omega, Nat.choose_one_right,
      show N + (N - 1) - 2 * (N - j) = 2 * j - 1 by omega]
    congr 2
    have hsign : (-1 : ℝ) ^ (N - 1) * (-1 : ℝ) ^ (N - j) = (-1 : ℝ) ^ (j - 1) := by
      rw [← pow_add]
      exact neg_one_pow_eq_of_even_add' ⟨N - 1, by omega⟩
    rw [← mul_assoc, hsign]
  rw [hlhs, hrhs] at h
  exact h.symm

/-- Complex polynomial version of the `s = N - 1` Chebyshev-II expansion (`1 ≤ N`). -/
theorem sum_choose_mul_chebyshevU_two_mul_sub_one_complex {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N,
        C ((-1 : ℂ) ^ (j - 1) * ((j * (2 * N).choose (N - j) : ℕ) : ℂ)) *
          Polynomial.Chebyshev.U ℂ ((2 * j - 1 : ℕ) : ℤ) =
      C ((N : ℂ) * (2 : ℂ) ^ (2 * N - 1)) * X * (1 - X ^ 2) ^ (N - 1) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (sum_choose_mul_chebyshevU_two_mul_sub_one hN)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.Chebyshev.map_U,
    Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise evaluation over `ℂ` of the `s = N - 1` Chebyshev-II identity (`1 ≤ N`). -/
theorem eval_sum_choose_mul_chebyshevU_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    ∑ j ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (j - 1) * ((j * (2 * N).choose (N - j) : ℕ) : ℂ) *
          (Polynomial.Chebyshev.U ℂ ((2 * j - 1 : ℕ) : ℤ)).eval z =
      (N : ℂ) * (2 : ℂ) ^ (2 * N - 1) * z * (1 - z ^ 2) ^ (N - 1) := by
  have hev := congrArg (Polynomial.eval z)
    (sum_choose_mul_chebyshevU_two_mul_sub_one_complex hN)
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C] at hev
  exact hev

/-- Pointwise evaluation over `ℝ` of the `s = N - 1` Chebyshev-II identity (`1 ≤ N`). -/
theorem eval_real_sum_choose_mul_chebyshevU_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (j - 1) * ((j * (2 * N).choose (N - j) : ℕ) : ℝ) *
          (Polynomial.Chebyshev.U ℝ ((2 * j - 1 : ℕ) : ℤ)).eval x =
      (N : ℝ) * (2 : ℝ) ^ (2 * N - 1) * x * (1 - x ^ 2) ^ (N - 1) := by
  have hev := congrArg (Polynomial.eval x) (sum_choose_mul_chebyshevU_two_mul_sub_one hN)
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C] at hev
  exact hev

/-- Specialization `s = N` of the Chebyshev-II derivative expansion in `ℝ[X]`:
$$\sum_{j = 0}^N (-1)^j \binom{2N + 1}{N - j} U_{2j}(X) = 2^{2N} (1 - X^2)^N.$$ -/
theorem sum_choose_mul_chebyshevU_two_mul (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ) =
      C ((2 : ℝ) ^ (2 * N)) * (1 - X ^ 2) ^ N := by
  have h := one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU (le_refl N)
  rw [iterate_derivative_chebyshevU_self ℝ N, Nat.sub_self, show N + N + 1 = 2 * N + 1 by omega]
    at h
  have hlhs : C ((2 : ℝ) ^ N / (N ! : ℝ)) * (1 - X ^ 2) ^ N * C ((2 : ℝ) ^ N * (N ! : ℝ)) =
      C ((2 : ℝ) ^ (2 * N)) * (1 - X ^ 2) ^ N := by
    have hconst : ((2 : ℝ) ^ N / (N ! : ℝ)) * ((2 : ℝ) ^ N * (N ! : ℝ)) = (2 : ℝ) ^ (2 * N) := by
      have hp : (2 : ℝ) ^ N * (2 : ℝ) ^ N = (2 : ℝ) ^ (2 * N) := by
        rw [← pow_add, two_mul]
      calc ((2 : ℝ) ^ N / (N ! : ℝ)) * ((2 : ℝ) ^ N * (N ! : ℝ))
          = ((N ! : ℝ) / (N ! : ℝ)) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) := by ring
        _ = (2 : ℝ) ^ (2 * N) := by rw [div_self (cast_fac_ne_zero_real' N), hp, one_mul]
    calc C ((2 : ℝ) ^ N / (N ! : ℝ)) * (1 - X ^ 2) ^ N * C ((2 : ℝ) ^ N * (N ! : ℝ))
        = (C ((2 : ℝ) ^ N / (N ! : ℝ)) * C ((2 : ℝ) ^ N * (N ! : ℝ))) * (1 - X ^ 2) ^ N := by ring
      _ = C ((2 : ℝ) ^ (2 * N)) * (1 - X ^ 2) ^ N := by rw [← C_mul, hconst]
  have hrhs : C ((-1 : ℝ) ^ N) *
        ∑ k ∈ Finset.range (N + 1),
          C ((-1 : ℝ) ^ k * (((N - k).choose 0 * (2 * N + 1).choose k : ℕ) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((N + N - 2 * k : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← mul_assoc, ← C_mul, show N + 1 - 1 - j = N - j by omega, Nat.choose_zero_right,
      one_mul, show N + N - 2 * (N - j) = 2 * j by omega]
    congr 2
    have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ (N - j) = (-1 : ℝ) ^ j := by
      rw [← pow_add]
      exact neg_one_pow_eq_of_even_add' ⟨N, by omega⟩
    rw [← mul_assoc, hsign]
  rw [hlhs, hrhs] at h
  exact h.symm

/-- Complex polynomial version of the `s = N` Chebyshev-II expansion. -/
theorem sum_choose_mul_chebyshevU_two_mul_complex (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℂ) ^ j * ((2 * N + 1).choose (N - j) : ℂ)) *
          Polynomial.Chebyshev.U ℂ ((2 * j : ℕ) : ℤ) =
      C ((2 : ℂ) ^ (2 * N)) * (1 - X ^ 2) ^ N := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (sum_choose_mul_chebyshevU_two_mul N)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.Chebyshev.map_U,
    Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise evaluation over `ℂ` of the `s = N` Chebyshev-II identity. -/
theorem eval_sum_choose_mul_chebyshevU_two_mul (N : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ j * ((2 * N + 1).choose (N - j) : ℂ) *
          (Polynomial.Chebyshev.U ℂ ((2 * j : ℕ) : ℤ)).eval z =
      (2 : ℂ) ^ (2 * N) * (1 - z ^ 2) ^ N := by
  have hev := congrArg (Polynomial.eval z) (sum_choose_mul_chebyshevU_two_mul_complex N)
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C] at hev
  exact hev

/-- Pointwise evaluation over `ℝ` of the `s = N` Chebyshev-II identity. -/
theorem eval_real_sum_choose_mul_chebyshevU_two_mul (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ) *
          (Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)).eval x =
      (2 : ℝ) ^ (2 * N) * (1 - x ^ 2) ^ N := by
  have hev := congrArg (Polynomial.eval x) (sum_choose_mul_chebyshevU_two_mul N)
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C] at hev
  exact hev

/-! ### 2. Odd-Even Chebyshev-II Relations -/

/-- **Odd-Even Binomial Chebyshev-II Identity**: for all `N : ℕ`,
$$\sum_{j = 0}^N (-1)^j (j + 1) \binom{2N + 2}{N - j} U_{2j + 1}(X)
  = (2N + 2) X \sum_{j = 0}^N (-1)^j \binom{2N + 1}{N - j} U_{2j}(X).$$ -/
theorem sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℝ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) =
      C ((2 * N + 2 : ℕ) : ℝ) * X *
        ∑ j ∈ Finset.range (N + 1),
          C ((-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ) := by
  have h5 := sum_choose_mul_chebyshevU_two_mul_sub_one (N := N + 1) (Nat.succ_pos N)
  have h6 := sum_choose_mul_chebyshevU_two_mul N
  have hshift : ∑ m ∈ Finset.Icc 1 (N + 1),
        C ((-1 : ℝ) ^ (m - 1) * ((m * (2 * (N + 1)).choose (N + 1 - m) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * m - 1 : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℝ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) := by
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [Finset.mem_Icc] at hm
      rw [show m - 1 + 1 = m by omega, show 2 * (N + 1) = 2 * N + 2 by omega,
        show N + 1 - m = N - (m - 1) by omega, show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
  rw [← hshift, h5, h6, Nat.add_sub_cancel]
  have hpow : (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (N + 1) - 1)) =
      ((2 * N + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N) := by
    rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega, pow_succ]
    push_cast; ring
  calc C (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (N + 1) - 1)) * X * (1 - X ^ 2) ^ N
      = C (((2 * N + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N)) * X * (1 - X ^ 2) ^ N := by
        rw [Nat.cast_add, Nat.cast_one] at hpow ⊢; rw [hpow]
    _ = C ((2 * N + 2 : ℕ) : ℝ) * X * (C ((2 : ℝ) ^ (2 * N)) * (1 - X ^ 2) ^ N) := by
        rw [C_mul]; ring

/-- Complex polynomial version of the odd-even binomial Chebyshev-II identity. -/
theorem sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU_complex (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℂ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℂ)) *
          Polynomial.Chebyshev.U ℂ ((2 * j + 1 : ℕ) : ℤ) =
      C ((2 * N + 2 : ℕ) : ℂ) * X *
        ∑ j ∈ Finset.range (N + 1),
          C ((-1 : ℂ) ^ j * ((2 * N + 1).choose (N - j) : ℂ)) *
            Polynomial.Chebyshev.U ℂ ((2 * j : ℕ) : ℤ) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU N)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.Chebyshev.map_U, Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise rational form over `ℂ` (`z ≠ 0`) of the odd-even binomial Chebyshev-II identity:
$$\frac{1}{z} \sum_{j = 0}^N (-1)^j (j + 1) \binom{2N + 2}{N - j} U_{2j + 1}(z)
  = (2N + 2) \sum_{j = 0}^N (-1)^j \binom{2N + 1}{N - j} U_{2j}(z).$$ -/
theorem one_div_mul_eval_sum_odd_chebyshevU_eq_sum_even (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (1 / z) *
        ∑ j ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℂ) *
            (Polynomial.Chebyshev.U ℂ ((2 * j + 1 : ℕ) : ℤ)).eval z =
      ((2 * N + 2 : ℕ) : ℂ) *
        ∑ j ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ j * ((2 * N + 1).choose (N - j) : ℂ) *
            (Polynomial.Chebyshev.U ℂ ((2 * j : ℕ) : ℤ)).eval z := by
  have hev := congrArg (Polynomial.eval z)
    (sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU_complex N)
  simp only [eval_finsetSum, eval_mul, eval_X, eval_C] at hev
  apply mul_left_cancel₀ hz
  calc z * ((1 / z) * _)
      = (z * (1 / z)) * _ := (mul_assoc _ _ _).symm
    _ = 1 * _ := by rw [mul_one_div_cancel hz]
    _ = _ := by rw [one_mul, hev]; ring

/-- Pointwise rational form over `ℝ` (`x ≠ 0`) of the odd-even binomial Chebyshev-II identity. -/
theorem one_div_mul_eval_real_sum_odd_chebyshevU_eq_sum_even (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (1 / x) *
        ∑ j ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℝ) *
            (Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ)).eval x =
      ((2 * N + 2 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ) *
            (Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)).eval x := by
  have hev := congrArg (Polynomial.eval x) (sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU N)
  simp only [eval_finsetSum, eval_mul, eval_X, eval_C] at hev
  apply mul_left_cancel₀ hx
  calc x * ((1 / x) * _)
      = (x * (1 / x)) * _ := (mul_assoc _ _ _).symm
    _ = 1 * _ := by rw [mul_one_div_cancel hx]
    _ = _ := by rw [one_mul, hev]; ring

/-- **Factorial Odd-Even Chebyshev-II Vanishing Identity** (upper odd index `2j + 1`) in `ℝ[X]`:
$$\sum_{j = 0}^N \frac{(-1)^j}{(N - j)! (N + 2 + j)!}
  \Big((j + 1) U_{2j + 1}(X) - (N + 2 + j) X U_{2j}(X)\Big) = 0.$$ -/
theorem sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
          (C ((j + 1 : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) -
            C ((N + 2 + j : ℕ) : ℝ) * X * Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)) = 0 := by
  apply mul_left_cancel₀ (C_ne_zero.mpr (cast_fac_ne_zero_real' (2 * N + 2)))
  rw [mul_zero, Finset.mul_sum]
  have h1 := sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU N
  have hterm : ∀ j ∈ Finset.range (N + 1),
      C (((2 * N + 2)! : ℕ) : ℝ) *
        (C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
          (C ((j + 1 : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) -
            C ((N + 2 + j : ℕ) : ℝ) * X * Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ))) =
      C ((-1 : ℝ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) -
        C ((2 * N + 2 : ℕ) : ℝ) * X *
          (C ((-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hf_even := Nat.choose_mul_factorial_mul_factorial (by omega : N - j ≤ 2 * N + 2)
    rw [show 2 * N + 2 - (N - j) = N + 2 + j by omega] at hf_even
    have hc_even : (((2 * N + 2).choose (N - j) : ℝ) * (((N - j)! : ℕ) : ℝ) *
        (((N + 2 + j)! : ℕ) : ℝ)) = (((2 * N + 2)! : ℕ) : ℝ) := by exact_mod_cast hf_even
    have hf_odd := Nat.choose_mul_factorial_mul_factorial (by omega : N - j ≤ 2 * N + 1)
    rw [show 2 * N + 1 - (N - j) = N + 1 + j by omega] at hf_odd
    have hc_odd : (((2 * N + 1).choose (N - j) : ℝ) * (((N - j)! : ℕ) : ℝ) *
        (((N + 1 + j)! : ℕ) : ℝ)) = (((2 * N + 1)! : ℕ) : ℝ) := by exact_mod_cast hf_odd
    have hfac_step : ((N + 2 + j)! : ℕ) = (N + 2 + j) * (N + 1 + j)! := by
      rw [show N + 2 + j = (N + 1 + j) + 1 by omega, Nat.factorial_succ]
    have hfac_top : ((2 * N + 2)! : ℕ) = (2 * N + 2) * (2 * N + 1)! := by
      rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega, Nat.factorial_succ]
    have hcoeff1 : (((2 * N + 2)! : ℕ) : ℝ) *
          ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) =
        (-1 : ℝ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℝ) := by
      push_cast; field_simp [cast_fac_ne_zero_real']; rw [← hc_even]; ring
    have hcoeff2 : (((2 * N + 2)! : ℕ) : ℝ) *
          ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) * ((N + 2 + j : ℕ) : ℝ) =
        ((2 * N + 2 : ℕ) : ℝ) * ((-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ)) := by
      have hd : ((N + 2 + j : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac_step, hfac_top]
      push_cast; field_simp [cast_fac_ne_zero_real', hd]; rw [← hc_odd]; ring
    have h1t : C (((2 * N + 2)! : ℕ) : ℝ) *
          C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) * C ((j + 1 : ℕ) : ℝ) =
        C ((-1 : ℝ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℝ)) := by
      rw [← C_mul, ← C_mul, hcoeff1]
    have h2t : C (((2 * N + 2)! : ℕ) : ℝ) *
          C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) * C ((N + 2 + j : ℕ) : ℝ) =
        C ((2 * N + 2 : ℕ) : ℝ) * C ((-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ)) := by
      rw [← C_mul, ← C_mul, hcoeff2, C_mul]
    calc C (((2 * N + 2)! : ℕ) : ℝ) *
            (C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
              (C ((j + 1 : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) -
                C ((N + 2 + j : ℕ) : ℝ) * X * Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)))
        = (C (((2 * N + 2)! : ℕ) : ℝ) *
              C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) * C ((j + 1 : ℕ) : ℝ)) *
            Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) -
          (C (((2 * N + 2)! : ℕ) : ℝ) *
              C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
              C ((N + 2 + j : ℕ) : ℝ)) * X *
            Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ) := by ring
      _ = _ := by rw [h1t, h2t]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, sub_self]

/-- Complex polynomial version of the upper-odd-index factorial Chebyshev-II vanishing identity. -/
theorem sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero_complex (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℂ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℂ)) *
          (C ((j + 1 : ℕ) : ℂ) * Polynomial.Chebyshev.U ℂ ((2 * j + 1 : ℕ) : ℤ) -
            C ((N + 2 + j : ℕ) : ℂ) * X * Polynomial.Chebyshev.U ℂ ((2 * j : ℕ) : ℤ)) = 0 := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero N)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_zero,
    Polynomial.map_X, Polynomial.map_C, Polynomial.Chebyshev.map_U, Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise evaluation over `ℂ` of the upper-odd-index factorial Chebyshev-II vanishing
identity. -/
theorem eval_sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero (N : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.range (N + 1),
        ((-1 : ℂ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℂ)) *
          (((j + 1 : ℕ) : ℂ) * (Polynomial.Chebyshev.U ℂ ((2 * j + 1 : ℕ) : ℤ)).eval z -
            ((N + 2 + j : ℕ) : ℂ) * z *
              (Polynomial.Chebyshev.U ℂ ((2 * j : ℕ) : ℤ)).eval z) = 0 := by
  have hev := congrArg (Polynomial.eval z)
    (sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero_complex N)
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_zero, eval_X, eval_C] at hev
  exact hev

/-- Pointwise evaluation over `ℝ` of the upper-odd-index factorial Chebyshev-II vanishing
identity. -/
theorem eval_real_sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (N + 1),
        ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
          (((j + 1 : ℕ) : ℝ) * (Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ)).eval x -
            ((N + 2 + j : ℕ) : ℝ) * x *
              (Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)).eval x) = 0 := by
  have hev := congrArg (Polynomial.eval x)
    (sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero N)
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_zero, eval_X, eval_C] at hev
  exact hev

/-- **Factorial Odd-Even Chebyshev-II Vanishing Identity** (lower odd index `2j - 1`) in `ℝ[X]`:
$$\sum_{j = 0}^N \frac{(-1)^j}{(N - j)! (N + 2 + j)!}
  \Big((j + 1) U_{2j - 1}(X) + (N - j) X U_{2j}(X)\Big) = 0.$$ -/
theorem sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
          (C ((j + 1 : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - 1) +
            C ((N - j : ℕ) : ℝ) * X * Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)) = 0 := by
  have h2 := sum_factorial_inv_mul_chebyshevU_odd_sub_even_eq_zero N
  have hterm : ∀ j ∈ Finset.range (N + 1),
      C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
          (C ((j + 1 : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - 1) +
            C ((N - j : ℕ) : ℝ) * X * Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)) =
        -(C ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
          (C ((j + 1 : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) -
            C ((N + 2 + j : ℕ) : ℝ) * X * Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ))) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hrec := Polynomial.Chebyshev.U_add_two ℝ (2 * (j : ℤ) - 1)
    rw [show 2 * (j : ℤ) - 1 + 2 = ((2 * j + 1 : ℕ) : ℤ) by omega,
      show 2 * (j : ℤ) - 1 + 1 = ((2 * j : ℕ) : ℤ) by omega] at hrec
    have hc : C ((N + 2 + j : ℕ) : ℝ) - 2 * C ((j + 1 : ℕ) : ℝ) = C ((N - j : ℕ) : ℝ) := by
      rw [← C_ofNat, ← C_mul, ← C_sub]
      congr 1
      rw [Nat.cast_sub (by omega : j ≤ N)]; push_cast; ring
    rw [hrec, ← hc]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, h2, neg_zero]

/-- Complex polynomial version of the lower-odd-index factorial Chebyshev-II vanishing identity. -/
theorem sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero_complex (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℂ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℂ)) *
          (C ((j + 1 : ℕ) : ℂ) * Polynomial.Chebyshev.U ℂ (2 * (j : ℤ) - 1) +
            C ((N - j : ℕ) : ℂ) * X * Polynomial.Chebyshev.U ℂ ((2 * j : ℕ) : ℤ)) = 0 := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero N)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_zero,
    Polynomial.map_X, Polynomial.map_C, Polynomial.Chebyshev.map_U, Complex.coe_algebraMap] at h
  push_cast at h ⊢
  exact h

/-- Pointwise evaluation over `ℂ` of the lower-odd-index factorial Chebyshev-II vanishing
identity. -/
theorem eval_sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero (N : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.range (N + 1),
        ((-1 : ℂ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℂ)) *
          (((j + 1 : ℕ) : ℂ) * (Polynomial.Chebyshev.U ℂ (2 * (j : ℤ) - 1)).eval z +
            ((N - j : ℕ) : ℂ) * z *
              (Polynomial.Chebyshev.U ℂ ((2 * j : ℕ) : ℤ)).eval z) = 0 := by
  have hev := congrArg (Polynomial.eval z)
    (sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero_complex N)
  simp only [eval_finsetSum, eval_mul, eval_add, eval_zero, eval_X, eval_C] at hev
  exact hev

/-- Pointwise evaluation over `ℝ` of the lower-odd-index factorial Chebyshev-II vanishing
identity. -/
theorem eval_real_sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (N + 1),
        ((-1 : ℝ) ^ j / (((N - j)! * (N + 2 + j)! : ℕ) : ℝ)) *
          (((j + 1 : ℕ) : ℝ) * (Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - 1)).eval x +
            ((N - j : ℕ) : ℝ) * x *
              (Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)).eval x) = 0 := by
  have hev := congrArg (Polynomial.eval x)
    (sum_factorial_inv_mul_chebyshevU_pred_add_even_eq_zero N)
  simp only [eval_finsetSum, eval_mul, eval_add, eval_zero, eval_X, eval_C] at hev
  exact hev

/-! ### 3. Bedratyuk–Lunio Multivariate Polynomial Syzygy for Chebyshev-II Polynomials -/

/-- The odd-index linear form
$$\sum_{j = 0}^N (-1)^j (j + 1) \binom{2N + 2}{N - j} \xi_{2j + 1}$$
in `MvPolynomial (Fin (2 * N + 2)) ℝ`. -/
noncomputable def chebyshevSyzygyOddPart (N : ℕ) : MvPolynomial (Fin (2 * N + 2)) ℝ :=
  ∑ j : Fin (N + 1),
    MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) *
        ((((j : ℕ) + 1) * (2 * N + 2).choose (N - (j : ℕ)) : ℕ) : ℝ)) *
      MvPolynomial.X ⟨2 * (j : ℕ) + 1, by omega⟩

/-- Definitional unfolding of `chebyshevSyzygyOddPart`. -/
theorem chebyshevSyzygyOddPart_def (N : ℕ) :
    chebyshevSyzygyOddPart N =
      ∑ j : Fin (N + 1),
        MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) *
            ((((j : ℕ) + 1) * (2 * N + 2).choose (N - (j : ℕ)) : ℕ) : ℝ)) *
          MvPolynomial.X ⟨2 * (j : ℕ) + 1, by omega⟩ :=
  rfl

/-- The even-index linear form
$$\sum_{j = 0}^N (-1)^j \binom{2N + 1}{N - j} \xi_{2j}$$
in `MvPolynomial (Fin (2 * N + 2)) ℝ`. -/
noncomputable def chebyshevSyzygyEvenPart (N : ℕ) : MvPolynomial (Fin (2 * N + 2)) ℝ :=
  ∑ j : Fin (N + 1),
    MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) * ((2 * N + 1).choose (N - (j : ℕ)) : ℝ)) *
      MvPolynomial.X ⟨2 * (j : ℕ), by omega⟩

/-- Definitional unfolding of `chebyshevSyzygyEvenPart`. -/
theorem chebyshevSyzygyEvenPart_def (N : ℕ) :
    chebyshevSyzygyEvenPart N =
      ∑ j : Fin (N + 1),
        MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) * ((2 * N + 1).choose (N - (j : ℕ)) : ℝ)) *
          MvPolynomial.X ⟨2 * (j : ℕ), by omega⟩ :=
  rfl

/-- **Bedratyuk–Lunio Multivariate Polynomial Syzygy**
$$\Psi_N(\xi_0, \ldots, \xi_{2N + 1})
  = \sum_{j = 0}^N (-1)^j (j + 1) \binom{2N + 2}{N - j} \xi_{2j + 1}
    - (N + 1) \xi_1 \sum_{j = 0}^N (-1)^j \binom{2N + 1}{N - j} \xi_{2j}$$
which vanishes identically upon substituting $\xi_k = U_k(z)$ for $0 \le k \le 2N + 1$. -/
noncomputable def chebyshevSyzygyMvPoly (N : ℕ) : MvPolynomial (Fin (2 * N + 2)) ℝ :=
  ∑ j : Fin (N + 1),
      MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) *
          ((((j : ℕ) + 1) * (2 * N + 2).choose (N - (j : ℕ)) : ℕ) : ℝ)) *
        MvPolynomial.X ⟨2 * (j : ℕ) + 1, by omega⟩ -
    MvPolynomial.C ((N + 1 : ℕ) : ℝ) * MvPolynomial.X ⟨1, by omega⟩ *
      ∑ j : Fin (N + 1),
        MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) * ((2 * N + 1).choose (N - (j : ℕ)) : ℝ)) *
          MvPolynomial.X ⟨2 * (j : ℕ), by omega⟩

/-- Definitional unfolding of `chebyshevSyzygyMvPoly`. -/
theorem chebyshevSyzygyMvPoly_def (N : ℕ) :
    chebyshevSyzygyMvPoly N =
      ∑ j : Fin (N + 1),
          MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) *
              ((((j : ℕ) + 1) * (2 * N + 2).choose (N - (j : ℕ)) : ℕ) : ℝ)) *
            MvPolynomial.X ⟨2 * (j : ℕ) + 1, by omega⟩ -
        MvPolynomial.C ((N + 1 : ℕ) : ℝ) * MvPolynomial.X ⟨1, by omega⟩ *
          ∑ j : Fin (N + 1),
            MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) * ((2 * N + 1).choose (N - (j : ℕ)) : ℝ)) *
              MvPolynomial.X ⟨2 * (j : ℕ), by omega⟩ :=
  rfl

/-- Decomposition of `chebyshevSyzygyMvPoly N` into an odd-index linear combination minus
`(N + 1) ξ₁` times an even-index linear combination. -/
theorem chebyshevSyzygyMvPoly_eq_odd_sub_X_one_mul_even (N : ℕ) :
    chebyshevSyzygyMvPoly N =
      chebyshevSyzygyOddPart N -
        MvPolynomial.C ((N + 1 : ℕ) : ℝ) * MvPolynomial.X ⟨1, by omega⟩ *
          chebyshevSyzygyEvenPart N :=
  rfl

/-- Evaluating `chebyshevSyzygyMvPoly N` at the top-odd basis vector `e_{2N + 1}` yields
`(-1)^N (N + 1)`. -/
@[simp, grind =]
theorem eval_indicator_top_chebyshevSyzygyMvPoly (N : ℕ) :
    MvPolynomial.eval (fun i : Fin (2 * N + 2) ↦ if (i : ℕ) = 2 * N + 1 then (1 : ℝ) else 0)
        (chebyshevSyzygyMvPoly N) =
      (-1 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ) := by
  rw [chebyshevSyzygyMvPoly_def, map_sub, map_mul, map_mul, map_sum, map_sum]
  have heven : ∑ j : Fin (N + 1),
      (MvPolynomial.eval fun i : Fin (2 * N + 2) ↦ if (i : ℕ) = 2 * N + 1 then (1 : ℝ) else 0)
        (MvPolynomial.C ((-1 : ℝ) ^ (j : ℕ) * ((2 * N + 1).choose (N - (j : ℕ)) : ℝ)) *
          MvPolynomial.X ⟨2 * (j : ℕ), by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hne : 2 * (j : ℕ) ≠ 2 * N + 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  rw [heven, mul_zero, sub_zero]
  rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
  · simp
  · intro j _ hj
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hne : 2 * (j : ℕ) + 1 ≠ 2 * N + 1 := by
      intro heq
      apply hj
      exact Fin.ext (by dsimp; omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- For every `N : ℕ`, the multivariate polynomial `chebyshevSyzygyMvPoly N` is nonzero. -/
theorem chebyshevSyzygyMvPoly_ne_zero (N : ℕ) : chebyshevSyzygyMvPoly N ≠ 0 := by
  intro hzero
  have hev := eval_indicator_top_chebyshevSyzygyMvPoly N
  rw [hzero, map_zero] at hev
  have hne : (-1 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero N (by norm_num)) (by positivity)
  exact hne hev.symm

/-- **Polynomial Syzygy Property over `ℝ[X]`**: substituting `ξ_i = U_i(X)` into
`chebyshevSyzygyMvPoly N` yields zero identically in `ℝ[X]`. -/
@[simp, grind =]
theorem aeval_chebyshevU_chebyshevSyzygyMvPoly (N : ℕ) :
    MvPolynomial.aeval (fun i : Fin (2 * N + 2) ↦ Polynomial.Chebyshev.U ℝ ((i : ℕ) : ℤ))
        (chebyshevSyzygyMvPoly N) = 0 := by
  rw [chebyshevSyzygyMvPoly_def, map_sub, map_mul, map_mul, map_sum, map_sum]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
  have hsmul : ∀ c : ℝ, c • (1 : ℝ[X]) = C c := fun c ↦ by
    rw [Algebra.smul_def, mul_one]; rfl
  simp_rw [hsmul, ← C_mul]
  have hodd_sum : ∑ x : Fin (N + 1),
        C ((-1 : ℝ) ^ (x : ℕ) *
            ((((x : ℕ) + 1) * (2 * N + 2).choose (N - (x : ℕ)) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * (x : ℕ) + 1 : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℝ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun j ↦
      C ((-1 : ℝ) ^ j * (((j + 1) * (2 * N + 2).choose (N - j) : ℕ) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ)) (N + 1)
  have heven_sum : ∑ x : Fin (N + 1),
        C ((-1 : ℝ) ^ (x : ℕ) * ((2 * N + 1).choose (N - (x : ℕ)) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * (x : ℕ) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (N + 1),
        C ((-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ)) *
          Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun j ↦
      C ((-1 : ℝ) ^ j * ((2 * N + 1).choose (N - j) : ℝ)) *
        Polynomial.Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)) (N + 1)
  have hU1 : Polynomial.Chebyshev.U ℝ ((1 : ℕ) : ℤ) = 2 * X := by simp
  rw [hU1, hodd_sum, heven_sum, sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU N]
  have hc : C ((N + 1 : ℕ) : ℝ) * (2 * X) = C ((2 * N + 2 : ℕ) : ℝ) * X := by
    rw [show 2 * N + 2 = 2 * (N + 1) by omega, Nat.cast_mul, Nat.cast_ofNat, C_mul, C_ofNat]
    ring
  rw [hc, sub_self]

/-- Polynomial syzygy property over `ℂ[X]`: substituting `ξ_i = U_i(X)` into
`chebyshevSyzygyMvPoly N` yields zero identically in `ℂ[X]`. -/
@[simp, grind =]
theorem aeval_chebyshevU_complex_chebyshevSyzygyMvPoly (N : ℕ) :
    MvPolynomial.aeval (fun i : Fin (2 * N + 2) ↦ Polynomial.Chebyshev.U ℂ ((i : ℕ) : ℤ))
        (chebyshevSyzygyMvPoly N) = 0 := by
  let mapAlg : ℝ[X] →ₐ[ℝ] ℂ[X] := Polynomial.mapAlgHom (Algebra.ofId ℝ ℂ)
  have hcomp : (fun i : Fin (2 * N + 2) ↦ Polynomial.Chebyshev.U ℂ ((i : ℕ) : ℤ)) =
      fun i : Fin (2 * N + 2) ↦ mapAlg (Polynomial.Chebyshev.U ℝ ((i : ℕ) : ℤ)) := by
    ext i : 1
    simp [mapAlg, Polynomial.mapAlgHom, Polynomial.Chebyshev.map_U]
  rw [hcomp, ← MvPolynomial.comp_aeval, AlgHom.comp_apply,
    aeval_chebyshevU_chebyshevSyzygyMvPoly, map_zero]

/-- Pointwise complex syzygy property: for every `z : ℂ`, `chebyshevSyzygyMvPoly N` vanishes at
`(U_0(z), U_1(z), …, U_{2N + 1}(z))`. -/
theorem aeval_eval_chebyshevU_chebyshevSyzygyMvPoly (N : ℕ) (z : ℂ) :
    MvPolynomial.aeval
        (fun i : Fin (2 * N + 2) ↦ (Polynomial.Chebyshev.U ℂ ((i : ℕ) : ℤ)).eval z)
        (chebyshevSyzygyMvPoly N) = 0 := by
  let ev : ℂ[X] →ₐ[ℝ] ℂ := (Polynomial.aeval z).restrictScalars ℝ
  have hcomp :
      (fun i : Fin (2 * N + 2) ↦ (Polynomial.Chebyshev.U ℂ ((i : ℕ) : ℤ)).eval z) =
        fun i : Fin (2 * N + 2) ↦ ev (Polynomial.Chebyshev.U ℂ ((i : ℕ) : ℤ)) := by
    ext i : 1
    simp [ev]
  rw [hcomp, ← MvPolynomial.comp_aeval, AlgHom.comp_apply,
    aeval_chebyshevU_complex_chebyshevSyzygyMvPoly, map_zero]

/-- Pointwise real syzygy property: for every `x : ℝ`, `chebyshevSyzygyMvPoly N` vanishes at
`(U_0(x), U_1(x), …, U_{2N + 1}(x))`. -/
theorem eval_chebyshevU_real_chebyshevSyzygyMvPoly (N : ℕ) (x : ℝ) :
    MvPolynomial.eval
        (fun i : Fin (2 * N + 2) ↦ (Polynomial.Chebyshev.U ℝ ((i : ℕ) : ℤ)).eval x)
        (chebyshevSyzygyMvPoly N) = 0 := by
  have hcomp :
      (fun i : Fin (2 * N + 2) ↦ (Polynomial.Chebyshev.U ℝ ((i : ℕ) : ℤ)).eval x) =
        fun i : Fin (2 * N + 2) ↦
          (Polynomial.aeval x) (Polynomial.Chebyshev.U ℝ ((i : ℕ) : ℤ)) := by
    ext i : 1
    simp
  rw [← MvPolynomial.aeval_eq_eval, hcomp, ← MvPolynomial.comp_aeval, AlgHom.comp_apply,
    aeval_chebyshevU_chebyshevSyzygyMvPoly, map_zero]

end Papers.arxiv_2602_19132
