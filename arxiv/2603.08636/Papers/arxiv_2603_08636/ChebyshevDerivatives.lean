module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly M. Khamitov, Dmitriy Dmitrishin,
   Alexander Stokolos, Daniel Gray, "Convolved Numbers of $k$-sections of the Fibonacci
   Sequence: Properties, Consequences", arXiv:2603.08636v2, https://arxiv.org/abs/2603.08636.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chebyshev Polynomial Expansions and Higher-Order Derivative Identities

This module formalizes the explicit power expansion of the Chebyshev polynomials of the second
kind $U_n(z)$ and the four higher-order derivative identities `\eqref{eq13}`, `\eqref{eq14}`,
`\eqref{eq15}`, and `\eqref{eq16}` from Section 3 and Section 4 of `arXiv:2603.08636v2`.

## Main declarations

- `Papers.arxiv_2603_08636.chebyshevU_eq_sum` and
  `Papers.arxiv_2603_08636.chebyshevU_eval_eq_sum`: explicit polynomial and evaluation
  expansions $U_n(z) = \sum_{j=0}^{\lfloor n/2 \rfloor} (-1)^j \binom{n-j}{j} (2z)^{n-2j}$.
- `Papers.arxiv_2603_08636.iterate_derivative_chebyshevU_eq_sum` and
  `Papers.arxiv_2603_08636.iterate_derivative_chebyshevU_eval_eq_sum`: explicit sum for the
  $s$-th derivative $U_n^{(s)}(z)$ (`\eqref{eq13}`).
- `Papers.arxiv_2603_08636.chebyshevUDeriv_half_add_inv_eq_sum`: binomial convolution expansion
  of $\frac{1}{2^s s!} U_{n+s-1}^{(s)}\!\left(\frac{1}{2}(w + w^{-1})\right)$ (`\eqref{eq14}`).
- `Papers.arxiv_2603_08636.chebyshevUDeriv_half_add_inv_eq_alt_sum`: alternating rational-form
  expansion of $\frac{1}{2^s s!} U_{n+s-1}^{(s)}\!\left(\frac{1}{2}(w + w^{-1})\right)$
  (`\eqref{eq15}`).
- `Papers.arxiv_2603_08636.two_pow_mul_one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU` and
  `Papers.arxiv_2603_08636.chebyshevUDeriv_eq_sum_chebyshevU`: linear combination expressing
  $\frac{2^s}{s!}(1 - z^2)^s U_{n+s-1}^{(s)}(z)$ in terms of $U_{n+2s-1-2j}(z)$ (`\eqref{eq16}`).

## Source correspondence

Formalizes the explicit expansion of $U_n(t)$ on line 256 (with corrected lower index $j = 0$)
and equations `\eqref{eq13}`, `\eqref{eq14}`, `\eqref{eq15}`, and `\eqref{eq16}` (lines 296–311)
of `Sequences__1_.tex`.

## Formalization Notes

- Line 256 of `Sequences__1_.tex` prints the lower summation limit as $j = 1$ rather than $j = 0$,
  omitting the leading term $(2t)^n$; `chebyshevU_eq_sum` and `chebyshevU_eval_eq_sum` formalize
  the corrected sum starting at $j = 0$.
-/

public section

namespace Papers.arxiv_2603_08636

open Polynomial

/-! ### Explicit polynomial and evaluation expansions for $U_n(z)$ -/

/-- Explicit polynomial expansion of the Chebyshev polynomial of the second kind (line 256,
corrected lower limit $j = 0$):
$U_n(X) = \sum_{j=0}^{\lfloor n/2 \rfloor} (-1)^j \binom{n-j}{j} 2^{n-2j} X^{n-2j}$. -/
theorem chebyshevU_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        C ((-1 : R) ^ j * (Nat.choose (n - j) j : R) * (2 : R) ^ (n - 2 * j)) *
          X ^ (n - 2 * j) := by
  let term : ℕ → ℕ → R[X] := fun m j =>
    C ((-1 : R) ^ j * (Nat.choose (m - j) j : R) * (2 : R) ^ (m - 2 * j)) * X ^ (m - 2 * j)
  change Polynomial.Chebyshev.U R n = ∑ j ∈ Finset.range (n / 2 + 1), term n j
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [term, Polynomial.Chebyshev.U_zero]
  | one =>
    simp only [term, Nat.reduceDiv, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_zero, pow_one, map_ofNat,
      Polynomial.Chebyshev.U_one]
  | more n ih1 ih2 =>
    have hnat : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hnat1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hnat, Polynomial.Chebyshev.U_add_two, ← hnat1, ih1, ih2]
    have hhalf : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
    have hsub1 : (n + 1) / 2 + 1 ≤ (n + 2) / 2 + 1 := by omega
    have hext : ∑ j ∈ Finset.range ((n + 1) / 2 + 1), term (n + 1) j =
        ∑ j ∈ Finset.range ((n + 2) / 2 + 1), term (n + 1) j := by
      refine Finset.sum_subset (Finset.range_mono hsub1) fun j hj1 hj2 => ?_
      simp only [Finset.mem_range, not_lt] at hj1 hj2
      have hlt : n + 1 - j < j := by omega
      simp [term, Nat.choose_eq_zero_of_lt hlt]
    rw [hext, hhalf, Finset.sum_range_succ' (term (n + 1)), Finset.sum_range_succ' (term (n + 2)),
      mul_add, Finset.mul_sum]
    have h0 : 2 * X * term (n + 1) 0 = term (n + 2) 0 := by
      simp only [term, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_zero, show n + 2 = (n + 1) + 1 by omega, pow_succ, map_mul, map_ofNat]
      ring
    rw [h0, add_sub_right_comm]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hk2 : 2 * k ≤ n := by omega
    have hidx1 : n + 1 - (k + 1) = n - k := by omega
    have hidx3 : n + 2 - (k + 1) = (n - k) + 1 := by omega
    have hidx4 : n + 2 - 2 * (k + 1) = n - 2 * k := by omega
    have hcho : (Nat.choose (n + 2 - (k + 1)) (k + 1) : R) =
        (Nat.choose (n - k) k : R) + (Nat.choose (n - k) (k + 1) : R) := by
      rw [hidx3, Nat.choose_succ_succ]
      push_cast
      ring
    rcases eq_or_lt_of_le hk2 with h2k | h2k
    · have hlt : n - k < k + 1 := by omega
      have hz : Nat.choose (n - k) (k + 1) = 0 := Nat.choose_eq_zero_of_lt hlt
      dsimp only [term]
      rw [hidx1, hidx4, hcho, hz]
      simp only [Nat.cast_zero, add_zero, zero_mul, mul_zero, map_zero, zero_sub]
      rw [show n - 2 * k = 0 by omega, pow_zero, pow_succ (-1 : R) k]
      simp only [map_mul, map_neg, map_one]
      ring
    · have hidx2 : n - 2 * k = (n + 1 - 2 * (k + 1)) + 1 := by omega
      have hpow2 : (2 : R) ^ (n - 2 * k) = 2 * (2 : R) ^ (n + 1 - 2 * (k + 1)) := by
        rw [hidx2, pow_succ']
      have hpowX : (X : R[X]) ^ (n - 2 * k) = X * X ^ (n + 1 - 2 * (k + 1)) := by
        rw [hidx2, pow_succ']
      dsimp only [term]
      rw [hidx1, hidx4, hcho, hpow2, hpowX, pow_succ (-1 : R) k]
      simp only [map_mul, map_neg, map_one, map_add, map_ofNat]
      ring

private lemma eval_finset_sum {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R[X]) (z : R) :
    (∑ j ∈ s, f j).eval z = ∑ j ∈ s, (f j).eval z :=
  map_sum (evalRingHom z) f s

/-- Explicit evaluation formula for the Chebyshev polynomial of the second kind (line 256,
corrected lower limit $j = 0$):
$U_n(z) = \sum_{j=0}^{\lfloor n/2 \rfloor} (-1)^j \binom{n-j}{j} (2z)^{n-2j}$. -/
theorem chebyshevU_eval_eq_sum (R : Type*) [CommRing R] (n : ℕ) (z : R) :
    (Polynomial.Chebyshev.U R n).eval z =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ j * (Nat.choose (n - j) j : R) * (2 * z) ^ (n - 2 * j) := by
  rw [chebyshevU_eq_sum, eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_pow, mul_assoc]

/-! ### Higher-order derivative expansion `\eqref{eq13}` -/

/-- Explicit polynomial expansion of the $s$-th derivative $U_n^{(s)}(X)$ (`\eqref{eq13}`):
$U_n^{(s)}(X) = s! \sum_{j=0}^{\lfloor (n-s)/2 \rfloor} (-1)^j \binom{n-j}{j} \binom{n-2j}{s}
2^{n-2j} X^{n-2j-s}$. -/
theorem iterate_derivative_chebyshevU_eq_sum (R : Type*) [CommRing R] (n s : ℕ) :
    derivative^[s] (Polynomial.Chebyshev.U R n) =
      C (Nat.factorial s : R) * ∑ j ∈ Finset.range ((n - s) / 2 + 1),
        C ((-1 : R) ^ j * (Nat.choose (n - j) j : R) * (Nat.choose (n - 2 * j) s : R) *
          (2 : R) ^ (n - 2 * j)) * X ^ (n - 2 * j - s) := by
  rw [chebyshevU_eq_sum, iterate_derivative_sum]
  have hsub : (n - s) / 2 + 1 ≤ n / 2 + 1 := by omega
  have hext : ∑ j ∈ Finset.range ((n - s) / 2 + 1),
      C ((-1 : R) ^ j * (Nat.choose (n - j) j : R) * (Nat.choose (n - 2 * j) s : R) *
        (2 : R) ^ (n - 2 * j)) * X ^ (n - 2 * j - s) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        C ((-1 : R) ^ j * (Nat.choose (n - j) j : R) * (Nat.choose (n - 2 * j) s : R) *
          (2 : R) ^ (n - 2 * j)) * X ^ (n - 2 * j - s) := by
    refine Finset.sum_subset (Finset.range_mono hsub) fun j hj1 hj2 => ?_
    simp only [Finset.mem_range, not_lt] at hj1 hj2
    have hlt : n - 2 * j < s := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hext, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul,
    Nat.descFactorial_eq_factorial_mul_choose, smul_eq_C_mul]
  simp only [Nat.cast_mul, map_mul]
  ring

/-- Evaluation formula for the $s$-th derivative $U_n^{(s)}(z)$ (`\eqref{eq13}`):
$U_n^{(s)}(z) = s! \sum_{j=0}^{\lfloor (n-s)/2 \rfloor} (-1)^j \binom{n-j}{j} \binom{n-2j}{s}
2^{n-2j} z^{n-2j-s}$. -/
theorem iterate_derivative_chebyshevU_eval_eq_sum (R : Type*) [CommRing R] (n s : ℕ) (z : R) :
    (derivative^[s] (Polynomial.Chebyshev.U R n)).eval z =
      (Nat.factorial s : R) * ∑ j ∈ Finset.range ((n - s) / 2 + 1),
        (-1 : R) ^ j * (Nat.choose (n - j) j : R) * (Nat.choose (n - 2 * j) s : R) *
          (2 : R) ^ (n - 2 * j) * z ^ (n - 2 * j - s) := by
  rw [iterate_derivative_chebyshevU_eq_sum, eval_mul, eval_C, eval_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-! ### Helper identities for Chebyshev derivatives and evaluations at $\frac{1}{2}(w + w^{-1})$ -/

private lemma derivative_chebyshevU_sub_sub_one (R : Type*) [CommRing R] (m : ℤ) :
    derivative (Polynomial.Chebyshev.U R (m + 1)) -
        derivative (Polynomial.Chebyshev.U R (m - 1)) =
      2 * ((m : R[X]) + 1) * Polynomial.Chebyshev.U R m := by
  have h1 := congr_arg derivative (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U R (m - 1))
  have h2 := Polynomial.Chebyshev.T_derivative_eq_U (R := R) (m + 1)
  simp only [derivative_mul, derivative_ofNat, derivative_sub] at h1
  rw [show m - 1 + 2 = m + 1 by ring] at h1
  rw [h2] at h1
  linear_combination (norm := (push_cast; ring_nf)) -h1

private lemma iterate_derivative_chebyshevU_add_one_sub_sub_one
    (R : Type*) [CommRing R] (m : ℤ) (s : ℕ) :
    derivative^[s + 1] (Polynomial.Chebyshev.U R (m + 1)) -
        derivative^[s + 1] (Polynomial.Chebyshev.U R (m - 1)) =
      2 * ((m : R[X]) + 1) * derivative^[s] (Polynomial.Chebyshev.U R m) := by
  induction s with
  | zero =>
    simpa using derivative_chebyshevU_sub_sub_one R m
  | succ s ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    rw [← derivative_sub, ih, derivative_mul]
    have hc : derivative (2 * ((m : R[X]) + 1)) = 0 := by simp
    rw [hc, zero_mul, zero_add]

private lemma iterate_derivative_chebyshevU_int_sub_one_eq_zero
    (R : Type*) [CommRing R] (s : ℕ) :
    derivative^[s + 1] (Polynomial.Chebyshev.U R ((s : ℤ) - 1)) = 0 := by
  cases s with
  | zero =>
    simp [Polynomial.Chebyshev.U_neg_one]
  | succ s =>
    have hidx : (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) := by push_cast; ring
    rw [hidx]
    refine iterate_derivative_eq_zero ?_
    have hdeg : (Polynomial.Chebyshev.U R (s : ℤ)).natDegree ≤ s := by
      rw [chebyshevU_eq_sum]
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      constructor
      · exact Nat.zero_le _
      · intro j _
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    omega

private lemma iterate_derivative_chebyshevU_nat_eq_zero
    (R : Type*) [CommRing R] {m s : ℕ} (hms : m < s) :
    derivative^[s] (Polynomial.Chebyshev.U R m) = 0 := by
  refine iterate_derivative_eq_zero ?_
  have hdeg : (Polynomial.Chebyshev.U R m).natDegree ≤ m := by
    rw [chebyshevU_eq_sum]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    constructor
    · exact Nat.zero_le _
    · intro j _
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  omega

private lemma succ_mul_choose_succ (N K : ℕ) :
    (K + 1) * Nat.choose N (K + 1) = (N - K) * Nat.choose N K := by
  induction N generalizing K with
  | zero => simp
  | succ N ih =>
    cases K with
    | zero => simp
    | succ K =>
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ, mul_add]
      have h1 := ih K
      have h2 := ih (K + 1)
      rcases lt_or_ge N (K + 1) with hlt | hle
      · have hz1 : Nat.choose N (K + 1) = 0 := Nat.choose_eq_zero_of_lt hlt
        have hz2 : Nat.choose N (K + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hsub : N + 1 - (K + 1) = 0 := by omega
        rw [hz1, hz2, hsub]; simp
      · have hs1 : N + 1 - (K + 1) = N - K := by omega
        have hs2 : N - K = (N - (K + 1)) + 1 := by omega
        rw [hs1, hs2, add_mul, one_mul]
        rw [hs2] at h1
        linear_combination h1 + h2

private lemma choose_step_identity (a b s : ℕ) :
    (s + 1) * (Nat.choose (a + s + 1) (s + 1) * Nat.choose (b + s + 1) (s + 1)) =
      (s + 1) * (Nat.choose (a + s) (s + 1) * Nat.choose (b + s) (s + 1)) +
        (a + b + s + 1) * (Nat.choose (a + s) s * Nat.choose (b + s) s) := by
  apply mul_left_cancel₀ (by positivity : s + 1 ≠ 0)
  have ha1 : (s + 1) * Nat.choose (a + s + 1) (s + 1) = (a + s + 1) * Nat.choose (a + s) s := by
    have h := Nat.add_one_mul_choose_eq (n := a + s) (k := s)
    linarith [h]
  have hb1 : (s + 1) * Nat.choose (b + s + 1) (s + 1) = (b + s + 1) * Nat.choose (b + s) s := by
    have h := Nat.add_one_mul_choose_eq (n := b + s) (k := s)
    linarith [h]
  have ha0 : (s + 1) * Nat.choose (a + s) (s + 1) = a * Nat.choose (a + s) s := by
    cases a with
    | zero => simp
    | succ a =>
      have h := succ_mul_choose_succ (a + 1 + s) s
      rw [show a + 1 + s - s = a + 1 by omega] at h
      exact h
  have hb0 : (s + 1) * Nat.choose (b + s) (s + 1) = b * Nat.choose (b + s) s := by
    cases b with
    | zero => simp
    | succ b =>
      have h := succ_mul_choose_succ (b + 1 + s) s
      rw [show b + 1 + s - s = b + 1 by omega] at h
      exact h
  calc
    (s + 1) * ((s + 1) * (Nat.choose (a + s + 1) (s + 1) * Nat.choose (b + s + 1) (s + 1)))
        = ((s + 1) * Nat.choose (a + s + 1) (s + 1)) *
            ((s + 1) * Nat.choose (b + s + 1) (s + 1)) := by ring
    _ = ((a + s + 1) * Nat.choose (a + s) s) * ((b + s + 1) * Nat.choose (b + s) s) := by
          rw [ha1, hb1]
    _ = ((s + 1) * Nat.choose (a + s) (s + 1)) * ((s + 1) * Nat.choose (b + s) (s + 1)) +
          (s + 1) * ((a + b + s + 1) * (Nat.choose (a + s) s * Nat.choose (b + s) s)) := by
          rw [ha0, hb0]; ring
    _ = (s + 1) * ((s + 1) * (Nat.choose (a + s) (s + 1) * Nat.choose (b + s) (s + 1)) +
          (a + b + s + 1) * (Nat.choose (a + s) s * Nat.choose (b + s) s)) := by ring

/-! ### Convolution sum formula `\eqref{eq14}` -/

private lemma chebyshevUDeriv_half_add_inv_scaled {K : Type*} [Field K] [CharZero K]
    (s n : ℕ) (hn : 1 ≤ n) {w : K} (hw : w ≠ 0) :
    (derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval ((1 / 2 : K) * (w + w⁻¹)) =
      (2 : K) ^ s * (Nat.factorial s : K) * w⁻¹ ^ (n - 1) *
        ∑ j ∈ Finset.range n,
          (Nat.choose (n + s - 1 - j) s : K) * (Nat.choose (s + j) s : K) * w ^ (2 * j) := by
  let z : K := (1 / 2 : K) * (w + w⁻¹)
  change (derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval z = _
  induction s generalizing n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, one_mul, Nat.choose_zero_right, Nat.zero_add]
    induction n using Nat.twoStepInduction with
    | zero => omega
    | one => simp
    | more n ih1 ih2 =>
      rcases eq_or_ne n 0 with rfl | hn0
      · have hidx2 : ((2 : ℕ) : ℤ) + (0 : ℕ) - 1 = 1 := by push_cast
        have h2z : 2 * z = w + w⁻¹ := by dsimp [z]; ring
        rw [hidx2, Polynomial.Chebyshev.U_one, eval_mul, eval_ofNat, eval_X, h2z]
        rw [show 2 - 1 = 1 by decide, pow_one]
        simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          mul_zero, pow_zero, mul_one]
        calc
          w + w⁻¹ = (w * w⁻¹) * w + w⁻¹ := by rw [mul_inv_cancel₀ hw, one_mul]
          _ = w⁻¹ * (1 + w ^ 2) := by ring
      · have ih1' := ih1 (by omega)
        have ih2' := ih2 (by omega)
        have hidx : ((n + 2 : ℕ) : ℤ) + (0 : ℕ) - 1 = ((n : ℤ) + (0 : ℕ) - 1) + 2 := by
          push_cast; ring
        have hidx1 : ((n + 1 : ℕ) : ℤ) + (0 : ℕ) - 1 = ((n : ℤ) + (0 : ℕ) - 1) + 1 := by
          push_cast; ring
        rw [hidx, Polynomial.Chebyshev.U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat,
          eval_X, ← hidx1, ih1', ih2']
        have h2z : 2 * z = w + w⁻¹ := by dsimp [z]; ring
        have hsplit1 : w⁻¹ ^ (n + 1 - 1) * ∑ j ∈ Finset.range (n + 1), w ^ (2 * j) =
            w⁻¹ ^ n * ∑ j ∈ Finset.range n, w ^ (2 * j) + w⁻¹ ^ n * w ^ (2 * n) := by
          rw [show n + 1 - 1 = n by omega, Finset.sum_range_succ, mul_add]
        have hsplit2 : w⁻¹ ^ (n + 2 - 1) *
            (∑ j ∈ Finset.range (n + 1), w ^ (2 * j) + w ^ (2 * (n + 1))) =
            w⁻¹ ^ (n + 1) * ∑ j ∈ Finset.range n, w ^ (2 * j) +
              w⁻¹ ^ (n + 1) * w ^ (2 * n) + w⁻¹ ^ (n + 1) * w ^ (2 * (n + 1)) := by
          rw [show n + 2 - 1 = n + 1 by omega, Finset.sum_range_succ]
          ring
        rw [h2z, hsplit1, Finset.sum_range_succ _ (n + 1), hsplit2]
        have h1 : w * w⁻¹ ^ n = w⁻¹ ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
        have h2 : w⁻¹ * w⁻¹ ^ n = w⁻¹ ^ (n + 1) := by rw [← pow_succ']
        have h3 : w * (w⁻¹ ^ n * w ^ (2 * n)) = w⁻¹ ^ (n + 1) * w ^ (2 * (n + 1)) := by
          have hpow1 : w⁻¹ ^ (n + 1) = w⁻¹ ^ 2 * w⁻¹ ^ (n - 1) := by
            rw [show n + 1 = 2 + (n - 1) by omega, pow_add]
          have hpow2 : w ^ (2 * (n + 1)) = w ^ 2 * w ^ (2 * n) := by
            rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
          rw [hpow1, hpow2]
          calc
            w * (w⁻¹ ^ n * w ^ (2 * n)) = (w * w⁻¹ ^ n) * w ^ (2 * n) := by ring
            _ = (w⁻¹ * w) ^ 2 * (w⁻¹ ^ (n - 1) * w ^ (2 * n)) := by
                  rw [h1, inv_mul_cancel₀ hw, one_pow, one_mul]
            _ = w⁻¹ ^ 2 * w⁻¹ ^ (n - 1) * (w ^ 2 * w ^ (2 * n)) := by ring
        have h4 : w⁻¹ * (w⁻¹ ^ n * w ^ (2 * n)) = w⁻¹ ^ (n + 1) * w ^ (2 * n) := by
          rw [← mul_assoc, ← pow_succ']
        calc
          (w + w⁻¹) * (w⁻¹ ^ n * ∑ j ∈ Finset.range n, w ^ (2 * j) + w⁻¹ ^ n * w ^ (2 * n)) -
              w⁻¹ ^ (n - 1) * ∑ j ∈ Finset.range n, w ^ (2 * j)
              = (w * w⁻¹ ^ n - w⁻¹ ^ (n - 1)) * ∑ j ∈ Finset.range n, w ^ (2 * j) +
                  (w⁻¹ * w⁻¹ ^ n) * ∑ j ∈ Finset.range n, w ^ (2 * j) +
                  w * (w⁻¹ ^ n * w ^ (2 * n)) + w⁻¹ * (w⁻¹ ^ n * w ^ (2 * n)) := by ring
          _ = w⁻¹ ^ (n + 1) * ∑ j ∈ Finset.range n, w ^ (2 * j) +
                w⁻¹ ^ (n + 1) * w ^ (2 * n) + w⁻¹ ^ (n + 1) * w ^ (2 * (n + 1)) := by
              rw [h1, sub_self, zero_mul, zero_add, h2, h3, h4]
              ring
  | succ s ih =>
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      rcases eq_or_ne n 1 with rfl | hn1
      · have hidx : (1 : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) + 1 := by push_cast; ring
        have hidx_prev : (1 : ℤ) + (s : ℤ) - 1 = (s : ℤ) := by ring
        have hrel := congr_arg (fun p : K[X] => p.eval z)
          (iterate_derivative_chebyshevU_add_one_sub_sub_one K (s : ℤ) s)
        rw [iterate_derivative_chebyshevU_int_sub_one_eq_zero, sub_zero] at hrel
        simp only [eval_mul, eval_ofNat, eval_add, eval_intCast, eval_one] at hrel
        have ih1 := ih 1 (le_refl 1)
        simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.choose_self,
          Nat.add_zero, Nat.cast_one, pow_zero, mul_one, Nat.sub_self] at ih1 ⊢
        rw [hidx]
        rw [hidx_prev] at ih1
        rw [hrel, ih1, pow_succ, Nat.factorial_succ,
          show 1 + s - 1 = s by omega, show 1 + (s + 1) - 1 = s + 1 by omega]
        simp only [Nat.choose_self, Nat.cast_one]
        push_cast
        ring
      · rcases eq_or_ne n 2 with rfl | hn2
        · have hidx : ((2 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 = ((s + 1 : ℕ) : ℤ) + 1 := by
            push_cast; ring
          have hidx_prev : ((2 : ℕ) : ℤ) + (s : ℤ) - 1 = ((s + 1 : ℕ) : ℤ) := by
            push_cast; ring
          have hrel := congr_arg (fun p : K[X] => p.eval z)
            (iterate_derivative_chebyshevU_add_one_sub_sub_one K ((s + 1 : ℕ) : ℤ) s)
          have hzero :
              derivative^[s + 1] (Polynomial.Chebyshev.U K (((s + 1 : ℕ) : ℤ) - 1)) = 0 := by
            rw [show (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) by push_cast; ring]
            exact iterate_derivative_chebyshevU_nat_eq_zero K (Nat.lt_succ_self s)
          rw [hzero, sub_zero] at hrel
          simp only [eval_mul, eval_ofNat, eval_add, eval_intCast, eval_one] at hrel
          have ih2 := ih 2 (by omega)
          rw [hidx_prev] at ih2
          have hsum2 : ∑ j ∈ Finset.range 2,
              (Nat.choose (2 + (s + 1) - 1 - j) (s + 1) : K) *
                (Nat.choose (s + 1 + j) (s + 1) : K) * w ^ (2 * j) =
              ((s + 2 : ℕ) : K) * (1 + w ^ 2) := by
            rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
              show 2 + (s + 1) - 1 - 0 = s + 2 by omega,
              show 2 + (s + 1) - 1 - 1 = s + 1 by omega]
            simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero,
              Nat.choose_succ_self_right, mul_zero, one_mul]
            push_cast
            ring
          have hsum2_prev : ∑ j ∈ Finset.range 2,
              (Nat.choose (2 + s - 1 - j) s : K) * (Nat.choose (s + j) s : K) * w ^ (2 * j) =
              ((s + 1 : ℕ) : K) * (1 + w ^ 2) := by
            rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
              show 2 + s - 1 - 0 = s + 1 by omega, show 2 + s - 1 - 1 = s by omega]
            simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero,
              Nat.choose_succ_self_right, mul_zero]
            push_cast
            ring
          rw [hidx, hrel, ih2, hsum2, hsum2_prev, pow_succ, Nat.factorial_succ]
          push_cast
          ring
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          have hm1 : 1 ≤ m := by omega
          have hidx1 : ((m + 2 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 =
              ((m + s + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
          have hidx2 : (m : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 =
              ((m + s + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
          have hidx_s : ((m + 2 : ℕ) : ℤ) + (s : ℤ) - 1 =
              ((m + s + 1 : ℕ) : ℤ) := by push_cast; ring
          have hrel := congr_arg (fun p : K[X] => p.eval z)
            (iterate_derivative_chebyshevU_add_one_sub_sub_one K ((m + s + 1 : ℕ) : ℤ) s)
          simp only [eval_sub, eval_mul, eval_ofNat, eval_add, Int.cast_natCast, eval_natCast,
            eval_one] at hrel
          have ih_prev := ihn m (by omega) hm1
          have ih_s := ih (m + 2) (by omega)
          rw [hidx_s] at ih_s
          rw [hidx1, sub_eq_iff_eq_add.mp hrel, ← hidx2, ih_prev, ih_s, add_comm]
          symm
          let T : ℕ → K := fun j =>
            (Nat.choose (m + 2 + (s + 1) - 1 - j) (s + 1) : K) *
              (Nat.choose (s + 1 + j) (s + 1) : K) * w ^ (2 * j)
          let Q : ℕ → K := fun j =>
            (Nat.choose (m + s + 1 - j) (s + 1) : K) *
              (Nat.choose (s + j) (s + 1) : K) * w ^ (2 * j)
          change (2 : K) ^ (s + 1) * (Nat.factorial (s + 1) : K) * w⁻¹ ^ (m + 2 - 1) *
              ∑ j ∈ Finset.range (m + 2), T j =
            (2 : K) ^ (s + 1) * (Nat.factorial (s + 1) : K) * w⁻¹ ^ (m - 1) *
              ∑ k ∈ Finset.range m,
                (Nat.choose (m + (s + 1) - 1 - k) (s + 1) : K) *
                  (Nat.choose (s + 1 + k) (s + 1) : K) * w ^ (2 * k) +
            2 * (((m + s + 1 : ℕ) : K) + 1) *
              ((2 : K) ^ s * (Nat.factorial s : K) * w⁻¹ ^ (m + 2 - 1) *
                ∑ j ∈ Finset.range (m + 2),
                  (Nat.choose (m + 2 + s - 1 - j) s : K) * (Nat.choose (s + j) s : K) * w ^ (2 * j))
          have hQsum : w⁻¹ ^ (m - 1) *
              ∑ k ∈ Finset.range m,
                (Nat.choose (m + (s + 1) - 1 - k) (s + 1) : K) *
                  (Nat.choose (s + 1 + k) (s + 1) : K) * w ^ (2 * k) =
              w⁻¹ ^ (m + 2 - 1) * ∑ j ∈ Finset.range (m + 2), Q j := by
            have hQ0 : Q 0 = 0 := by simp [Q]
            have hQm1 : Q (m + 1) = 0 := by simp [Q]
            rw [Finset.sum_range_succ, hQm1, add_zero, Finset.sum_range_succ', hQ0, add_zero,
              Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [Finset.mem_range] at hk
            dsimp only [Q]
            rw [show m + (s + 1) - 1 - k = m + s + 1 - (k + 1) by omega,
              show s + 1 + k = s + (k + 1) by omega,
              show m + 2 - 1 = (m - 1) + 2 by omega,
              show 2 * (k + 1) = 2 * k + 2 by omega,
              pow_add (w⁻¹) (m - 1) 2, pow_add w (2 * k) 2]
            have hww : w⁻¹ ^ 2 * w ^ 2 = 1 := by
              calc
                w⁻¹ ^ 2 * w ^ 2 = (w⁻¹ * w) ^ 2 := by ring
                _ = 1 := by rw [inv_mul_cancel₀ hw, one_pow]
            calc
              w⁻¹ ^ (m - 1) *
                  ((Nat.choose (m + s + 1 - (k + 1)) (s + 1) : K) *
                    (Nat.choose (s + (k + 1)) (s + 1) : K) * w ^ (2 * k))
                  = (w⁻¹ ^ 2 * w ^ 2) *
                      (w⁻¹ ^ (m - 1) *
                        ((Nat.choose (m + s + 1 - (k + 1)) (s + 1) : K) *
                          (Nat.choose (s + (k + 1)) (s + 1) : K) * w ^ (2 * k))) := by
                    rw [hww, one_mul]
              _ = w⁻¹ ^ (m - 1) * w⁻¹ ^ 2 *
                    ((Nat.choose (m + s + 1 - (k + 1)) (s + 1) : K) *
                      (Nat.choose (s + (k + 1)) (s + 1) : K) * (w ^ (2 * k) * w ^ 2)) := by ring
          rw [mul_assoc ((2 : K) ^ (s + 1) * (Nat.factorial (s + 1) : K)) (w⁻¹ ^ (m - 1)),
            hQsum, pow_succ (2 : K) s, Nat.factorial_succ]
          push_cast
          have hsub :
              (2 : K) ^ s * 2 * (((s : K) + 1) * (Nat.factorial s : K)) *
                  w⁻¹ ^ (m + 1) * ∑ j ∈ Finset.range (m + 2), T j -
                (2 : K) ^ s * 2 * (((s : K) + 1) * (Nat.factorial s : K)) *
                  (w⁻¹ ^ (m + 1) * ∑ j ∈ Finset.range (m + 2), Q j) =
              (2 : K) ^ s * 2 * (Nat.factorial s : K) * w⁻¹ ^ (m + 1) *
                ∑ j ∈ Finset.range (m + 2), (((s : K) + 1) * (T j - Q j)) := by
            rw [← mul_assoc ((2 : K) ^ s * 2 * (((s : K) + 1) * (Nat.factorial s : K))),
              ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          apply eq_of_sub_eq_zero
          rw [← sub_sub, hsub, sub_eq_zero, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_range] at hj
          dsimp only [T, Q]
          have hstep : (((s : K) + 1) *
              ((Nat.choose (m + 2 + (s + 1) - 1 - j) (s + 1) : K) *
                (Nat.choose (s + 1 + j) (s + 1) : K) -
              (Nat.choose (m + s + 1 - j) (s + 1) : K) *
                (Nat.choose (s + j) (s + 1) : K))) =
              (((m + s + 1 : ℕ) : K) + 1) *
                ((Nat.choose (m + s + 1 - j) s : K) * (Nat.choose (s + j) s : K)) := by
            have hnat := congr_arg (Nat.cast (R := K)) (choose_step_identity (m + 1 - j) j s)
            have hid1 : (m + 1 - j) + s + 1 = m + 2 + (s + 1) - 1 - j := by omega
            have hid2 : (m + 1 - j) + s = m + s + 1 - j := by omega
            have hid3 : (m + 1 - j) + j + s + 1 = (m + s + 1) + 1 := by omega
            rw [hid1, hid2, hid3,
              show j + s + 1 = s + 1 + j by omega,
              show j + s = s + j by omega] at hnat
            push_cast at hnat
            push_cast
            linear_combination hnat
          rw [show m + 2 + s - 1 - j = m + s + 1 - j by omega]
          calc
            (2 : K) ^ s * 2 * (Nat.factorial s : K) * w⁻¹ ^ (m + 1) *
                (((s : K) + 1) *
                  ((Nat.choose (m + 2 + (s + 1) - 1 - j) (s + 1) : K) *
                      (Nat.choose (s + 1 + j) (s + 1) : K) * w ^ (2 * j) -
                    (Nat.choose (m + s + 1 - j) (s + 1) : K) *
                      (Nat.choose (s + j) (s + 1) : K) * w ^ (2 * j)))
                = (2 : K) ^ s * 2 * (Nat.factorial s : K) * w⁻¹ ^ (m + 1) * w ^ (2 * j) *
                    (((s : K) + 1) *
                      ((Nat.choose (m + 2 + (s + 1) - 1 - j) (s + 1) : K) *
                          (Nat.choose (s + 1 + j) (s + 1) : K) -
                        (Nat.choose (m + s + 1 - j) (s + 1) : K) *
                          (Nat.choose (s + j) (s + 1) : K))) := by ring
            _ = (2 : K) ^ s * 2 * (Nat.factorial s : K) * w⁻¹ ^ (m + 1) * w ^ (2 * j) *
                  ((((m + s + 1 : ℕ) : K) + 1) *
                    ((Nat.choose (m + s + 1 - j) s : K) * (Nat.choose (s + j) s : K))) := by
                  rw [hstep]
            _ = 2 * ((m : K) + (s : K) + 1 + 1) *
                  ((2 : K) ^ s * (Nat.factorial s : K) * w⁻¹ ^ (m + 1) *
                    ((Nat.choose (m + s + 1 - j) s : K) * (Nat.choose (s + j) s : K) *
                      w ^ (2 * j))) := by push_cast; ring

/-- Binomial convolution expansion of
$\frac{1}{2^s s!} U_{n+s-1}^{(s)}\!\left(\frac{1}{2}(w + w^{-1})\right)$
(`\eqref{eq14}`, with $z = w^2$):
$\frac{1}{2^s s!} U_{n+s-1}^{(s)}\!\left(\frac{1}{2}(w + w^{-1})\right) =
w^{-(n-1)} \sum_{j=0}^{n-1} \binom{n+s-1-j}{s} \binom{s+j}{s} w^{2j}$. -/
theorem chebyshevUDeriv_half_add_inv_eq_sum {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {w : K} (hw : w ≠ 0) :
    (1 / ((2 : K) ^ s * (Nat.factorial s : K))) *
        (derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval ((1 / 2 : K) * (w + w⁻¹)) =
      w⁻¹ ^ (n - 1) * ∑ j ∈ Finset.range n,
        (Nat.choose (n + s - 1 - j) s : K) * (Nat.choose (s + j) s : K) * w ^ (2 * j) := by
  have hne : (2 : K) ^ s * (Nat.factorial s : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero s (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
  rw [chebyshevUDeriv_half_add_inv_scaled s n hn hw, one_div,
    mul_assoc ((2 : K) ^ s * (Nat.factorial s : K)),
    inv_mul_cancel_left₀ hne]

/-! ### Chebyshev polynomial expansion `\eqref{eq16}` and rational form `\eqref{eq15}` -/

private lemma two_mul_one_sub_X_sq_mul_derivative_chebyshevU (R : Type*) [CommRing R] (m : ℤ) :
    2 * (1 - X ^ 2) * derivative (Polynomial.Chebyshev.U R m) =
      ((m : R[X]) + 2) * Polynomial.Chebyshev.U R (m - 1) -
        (m : R[X]) * Polynomial.Chebyshev.U R (m + 1) := by
  have h1 := Polynomial.Chebyshev.add_one_mul_T_eq_poly_in_U (R := R) m
  have h2 := Polynomial.Chebyshev.T_eq_X_mul_U_sub_U (R := R) (m - 1)
  have h3 := Polynomial.Chebyshev.U_add_one (R := R) m
  simp only [sub_add_cancel] at h2
  rw [show m - 1 + 2 = m + 1 by ring] at h2
  linear_combination 2 * h1 - 2 * ((m : R[X]) + 1) * h2 + (m : R[X]) * h3

private lemma diff_op_chebyshevU (R : Type*) [CommRing R] (m : ℤ) (s : ℕ) :
    2 * (1 - X ^ 2) * derivative (Polynomial.Chebyshev.U R m) +
        4 * (s : R[X]) * X * Polynomial.Chebyshev.U R m =
      ((m : R[X]) + 2 * (s : R[X]) + 2) * Polynomial.Chebyshev.U R (m - 1) -
        ((m : R[X]) - 2 * (s : R[X])) * Polynomial.Chebyshev.U R (m + 1) := by
  have h1 := two_mul_one_sub_X_sq_mul_derivative_chebyshevU R m
  have h2 := Polynomial.Chebyshev.U_add_one (R := R) m
  linear_combination h1 - 2 * (s : R[X]) * h2

private lemma chebyshevUDeriv_step (R : Type*) [CommRing R] (n s : ℕ) :
    (2 : R[X]) ^ (s + 1) * (1 - X ^ 2) ^ (s + 1) *
        derivative^[s + 1] (Polynomial.Chebyshev.U R (n + (s + 1) - 1)) =
      2 * (1 - X ^ 2) * derivative
        ((2 : R[X]) ^ s * (1 - X ^ 2) ^ s *
          derivative^[s] (Polynomial.Chebyshev.U R ((n + 1) + s - 1))) +
      4 * (s : R[X]) * X *
        ((2 : R[X]) ^ s * (1 - X ^ 2) ^ s *
          derivative^[s] (Polynomial.Chebyshev.U R ((n + 1) + s - 1))) := by
  have hidx : (n : ℤ) + ((s : ℤ) + 1) - 1 = (n : ℤ) + 1 + (s : ℤ) - 1 := by ring
  rw [hidx, Function.iterate_succ_apply' (derivative (R := R)) s]
  cases s with
  | zero =>
    simp
  | succ s =>
    have htwo : derivative ((2 : R[X]) ^ (s + 1)) = 0 := by
      rw [show (2 : R[X]) ^ (s + 1) = ((2 ^ (s + 1) : ℕ) : R[X]) by norm_cast, derivative_natCast]
    simp only [derivative_mul, htwo, zero_mul, zero_add, derivative_pow, derivative_sub,
      derivative_one, derivative_X, Nat.cast_ofNat, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      C_add, C_1, map_natCast, map_ofNat]
    rw [pow_succ (2 : R[X]) (s + 1), pow_succ (1 - X ^ 2) (s + 1), pow_succ (1 - X ^ 2) s]
    push_cast
    ring

private lemma choose_eq16_step {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ s + 1) :
    ((n + 4 * s + 4 - 2 * j : ℕ) : ℤ) *
        ((Nat.choose (n + s + 1 - j) n * Nat.choose (n + 2 * s + 1) (j - 1) : ℕ) : ℤ) +
      ((n : ℤ) - 2 * (j : ℤ)) *
        ((Nat.choose (n + s - j) n * Nat.choose (n + 2 * s + 1) j : ℕ) : ℤ) =
    ((s + 1 : ℕ) : ℤ) *
      ((Nat.choose (n + s - j) (n - 1) * Nat.choose (n + 2 * s + 2) j : ℕ) : ℤ) := by
  have hA1 : (n : ℤ) * (Nat.choose (n + s - j) n : ℤ) =
      ((s + 1 - j : ℕ) : ℤ) * (Nat.choose (n + s - j) (n - 1) : ℤ) := by
    exact_mod_cast by
      have h := succ_mul_choose_succ (n + s - j) (n - 1)
      rw [show (n - 1) + 1 = n by omega, show n + s - j - (n - 1) = s + 1 - j by omega] at h
      exact h
  have hA2 : (n : ℤ) * (Nat.choose (n + s + 1 - j) n : ℤ) =
      ((n + s + 1 - j : ℕ) : ℤ) * (Nat.choose (n + s - j) (n - 1) : ℤ) := by
    exact_mod_cast by
      have h := Nat.add_one_mul_choose_eq (n := n + s - j) (k := n - 1)
      rw [show (n - 1) + 1 = n by omega, show (n + s - j) + 1 = n + s + 1 - j by omega] at h
      linarith [h]
  have hB1 : (j : ℤ) * (Nat.choose (n + 2 * s + 1) j : ℤ) =
      ((n + 2 * s + 2 - j : ℕ) : ℤ) * (Nat.choose (n + 2 * s + 1) (j - 1) : ℤ) := by
    exact_mod_cast by
      have h := succ_mul_choose_succ (n + 2 * s + 1) (j - 1)
      rw [show (j - 1) + 1 = j by omega,
        show n + 2 * s + 1 - (j - 1) = n + 2 * s + 2 - j by omega] at h
      exact h
  have hB2 : (j : ℤ) * (Nat.choose (n + 2 * s + 2) j : ℤ) =
      ((n + 2 * s + 2 : ℕ) : ℤ) * (Nat.choose (n + 2 * s + 1) (j - 1) : ℤ) := by
    exact_mod_cast by
      have h := Nat.add_one_mul_choose_eq (n := n + 2 * s + 1) (k := j - 1)
      rw [show (j - 1) + 1 = j by omega, show n + 2 * s + 1 + 1 = n + 2 * s + 2 by omega] at h
      linarith [h]
  have hnj : (n : ℤ) * (j : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hnj
  have hs1 : ((s + 1 - j : ℕ) : ℤ) = (s : ℤ) + 1 - (j : ℤ) := by omega
  have hs2 : ((n + s + 1 - j : ℕ) : ℤ) = (n : ℤ) + (s : ℤ) + 1 - (j : ℤ) := by omega
  have hs3 : ((n + 2 * s + 2 - j : ℕ) : ℤ) = (n : ℤ) + 2 * (s : ℤ) + 2 - (j : ℤ) := by omega
  have hs4 : ((n + 4 * s + 4 - 2 * j : ℕ) : ℤ) = (n : ℤ) + 4 * (s : ℤ) + 4 - 2 * (j : ℤ) := by omega
  push_cast
  calc
    (n : ℤ) * (j : ℤ) *
        (((n + 4 * s + 4 - 2 * j : ℕ) : ℤ) *
            ((Nat.choose (n + s + 1 - j) n : ℤ) * (Nat.choose (n + 2 * s + 1) (j - 1) : ℤ)) +
          ((n : ℤ) - 2 * (j : ℤ)) *
            ((Nat.choose (n + s - j) n : ℤ) * (Nat.choose (n + 2 * s + 1) j : ℤ)))
        = (j : ℤ) * ((n + 4 * s + 4 - 2 * j : ℕ) : ℤ) *
            ((n : ℤ) * (Nat.choose (n + s + 1 - j) n : ℤ)) *
            (Nat.choose (n + 2 * s + 1) (j - 1) : ℤ) +
          ((n : ℤ) - 2 * (j : ℤ)) * ((n : ℤ) * (Nat.choose (n + s - j) n : ℤ)) *
            ((j : ℤ) * (Nat.choose (n + 2 * s + 1) j : ℤ)) := by ring
    _ = (j : ℤ) * ((n + 4 * s + 4 - 2 * j : ℕ) : ℤ) *
          (((n + s + 1 - j : ℕ) : ℤ) * (Nat.choose (n + s - j) (n - 1) : ℤ)) *
          (Nat.choose (n + 2 * s + 1) (j - 1) : ℤ) +
        ((n : ℤ) - 2 * (j : ℤ)) *
          (((s + 1 - j : ℕ) : ℤ) * (Nat.choose (n + s - j) (n - 1) : ℤ)) *
          (((n + 2 * s + 2 - j : ℕ) : ℤ) * (Nat.choose (n + 2 * s + 1) (j - 1) : ℤ)) := by
        rw [hA2, hA1, hB1]
    _ = (n : ℤ) * ((s : ℤ) + 1) * (Nat.choose (n + s - j) (n - 1) : ℤ) *
          (((n + 2 * s + 2 : ℕ) : ℤ) * (Nat.choose (n + 2 * s + 1) (j - 1) : ℤ)) := by
        rw [hs1, hs2, hs3, hs4]
        push_cast
        ring
    _ = (n : ℤ) * (j : ℤ) *
          (((s : ℤ) + 1) *
            ((Nat.choose (n + s - j) (n - 1) : ℤ) * (Nat.choose (n + 2 * s + 2) j : ℤ))) := by
        rw [← hB2]
        ring

/-- Polynomial identity for `\eqref{eq16}` over any commutative ring:
$2^s (1 - X^2)^s U_{n+s-1}^{(s)}(X) = (-1)^s s! \sum_{j=0}^s (-1)^j \binom{n+s-1-j}{n-1}
\binom{n+2s}{j} U_{n+2s-1-2j}(X)$. -/
theorem two_pow_mul_one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU
    (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (2 : R[X]) ^ s * (1 - X ^ 2) ^ s *
        derivative^[s] (Polynomial.Chebyshev.U R (n + s - 1)) =
      (-1 : R[X]) ^ s * (Nat.factorial s : R[X]) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : R[X]) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : R[X]) *
            (Nat.choose (n + 2 * s) j : R[X]) *
            Polynomial.Chebyshev.U R (n + 2 * s - 1 - 2 * j) := by
  induction s generalizing n with
  | zero =>
    simp
  | succ s ih =>
    have hidx_lhs : (n : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 = (n : ℤ) + ((s : ℤ) + 1) - 1 := by
      push_cast; ring
    have hidx_rhs : (n : ℤ) + 1 + (s : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) + (s : ℤ) - 1 := by
      push_cast; ring
    rw [hidx_lhs, chebyshevUDeriv_step R n s, hidx_rhs, ih (by omega : 1 ≤ n + 1)]
    push_cast
    have hcoeff : ∀ (c : R[X]) (p : R[X]),
        derivative c = 0 →
        2 * (1 - X ^ 2) * derivative (c * p) + 4 * (s : R[X]) * X * (c * p) =
          c * (2 * (1 - X ^ 2) * derivative p + 4 * (s : R[X]) * X * p) := by
      intro c p hc
      rw [derivative_mul, hc, zero_mul, zero_add]
      ring
    have hderiv_int : ∀ (z : ℤ), derivative (z : R[X]) = 0 := fun z => @derivative_intCast R _ z
    have hderiv_nat : ∀ (m : ℕ), derivative (m : R[X]) = 0 := fun m => @derivative_natCast R _ m
    have hpre0 : derivative ((-1 : R[X]) ^ s * (Nat.factorial s : R[X])) = 0 := by
      rw [show (-1 : R[X]) ^ s = (((-1 : ℤ) ^ s : ℤ) : R[X]) by push_cast; ring,
        derivative_mul, hderiv_int, hderiv_nat]
      ring
    rw [hcoeff _ _ hpre0, derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∑ x ∈ Finset.range (s + 1),
        (2 * (1 - X ^ 2) *
            derivative
              ((-1 : R[X]) ^ x * (Nat.choose (n + 1 + s - 1 - x) n : R[X]) *
                (Nat.choose (n + 1 + 2 * s) x : R[X]) *
                Polynomial.Chebyshev.U R ((n : ℤ) + 1 + 2 * (s : ℤ) - 1 - 2 * (x : ℤ))) +
          4 * (s : R[X]) * X *
            ((-1 : R[X]) ^ x * (Nat.choose (n + 1 + s - 1 - x) n : R[X]) *
              (Nat.choose (n + 1 + 2 * s) x : R[X]) *
              Polynomial.Chebyshev.U R ((n : ℤ) + 1 + 2 * (s : ℤ) - 1 - 2 * (x : ℤ)))) =
        ∑ x ∈ Finset.range (s + 1),
          (-1 : R[X]) ^ x * (Nat.choose (n + s - x) n : R[X]) *
            (Nat.choose (n + 2 * s + 1) x : R[X]) *
            (((n + 4 * s + 2 - 2 * x : ℕ) : R[X]) *
                Polynomial.Chebyshev.U R (n + 2 * s - 1 - 2 * x) -
              ((n : R[X]) - 2 * (x : R[X])) *
                Polynomial.Chebyshev.U R (n + 2 * s + 1 - 2 * x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_range] at hx
      have hc0 : derivative
          ((-1 : R[X]) ^ x * (Nat.choose (n + 1 + s - 1 - x) n : R[X]) *
            (Nat.choose (n + 1 + 2 * s) x : R[X])) = 0 := by
        rw [show (-1 : R[X]) ^ x = (((-1 : ℤ) ^ x : ℤ) : R[X]) by push_cast; ring,
          derivative_mul, derivative_mul, hderiv_int, hderiv_nat, hderiv_nat]
        ring
      rw [hcoeff _ _ hc0]
      have hidx : (n : ℤ) + 1 + 2 * (s : ℤ) - 1 - 2 * (x : ℤ) =
          ((n + 2 * s - 2 * x : ℕ) : ℤ) := by omega
      rw [hidx, diff_op_chebyshevU R ((n + 2 * s - 2 * x : ℕ) : ℤ) s]
      have hid1 : ((n + 2 * s - 2 * x : ℕ) : ℤ) - 1 = (n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (x : ℤ) := by
        omega
      have hid2 : ((n + 2 * s - 2 * x : ℕ) : ℤ) + 1 =
          (n : ℤ) + 2 * (s : ℤ) + 1 - 2 * (x : ℤ) := by omega
      have hid3 : (((n + 2 * s - 2 * x : ℕ) : R[X]) + 2 * (s : R[X]) + 2) =
          ((n + 4 * s + 2 - 2 * x : ℕ) : R[X]) := by
        have hnat : ((n + 2 * s - 2 * x) + 2 * s + 2 : ℕ) = n + 4 * s + 2 - 2 * x := by omega
        have hcast := congr_arg (Nat.cast (R := R[X])) hnat
        push_cast at hcast
        exact hcast
      have hid4 : (((n + 2 * s - 2 * x : ℕ) : R[X]) - 2 * (s : R[X])) =
          ((n : R[X]) - 2 * (x : R[X])) := by
        have hint : ((n + 2 * s - 2 * x : ℕ) : ℤ) - 2 * (s : ℤ) = (n : ℤ) - 2 * (x : ℤ) := by
          omega
        have hcast := congr_arg (Int.cast (R := R[X])) hint
        push_cast at hcast
        exact hcast
      rw [Int.cast_natCast, hid1, hid2, hid3, hid4,
        show n + 1 + s - 1 - x = n + s - x by omega,
        show n + 1 + 2 * s = n + 2 * s + 1 by omega]
    rw [hterm]
    let A : ℕ → R[X] := fun x =>
      (-1 : R[X]) ^ x * (Nat.choose (n + s - x) n : R[X]) *
        (Nat.choose (n + 2 * s + 1) x : R[X]) *
        ((n + 4 * s + 2 - 2 * x : ℕ) : R[X]) *
        Polynomial.Chebyshev.U R (n + 2 * s - 1 - 2 * x)
    let B : ℕ → R[X] := fun x =>
      (-1 : R[X]) ^ x * (Nat.choose (n + s - x) n : R[X]) *
        (Nat.choose (n + 2 * s + 1) x : R[X]) *
        ((n : R[X]) - 2 * (x : R[X])) *
        Polynomial.Chebyshev.U R (n + 2 * s + 1 - 2 * x)
    have hsplit : ∑ x ∈ Finset.range (s + 1),
        (-1 : R[X]) ^ x * (Nat.choose (n + s - x) n : R[X]) *
          (Nat.choose (n + 2 * s + 1) x : R[X]) *
          (((n + 4 * s + 2 - 2 * x : ℕ) : R[X]) *
              Polynomial.Chebyshev.U R (n + 2 * s - 1 - 2 * x) -
            ((n : R[X]) - 2 * (x : R[X])) *
              Polynomial.Chebyshev.U R (n + 2 * s + 1 - 2 * x)) =
        ∑ x ∈ Finset.range (s + 1), A x - ∑ x ∈ Finset.range (s + 1), B x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [A, B]; ring
    rw [hsplit]
    let Cterm : ℕ → R[X] := fun j =>
      (-1 : R[X]) ^ j * (Nat.choose (n + (s + 1) - 1 - j) (n - 1) : R[X]) *
        (Nat.choose (n + 2 * (s + 1)) j : R[X]) *
        Polynomial.Chebyshev.U R (n + 2 * (s + 1) - 1 - 2 * j)
    change (-1 : R[X]) ^ s * (Nat.factorial s : R[X]) *
        (∑ x ∈ Finset.range (s + 1), A x - ∑ x ∈ Finset.range (s + 1), B x) =
      (-1 : R[X]) ^ (s + 1) * (Nat.factorial (s + 1) : R[X]) *
        ∑ j ∈ Finset.range (s + 1 + 1), Cterm j
    rw [Finset.sum_range_succ Cterm (s + 1), Finset.sum_range_succ' Cterm s,
      Finset.sum_range_succ A s, Finset.sum_range_succ' B s]
    have hB0 : B 0 = ((s + 1 : ℕ) : R[X]) * Cterm 0 := by
      dsimp only [B, Cterm]
      simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
        Nat.cast_zero, mul_zero, sub_zero]
      have hcho : (Nat.choose (n + s) n : R[X]) * (n : R[X]) =
          ((s + 1 : ℕ) : R[X]) * (Nat.choose (n + s) (n - 1) : R[X]) := by
        have hnat : Nat.choose (n + s) n * n = (s + 1) * Nat.choose (n + s) (n - 1) := by
          have h1 := Nat.add_one_mul_choose_eq (n := n + s) (k := n - 1)
          have h2 := Nat.choose_succ_succ (n + s) (n - 1)
          simp only [Nat.succ_eq_add_one] at h2
          rw [show (n - 1) + 1 = n by omega] at h1 h2
          rw [h2] at h1
          linarith [h1]
        have hcast := congr_arg (Nat.cast (R := R[X])) hnat
        simp only [Nat.cast_mul] at hcast
        exact hcast
      rw [show (n : ℤ) + 2 * ((s : ℤ) + 1) - 1 = (n : ℤ) + 2 * (s : ℤ) + 1 by ring,
        show n + (s + 1) - 1 = n + s by omega]
      calc
        (Nat.choose (n + s) n : R[X]) * (n : R[X]) *
            Polynomial.Chebyshev.U R (n + 2 * s + 1)
            = (((s + 1 : ℕ) : R[X]) * (Nat.choose (n + s) (n - 1) : R[X])) *
                Polynomial.Chebyshev.U R (n + 2 * s + 1) := by rw [hcho]
        _ = ((s + 1 : ℕ) : R[X]) *
              ((Nat.choose (n + s) (n - 1) : R[X]) *
                Polynomial.Chebyshev.U R (n + 2 * s + 1)) := by ring
    have hAs : A s = -(((s + 1 : ℕ) : R[X]) * Cterm (s + 1)) := by
      dsimp only [A, Cterm]
      rw [show n + s - s = n by omega, Nat.choose_self, Nat.cast_one, mul_one,
        show n + 4 * s + 2 - 2 * s = n + 2 * s + 2 by omega,
        show (n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (s : ℤ) = ((n - 1 : ℕ) : ℤ) by omega,
        show n + (s + 1) - 1 - (s + 1) = n - 1 by omega, Nat.choose_self, Nat.cast_one, mul_one,
        show n + 2 * (s + 1) = n + 2 * s + 2 by omega,
        show (n : ℤ) + 2 * ((s : ℤ) + 1) - 1 - 2 * ((s + 1 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) by omega,
        pow_succ (-1 : R[X]) s]
      have hcho : (Nat.choose (n + 2 * s + 1) s : R[X]) * ((n + 2 * s + 2 : ℕ) : R[X]) =
          ((s + 1 : ℕ) : R[X]) * (Nat.choose (n + 2 * s + 2) (s + 1) : R[X]) := by
        have hnat : Nat.choose (n + 2 * s + 1) s * (n + 2 * s + 2) =
            (s + 1) * Nat.choose (n + 2 * s + 2) (s + 1) := by
          have h1 := Nat.add_one_mul_choose_eq (n := n + 2 * s + 1) (k := s)
          rw [show n + 2 * s + 1 + 1 = n + 2 * s + 2 by omega] at h1
          linarith [h1]
        have hcast := congr_arg (Nat.cast (R := R[X])) hnat
        simp only [Nat.cast_mul] at hcast
        exact hcast
      calc
        (-1 : R[X]) ^ s * (Nat.choose (n + 2 * s + 1) s : R[X]) *
            ((n + 2 * s + 2 : ℕ) : R[X]) * Polynomial.Chebyshev.U R ((n - 1 : ℕ) : ℤ)
            = (-1 : R[X]) ^ s *
                ((Nat.choose (n + 2 * s + 1) s : R[X]) * ((n + 2 * s + 2 : ℕ) : R[X])) *
                Polynomial.Chebyshev.U R ((n - 1 : ℕ) : ℤ) := by ring
        _ = (-1 : R[X]) ^ s *
              (((s + 1 : ℕ) : R[X]) * (Nat.choose (n + 2 * s + 2) (s + 1) : R[X])) *
              Polynomial.Chebyshev.U R ((n - 1 : ℕ) : ℤ) := by rw [hcho]
        _ = -(((s + 1 : ℕ) : R[X]) *
              ((-1 : R[X]) ^ s * -1 * (Nat.choose (n + 2 * s + 2) (s + 1) : R[X]) *
                Polynomial.Chebyshev.U R ((n - 1 : ℕ) : ℤ))) := by ring
    have hmid : ∑ k ∈ Finset.range s, A k - ∑ k ∈ Finset.range s, B (k + 1) =
        -(((s + 1 : ℕ) : R[X]) * ∑ k ∈ Finset.range s, Cterm (k + 1)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      dsimp only [A, B, Cterm]
      have hidxU1 : (n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (k : ℤ) =
          (n : ℤ) + 2 * ((s : ℤ) + 1) - 1 - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hidxU2 : (n : ℤ) + 2 * (s : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ) =
          (n : ℤ) + 2 * ((s : ℤ) + 1) - 1 - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hidxC1 : n + (s + 1) - 1 - (k + 1) = n + s - (k + 1) := by omega
      have hidxC2 : n + 2 * (s + 1) = n + 2 * s + 2 := by omega
      rw [hidxU1, hidxU2, hidxC1, hidxC2, pow_succ (-1 : R[X]) k]
      have hstep : ((n + 4 * s + 2 - 2 * k : ℕ) : R[X]) *
            ((Nat.choose (n + s - k) n : R[X]) * (Nat.choose (n + 2 * s + 1) k : R[X])) +
          ((n : R[X]) - 2 * ((k : R[X]) + 1)) *
            ((Nat.choose (n + s - (k + 1)) n : R[X]) *
              (Nat.choose (n + 2 * s + 1) (k + 1) : R[X])) =
          ((s : R[X]) + 1) *
            ((Nat.choose (n + s - (k + 1)) (n - 1) : R[X]) *
              (Nat.choose (n + 2 * s + 2) (k + 1) : R[X])) := by
        have hnat := congr_arg (Int.cast (R := R[X]))
          (choose_eq16_step hn s (j := k + 1) (by omega) (by omega))
        rw [show n + 4 * s + 4 - 2 * (k + 1) = n + 4 * s + 2 - 2 * k by omega,
          show n + s + 1 - (k + 1) = n + s - k by omega,
          show k + 1 - 1 = k by omega] at hnat
        push_cast at hnat
        exact hnat
      push_cast
      calc
        (-1 : R[X]) ^ k * (Nat.choose (n + s - k) n : R[X]) *
            (Nat.choose (n + 2 * s + 1) k : R[X]) *
            ((n + 4 * s + 2 - 2 * k : ℕ) : R[X]) *
            Polynomial.Chebyshev.U R ((n : ℤ) + 2 * ((s : ℤ) + 1) - 1 - 2 * ((k : ℤ) + 1)) -
          (-1 : R[X]) ^ k * -1 * (Nat.choose (n + s - (k + 1)) n : R[X]) *
            (Nat.choose (n + 2 * s + 1) (k + 1) : R[X]) *
            ((n : R[X]) - 2 * ((k : R[X]) + 1)) *
            Polynomial.Chebyshev.U R ((n : ℤ) + 2 * ((s : ℤ) + 1) - 1 - 2 * ((k : ℤ) + 1))
            = (-1 : R[X]) ^ k *
                (((n + 4 * s + 2 - 2 * k : ℕ) : R[X]) *
                    ((Nat.choose (n + s - k) n : R[X]) *
                      (Nat.choose (n + 2 * s + 1) k : R[X])) +
                  ((n : R[X]) - 2 * ((k : R[X]) + 1)) *
                    ((Nat.choose (n + s - (k + 1)) n : R[X]) *
                      (Nat.choose (n + 2 * s + 1) (k + 1) : R[X]))) *
                Polynomial.Chebyshev.U R
                  ((n : ℤ) + 2 * ((s : ℤ) + 1) - 1 - 2 * ((k : ℤ) + 1)) := by ring
        _ = (-1 : R[X]) ^ k *
              (((s : R[X]) + 1) *
                ((Nat.choose (n + s - (k + 1)) (n - 1) : R[X]) *
                  (Nat.choose (n + 2 * s + 2) (k + 1) : R[X]))) *
              Polynomial.Chebyshev.U R
                ((n : ℤ) + 2 * ((s : ℤ) + 1) - 1 - 2 * ((k : ℤ) + 1)) := by rw [hstep]
        _ = -((((s : R[X]) + 1)) *
              ((-1 : R[X]) ^ k * -1 * (Nat.choose (n + s - (k + 1)) (n - 1) : R[X]) *
                (Nat.choose (n + 2 * s + 2) (k + 1) : R[X]) *
                Polynomial.Chebyshev.U R
                  ((n : ℤ) + 2 * ((s : ℤ) + 1) - 1 - 2 * ((k : ℤ) + 1)))) := by ring
    rw [hB0, hAs, pow_succ (-1 : R[X]) s, Nat.factorial_succ]
    have hrearr : ∑ x ∈ Finset.range s, A x + -(((s + 1 : ℕ) : R[X]) * Cterm (s + 1)) -
        (∑ k ∈ Finset.range s, B (k + 1) + ((s + 1 : ℕ) : R[X]) * Cterm 0) =
      (∑ k ∈ Finset.range s, A k - ∑ k ∈ Finset.range s, B (k + 1)) -
        ((s + 1 : ℕ) : R[X]) * (Cterm 0 + Cterm (s + 1)) := by ring
    rw [hrearr, hmid]
    push_cast
    ring

/-- Chebyshev polynomial expansion of higher-order derivatives (`\eqref{eq16}`):
$\frac{2^s}{s!}(1 - z^2)^s U_{n+s-1}^{(s)}(z) = (-1)^s \sum_{j=0}^s (-1)^j
\binom{n+s-1-j}{n-1}\binom{n+2s}{j} U_{n+2s-1-2j}(z)$. -/
theorem chebyshevUDeriv_eq_sum_chebyshevU {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (z : K) :
    ((2 : K) ^ s / (Nat.factorial s : K)) * (1 - z ^ 2) ^ s *
        (derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval z =
      (-1 : K) ^ s * ∑ j ∈ Finset.range (s + 1),
        (-1 : K) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K) *
          (Nat.choose (n + 2 * s) j : K) *
          (Polynomial.Chebyshev.U K (n + 2 * s - 1 - 2 * j)).eval z := by
  have hpoly := congr_arg (fun p : K[X] => p.eval z)
    (two_pow_mul_one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU K hn s)
  simp only [eval_mul, eval_pow, eval_ofNat, eval_sub, eval_one, eval_X, eval_neg,
    eval_natCast, eval_finset_sum] at hpoly
  have hs : (Nat.factorial s : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hs]
  linear_combination hpoly

/-- Closed-form evaluation of $U_m\!\left(\frac{1}{2}(w + w^{-1})\right)$ for $w \neq 0$,
$w^2 \neq 1$:
$U_m\!\left(\frac{1}{2}(w + w^{-1})\right) = \frac{w^{-m}(1 - w^{2(m+1)})}{1 - w^2}$. -/
theorem chebyshevU_half_add_inv {K : Type*} [Field K] [CharZero K] (m : ℕ) {w : K}
    (hw : w ≠ 0) (hw2 : w ^ 2 ≠ 1) :
    (Polynomial.Chebyshev.U K m).eval ((1 / 2 : K) * (w + w⁻¹)) =
      w⁻¹ ^ m * (1 - w ^ (2 * (m + 1))) / (1 - w ^ 2) := by
  have h1w2 : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw2.symm
  have hbase := chebyshevUDeriv_half_add_inv_scaled 0 (m + 1) (by omega) hw
  have hidx : ((m + 1 : ℕ) : ℤ) + (0 : ℕ) - 1 = (m : ℤ) := by push_cast; ring
  simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.add_sub_cancel, pow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, Nat.choose_zero_right] at hbase
  rw [hidx] at hbase
  rw [eq_div_iff h1w2, hbase]
  have hgeom : (∑ j ∈ Finset.range (m + 1), w ^ (2 * j)) * (1 - w ^ 2) = 1 - w ^ (2 * (m + 1)) := by
    have h := geom_sum_mul (w ^ 2) (m + 1)
    simp only [← pow_mul] at h
    linear_combination -h
  calc
    (w⁻¹ ^ m * ∑ j ∈ Finset.range (m + 1), w ^ (2 * j)) * (1 - w ^ 2)
        = w⁻¹ ^ m * ((∑ j ∈ Finset.range (m + 1), w ^ (2 * j)) * (1 - w ^ 2)) := by ring
    _ = w⁻¹ ^ m * (1 - w ^ (2 * (m + 1))) := by rw [hgeom]

/-- Alternating rational-form expansion (`\eqref{eq15}`, with $z = w^2$):
$\frac{1}{2^s s!} U_{n+s-1}^{(s)}\!\left(\frac{1}{2}(w + w^{-1})\right) =
w^{-(n-1)} (1 - w^2)^{-(2s+1)} \sum_{j=0}^s (-1)^j \binom{n+2s}{j} \binom{n+s-1-j}{n-1}
(w^{2j} - w^{2(n+2s-j)})$. -/
theorem chebyshevUDeriv_half_add_inv_eq_alt_sum {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {w : K} (hw : w ≠ 0) (hw2 : w ^ 2 ≠ 1) :
    (1 / ((2 : K) ^ s * (Nat.factorial s : K))) *
        (derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval ((1 / 2 : K) * (w + w⁻¹)) =
      w⁻¹ ^ (n - 1) * ((1 - w ^ 2) ^ (2 * s + 1))⁻¹ *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
            (Nat.choose (n + s - 1 - j) (n - 1) : K) *
            (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j))) := by
  have h16 := chebyshevUDeriv_eq_sum_chebyshevU hn s ((1 / 2 : K) * (w + w⁻¹))
  have h1w2 : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw2.symm
  have hzsq : 1 - ((1 / 2 : K) * (w + w⁻¹)) ^ 2 = -(w⁻¹ ^ 2 * (1 - w ^ 2) ^ 2 / 4) := by
    have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
    have hww2 : w ^ 2 * w⁻¹ ^ 2 = 1 := by
      calc
        w ^ 2 * w⁻¹ ^ 2 = (w * w⁻¹) ^ 2 := by ring
        _ = 1 := by rw [hww, one_pow]
    have hw4 : w ^ 4 * w⁻¹ ^ 2 = w ^ 2 := by
      calc
        w ^ 4 * w⁻¹ ^ 2 = w ^ 2 * (w ^ 2 * w⁻¹ ^ 2) := by ring
        _ = w ^ 2 := by rw [hww2, mul_one]
    calc
      1 - ((1 / 2 : K) * (w + w⁻¹)) ^ 2
          = 1 - (w ^ 2 + 2 * (w * w⁻¹) + w⁻¹ ^ 2) / 4 := by ring
      _ = (2 * (w ^ 2 * w⁻¹ ^ 2) - w ^ 4 * w⁻¹ ^ 2 - w⁻¹ ^ 2) / 4 := by rw [hww, hww2, hw4]; ring
      _ = -(w⁻¹ ^ 2 * (1 - w ^ 2) ^ 2 / 4) := by ring
  have hlhs : ((2 : K) ^ s / (Nat.factorial s : K)) * (1 - ((1 / 2 : K) * (w + w⁻¹)) ^ 2) ^ s =
      (-1 : K) ^ s * w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) *
        (1 / ((2 : K) ^ s * (Nat.factorial s : K))) := by
    rw [hzsq, neg_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h4 : (4 : K) ^ s = (2 : K) ^ s * (2 : K) ^ s := by
      rw [show (4 : K) = 2 ^ 2 by norm_num, ← pow_mul, two_mul, pow_add]
    have h2 : (2 : K) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
    rw [h4, one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    calc
      (2 : K) ^ s * (Nat.factorial s : K)⁻¹ *
          ((-1 : K) ^ s * (w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) * (((2 : K) ^ s)⁻¹ *
            ((2 : K) ^ s)⁻¹)))
          = ((2 : K) ^ s * ((2 : K) ^ s)⁻¹) *
              ((-1 : K) ^ s * w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) *
                (((2 : K) ^ s)⁻¹ * (Nat.factorial s : K)⁻¹)) := by ring
      _ = (-1 : K) ^ s * w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) *
            (((2 : K) ^ s)⁻¹ * (Nat.factorial s : K)⁻¹) := by
          rw [mul_inv_cancel₀ h2, one_mul]
  rw [hlhs] at h16
  have hrhs : ∑ j ∈ Finset.range (s + 1),
      (-1 : K) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K) *
        (Nat.choose (n + 2 * s) j : K) *
        (Polynomial.Chebyshev.U K (n + 2 * s - 1 - 2 * j)).eval ((1 / 2 : K) * (w + w⁻¹)) =
      w⁻¹ ^ (n - 1) * w⁻¹ ^ (2 * s) * (1 - w ^ 2)⁻¹ *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
            (Nat.choose (n + s - 1 - j) (n - 1) : K) *
            (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hidxU : ((n + 2 * s - 1 - 2 * j : ℕ) : ℤ) =
        (n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (j : ℤ) := by omega
    rw [← hidxU, chebyshevU_half_add_inv (n + 2 * s - 1 - 2 * j) hw hw2]
    have hidx1 : (n + 2 * s - 1 - 2 * j) + 1 = n + 2 * s - 2 * j := by omega
    have hidx2 : n + 2 * s - 1 - 2 * j = (n - 1) + (2 * s - 2 * j) := by omega
    rw [hidx1, hidx2, pow_add (w⁻¹) (n - 1) (2 * s - 2 * j)]
    have hwpow : w⁻¹ ^ (2 * s - 2 * j) * (1 - w ^ (2 * (n + 2 * s - 2 * j))) =
        w⁻¹ ^ (2 * s) * (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j))) := by
      have hexp1 : w⁻¹ ^ (2 * s - 2 * j) * w⁻¹ ^ (2 * j) = w⁻¹ ^ (2 * s) := by
        rw [← pow_add]; congr 1; omega
      have hexp2 : w ^ (2 * (n + 2 * s - 2 * j)) * w ^ (2 * j) = w ^ (2 * (n + 2 * s - j)) := by
        rw [← pow_add]; congr 1; omega
      have hww : w⁻¹ ^ (2 * j) * w ^ (2 * j) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hw, one_pow]
      calc
        w⁻¹ ^ (2 * s - 2 * j) * (1 - w ^ (2 * (n + 2 * s - 2 * j)))
            = w⁻¹ ^ (2 * s - 2 * j) * (w⁻¹ ^ (2 * j) * w ^ (2 * j)) *
                (1 - w ^ (2 * (n + 2 * s - 2 * j))) := by rw [hww, mul_one]
        _ = (w⁻¹ ^ (2 * s - 2 * j) * w⁻¹ ^ (2 * j)) *
              (w ^ (2 * j) - w ^ (2 * (n + 2 * s - 2 * j)) * w ^ (2 * j)) := by ring
        _ = w⁻¹ ^ (2 * s) * (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j))) := by rw [hexp1, hexp2]
    rw [div_eq_mul_inv]
    calc
      (-1 : K) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K) *
          (Nat.choose (n + 2 * s) j : K) *
          (w⁻¹ ^ (n - 1) * w⁻¹ ^ (2 * s - 2 * j) *
            (1 - w ^ (2 * (n + 2 * s - 2 * j))) * (1 - w ^ 2)⁻¹)
          = (-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
              (Nat.choose (n + s - 1 - j) (n - 1) : K) *
              w⁻¹ ^ (n - 1) * (1 - w ^ 2)⁻¹ *
              (w⁻¹ ^ (2 * s - 2 * j) * (1 - w ^ (2 * (n + 2 * s - 2 * j)))) := by ring
      _ = w⁻¹ ^ (n - 1) * w⁻¹ ^ (2 * s) * (1 - w ^ 2)⁻¹ *
            ((-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
              (Nat.choose (n + s - 1 - j) (n - 1) : K) *
              (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j)))) := by rw [hwpow]; ring
  rw [hrhs] at h16
  have hpre : (-1 : K) ^ s * w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (inv_ne_zero hw)))
      (pow_ne_zero _ h1w2)
  apply mul_left_cancel₀ hpre
  calc
    (-1 : K) ^ s * w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) *
        ((1 / ((2 : K) ^ s * (Nat.factorial s : K))) *
          (derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval ((1 / 2 : K) * (w + w⁻¹)))
        = (-1 : K) ^ s * w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) *
            (1 / ((2 : K) ^ s * (Nat.factorial s : K))) *
            (derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval
              ((1 / 2 : K) * (w + w⁻¹)) := by
          ring
    _ = (-1 : K) ^ s *
          (w⁻¹ ^ (n - 1) * w⁻¹ ^ (2 * s) * (1 - w ^ 2)⁻¹ *
            ∑ j ∈ Finset.range (s + 1),
              (-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
                (Nat.choose (n + s - 1 - j) (n - 1) : K) *
                (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j)))) := h16
    _ = (-1 : K) ^ s * w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) *
          (w⁻¹ ^ (n - 1) * ((1 - w ^ 2) ^ (2 * s + 1))⁻¹ *
            ∑ j ∈ Finset.range (s + 1),
              (-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
                (Nat.choose (n + s - 1 - j) (n - 1) : K) *
                (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j)))) := by
          rw [pow_succ (1 - w ^ 2) (2 * s), mul_inv]
          have hcancel : (1 - w ^ 2) ^ (2 * s) * ((1 - w ^ 2) ^ (2 * s))⁻¹ = 1 :=
            mul_inv_cancel₀ (pow_ne_zero _ h1w2)
          calc
            (-1 : K) ^ s *
                (w⁻¹ ^ (n - 1) * w⁻¹ ^ (2 * s) * (1 - w ^ 2)⁻¹ *
                  ∑ j ∈ Finset.range (s + 1),
                    (-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
                      (Nat.choose (n + s - 1 - j) (n - 1) : K) *
                      (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j))))
                = ((1 - w ^ 2) ^ (2 * s) * ((1 - w ^ 2) ^ (2 * s))⁻¹) *
                    ((-1 : K) ^ s * w⁻¹ ^ (2 * s) *
                      (w⁻¹ ^ (n - 1) * (1 - w ^ 2)⁻¹ *
                        ∑ j ∈ Finset.range (s + 1),
                          (-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
                            (Nat.choose (n + s - 1 - j) (n - 1) : K) *
                            (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j))))) := by
                  rw [hcancel]
                  ring
            _ = (-1 : K) ^ s * w⁻¹ ^ (2 * s) * (1 - w ^ 2) ^ (2 * s) *
                  (w⁻¹ ^ (n - 1) * (((1 - w ^ 2) ^ (2 * s))⁻¹ * (1 - w ^ 2)⁻¹) *
                    ∑ j ∈ Finset.range (s + 1),
                      (-1 : K) ^ j * (Nat.choose (n + 2 * s) j : K) *
                        (Nat.choose (n + s - 1 - j) (n - 1) : K) *
                        (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j)))) := by ring

end Papers.arxiv_2603_08636
