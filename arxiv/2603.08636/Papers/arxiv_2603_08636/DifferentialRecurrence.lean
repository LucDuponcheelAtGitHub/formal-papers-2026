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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2603_08636.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_08636.ChebyshevDerivatives
import Papers.arxiv_2603_08636.GeneratingFunctions

/-!
# Differential Recurrence for Convolved Fibonacci Numbers and Section 6 Identities

This module formalizes the differentiated Chebyshev derivative expansion, the recurrence
`\eqref{eq19}` for $s$-fold convolved Fibonacci numbers $F_n^{(s)}$ together with its $s = 2$
specialization, the low-degree Chebyshev derivative evaluations for $U_{2+s}^{(s)}(z)$ and
$U_{3+s}^{(s)}(z)$, and the convolution and binomial-Fibonacci sum identities of Section 6 of
`arXiv:2603.08636v2`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_08636.diff_chebyshevUDeriv_eq_sum_chebyshevU`: derivative with respect
  to $z$ of `\eqref{eq16}` (`Sequences__1_.tex:340-343`).
- `Papers.arxiv_2603_08636.four_mul_s_mul_convolvedFib_add`: intermediate relation at
  $z = i / 2$ (`Sequences__1_.tex:347`).
- `Papers.arxiv_2603_08636.coe_convolvedFib_recurrence_in_s`: recurrence `\eqref{eq19}` in $s$
  for $F_n^{(s)}$ (`Sequences__1_.tex:351-352`).
- `Papers.arxiv_2603_08636.coe_convolvedFib_two_eq_sum_one`: $s = 2$ specialization of
  `\eqref{eq19}` (`Sequences__1_.tex:356`).
- `Papers.arxiv_2603_08636.chebyshevUDeriv_two_add_eval` and
  `Papers.arxiv_2603_08636.chebyshevUDeriv_three_add_eval`: closed-form evaluations of
  $\frac{1}{2^s s!} U_{2+s}^{(s)}(z)$ and $\frac{1}{2^s s!} U_{3+s}^{(s)}(z)$
  (`Sequences__1_.tex:554, 557`).
- `Papers.arxiv_2603_08636.sum_fib_mul_fib_eq`,
  `Papers.arxiv_2603_08636.sum_fib_mul_linear_fib_eq`,
  `Papers.arxiv_2603_08636.sum_weighted_fib_mul_lucas_eq`,
  `Papers.arxiv_2603_08636.sum_mul_choose_sub_eq`,
  `Papers.arxiv_2603_08636.sum_fibSection_mul_fibSection_eq`,
  `Papers.arxiv_2603_08636.sum_fibSection_mul_linear_fibSection_eq`, and
  `Papers.arxiv_2603_08636.sum_weighted_fibSection_sum_eq`: Section 6 convolution and
  binomial-Fibonacci identities (`Sequences__1_.tex:498-509, 513, 536-549`).

## Source correspondence

Formalizes Section 4 lines 340–356 (`\eqref{eq19}`) and Section 6 lines 498–557 of
`arXiv:2603.08636v2` (`Sequences__1_.tex`).
-/

public section

namespace Papers.arxiv_2603_08636

open Polynomial
open scoped goldenRatio

/-! ### Low-degree Chebyshev derivative evaluations (`Sequences__1_.tex:554, 557`) -/

private lemma two_mul_choose_add_two (s : ℕ) :
    2 * Nat.choose (s + 2) s = (s + 1) * (s + 2) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s + 1 + 2 = (s + 2) + 1 by omega, Nat.choose_succ_succ, mul_add]
    have h1 : Nat.choose (s + 2) (s + 1) = s + 2 := Nat.choose_succ_self_right (s + 1)
    nlinarith

private lemma six_mul_choose_add_three (s : ℕ) :
    6 * Nat.choose (s + 3) s = (s + 1) * (s + 2) * (s + 3) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s + 1 + 3 = (s + 3) + 1 by omega, Nat.choose_succ_succ, mul_add]
    have h1 : 2 * Nat.choose (s + 3) (s + 1) = (s + 2) * (s + 3) := by
      simpa [Nat.add_assoc] using two_mul_choose_add_two (s + 1)
    nlinarith

/-- Evaluation of the $s$-th derivative of $U_{2+s}$ (`Sequences__1_.tex:554`):
$\frac{1}{2^s s!} U_{2+s}^{(s)}(z) = 2(s + 1)(s + 2)z^2 - (s + 1)$. -/
theorem chebyshevUDeriv_two_add_eval {K : Type*} [Field K] [CharZero K] (s : ℕ) (z : K) :
    (1 / ((2 : K) ^ s * (Nat.factorial s : K))) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (2 + s))).eval z =
      2 * (s + 1 : K) * (s + 2 : K) * z ^ 2 - (s + 1 : K) := by
  have heval := iterate_derivative_chebyshevU_eval_eq_sum K (2 + s) s z
  have hsub : (2 + s - s) / 2 + 1 = 2 := by omega
  rw [hsub, Finset.sum_range_succ, Finset.sum_range_one] at heval
  have h1_1 : 2 + s - 1 = s + 1 := by omega
  have h1_2 : 2 + s - 2 * 1 = s := by omega
  rw [h1_1, h1_2] at heval
  simp only [Nat.sub_self, mul_zero, Nat.sub_zero, show 2 + s = s + 2 by omega] at heval
  have hc0 : (Nat.choose (s + 2) s : K) = ((s + 1 : K) * (s + 2 : K)) / 2 := by
    have hnat : ((2 * Nat.choose (s + 2) s : ℕ) : K) = (((s + 1) * (s + 2) : ℕ) : K) := by
      exact_mod_cast two_mul_choose_add_two s
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hnat
    calc
      (Nat.choose (s + 2) s : K) = (2 * (Nat.choose (s + 2) s : K)) / 2 := by ring
      _ = ((s + 1 : K) * (s + 2 : K)) / 2 := by rw [hnat]
  have hc1 : (Nat.choose (s + 1) 1 : K) = (s + 1 : K) := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  rw [Nat.cast_add, Nat.cast_ofNat] at heval
  have hu : Polynomial.Chebyshev.U K (2 + (s : ℤ)) = Polynomial.Chebyshev.U K ((s : ℤ) + 2) := by
    ring_nf
  rw [hu, heval]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, pow_one,
    Nat.choose_self, show s + 2 - s = 2 by omega, hc0, hc1]
  have hpow : (2 : K) ^ (s + 2) = 4 * (2 : K) ^ s := by
    rw [pow_add]
    ring
  have hfac : (Nat.factorial s : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hden : (2 : K) ^ s * (Nat.factorial s : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero s two_ne_zero) hfac
  rw [hpow, one_div]
  field_simp [hden, hfac]
  ring

/-- Evaluation of the $s$-th derivative of $U_{3+s}$ (`Sequences__1_.tex:557`):
$\frac{1}{2^s s!} U_{3+s}^{(s)}(z) = \frac{4}{3}(s + 1)(s + 2)(s + 3)z^3 - 2(s + 1)(s + 2)z$. -/
theorem chebyshevUDeriv_three_add_eval {K : Type*} [Field K] [CharZero K] (s : ℕ) (z : K) :
    (1 / ((2 : K) ^ s * (Nat.factorial s : K))) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (3 + s))).eval z =
      (4 / 3 : K) * (s + 1 : K) * (s + 2 : K) * (s + 3 : K) * z ^ 3 -
        2 * (s + 1 : K) * (s + 2 : K) * z := by
  have heval := iterate_derivative_chebyshevU_eval_eq_sum K (3 + s) s z
  have hsub : (3 + s - s) / 2 + 1 = 2 := by omega
  rw [hsub, Finset.sum_range_succ, Finset.sum_range_one] at heval
  have h1_1 : 3 + s - 1 = s + 2 := by omega
  have h1_2 : 3 + s - 2 * 1 = s + 1 := by omega
  rw [h1_1, h1_2] at heval
  simp only [Nat.add_sub_cancel_left, mul_zero, Nat.sub_zero, show 3 + s = s + 3 by omega] at heval
  have hc0 : (Nat.choose (s + 3) s : K) = ((s + 1 : K) * (s + 2 : K) * (s + 3 : K)) / 6 := by
    have hnat :
        ((6 * Nat.choose (s + 3) s : ℕ) : K) = (((s + 1) * (s + 2) * (s + 3) : ℕ) : K) := by
      exact_mod_cast six_mul_choose_add_three s
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hnat
    calc
      (Nat.choose (s + 3) s : K) = (6 * (Nat.choose (s + 3) s : K)) / 6 := by ring
      _ = ((s + 1 : K) * (s + 2 : K) * (s + 3 : K)) / 6 := by rw [hnat]
  have hc1 : (Nat.choose (s + 2) 1 : K) = (s + 2 : K) := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  have hc2 : (Nat.choose (s + 1) s : K) = (s + 1 : K) := by
    rw [Nat.choose_succ_self_right]
    push_cast
    ring
  rw [Nat.cast_add, Nat.cast_ofNat] at heval
  have hu : Polynomial.Chebyshev.U K (3 + (s : ℤ)) = Polynomial.Chebyshev.U K ((s : ℤ) + 3) := by
    ring_nf
  rw [hu, heval]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, pow_one,
    hc0, hc1, hc2]
  have hpow3 : (2 : K) ^ (s + 3) = 8 * (2 : K) ^ s := by
    rw [pow_add]
    ring
  have hpow1 : (2 : K) ^ (s + 1) = 2 * (2 : K) ^ s := by
    rw [pow_succ']
  have hfac : (Nat.factorial s : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hden : (2 : K) ^ s * (Nat.factorial s : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero s two_ne_zero) hfac
  rw [hpow3, hpow1, one_div]
  field_simp [hden, hfac]
  ring

/-! ### Differential recurrence `\eqref{eq19}` (`Sequences__1_.tex:340-356`) -/

private lemma derivative_one_sub_X_sq_pow (R : Type*) [CommRing R] (s : ℕ) :
    Polynomial.derivative ((1 - Polynomial.X ^ 2 : R[X]) ^ s) =
      (s : R[X]) * (1 - Polynomial.X ^ 2) ^ (s - 1) * (-2 * Polynomial.X) := by
  cases s with
  | zero => simp
  | succ s =>
    rw [Polynomial.derivative_pow]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_pow,
      Polynomial.derivative_X, Nat.cast_ofNat, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      C_add, C_1, map_natCast, map_ofNat]
    ring

/-- Differentiated Chebyshev derivative expansion (`Sequences__1_.tex:340-343`), obtained by
differentiating `\eqref{eq16}` with respect to $z$. -/
theorem diff_chebyshevUDeriv_eq_sum_chebyshevU {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (z : K) :
    ((2 : K) ^ s / (Nat.factorial s : K)) * (s : K) * (1 - z ^ 2) ^ (s - 1) * (-2 * z) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval z +
      ((2 : K) ^ s / (Nat.factorial s : K)) * (1 - z ^ 2) ^ s *
        (Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U K (n + s - 1))).eval z =
      (-1 : K) ^ s * ∑ j ∈ Finset.range (s + 1),
        (-1 : K) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K) *
          (Nat.choose (n + 2 * s) j : K) *
          (Polynomial.derivative (Polynomial.Chebyshev.U K (n + 2 * s - 1 - 2 * j))).eval z := by
  have hpoly := congrArg (fun p : K[X] => (Polynomial.derivative p).eval z)
    (two_pow_mul_one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU K hn s)
  have hderiv_two : Polynomial.derivative ((2 : K[X]) ^ s) = 0 := by
    rw [show (2 : K[X]) ^ s = ((2 ^ s : ℕ) : K[X]) by norm_cast, Polynomial.derivative_natCast]
  have hderiv_pre : Polynomial.derivative ((-1 : K[X]) ^ s * (Nat.factorial s : K[X])) = 0 := by
    rw [show (-1 : K[X]) ^ s = (((-1 : ℤ) ^ s : ℤ) : K[X]) by push_cast; ring,
      Polynomial.derivative_mul, Polynomial.derivative_intCast, Polynomial.derivative_natCast]
    ring
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul, hderiv_two, zero_mul, zero_add,
    derivative_one_sub_X_sq_pow, ← Function.iterate_succ_apply' Polynomial.derivative s,
    Polynomial.derivative_mul, hderiv_pre, zero_mul, zero_add, Polynomial.derivative_sum] at hpoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_neg,
    Polynomial.eval_X] at hpoly
  simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom] at hpoly
  have hcoeff : ∀ j ∈ Finset.range (s + 1),
      (Polynomial.derivative
        ((-1 : K[X]) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K[X]) *
          (Nat.choose (n + 2 * s) j : K[X]) *
          Polynomial.Chebyshev.U K (n + 2 * s - 1 - 2 * j))).eval z =
      (-1 : K) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K) *
        (Nat.choose (n + 2 * s) j : K) *
        (Polynomial.derivative (Polynomial.Chebyshev.U K (n + 2 * s - 1 - 2 * j))).eval z := by
    intro j _
    have hc0 : Polynomial.derivative
        ((-1 : K[X]) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K[X]) *
          (Nat.choose (n + 2 * s) j : K[X])) = 0 := by
      rw [show (-1 : K[X]) ^ j = (((-1 : ℤ) ^ j : ℤ) : K[X]) by push_cast; ring,
        Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_intCast,
        Polynomial.derivative_natCast, Polynomial.derivative_natCast]
      ring
    rw [Polynomial.derivative_mul, hc0, zero_mul, zero_add]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_natCast]
  rw [Finset.sum_congr rfl hcoeff] at hpoly
  have hs : (Nat.factorial s : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hmul := congrArg (fun x : K => (Nat.factorial s : K)⁻¹ * x) hpoly
  calc
    ((2 : K) ^ s / (Nat.factorial s : K)) * (s : K) * (1 - z ^ 2) ^ (s - 1) * (-2 * z) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval z +
      ((2 : K) ^ s / (Nat.factorial s : K)) * (1 - z ^ 2) ^ s *
        (Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U K (n + s - 1))).eval z
      = (Nat.factorial s : K)⁻¹ *
          ((2 : K) ^ s * ((s : K) * (1 - z ^ 2) ^ (s - 1) * (-2 * z)) *
              (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval z +
            (2 : K) ^ s * (1 - z ^ 2) ^ s *
              (Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U K (n + s - 1))).eval z) := by
          rw [div_eq_mul_inv]
          ring
    _ = (Nat.factorial s : K)⁻¹ *
          ((-1 : K) ^ s * (Nat.factorial s : K) * ∑ j ∈ Finset.range (s + 1),
            (-1 : K) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K) *
              (Nat.choose (n + 2 * s) j : K) *
              (Polynomial.derivative (Polynomial.Chebyshev.U K (n + 2 * s - 1 - 2 * j))).eval z) :=
          hmul
    _ = ((Nat.factorial s : K)⁻¹ * (Nat.factorial s : K)) *
          ((-1 : K) ^ s * ∑ j ∈ Finset.range (s + 1),
            (-1 : K) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K) *
              (Nat.choose (n + 2 * s) j : K) *
              (Polynomial.derivative
                (Polynomial.Chebyshev.U K (n + 2 * s - 1 - 2 * j))).eval z) := by
          ring
    _ = (-1 : K) ^ s * ∑ j ∈ Finset.range (s + 1),
          (-1 : K) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : K) *
            (Nat.choose (n + 2 * s) j : K) *
            (Polynomial.derivative (Polynomial.Chebyshev.U K (n + 2 * s - 1 - 2 * j))).eval z := by
          rw [inv_mul_cancel₀ hs, one_mul]

private lemma iterate_derivative_chebyshevU_eval_half_I (m r : ℕ) :
    (Polynomial.derivative^[r] (Polynomial.Chebyshev.U ℂ ((m : ℤ) + (r : ℤ) - 1))).eval
        (Complex.I / 2) =
      (2 : ℂ) ^ r * (Nat.factorial r : ℂ) * Complex.I ^ (m - 1) * (convolvedFib m r : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [CharP.cast_eq_zero, zero_add, convolvedFib_zero_left, mul_zero]
    cases r with
    | zero =>
      simp [Polynomial.Chebyshev.U_neg_one]
    | succ r =>
      have hidx : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
      rw [hidx]
      have hdeg : (Polynomial.Chebyshev.U ℂ (r : ℤ)).natDegree ≤ r := by
        rw [chebyshevU_eq_sum]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun j _ => ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
      rw [Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hdeg), Polynomial.eval_zero]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have h11 := coe_convolvedFib_eq_chebyshevU hm1 r
    have hden : (2 : ℂ) ^ r * (Nat.factorial r : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero r two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    have hinv : Complex.I ^ (m - 1) * (-Complex.I) ^ (m - 1) = 1 := by
      rw [← mul_pow]
      have hi : Complex.I * -Complex.I = 1 := by
        calc
          Complex.I * -Complex.I = -(Complex.I ^ 2) := by ring
          _ = 1 := by rw [Complex.I_sq]; ring
      rw [hi, one_pow]
    calc
      (Polynomial.derivative^[r] (Polynomial.Chebyshev.U ℂ ((m : ℤ) + (r : ℤ) - 1))).eval
          (Complex.I / 2)
        = (Complex.I ^ (m - 1) * (-Complex.I) ^ (m - 1)) *
            (Polynomial.derivative^[r]
              (Polynomial.Chebyshev.U ℂ ((m : ℤ) + (r : ℤ) - 1))).eval (Complex.I / 2) := by
            rw [hinv, one_mul]
        _ = ((2 : ℂ) ^ r * (Nat.factorial r : ℂ) * Complex.I ^ (m - 1)) *
              (((-Complex.I) ^ (m - 1) / ((2 : ℂ) ^ r * (Nat.factorial r : ℂ))) *
                (Polynomial.derivative^[r]
                  (Polynomial.Chebyshev.U ℂ ((m : ℤ) + (r : ℤ) - 1))).eval (Complex.I / 2)) := by
            have hcancel :
                ((2 : ℂ) ^ r * (Nat.factorial r : ℂ)) *
                  ((-Complex.I) ^ (m - 1) / ((2 : ℂ) ^ r * (Nat.factorial r : ℂ))) =
                (-Complex.I) ^ (m - 1) := mul_div_cancel₀ _ hden
            calc
              Complex.I ^ (m - 1) * (-Complex.I) ^ (m - 1) *
                  (Polynomial.derivative^[r]
                    (Polynomial.Chebyshev.U ℂ ((m : ℤ) + (r : ℤ) - 1))).eval (Complex.I / 2)
                = Complex.I ^ (m - 1) *
                    (((2 : ℂ) ^ r * (Nat.factorial r : ℂ)) *
                      ((-Complex.I) ^ (m - 1) / ((2 : ℂ) ^ r * (Nat.factorial r : ℂ)))) *
                    (Polynomial.derivative^[r]
                      (Polynomial.Chebyshev.U ℂ ((m : ℤ) + (r : ℤ) - 1))).eval
                      (Complex.I / 2) := by rw [hcancel]
              _ = ((2 : ℂ) ^ r * (Nat.factorial r : ℂ) * Complex.I ^ (m - 1)) *
                    (((-Complex.I) ^ (m - 1) / ((2 : ℂ) ^ r * (Nat.factorial r : ℂ))) *
                      (Polynomial.derivative^[r]
                        (Polynomial.Chebyshev.U ℂ ((m : ℤ) + (r : ℤ) - 1))).eval
                        (Complex.I / 2)) := by ring
        _ = (2 : ℂ) ^ r * (Nat.factorial r : ℂ) * Complex.I ^ (m - 1) *
              (convolvedFib m r : ℂ) := by
            rw [← h11]

/-- Intermediate identity obtained by evaluating the differentiated Chebyshev identity at
$z = i / 2$ (`Sequences__1_.tex:347`):
$4 s 5^{s-1} F_n^{(s)} + 2(s + 1) 5^s F_{n-1}^{(s+1)} =
2 \sum_{j=0}^s \binom{n+2s}{j} \binom{n+s-1-j}{n-1} F_{n+2s-2j-1}^{(1)}$. -/
theorem four_mul_s_mul_convolvedFib_add {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    4 * (s : ℝ) * (5 : ℝ) ^ (s - 1) * (convolvedFib n s : ℝ) +
      2 * (s + 1 : ℝ) * (5 : ℝ) ^ s * (convolvedFib (n - 1) (s + 1) : ℝ) =
      2 * ∑ j ∈ Finset.range (s + 1),
        (Nat.choose (n + 2 * s) j : ℝ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
          (convolvedFib (n + 2 * s - 2 * j - 1) 1 : ℝ) := by
  have hdiff := diff_chebyshevUDeriv_eq_sum_chebyshevU (K := ℂ) hn s (Complex.I / 2)
  have h1z : (1 - (Complex.I / 2) ^ 2 : ℂ) = 5 / 4 := by
    calc
      (1 - (Complex.I / 2) ^ 2 : ℂ) = 1 - Complex.I ^ 2 / 4 := by ring
      _ = 5 / 4 := by rw [Complex.I_sq]; norm_num
  have hterm1 :
      ((2 : ℂ) ^ s / (Nat.factorial s : ℂ)) * (s : ℂ) * (1 - (Complex.I / 2) ^ 2) ^ (s - 1) *
          (-2 * (Complex.I / 2)) *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
            (Complex.I / 2) =
        (-Complex.I ^ n) *
          (4 * (s : ℂ) * (5 : ℂ) ^ (s - 1) * (convolvedFib n s : ℂ)) := by
    cases s with
    | zero => simp
    | succ s' =>
      have hidx : (n : ℤ) + ((s' + 1 : ℕ) : ℤ) - 1 = (n : ℤ) + ((s' + 1 : ℕ) : ℤ) - 1 := rfl
      rw [hidx, iterate_derivative_chebyshevU_eval_half_I n (s' + 1), h1z]
      have hfac : (Nat.factorial (s' + 1) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hi : (-2 * (Complex.I / 2)) * Complex.I ^ (n - 1) = -Complex.I ^ n := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_rhs => rw [hn1, pow_succ']
        ring
      have hpow2 : (2 : ℂ) ^ (s' + 1) * (2 : ℂ) ^ (s' + 1) = 4 * (4 : ℂ) ^ s' := by
        rw [pow_succ (2 : ℂ) s', show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
        ring
      have h4 : (4 : ℂ) ^ s' ≠ 0 := pow_ne_zero s' (by norm_num)
      rw [div_pow, show s' + 1 - 1 = s' by omega]
      calc
        ((2 : ℂ) ^ (s' + 1) / (Nat.factorial (s' + 1) : ℂ)) * ((s' + 1 : ℕ) : ℂ) *
            ((5 : ℂ) ^ s' / (4 : ℂ) ^ s') * (-2 * (Complex.I / 2)) *
            ((2 : ℂ) ^ (s' + 1) * (Nat.factorial (s' + 1) : ℂ) * Complex.I ^ (n - 1) *
              (convolvedFib n (s' + 1) : ℂ))
          = ((Nat.factorial (s' + 1) : ℂ) / (Nat.factorial (s' + 1) : ℂ)) *
              (((2 : ℂ) ^ (s' + 1) * (2 : ℂ) ^ (s' + 1)) / (4 : ℂ) ^ s') *
              (((-2 * (Complex.I / 2)) * Complex.I ^ (n - 1)) *
                (((s' + 1 : ℕ) : ℂ) * (5 : ℂ) ^ s' * (convolvedFib n (s' + 1) : ℂ))) := by
              ring
        _ = (-Complex.I ^ n) *
              (4 * ((s' + 1 : ℕ) : ℂ) * (5 : ℂ) ^ s' * (convolvedFib n (s' + 1) : ℂ)) := by
              rw [div_self hfac, one_mul, hpow2, mul_div_cancel_right₀ _ h4, hi]
              ring
  have hterm2 :
      ((2 : ℂ) ^ s / (Nat.factorial s : ℂ)) * (1 - (Complex.I / 2) ^ 2) ^ s *
          (Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
            (Complex.I / 2) =
        (-Complex.I ^ n) *
          (2 * (s + 1 : ℂ) * (5 : ℂ) ^ s * (convolvedFib (n - 1) (s + 1) : ℂ)) := by
    have hidx : (n : ℤ) + (s : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 := by
      have hn' : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      push_cast
      linarith
    rw [hidx, iterate_derivative_chebyshevU_eval_half_I (n - 1) (s + 1), h1z]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · have hi : Complex.I ^ (n - 1 - 1) = -Complex.I ^ n := by
        have hn2 : n = (n - 1 - 1) + 2 := by omega
        conv_rhs => rw [hn2, pow_add, Complex.I_sq]
        ring
      have hfac : (Nat.factorial s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hpow2 : (2 : ℂ) ^ s * (2 : ℂ) ^ (s + 1) = 2 * (4 : ℂ) ^ s := by
        rw [pow_succ', show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
        ring
      have h4 : (4 : ℂ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      rw [div_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc
        ((2 : ℂ) ^ s / (Nat.factorial s : ℂ)) * ((5 : ℂ) ^ s / (4 : ℂ) ^ s) *
            ((2 : ℂ) ^ (s + 1) * (((s : ℂ) + 1) * (Nat.factorial s : ℂ)) *
              Complex.I ^ (n - 1 - 1) * (convolvedFib (n - 1) (s + 1) : ℂ))
          = ((Nat.factorial s : ℂ) / (Nat.factorial s : ℂ)) *
              (((2 : ℂ) ^ s * (2 : ℂ) ^ (s + 1)) / (4 : ℂ) ^ s) *
              Complex.I ^ (n - 1 - 1) * ((s : ℂ) + 1) * (5 : ℂ) ^ s *
              (convolvedFib (n - 1) (s + 1) : ℂ) := by
              ring
        _ = (-Complex.I ^ n) *
              (2 * (s + 1 : ℂ) * (5 : ℂ) ^ s * (convolvedFib (n - 1) (s + 1) : ℂ)) := by
              rw [div_self hfac, one_mul, hpow2, mul_div_cancel_right₀ _ h4, hi]
              ring
  have hrhs :
      (-1 : ℂ) ^ s * ∑ j ∈ Finset.range (s + 1),
          (-1 : ℂ) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
            (Nat.choose (n + 2 * s) j : ℂ) *
            (Polynomial.derivative (Polynomial.Chebyshev.U ℂ (n + 2 * s - 1 - 2 * j))).eval
              (Complex.I / 2) =
        (-Complex.I ^ n) *
          (2 * ∑ j ∈ Finset.range (s + 1),
            (Nat.choose (n + 2 * s) j : ℂ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
              (convolvedFib (n + 2 * s - 2 * j - 1) 1 : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hidx : (n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (j : ℤ) =
        ((n + 2 * s - 2 * j - 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - 1 := by
      omega
    rw [← Function.iterate_one Polynomial.derivative, hidx,
      iterate_derivative_chebyshevU_eval_half_I (n + 2 * s - 2 * j - 1) 1]
    rcases eq_or_ne (n + 2 * s - 2 * j - 1) 0 with hm0 | hm0
    · simp [hm0]
    · have hi : (-1 : ℂ) ^ s * (-1 : ℂ) ^ j * Complex.I ^ (n + 2 * s - 2 * j - 1 - 1) =
          -Complex.I ^ n := by
        have h2j : (-1 : ℂ) ^ j = Complex.I ^ (2 * j) := by
          rw [pow_mul, Complex.I_sq]
        have h2s : (-1 : ℂ) ^ s = Complex.I ^ (2 * s) := by
          rw [pow_mul, Complex.I_sq]
        have hjs : j ≤ s := Nat.lt_succ_iff.mp hj
        have hm0' : 1 ≤ n + 2 * s - 2 * j - 1 := Nat.one_le_iff_ne_zero.mpr hm0
        have hexp : 2 * j + (n + 2 * s - 2 * j - 1 - 1 + 2) = n + 2 * s := by omega
        calc
          (-1 : ℂ) ^ s * (-1 : ℂ) ^ j * Complex.I ^ (n + 2 * s - 2 * j - 1 - 1)
            = -((-1 : ℂ) ^ s * (-1 : ℂ) ^ j *
                (Complex.I ^ (n + 2 * s - 2 * j - 1 - 1) * Complex.I ^ 2)) := by
                rw [Complex.I_sq]
                ring
          _ = -((-1 : ℂ) ^ s *
                (Complex.I ^ (2 * j) * Complex.I ^ (n + 2 * s - 2 * j - 1 - 1 + 2))) := by
                rw [h2j, ← pow_add]
                ring
          _ = -((-1 : ℂ) ^ s * Complex.I ^ (n + 2 * s)) := by
                rw [← pow_add, hexp]
          _ = -(((-1 : ℂ) ^ s * (-1 : ℂ) ^ s) * Complex.I ^ n) := by
                rw [pow_add, h2s]
                ring
          _ = -Complex.I ^ n := by
                rw [← mul_pow]
                norm_num
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
      calc
        (-1 : ℂ) ^ s *
            ((-1 : ℂ) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
              (Nat.choose (n + 2 * s) j : ℂ) *
              (2 * Complex.I ^ (n + 2 * s - 2 * j - 1 - 1) *
                (convolvedFib (n + 2 * s - 2 * j - 1) 1 : ℂ)))
          = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ j * Complex.I ^ (n + 2 * s - 2 * j - 1 - 1)) *
              (2 * ((Nat.choose (n + 2 * s) j : ℂ) *
                (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
                (convolvedFib (n + 2 * s - 2 * j - 1) 1 : ℂ))) := by ring
        _ = -Complex.I ^ n *
              (2 * ((Nat.choose (n + 2 * s) j : ℂ) *
                (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
                (convolvedFib (n + 2 * s - 2 * j - 1) 1 : ℂ))) := by rw [hi]
  rw [hterm1, hterm2, ← mul_add, hrhs] at hdiff
  have hI_ne : (-Complex.I ^ n : ℂ) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero n Complex.I_ne_zero)
  have hcomplex := mul_left_cancel₀ hI_ne hdiff
  apply Complex.ofReal_injective
  push_cast
  exact hcomplex

/-- Differential recurrence `\eqref{eq19}` (`Sequences__1_.tex:351-352`) expressing $F_n^{(s)}$ in
terms of $F_{n+1}^{(s-1)}$ and once-convolved Fibonacci numbers $F_{n+2s-2j-2}^{(1)}$. -/
theorem coe_convolvedFib_recurrence_in_s {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (convolvedFib n s : ℝ) =
      -((2 * (s - 1 : ℝ)) / (5 * (s : ℝ))) * (convolvedFib (n + 1) (s - 1) : ℝ) +
        (1 / ((5 : ℝ) ^ (s - 1) * (s : ℝ))) *
          ∑ j ∈ Finset.range s,
            (Nat.choose (n + 2 * s - 1) j : ℝ) * (Nat.choose (n + s - 1 - j) n : ℝ) *
              (convolvedFib (n + 2 * s - 2 * j - 2) 1 : ℝ) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm 1 s']
  have hrel := four_mul_s_mul_convolvedFib_add (n := n + 1) (by omega) s'
  have hidx0 : n + 1 - 1 = n := by omega
  have hidx1 : n + 1 + 2 * s' = n + 2 * (s' + 1) - 1 := by omega
  have hidx2 : n + 1 + s' - 1 = n + (s' + 1) - 1 := by omega
  have hidx3 : ∀ j : ℕ, n + 2 * (s' + 1) - 1 - 2 * j - 1 = n + 2 * s' - 2 * j := fun j => by omega
  have hidx3' : ∀ j : ℕ, n + 2 * (s' + 1) - 2 * j - 2 = n + 2 * s' - 2 * j := fun j => by omega
  rw [hidx0, hidx1, hidx2] at hrel
  simp_rw [hidx3] at hrel
  simp_rw [hidx3']
  have hs_ne : (s' + 1 : ℝ) ≠ 0 := by positivity
  have h5_ne : (5 : ℝ) ^ s' ≠ 0 := pow_ne_zero s' (by norm_num)
  have hden_ne : 2 * (s' + 1 : ℝ) * (5 : ℝ) ^ s' ≠ 0 := by positivity
  have hpow : (s' : ℝ) * (5 : ℝ) ^ (s' - 1) = (s' : ℝ) * (5 : ℝ) ^ s' / 5 := by
    cases s' with
    | zero => simp
    | succ s'' =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  have hcast : ((s' + 1 : ℕ) : ℝ) = (s' : ℝ) + 1 := by push_cast; ring
  have hsub1 : s' + 1 - 1 = s' := Nat.add_sub_cancel s' 1
  rw [hsub1, hcast]
  apply mul_left_cancel₀ hden_ne
  calc
    2 * ((s' : ℝ) + 1) * (5 : ℝ) ^ s' * (convolvedFib n (s' + 1) : ℝ)
      = (4 * (s' : ℝ) * (5 : ℝ) ^ (s' - 1) * (convolvedFib (n + 1) s' : ℝ) +
          2 * ((s' : ℝ) + 1) * (5 : ℝ) ^ s' * (convolvedFib n (s' + 1) : ℝ)) -
        4 * (s' : ℝ) * (5 : ℝ) ^ (s' - 1) * (convolvedFib (n + 1) s' : ℝ) := by ring
    _ = (2 * ∑ j ∈ Finset.range (s' + 1),
          (Nat.choose (n + 2 * (s' + 1) - 1) j : ℝ) *
            (Nat.choose (n + (s' + 1) - 1 - j) n : ℝ) *
            (convolvedFib (n + 2 * s' - 2 * j) 1 : ℝ)) -
        4 * (s' : ℝ) * (5 : ℝ) ^ (s' - 1) * (convolvedFib (n + 1) s' : ℝ) := by
        rw [hrel]
    _ = 2 * ((s' : ℝ) + 1) * (5 : ℝ) ^ s' *
          (-((2 * ((s' : ℝ) + 1 - 1)) / (5 * ((s' : ℝ) + 1))) * (convolvedFib (n + 1) s' : ℝ) +
            (1 / ((5 : ℝ) ^ s' * ((s' : ℝ) + 1))) *
              ∑ j ∈ Finset.range (s' + 1),
                (Nat.choose (n + 2 * (s' + 1) - 1) j : ℝ) *
                  (Nat.choose (n + (s' + 1) - 1 - j) n : ℝ) *
                  (convolvedFib (n + 2 * s' - 2 * j) 1 : ℝ)) := by
        rw [mul_assoc 4 (s' : ℝ), hpow]
        field_simp [hs_ne, h5_ne]
        ring

/-- Specialization of `\eqref{eq19}` at $s = 2$ (`Sequences__1_.tex:356`):
$F_n^{(2)} = \frac{1}{10}((n + 1) F_{n+2}^{(1)} - 2 F_{n+1}^{(1)} + (n + 3) F_n^{(1)})$. -/
theorem coe_convolvedFib_two_eq_sum_one {n : ℕ} (hn : 1 ≤ n) :
    (convolvedFib n 2 : ℝ) =
      (1 / 10 : ℝ) *
        ((n + 1 : ℝ) * (convolvedFib (n + 2) 1 : ℝ) -
          2 * (convolvedFib (n + 1) 1 : ℝ) +
          (n + 3 : ℝ) * (convolvedFib n 1 : ℝ)) := by
  have h := coe_convolvedFib_recurrence_in_s hn (s := 2) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hc0 : (Nat.choose (n + 1) n : ℝ) = (n : ℝ) + 1 := by
    rw [Nat.choose_succ_self_right]
    push_cast
    ring
  have h4n1 : n + 2 * 2 - 1 = n + 3 := by omega
  have h4n2 : n + 2 * 2 - 2 * 0 - 2 = n + 2 := by omega
  have h4n4 : n + 2 * 2 - 2 * 1 - 2 = n := by omega
  rw [h4n1, h4n2, h4n4] at h
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, hc0, Nat.choose_self, mul_one, Nat.cast_ofNat, pow_one] at h
  have hc1 : (Nat.choose (n + 3) 1 : ℝ) = (n : ℝ) + 3 := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  rw [h, hc1]
  ring

/-! ### Section 6 convolution & binomial identities (`Sequences__1_.tex:498-513, 536-549`) -/

private lemma lucas_sq_sub_five_fib_sq (k : ℕ) :
    (Nat.lucas k : ℝ) ^ 2 - 5 * (Nat.fib k : ℝ) ^ 2 = 4 * (-1 : ℝ) ^ k := by
  rw [coe_lucas_eq, Real.coe_fib_eq]
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_ne : (√5 : ℝ) ≠ 0 := by positivity
  have hmul : φ ^ k * ψ ^ k = (-1 : ℝ) ^ k := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  field_simp [h5_ne]
  rw [h5]
  calc
    (φ ^ k + ψ ^ k) ^ 2 * 5 - 5 * (φ ^ k - ψ ^ k) ^ 2
      = 20 * (φ ^ k * ψ ^ k) := by ring
    _ = 20 * (-1 : ℝ) ^ k := by rw [hmul]
    _ = 5 * 4 * (-1 : ℝ) ^ k := by ring

private lemma coe_lucas_eq_fib_add_fib {m : ℕ} (hm : 1 ≤ m) :
    (Nat.lucas m : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m - 1) : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 r, Nat.add_sub_cancel, coe_lucas_eq, Real.coe_fib_eq, Real.coe_fib_eq]
  have h5_ne : (√5 : ℝ) ≠ 0 := by positivity
  have hp2 : φ ^ (r + 2) = (φ + 1) * φ ^ r := by
    rw [pow_add, Real.goldenRatio_sq]
    ring
  have hq2 : ψ ^ (r + 2) = (ψ + 1) * ψ ^ r := by
    rw [pow_add, Real.goldenConj_sq]
    ring
  have hp1 : φ ^ (r + 1) = φ * φ ^ r := by rw [pow_succ']
  have hq1 : ψ ^ (r + 1) = ψ * ψ ^ r := by rw [pow_succ']
  have hphi_id : φ + 2 = √5 * φ := by
    have hsq := Real.goldenRatio_sq
    have hdiff := Real.goldenRatio_sub_goldenConj
    have hsum := Real.goldenRatio_add_goldenConj
    nlinarith
  have hpsi_id : ψ + 2 = -√5 * ψ := by
    have hsq := Real.goldenConj_sq
    have hdiff := Real.goldenRatio_sub_goldenConj
    have hsum := Real.goldenRatio_add_goldenConj
    nlinarith
  field_simp [h5_ne]
  rw [hp2, hq2, hp1, hq1]
  calc
    (φ * φ ^ r + ψ * ψ ^ r) * √5
      = (√5 * φ) * φ ^ r - (-√5 * ψ) * ψ ^ r := by ring
    _ = (φ + 2) * φ ^ r - (ψ + 2) * ψ ^ r := by rw [hphi_id, hpsi_id]
    _ = (φ + 1) * φ ^ r - (ψ + 1) * ψ ^ r + (φ ^ r - ψ ^ r) := by ring

private lemma coe_convolvedFibSection_eq_sum_fibSection {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (s : ℕ) :
    (5 * (Nat.fib k : ℝ) ^ 2) ^ s * (convolvedFibSection n k s : ℝ) =
      ∑ j ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
          (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
          (fibSection (n + 2 * s - 2 * j) k : ℝ) := by
  have h2s_ne : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
  have hfac_ne : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rcases Nat.even_or_odd k with hkeven | hkodd
  · have h20 := coe_convolvedFibSection_eq_chebyshevU_even (K := ℝ) hn hk hkeven s
    have h16 := chebyshevUDeriv_eq_sum_chebyshevU (K := ℝ) hn s ((1 / 2 : ℝ) * (Nat.lucas k : ℝ))
    have hquad : 1 - ((1 / 2 : ℝ) * (Nat.lucas k : ℝ)) ^ 2 = -(5 * (Nat.fib k : ℝ) ^ 2) / 4 := by
      have hluc := lucas_sq_sub_five_fib_sq k
      rw [Even.neg_one_pow hkeven] at hluc
      linarith
    have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    have hderiv :
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℝ (n + s - 1))).eval
            ((1 / 2 : ℝ) * (Nat.lucas k : ℝ)) =
          (2 : ℝ) ^ s * (Nat.factorial s : ℝ) * (convolvedFibSection n k s : ℝ) := by
      rw [h20, one_div]
      field_simp [h2s_ne, hfac_ne]
    rw [hquad, hderiv] at h16
    have hlhs :
        ((2 : ℝ) ^ s / (Nat.factorial s : ℝ)) * (-(5 * (Nat.fib k : ℝ) ^ 2) / 4) ^ s *
            ((2 : ℝ) ^ s * (Nat.factorial s : ℝ) * (convolvedFibSection n k s : ℝ)) =
          (-1 : ℝ) ^ s * ((5 * (Nat.fib k : ℝ) ^ 2) ^ s * (convolvedFibSection n k s : ℝ)) := by
      rw [div_pow, neg_pow, h4]
      field_simp [h2s_ne, hfac_ne]
    rw [hlhs] at h16
    have hk1_odd : Odd (k - 1) := by
      obtain ⟨m, rfl⟩ := hkeven
      exact ⟨m - 1, by omega⟩
    have hrhs :
        (-1 : ℝ) ^ s * ∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              (Nat.choose (n + 2 * s) j : ℝ) *
              (Polynomial.Chebyshev.U ℝ (n + 2 * s - 1 - 2 * j)).eval
                ((1 / 2 : ℝ) * (Nat.lucas k : ℝ)) =
          (-1 : ℝ) ^ s * ∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
              (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              (fibSection (n + 2 * s - 2 * j) k : ℝ) := by
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have h10 := coe_fibSection_eq_chebyshevU_even (K := ℝ) (n := n + 2 * s - 2 * j)
        (by omega) hk hkeven
      have hidx : ((n + 2 * s - 2 * j : ℕ) : ℤ) - 1 =
          (n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (j : ℤ) := by omega
      rw [hidx] at h10
      rw [← h10, pow_mul, Odd.neg_one_pow hk1_odd]
      ring
    rw [hrhs] at h16
    exact mul_left_cancel₀ (pow_ne_zero s (by norm_num)) h16
  · have h20 := coe_convolvedFibSection_eq_chebyshevU_odd hn hkodd s
    have h16 := chebyshevUDeriv_eq_sum_chebyshevU (K := ℂ) hn s
      ((Complex.I / 2) * (Nat.lucas k : ℂ))
    have hquad : 1 - ((Complex.I / 2) * (Nat.lucas k : ℂ)) ^ 2 =
        (5 * (Nat.fib k : ℂ) ^ 2) / 4 := by
      have hluc := congrArg Complex.ofReal (lucas_sq_sub_five_fib_sq k)
      push_cast at hluc
      rw [Odd.neg_one_pow hkodd] at hluc
      calc
        1 - ((Complex.I / 2) * (Nat.lucas k : ℂ)) ^ 2
          = 1 - Complex.I ^ 2 * (Nat.lucas k : ℂ) ^ 2 / 4 := by ring
        _ = (4 + (Nat.lucas k : ℂ) ^ 2) / 4 := by rw [Complex.I_sq]; ring
        _ = (5 * (Nat.fib k : ℂ) ^ 2) / 4 := by linear_combination hluc / 4
    have h2c_ne : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
    have hfacc_ne : (Nat.factorial s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have h4c : (4 : ℂ) ^ s = (2 : ℂ) ^ s * (2 : ℂ) ^ s := by
      rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
    have hderiv :
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
            ((Complex.I / 2) * (Nat.lucas k : ℂ)) =
          (2 : ℂ) ^ s * (Nat.factorial s : ℂ) * Complex.I ^ (n - 1) *
            (convolvedFibSection n k s : ℂ) := by
      have hinv : Complex.I ^ (n - 1) * (-Complex.I) ^ (n - 1) = 1 := by
        rw [← mul_pow]
        have hi : Complex.I * -Complex.I = 1 := by
          calc
            Complex.I * -Complex.I = -(Complex.I ^ 2) := by ring
            _ = 1 := by rw [Complex.I_sq]; ring
        rw [hi, one_pow]
      calc
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
            ((Complex.I / 2) * (Nat.lucas k : ℂ))
          = (Complex.I ^ (n - 1) * (-Complex.I) ^ (n - 1)) *
              (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
                ((Complex.I / 2) * (Nat.lucas k : ℂ)) := by
              rw [hinv, one_mul]
        _ = ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * Complex.I ^ (n - 1)) *
              (((-Complex.I) ^ (n - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
                (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
                  ((Complex.I / 2) * (Nat.lucas k : ℂ))) := by
              field_simp [h2c_ne, hfacc_ne]
        _ = (2 : ℂ) ^ s * (Nat.factorial s : ℂ) * Complex.I ^ (n - 1) *
              (convolvedFibSection n k s : ℂ) := by rw [← h20]
    rw [hquad, hderiv] at h16
    have hlhs :
        ((2 : ℂ) ^ s / (Nat.factorial s : ℂ)) * ((5 * (Nat.fib k : ℂ) ^ 2) / 4) ^ s *
            ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * Complex.I ^ (n - 1) *
              (convolvedFibSection n k s : ℂ)) =
          Complex.I ^ (n - 1) *
            ((5 * (Nat.fib k : ℂ) ^ 2) ^ s * (convolvedFibSection n k s : ℂ)) := by
      rw [div_pow, h4c]
      field_simp [h2c_ne, hfacc_ne]
    rw [hlhs] at h16
    have hk1_even : Even (k - 1) := by
      obtain ⟨m, rfl⟩ := hkodd
      exact ⟨m, by omega⟩
    have hrhs :
        (-1 : ℂ) ^ s * ∑ j ∈ Finset.range (s + 1),
            (-1 : ℂ) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
              (Nat.choose (n + 2 * s) j : ℂ) *
              (Polynomial.Chebyshev.U ℂ (n + 2 * s - 1 - 2 * j)).eval
                ((Complex.I / 2) * (Nat.lucas k : ℂ)) =
          Complex.I ^ (n - 1) * ∑ j ∈ Finset.range (s + 1),
            (-1 : ℂ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℂ) *
              (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
              (fibSection (n + 2 * s - 2 * j) k : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have h10 := coe_fibSection_eq_chebyshevU_odd (n := n + 2 * s - 2 * j) (by omega) hkodd
      have hidx : ((n + 2 * s - 2 * j : ℕ) : ℤ) - 1 =
          (n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (j : ℤ) := by omega
      rw [hidx] at h10
      have hU :
          (Polynomial.Chebyshev.U ℂ ((n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (j : ℤ))).eval
              ((Complex.I / 2) * (Nat.lucas k : ℂ)) =
            Complex.I ^ (n + 2 * s - 2 * j - 1) * (fibSection (n + 2 * s - 2 * j) k : ℂ) := by
        have hinv : Complex.I ^ (n + 2 * s - 2 * j - 1) *
            (-Complex.I) ^ (n + 2 * s - 2 * j - 1) = 1 := by
          rw [← mul_pow]
          have hi : Complex.I * -Complex.I = 1 := by
            calc
              Complex.I * -Complex.I = -(Complex.I ^ 2) := by ring
              _ = 1 := by rw [Complex.I_sq]; ring
          rw [hi, one_pow]
        calc
          (Polynomial.Chebyshev.U ℂ ((n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (j : ℤ))).eval
              ((Complex.I / 2) * (Nat.lucas k : ℂ))
            = (Complex.I ^ (n + 2 * s - 2 * j - 1) * (-Complex.I) ^ (n + 2 * s - 2 * j - 1)) *
                (Polynomial.Chebyshev.U ℂ ((n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (j : ℤ))).eval
                  ((Complex.I / 2) * (Nat.lucas k : ℂ)) := by
                rw [hinv, one_mul]
          _ = Complex.I ^ (n + 2 * s - 2 * j - 1) *
                ((-Complex.I) ^ (n + 2 * s - 2 * j - 1) *
                  (Polynomial.Chebyshev.U ℂ ((n : ℤ) + 2 * (s : ℤ) - 1 - 2 * (j : ℤ))).eval
                    ((Complex.I / 2) * (Nat.lucas k : ℂ))) := by ring
          _ = Complex.I ^ (n + 2 * s - 2 * j - 1) *
                (fibSection (n + 2 * s - 2 * j) k : ℂ) := by rw [← h10]
      have hi : (-1 : ℂ) ^ s * (-1 : ℂ) ^ j * Complex.I ^ (n + 2 * s - 2 * j - 1) =
          Complex.I ^ (n - 1) := by
        have h2j : (-1 : ℂ) ^ j = Complex.I ^ (2 * j) := by rw [pow_mul, Complex.I_sq]
        have h2s : (-1 : ℂ) ^ s = Complex.I ^ (2 * s) := by rw [pow_mul, Complex.I_sq]
        have hexp : 2 * j + (n + 2 * s - 2 * j - 1) = 2 * s + (n - 1) := by omega
        calc
          (-1 : ℂ) ^ s * (-1 : ℂ) ^ j * Complex.I ^ (n + 2 * s - 2 * j - 1)
            = (-1 : ℂ) ^ s * (Complex.I ^ (2 * j) * Complex.I ^ (n + 2 * s - 2 * j - 1)) := by
                rw [h2j]
                ring
          _ = (-1 : ℂ) ^ s * Complex.I ^ (2 * j + (n + 2 * s - 2 * j - 1)) := by rw [← pow_add]
          _ = Complex.I ^ (2 * s) * (Complex.I ^ (2 * s) * Complex.I ^ (n - 1)) := by
                rw [hexp, pow_add, h2s]
          _ = ((-1 : ℂ) * (-1 : ℂ)) ^ s * Complex.I ^ (n - 1) := by
                rw [← h2s, ← mul_assoc, ← mul_pow]
          _ = Complex.I ^ (n - 1) := by norm_num
      rw [hU, pow_mul, Even.neg_one_pow hk1_even, one_pow]
      calc
        (-1 : ℂ) ^ s *
            ((-1 : ℂ) ^ j * (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
              (Nat.choose (n + 2 * s) j : ℂ) *
              (Complex.I ^ (n + 2 * s - 2 * j - 1) *
                (fibSection (n + 2 * s - 2 * j) k : ℂ)))
          = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ j * Complex.I ^ (n + 2 * s - 2 * j - 1)) *
              ((Nat.choose (n + 2 * s) j : ℂ) *
                (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
                (fibSection (n + 2 * s - 2 * j) k : ℂ)) := by ring
        _ = Complex.I ^ (n - 1) *
              (1 * (Nat.choose (n + 2 * s) j : ℂ) *
                (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
                (fibSection (n + 2 * s - 2 * j) k : ℂ)) := by rw [hi]; ring
    rw [hrhs] at h16
    have hcomplex := mul_left_cancel₀ (pow_ne_zero (n - 1) Complex.I_ne_zero) h16
    apply Complex.ofReal_injective
    push_cast
    exact hcomplex

private lemma coe_convolvedFibSection_one_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    5 * (Nat.fib k : ℝ) ^ 2 * (convolvedFibSection n k 1 : ℝ) =
      (n : ℝ) * (fibSection (n + 2) k : ℝ) +
        (-1 : ℝ) ^ (k - 1) * (n + 2 : ℝ) * (fibSection n k : ℝ) := by
  have h := coe_convolvedFibSection_eq_sum_fibSection hn hk 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hc0 : (Nat.choose n (n - 1) : ℝ) = (n : ℝ) := by
    have hsym : Nat.choose n (n - 1) = Nat.choose ((n - 1) + 1) (n - 1) := by
      congr 1
      omega
    rw [hsym, Nat.choose_succ_self_right]
    exact_mod_cast (show n - 1 + 1 = n by omega)
  have hc1 : (Nat.choose (n + 2) 1 : ℝ) = (n : ℝ) + 2 := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, hc0, mul_one, hc1,
    Nat.add_sub_cancel, Nat.choose_self] at h
  rw [h]
  ring

private lemma coe_convolvedFibSection_two_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    25 * (Nat.fib k : ℝ) ^ 4 * (convolvedFibSection n k 2 : ℝ) =
      ((n * (n + 1) : ℝ) / 2) * (fibSection (n + 4) k : ℝ) +
        (-1 : ℝ) ^ (k - 1) * (n * (n + 4) : ℝ) * (fibSection (n + 2) k : ℝ) +
        (((n + 3) * (n + 4) : ℝ) / 2) * (fibSection n k : ℝ) := by
  have h := coe_convolvedFibSection_eq_sum_fibSection hn hk 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by linarith
  have hc0 : (Nat.choose (n + 1) (n - 1) : ℝ) = ((n * (n + 1) : ℝ) / 2) := by
    have hsym : Nat.choose (n + 1) (n - 1) = Nat.choose ((n - 1) + 2) (n - 1) := by
      congr 1
      omega
    have hnat : ((2 * Nat.choose ((n - 1) + 2) (n - 1) : ℕ) : ℝ) =
        (((n - 1 + 1) * (n - 1 + 2) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_add_two (n - 1)
    rw [hsym]
    push_cast at hnat
    rw [hn1'] at hnat
    linarith
  have hc1 : (Nat.choose (n + 4) 1 : ℝ) = (n : ℝ) + 4 := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  have hc1' : (Nat.choose n (n - 1) : ℝ) = (n : ℝ) := by
    have hsym : Nat.choose n (n - 1) = Nat.choose ((n - 1) + 1) (n - 1) := by
      congr 1
      omega
    rw [hsym, Nat.choose_succ_self_right]
    push_cast
    linarith
  have hc2 : (Nat.choose (n + 4) 2 : ℝ) = (((n + 3) * (n + 4) : ℝ) / 2) := by
    have hsym : Nat.choose (n + 4) 2 = Nat.choose ((n + 2) + 2) (n + 2) := by
      rw [← Nat.choose_symm (by omega : 2 ≤ n + 4)]
      congr 1
    have hnat : ((2 * Nat.choose ((n + 2) + 2) (n + 2) : ℕ) : ℝ) =
        (((n + 2 + 1) * (n + 2 + 2) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_add_two (n + 2)
    rw [hsym]
    push_cast at hnat
    linarith
  have hpow : (5 * (Nat.fib k : ℝ) ^ 2) ^ 2 = 25 * (Nat.fib k : ℝ) ^ 4 := by ring
  rw [hpow] at h
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    show n + 2 - 1 = n + 1 by omega, show n + 2 * 2 = n + 4 by omega, hc0, mul_one, hc1,
    show n + 1 - 1 = n by omega, hc1', show n + 4 - 2 * 1 = n + 2 by omega, hc2,
    show n + 1 - 2 = n - 1 by omega, Nat.choose_self, show n + 4 - 2 * 2 = n by omega,
    show (k - 1) * 2 = 2 * (k - 1) by ring, pow_mul, neg_one_sq, one_pow] at h
  rw [h]
  ring

/-- Convolution identity for $k$-sections of the Fibonacci sequence (`Sequences__1_.tex:536`):
$\sum_{j=0}^{n-1} F_{(j+1)k} F_{(n-j)k} =
\frac{1}{5 F_k}\left(n F_{(n+2)k} + (-1)^{k-1}(n + 2) F_{nk}\right)$ for $k \ge 1$. -/
theorem sum_fibSection_mul_fibSection_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range n, (Nat.fib ((j + 1) * k) : ℝ) * (Nat.fib ((n - j) * k) : ℝ) =
      (1 / (5 * (Nat.fib k : ℝ))) *
        ((n : ℝ) * (Nat.fib ((n + 2) * k) : ℝ) +
          (-1 : ℝ) ^ (k - 1) * (n + 2 : ℝ) * (Nat.fib (n * k) : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hfk_ne : (Nat.fib k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    have hsec : ∀ m : ℕ, (fibSection m k : ℝ) * (Nat.fib k : ℝ) = (Nat.fib (m * k) : ℝ) := by
      intro m
      exact_mod_cast fibSection_mul_fib m k
    have hconv :
        ∑ j ∈ Finset.range n, (Nat.fib ((j + 1) * k) : ℝ) * (Nat.fib ((n - j) * k) : ℝ) =
          (Nat.fib k : ℝ) ^ 2 * (convolvedFibSection n k 1 : ℝ) := by
      rw [convolvedFibSection_succ_right n k 0]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [convolvedFibSection_zero_right, ← hsec]
      ring
    have h1 := coe_convolvedFibSection_one_eq hn hk
    rw [hconv]
    field_simp [hfk_ne]
    calc
      (Nat.fib k : ℝ) ^ 3 * (convolvedFibSection n k 1 : ℝ) * 5
        = (Nat.fib k : ℝ) * (5 * (Nat.fib k : ℝ) ^ 2 * (convolvedFibSection n k 1 : ℝ)) := by
            ring
      _ = (Nat.fib k : ℝ) *
            ((n : ℝ) * (fibSection (n + 2) k : ℝ) +
              (-1 : ℝ) ^ (k - 1) * (n + 2 : ℝ) * (fibSection n k : ℝ)) := by rw [h1]
      _ = (n : ℝ) * ((fibSection (n + 2) k : ℝ) * (Nat.fib k : ℝ)) +
            (-1 : ℝ) ^ (k - 1) * (n + 2 : ℝ) * ((fibSection n k : ℝ) * (Nat.fib k : ℝ)) := by
            ring
      _ = (n : ℝ) * (Nat.fib ((n + 2) * k) : ℝ) +
            (-1 : ℝ) ^ (k - 1) * (n + 2 : ℝ) * (Nat.fib (n * k) : ℝ) := by
            rw [hsec (n + 2), hsec n]

/-- Second-order linear combination convolution identity for $k$-sections of the Fibonacci
sequence (`Sequences__1_.tex:539-542`) for $k \ge 1$. -/
theorem sum_fibSection_mul_linear_fibSection_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range n,
        (Nat.fib ((j + 1) * k) : ℝ) *
          ((n - j : ℝ) * (Nat.fib ((n - j + 2) * k) : ℝ) +
            (-1 : ℝ) ^ (k - 1) * (n - j + 2 : ℝ) * (Nat.fib ((n - j) * k) : ℝ)) =
      (1 / (5 * (Nat.fib k : ℝ))) *
        (((n * (n + 1) : ℝ) / 2) * (Nat.fib ((n + 4) * k) : ℝ) +
          (-1 : ℝ) ^ (k - 1) * (n * (n + 4) : ℝ) * (Nat.fib ((n + 2) * k) : ℝ) +
          (((n + 3) * (n + 4) : ℝ) / 2) * (Nat.fib (n * k) : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hfk_ne : (Nat.fib k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    have hsec : ∀ m : ℕ, (fibSection m k : ℝ) * (Nat.fib k : ℝ) = (Nat.fib (m * k) : ℝ) := by
      intro m
      exact_mod_cast fibSection_mul_fib m k
    have hlhs :
        ∑ j ∈ Finset.range n,
            (Nat.fib ((j + 1) * k) : ℝ) *
              ((n - j : ℝ) * (Nat.fib ((n - j + 2) * k) : ℝ) +
                (-1 : ℝ) ^ (k - 1) * (n - j + 2 : ℝ) * (Nat.fib ((n - j) * k) : ℝ)) =
          5 * (Nat.fib k : ℝ) ^ 4 * (convolvedFibSection n k 2 : ℝ) := by
      rw [convolvedFibSection_succ_right n k 1]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have h1 := coe_convolvedFibSection_one_eq (n := n - j) (by omega) hk
      have hnj : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : j ≤ n)
      have hnj' : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by linarith
      rw [hnj'] at h1
      calc
        (Nat.fib ((j + 1) * k) : ℝ) *
            (((n : ℝ) - (j : ℝ)) * (Nat.fib ((n - j + 2) * k) : ℝ) +
              (-1 : ℝ) ^ (k - 1) * ((n : ℝ) - (j : ℝ) + 2) * (Nat.fib ((n - j) * k) : ℝ))
          = ((fibSection (j + 1) k : ℝ) * (Nat.fib k : ℝ)) *
              (((n : ℝ) - (j : ℝ)) * ((fibSection (n - j + 2) k : ℝ) * (Nat.fib k : ℝ)) +
                (-1 : ℝ) ^ (k - 1) * ((n : ℝ) - (j : ℝ) + 2) *
                  ((fibSection (n - j) k : ℝ) * (Nat.fib k : ℝ))) := by
              rw [hsec (j + 1), hsec (n - j + 2), hsec (n - j)]
        _ = (Nat.fib k : ℝ) ^ 2 * (fibSection (j + 1) k : ℝ) *
              (((n : ℝ) - (j : ℝ)) * (fibSection (n - j + 2) k : ℝ) +
                (-1 : ℝ) ^ (k - 1) * ((n : ℝ) - (j : ℝ) + 2) * (fibSection (n - j) k : ℝ)) := by
              ring
        _ = (Nat.fib k : ℝ) ^ 2 * (fibSection (j + 1) k : ℝ) *
              (5 * (Nat.fib k : ℝ) ^ 2 * (convolvedFibSection (n - j) k 1 : ℝ)) := by
              rw [h1]
        _ = 5 * (Nat.fib k : ℝ) ^ 4 *
              ((fibSection (j + 1) k : ℝ) * (convolvedFibSection (n - j) k 1 : ℝ)) := by
              ring
    have h2 := coe_convolvedFibSection_two_eq hn hk
    rw [hlhs]
    field_simp [hfk_ne]
    calc
      (5 : ℝ) ^ 2 * (Nat.fib k : ℝ) ^ 5 * (convolvedFibSection n k 2 : ℝ) * 2
        = 2 * (Nat.fib k : ℝ) * (25 * (Nat.fib k : ℝ) ^ 4 * (convolvedFibSection n k 2 : ℝ)) := by
            ring
      _ = 2 * (Nat.fib k : ℝ) *
            (((n * (n + 1) : ℝ) / 2) * (fibSection (n + 4) k : ℝ) +
              (-1 : ℝ) ^ (k - 1) * (n * (n + 4) : ℝ) * (fibSection (n + 2) k : ℝ) +
              (((n + 3) * (n + 4) : ℝ) / 2) * (fibSection n k : ℝ)) := by
            rw [h2]
      _ = (n : ℝ) * ((n : ℝ) + 1) * ((fibSection (n + 4) k : ℝ) * (Nat.fib k : ℝ)) +
            2 * (-1 : ℝ) ^ (k - 1) * (n : ℝ) * ((n : ℝ) + 4) *
              ((fibSection (n + 2) k : ℝ) * (Nat.fib k : ℝ)) +
            ((n : ℝ) + 4) * ((n : ℝ) + 3) * ((fibSection n k : ℝ) * (Nat.fib k : ℝ)) := by
            ring
      _ = (n : ℝ) *
            (((n : ℝ) + 1) * (Nat.fib ((n + 4) * k) : ℝ) +
              2 * (-1 : ℝ) ^ (k - 1) * ((n : ℝ) + 4) * (Nat.fib ((n + 2) * k) : ℝ)) +
            ((n : ℝ) + 4) * ((n : ℝ) + 3) * (Nat.fib (n * k) : ℝ) := by
            rw [hsec (n + 4), hsec (n + 2), hsec n]
            ring

/-- Weighted convolution identity for adjacent $k$-sections (`Sequences__1_.tex:546-549`) for
$k \ge 1$. -/
theorem sum_weighted_fibSection_sum_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range n,
        (n - j : ℝ) * (Nat.fib ((j + 1) * k) : ℝ) *
          ((Nat.fib ((n - j + 2) * k) : ℝ) + (-1 : ℝ) ^ (k - 1) * (Nat.fib ((n - j) * k) : ℝ)) =
      (1 / (5 * (Nat.fib k : ℝ))) *
        (((n * (n + 1) : ℝ) / 2) * (Nat.fib ((n + 4) * k) : ℝ) +
          (-1 : ℝ) ^ (k - 1) * (n * (n + 2) : ℝ) * (Nat.fib ((n + 2) * k) : ℝ) +
          ((1 / 2 : ℝ) * ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 4)) * (Nat.fib (n * k) : ℝ)) := by
  have h1 := sum_fibSection_mul_linear_fibSection_eq n hk
  have h2 := sum_fibSection_mul_fibSection_eq n hk
  have hdiff :
      ∑ j ∈ Finset.range n,
          (n - j : ℝ) * (Nat.fib ((j + 1) * k) : ℝ) *
            ((Nat.fib ((n - j + 2) * k) : ℝ) +
              (-1 : ℝ) ^ (k - 1) * (Nat.fib ((n - j) * k) : ℝ)) =
        (∑ j ∈ Finset.range n,
          (Nat.fib ((j + 1) * k) : ℝ) *
            ((n - j : ℝ) * (Nat.fib ((n - j + 2) * k) : ℝ) +
              (-1 : ℝ) ^ (k - 1) * (n - j + 2 : ℝ) * (Nat.fib ((n - j) * k) : ℝ))) -
          2 * (-1 : ℝ) ^ (k - 1) *
            ∑ j ∈ Finset.range n,
              (Nat.fib ((j + 1) * k) : ℝ) * (Nat.fib ((n - j) * k) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsq : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hdiff, h1, h2]
  linear_combination
    -(2 * (n + 2 : ℝ) / (5 * (Nat.fib k : ℝ)) * (Nat.fib (n * k) : ℝ)) * hsq

/-- Convolution identity for Fibonacci numbers in $\mathbb{N}$ (`Sequences__1_.tex:498`):
$5 \sum_{j=0}^{n-1} F_{j+1} F_{n-j} = n F_{n+2} + (n + 2) F_n$. -/
theorem sum_fib_mul_fib_eq (n : ℕ) :
    5 * ∑ j ∈ Finset.range n, Nat.fib (j + 1) * Nat.fib (n - j) =
      n * Nat.fib (n + 2) + (n + 2) * Nat.fib n := by
  have h := sum_fibSection_mul_fibSection_eq n (k := 1) (by omega)
  simp only [mul_one, Nat.fib_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul] at h
  exact_mod_cast (show (5 * ∑ j ∈ Finset.range n, (Nat.fib (j + 1) : ℝ) * (Nat.fib (n - j) : ℝ)) =
      (n : ℝ) * (Nat.fib (n + 2) : ℝ) + ((n + 2 : ℕ) : ℝ) * (Nat.fib n : ℝ) by
    push_cast
    linarith)

/-- Convolution identity for Fibonacci numbers in $\mathbb{R}$ (`Sequences__1_.tex:498`):
$\sum_{j=0}^{n-1} F_{j+1} F_{n-j} = \frac{1}{5}(n F_{n+2} + (n + 2) F_n)$. -/
theorem coe_sum_fib_mul_fib_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, (Nat.fib (j + 1) : ℝ) * (Nat.fib (n - j) : ℝ) =
      (1 / 5 : ℝ) * ((n : ℝ) * (Nat.fib (n + 2) : ℝ) + (n + 2 : ℝ) * (Nat.fib n : ℝ)) := by
  have h := sum_fibSection_mul_fibSection_eq n (k := 1) (by omega)
  simpa using h

/-- Second-order linear combination convolution identity for Fibonacci numbers
(`Sequences__1_.tex:501-504`). -/
theorem sum_fib_mul_linear_fib_eq (n : ℕ) :
    ∑ j ∈ Finset.range n,
        (Nat.fib (j + 1) : ℝ) *
          ((n - j : ℝ) * (Nat.fib (n + 2 - j) : ℝ) + (n + 2 - j : ℝ) * (Nat.fib (n - j) : ℝ)) =
      (1 / 5 : ℝ) *
        (((n * (n + 1) : ℝ) / 2) * (Nat.fib (n + 4) : ℝ) +
          (n * (n + 4) : ℝ) * (Nat.fib (n + 2) : ℝ) +
          (((n + 3) * (n + 4) : ℝ) / 2) * (Nat.fib n : ℝ)) := by
  have h := sum_fibSection_mul_linear_fibSection_eq n (k := 1) (by omega)
  simp only [mul_one, Nat.fib_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul] at h
  have hsum :
      ∑ j ∈ Finset.range n,
          (Nat.fib (j + 1) : ℝ) *
            ((n - j : ℝ) * (Nat.fib (n + 2 - j) : ℝ) + (n + 2 - j : ℝ) * (Nat.fib (n - j) : ℝ)) =
        ∑ j ∈ Finset.range n,
          (Nat.fib (j + 1) : ℝ) *
            (((n : ℝ) - (j : ℝ)) * (Nat.fib (n - j + 2) : ℝ) +
              ((n : ℝ) - (j : ℝ) + 2) * (Nat.fib (n - j) : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hidx : n + 2 - j = n - j + 2 := by omega
    rw [hidx]
    ring
  rw [hsum, h]

/-- Weighted Fibonacci-Lucas convolution identity (`Sequences__1_.tex:508`):
$\sum_{j=0}^{n-1} (n - j) F_{j+1} L_{n+1-j} = \frac{1}{10}(n(5n + 7) F_{n+2} + 2(n + 2) F_n)$. -/
theorem sum_weighted_fib_mul_lucas_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, (n - j : ℝ) * (Nat.fib (j + 1) : ℝ) * (Nat.lucas (n + 1 - j) : ℝ) =
      (1 / 10 : ℝ) *
        ((n * (5 * n + 7) : ℝ) * (Nat.fib (n + 2) : ℝ) + 2 * (n + 2 : ℝ) * (Nat.fib n : ℝ)) := by
  have h := sum_weighted_fibSection_sum_eq n (k := 1) (by omega)
  simp only [mul_one, Nat.fib_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul] at h
  have hsum :
      ∑ j ∈ Finset.range n,
          (n - j : ℝ) * (Nat.fib (j + 1) : ℝ) * (Nat.lucas (n + 1 - j) : ℝ) =
        ∑ j ∈ Finset.range n,
          ((n : ℝ) - (j : ℝ)) * (Nat.fib (j + 1) : ℝ) *
            ((Nat.fib (n - j + 2) : ℝ) + (Nat.fib (n - j) : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hluc : (Nat.lucas (n + 1 - j) : ℝ) =
        (Nat.fib (n - j + 2) : ℝ) + (Nat.fib (n - j) : ℝ) := by
      have hidx : n + 1 - j = (n - j) + 1 := by omega
      rw [hidx, coe_lucas_eq_fib_add_fib (by omega), Nat.add_sub_cancel]
    rw [hluc]
  have hfib4 : (Nat.fib (n + 4) : ℝ) = 3 * (Nat.fib (n + 2) : ℝ) - (Nat.fib n : ℝ) := by
    have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have hnat : Nat.fib (n + 4) + Nat.fib n = 3 * Nat.fib (n + 2) := by omega
    have hcast : ((Nat.fib (n + 4) + Nat.fib n : ℕ) : ℝ) = ((3 * Nat.fib (n + 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  rw [hsum, h, hfib4]
  ring

private lemma sum_range_choose_sub_eq_fib (m : ℕ) :
    ∑ j ∈ Finset.range (m / 2 + 1), Nat.choose (m - j) j = Nat.fib (m + 1) := by
  have hU := chebyshevU_eval_eq_sum ℂ m (Complex.I / 2)
  have hF := coe_fib_eq_chebyshevU (n := m + 1) (by omega)
  push_cast at hF
  rw [add_sub_cancel_right, hU, Finset.mul_sum] at hF
  have hsum :
      ∑ j ∈ Finset.range (m / 2 + 1),
          (-Complex.I) ^ m *
            ((-1 : ℂ) ^ j * (Nat.choose (m - j) j : ℂ) * (2 * (Complex.I / 2)) ^ (m - 2 * j)) =
        ∑ j ∈ Finset.range (m / 2 + 1), (Nat.choose (m - j) j : ℂ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have h2j : (-1 : ℂ) ^ j = Complex.I ^ (2 * j) := by rw [pow_mul, Complex.I_sq]
    have h2i : 2 * (Complex.I / 2) = Complex.I := by ring
    have hi : (-Complex.I) ^ m * (-1 : ℂ) ^ j * (2 * (Complex.I / 2)) ^ (m - 2 * j) = 1 := by
      have hexp : 2 * j + (m - 2 * j) = m := by omega
      have hprod : -Complex.I * Complex.I = 1 := by
        calc
          -Complex.I * Complex.I = -(Complex.I ^ 2) := by ring
          _ = 1 := by rw [Complex.I_sq]; ring
      calc
        (-Complex.I) ^ m * (-1 : ℂ) ^ j * (2 * (Complex.I / 2)) ^ (m - 2 * j)
          = (-Complex.I) ^ m * (Complex.I ^ (2 * j) * Complex.I ^ (m - 2 * j)) := by
              rw [h2j, h2i]
              ring
        _ = (-Complex.I * Complex.I) ^ m := by rw [← pow_add, hexp, ← mul_pow]
        _ = 1 := by rw [hprod, one_pow]
    calc
      (-Complex.I) ^ m *
          ((-1 : ℂ) ^ j * (Nat.choose (m - j) j : ℂ) * (2 * (Complex.I / 2)) ^ (m - 2 * j))
        = ((-Complex.I) ^ m * (-1 : ℂ) ^ j * (2 * (Complex.I / 2)) ^ (m - 2 * j)) *
            (Nat.choose (m - j) j : ℂ) := by ring
      _ = (Nat.choose (m - j) j : ℂ) := by rw [hi, one_mul]
  rw [hsum] at hF
  exact_mod_cast hF.symm

private lemma sum_Icc_mul_choose_sub_step (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 ((m + 2) / 2), j * Nat.choose (m + 2 - j) j) +
        (∑ j ∈ Finset.Icc 1 (m / 2), j * Nat.choose (m - j) j) =
      (m + 1) * Nat.fib (m + 1) := by
  have hs1 : ∑ j ∈ Finset.Icc 1 ((m + 2) / 2), j * Nat.choose (m + 2 - j) j =
      ∑ i ∈ Finset.range (m / 2 + 1), (m + 1 - i) * Nat.choose (m - i) i := by
    have hhalf : (m + 2) / 2 = m / 2 + 1 := by omega
    rw [hhalf]
    change ∑ j ∈ Finset.Ico 1 (m / 2 + 1 + 1), j * Nat.choose (m + 2 - j) j = _
    rw [← Finset.sum_Ico_add (fun j => j * Nat.choose (m + 2 - j) j) 0 (m / 2 + 1) 1,
      Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hcho := Nat.add_one_mul_choose_eq (n := m - i) (k := i)
    have hidx1 : m - i + 1 = m + 1 - i := by omega
    have hidx2 : m + 2 - (1 + i) = m + 1 - i := by omega
    rw [hidx1] at hcho
    rw [hidx2, Nat.add_comm 1 i]
    calc
      (i + 1) * Nat.choose (m + 1 - i) (i + 1) = Nat.choose (m + 1 - i) (i + 1) * (i + 1) := by
          ring
      _ = (m + 1 - i) * Nat.choose (m - i) i := hcho.symm
  have hs2 : ∑ j ∈ Finset.Icc 1 (m / 2), j * Nat.choose (m - j) j =
      ∑ i ∈ Finset.range (m / 2 + 1), i * Nat.choose (m - i) i := by
    rw [Finset.sum_range_succ' (fun i => i * Nat.choose (m - i) i) (m / 2), zero_mul, add_zero]
    change ∑ j ∈ Finset.Ico 1 (m / 2 + 1), j * Nat.choose (m - j) j = _
    rw [← Finset.sum_Ico_add (fun j => j * Nat.choose (m - j) j) 0 (m / 2) 1,
      Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.add_comm]
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  have hsum :
      ∑ i ∈ Finset.range (m / 2 + 1),
          ((m + 1 - i) * Nat.choose (m - i) i + i * Nat.choose (m - i) i) =
        ∑ i ∈ Finset.range (m / 2 + 1), (m + 1) * Nat.choose (m - i) i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [← add_mul, show m + 1 - i + i = m + 1 by omega]
  rw [hsum, ← Finset.mul_sum, sum_range_choose_sub_eq_fib]

private lemma five_mul_sum_Icc_mul_choose_sub (n : ℕ) :
    5 * ∑ j ∈ Finset.Icc 1 (n / 2), j * Nat.choose (n - j) j =
      (n - 1) * Nat.fib (n + 1) + (n + 1) * Nat.fib (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 =>
    have hstep :
        5 * ((∑ j ∈ Finset.Icc 1 ((m + 2) / 2), j * Nat.choose (m + 2 - j) j) +
          (∑ j ∈ Finset.Icc 1 (m / 2), j * Nat.choose (m - j) j)) =
        5 * ((m + 1) * Nat.fib (m + 1)) := by
      rw [sum_Icc_mul_choose_sub_step m]
    rw [mul_add, ih1] at hstep
    rcases eq_or_ne m 0 with rfl | hm_ne
    · simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.fib_one, mul_one, Finset.Icc_self,
        Finset.sum_singleton, Nat.reduceSub, Nat.choose_self, Nat.zero_sub, zero_add] at hstep ⊢
      norm_num [Nat.fib]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
      have hf1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
        rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two, show m - 1 + 1 = m by omega]
      have hf2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      have hf3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      have hm2_sub : m + 2 - 1 = m + 1 := by omega
      have hm2_add : m + 2 + 1 = m + 3 := by omega
      rw [hm2_add, hm2_sub]
      zify [hm1] at hstep hf1 hf2 hf3 ⊢
      linear_combination hstep - ((m : ℤ) + 1) * (hf3 + hf2 - hf1)

/-- Binomial-Fibonacci sum identity (`Sequences__1_.tex:513`) for $n \ge 1$:
$\sum_{j=1}^{\lfloor n/2 \rfloor} j \binom{n - j}{j} =
\frac{1}{5}((n - 1) F_{n+1} + (n + 1) F_{n-1}) = \frac{1}{5}(n L_n - F_n)$. -/
theorem sum_mul_choose_sub_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 (n / 2), (j : ℝ) * (Nat.choose (n - j) j : ℝ) =
        (1 / 5 : ℝ) *
          ((n - 1 : ℝ) * (Nat.fib (n + 1) : ℝ) + (n + 1 : ℝ) * (Nat.fib (n - 1) : ℝ))) ∧
      (∑ j ∈ Finset.Icc 1 (n / 2), (j : ℝ) * (Nat.choose (n - j) j : ℝ) =
        (1 / 5 : ℝ) * ((n : ℝ) * (Nat.lucas n : ℝ) - (Nat.fib n : ℝ))) := by
  have hnat : ((5 * ∑ j ∈ Finset.Icc 1 (n / 2), j * Nat.choose (n - j) j : ℕ) : ℝ) =
      (((n - 1) * Nat.fib (n + 1) + (n + 1) * Nat.fib (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast five_mul_sum_Icc_mul_choose_sub n
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by linarith
  push_cast at hnat
  rw [hn1'] at hnat
  have hfirst :
      ∑ j ∈ Finset.Icc 1 (n / 2), (j : ℝ) * (Nat.choose (n - j) j : ℝ) =
        (1 / 5 : ℝ) *
          ((n - 1 : ℝ) * (Nat.fib (n + 1) : ℝ) + (n + 1 : ℝ) * (Nat.fib (n - 1) : ℝ)) := by
    linarith
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hluc : (Nat.lucas n : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib (n - 1) : ℝ) :=
    coe_lucas_eq_fib_add_fib hn
  have hfib : (Nat.fib n : ℝ) = (Nat.fib (n + 1) : ℝ) - (Nat.fib (n - 1) : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 m, Nat.add_sub_cancel]
    have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hcast : ((Nat.fib (m + 2) : ℕ) : ℝ) = ((Nat.fib m + Nat.fib (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at hcast
    linarith
  rw [hluc, hfib]
  ring

end Papers.arxiv_2603_08636
