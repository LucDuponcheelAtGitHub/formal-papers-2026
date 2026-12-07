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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2603_08636.Defs

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Generating Functions and Chebyshev Derivative Representations

This module formalizes the ordinary generating functions for the Fibonacci sequence $F_n$, the
$k$-sections $\Phi_{n,k}$, the $s$-fold convolved Fibonacci numbers $F_n^{(s)}$, the $s$-fold
convolved $k$-sections $\Phi_{n,k}^{(s)}$, and the $s$-th formal derivatives of the Chebyshev
polynomials of the second kind $U_n^{(s)}$, together with the higher-order linear recurrence
operator $\Lambda_{k,s}$ and the Chebyshev derivative formulas for $\Phi_{n,k}^{(s)}$ and
$F_n^{(s)}$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_08636.fibPowerSeries`,
  `Papers.arxiv_2603_08636.one_sub_X_sub_X_sq_mul_fibPowerSeries`: generating function
  $z / (1 - z - z^2)$ of $F_n$.
- `Papers.arxiv_2603_08636.fibSectionPowerSeries`,
  `Papers.arxiv_2603_08636.charPoly_mul_fibSectionPowerSeries`: generating function
  $z / (1 - L_k z + (-1)^k z^2)$ of $\Phi_{n,k}$.
- `Papers.arxiv_2603_08636.convolvedFibPowerSeries`,
  `Papers.arxiv_2603_08636.one_sub_X_sub_X_sq_pow_mul_convolvedFibPowerSeries`: generating
  function $z / (1 - z - z^2)^{s+1}$ of $F_n^{(s)}$.
- `Papers.arxiv_2603_08636.convolvedFibSectionPowerSeries`,
  `Papers.arxiv_2603_08636.charPoly_pow_mul_convolvedFibSectionPowerSeries`: generating function
  $z / (1 - L_k z + (-1)^k z^2)^{s+1}$ of $\Phi_{n,k}^{(s)}$.
- `Papers.arxiv_2603_08636.sectionRecurrenceForm`,
  `Papers.arxiv_2603_08636.convolvedFibSection_linear_recurrence`: linear recurrence operator
  $\Lambda_{k,s}$ of order $2s + 2$ annihilating $\Phi_{n,k}^{(s)}$.
- `Papers.arxiv_2603_08636.chebyshevUPowerSeries`,
  `Papers.arxiv_2603_08636.chebyshevUDerivPowerSeries`,
  `Papers.arxiv_2603_08636.one_sub_two_C_X_add_X_sq_pow_mul_chebyshevUDerivPowerSeries`:
  generating functions for $U_n(t)$ and $U_{n+s-1}^{(s)}(t)$.
- `Papers.arxiv_2603_08636.coe_convolvedFibSection_eq_chebyshevU_odd`,
  `Papers.arxiv_2603_08636.coe_convolvedFibSection_eq_chebyshevU_even`: Chebyshev derivative
  representations (`\eqref{eq20}`) and specializations (`\eqref{eq8}`–`\eqref{eq12}`).

## Source correspondence

Formalizes Section 2 line 202, Section 3 lines 236–291 (`\eqref{eq8}`–`\eqref{eq12}`), Section 4
lines 369–389 (`\eqref{eq20}`), and Section 5 lines 470–488 of `arXiv:2603.08636v2`
(`Sequences__1_.tex`).

## Formalization Notes

- Equation `\eqref{eq12}` (`Sequences__1_.tex:289`) retains the odd-$k$ factor $(-i)^{n-1}$ in the
  even-$k$ specialization $k = 2$ (evaluating $\Phi_{n,2}^{(s)}$, which equals $F_{2n}$ at
  $s = 0$); `coe_convolvedFibSection_two_eq_chebyshevU` formalizes the corrected identity without
  $(-i)^{n-1}$.
- Line 246 of `Sequences__1_.tex` prints $\hat{f}_0(z) = f(z),\; \hat{f}_1(z) = \hat{f}(z)$;
  `fibSectionPowerSeries_one` and `fibSectionPowerSeries_two` formalize the shifted
  identifications $\hat{f}_1(z) = f(z)$ and $\hat{f}_2(z) = \hat{f}(z)$.
-/

public section

namespace Papers.arxiv_2603_08636

/-! ### Private `PowerSeries` coefficient helpers -/

@[simp]
private lemma coeff_zero_mul {R : Type*} [Semiring R] (p q : PowerSeries R) :
    PowerSeries.coeff 0 (p * q) = PowerSeries.coeff 0 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]

@[simp]
private lemma coeff_zero_pow {R : Type*} [Semiring R] (p : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff 0 (p ^ m) = PowerSeries.coeff 0 p ^ m := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]

private lemma coeff_X_mul_zero {R : Type*} [Semiring R] (p : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * p) = 0 := by
  rw [← pow_one (PowerSeries.X : PowerSeries R), PowerSeries.coeff_X_pow_mul' p 1 0]
  simp

private lemma coeff_X_mul_succ {R : Type*} [Semiring R] (p : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * p) = PowerSeries.coeff n p := by
  simp

private lemma coeff_X_sq_mul_zero {R : Type*} [Semiring R] (p : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X ^ 2 * p) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul' p 2 0]
  simp

@[simp]
private lemma coeff_X_sq_mul_one {R : Type*} [Semiring R] (p : PowerSeries R) :
    PowerSeries.coeff 1 (PowerSeries.X ^ 2 * p) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul' p 2 1]
  simp

@[simp]
private lemma coeff_X_sq_mul_add_two {R : Type*} [Semiring R] (p : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * p) = PowerSeries.coeff n p :=
  PowerSeries.coeff_X_pow_mul p 2 n

private lemma coeff_mul_X_succ {R : Type*} [Semiring R] (p : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (p * PowerSeries.X) = PowerSeries.coeff n p := by
  simp

@[simp]
private lemma coeff_mul_X_sq_add_two {R : Type*} [Semiring R] (p : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 2) (p * PowerSeries.X ^ 2) = PowerSeries.coeff n p :=
  PowerSeries.coeff_mul_X_pow p 2 n

private lemma coeff_C_mul_X_sq {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ 2) = if n = 2 then a else 0 :=
  PowerSeries.coeff_C_mul_X_pow a 2 n

@[simp]
private lemma coeff_C_pow_mul_X_sq {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C a ^ 2 * PowerSeries.X ^ 2) = if n = 2 then a ^ 2 else 0 := by
  rw [← map_pow]
  exact PowerSeries.coeff_C_mul_X_pow (a ^ 2) 2 n

/-! ### Ordinary generating functions for Fibonacci numbers and $k$-sections -/

/-- Ordinary generating function $f(z) = \sum_{n=1}^{\infty} F_n z^n$ of the Fibonacci
sequence (`Sequences__1_.tex:237`). -/
def fibPowerSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n => (Nat.fib n : R)

/-- Unfolding equation for `fibPowerSeries`. -/
theorem fibPowerSeries_def (R : Type*) [Semiring R] :
    fibPowerSeries R = PowerSeries.mk fun n => (Nat.fib n : R) := by
  rw [fibPowerSeries]

@[simp]
theorem coeff_fibPowerSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (fibPowerSeries R) = (Nat.fib n : R) := by
  rw [fibPowerSeries_def, PowerSeries.coeff_mk]

/-- Functional equation $(1 - z - z^2) f(z) = z$ for the Fibonacci generating function
(`Sequences__1_.tex:237`). -/
theorem one_sub_X_sub_X_sq_mul_fibPowerSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * fibPowerSeries R = PowerSeries.X := by
  ext n
  rcases n with _ | _ | m
  · simp
  · simp [sub_mul]
  · simp only [sub_mul, one_mul, map_sub, coeff_X_mul_succ, coeff_X_sq_mul_add_two,
      coeff_fibPowerSeries, PowerSeries.coeff_X, Nat.add_eq_right, Nat.fib_add_two, Nat.cast_add]
    ring_nf
    simp

/-- Ordinary generating function $\hat{f}_k(z) = \sum_{n=1}^{\infty} \Phi_{n,k} z^n$ of the
$k$-section of the Fibonacci sequence (`Sequences__1_.tex:244`). -/
def fibSectionPowerSeries (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => (fibSection n k : R)

/-- Unfolding equation for `fibSectionPowerSeries`. -/
theorem fibSectionPowerSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    fibSectionPowerSeries R k = PowerSeries.mk fun n => (fibSection n k : R) := by
  rw [fibSectionPowerSeries]

@[simp]
theorem coeff_fibSectionPowerSeries (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (fibSectionPowerSeries R k) = (fibSection n k : R) := by
  rw [fibSectionPowerSeries_def, PowerSeries.coeff_mk]

/-- Functional equation $(1 - L_k z + (-1)^k z^2) \hat{f}_k(z) = z$ for the $k$-section
generating function when $k \ge 1$ (`Sequences__1_.tex:244`). -/
theorem charPoly_mul_fibSectionPowerSeries (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - PowerSeries.C (Nat.lucas k : R) * PowerSeries.X +
      PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2) * fibSectionPowerSeries R k =
      PowerSeries.X := by
  ext n
  rcases n with _ | _ | m
  · simp
  · simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul,
      coeff_X_mul_succ, coeff_fibSectionPowerSeries, PowerSeries.coeff_X, fibSection_one hk]
    simp
  · have hrec := congrArg (Int.cast (R := R)) (fibSection_add_two m hk)
    push_cast at hrec
    simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul,
      coeff_X_mul_succ, coeff_X_sq_mul_add_two, coeff_fibSectionPowerSeries, PowerSeries.coeff_X,
      Nat.add_eq_right, hrec]
    ring_nf
    simp

/-- Specialization $k = 2$: $(1 - 3z + z^2) \hat{f}_2(z) = z$ (`Sequences__1_.tex:239`). -/
theorem three_charPoly_mul_fibSectionPowerSeries_two (R : Type*) [CommRing R] :
    (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * fibSectionPowerSeries R 2 =
      PowerSeries.X := by
  have h := charPoly_mul_fibSectionPowerSeries R (k := 2) (by omega)
  have hl2 : PowerSeries.C (Nat.lucas 2 : R) = 3 := by
    rw [Nat.lucas_two, Nat.cast_ofNat, map_ofNat]
  have hneg : PowerSeries.C ((-1 : R) ^ 2) = 1 := by
    rw [neg_one_sq, map_one]
  rwa [hl2, hneg, one_mul] at h

/-- Identification $\hat{f}_1(z) = f(z)$ (`\Phi_{n,1} = F_n`, corrected `Sequences__1_.tex:246`). -/
theorem fibSectionPowerSeries_one (R : Type*) [Semiring R] :
    fibSectionPowerSeries R 1 = fibPowerSeries R := by
  ext n
  simp

/-- Identification $\hat{f}_2(z) = \sum_{n=1}^{\infty} F_{2n} z^n = \hat{f}(z)$
(corrected `Sequences__1_.tex:246`). -/
theorem fibSectionPowerSeries_two (R : Type*) [Semiring R] :
    fibSectionPowerSeries R 2 = PowerSeries.mk fun n => (Nat.fib (2 * n) : R) := by
  ext n
  simp [fibSection_two_right]

/-! ### Generating functions for convolved Fibonacci numbers and convolved $k$-sections -/

/-- Ordinary generating function $\tilde{f}(z) = \sum_{n=1}^{\infty} F_n^{(s)} z^n$ of the
$s$-fold convolved Fibonacci numbers (`Sequences__1_.tex:248`). -/
def convolvedFibPowerSeries (R : Type*) [Semiring R] (s : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => (convolvedFib n s : R)

/-- Unfolding equation for `convolvedFibPowerSeries`. -/
theorem convolvedFibPowerSeries_def (R : Type*) [Semiring R] (s : ℕ) :
    convolvedFibPowerSeries R s = PowerSeries.mk fun n => (convolvedFib n s : R) := by
  rw [convolvedFibPowerSeries]

@[simp]
theorem coeff_convolvedFibPowerSeries (R : Type*) [Semiring R] (s n : ℕ) :
    PowerSeries.coeff n (convolvedFibPowerSeries R s) = (convolvedFib n s : R) := by
  rw [convolvedFibPowerSeries_def, PowerSeries.coeff_mk]

/-- Convolution product identity $f(z) \tilde{f}_s(z) = z \tilde{f}_{s+1}(z)$ for convolved
Fibonacci numbers. -/
theorem fibPowerSeries_mul_convolvedFibPowerSeries (R : Type*) [Semiring R] (s : ℕ) :
    fibPowerSeries R * convolvedFibPowerSeries R s =
      PowerSeries.X * convolvedFibPowerSeries R (s + 1) := by
  ext n
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (fibPowerSeries R) *
          PowerSeries.coeff b (convolvedFibPowerSeries R s)),
      Finset.sum_range_succ', Finset.sum_range_succ]
    simp [convolvedFib_succ_right]

/-- Functional equation $(1 - z - z^2)^{s+1} \sum_{n=1}^{\infty} F_n^{(s)} z^n = z$ for the
$s$-fold convolved Fibonacci generating function (`Sequences__1_.tex:248`). -/
theorem one_sub_X_sub_X_sq_pow_mul_convolvedFibPowerSeries
    (R : Type*) [CommRing R] (s : ℕ) :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ (s + 1) * convolvedFibPowerSeries R s =
      PowerSeries.X := by
  induction s with
  | zero =>
    simpa [convolvedFibPowerSeries_def, fibPowerSeries_def] using
      one_sub_X_sub_X_sq_mul_fibPowerSeries R
  | succ s ih =>
    have hmul :
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ (s + 2) *
            (PowerSeries.X * convolvedFibPowerSeries R (s + 1)) =
          PowerSeries.X * PowerSeries.X := by
      rw [← fibPowerSeries_mul_convolvedFibPowerSeries]
      calc
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ (s + 2) *
            (fibPowerSeries R * convolvedFibPowerSeries R s)
          = ((1 - PowerSeries.X - PowerSeries.X ^ 2) * fibPowerSeries R) *
              ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ (s + 1) *
                convolvedFibPowerSeries R s) := by
            rw [pow_succ']
            ring
        _ = PowerSeries.X * PowerSeries.X := by
            rw [one_sub_X_sub_X_sq_mul_fibPowerSeries, ih]
    ext n
    have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hmul
    simpa [mul_left_comm] using hcoeff

/-- Fourth-order linear recurrence for the once-convolved Fibonacci numbers $F_n^{(1)}$
(`Sequences__1_.tex:202`):
$F_{n+4}^{(1)} = 2 F_{n+3}^{(1)} + F_{n+2}^{(1)} - 2 F_{n+1}^{(1)} - F_n^{(1)}$. -/
theorem convolvedFib_one_add_four (n : ℕ) :
    (convolvedFib (n + 4) 1 : ℤ) =
      2 * (convolvedFib (n + 3) 1 : ℤ) + (convolvedFib (n + 2) 1 : ℤ) -
        2 * (convolvedFib (n + 1) 1 : ℤ) - (convolvedFib n 1 : ℤ) := by
  have h := one_sub_X_sub_X_sq_pow_mul_convolvedFibPowerSeries ℤ 1
  have hpoly :
      (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ 2 =
        1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 +
          2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    ring
  rw [hpoly] at h
  have hcoeff := congrArg (PowerSeries.coeff (n + 4)) h
  have hx1 :
      PowerSeries.coeff (n + 4) (PowerSeries.X * convolvedFibPowerSeries ℤ 1) =
        (convolvedFib (n + 3) 1 : ℤ) := by
    rw [show n + 4 = (n + 3) + 1 by omega, coeff_X_mul_succ, coeff_convolvedFibPowerSeries]
  have hx2 :
      PowerSeries.coeff (n + 4) (PowerSeries.X ^ 2 * convolvedFibPowerSeries ℤ 1) =
        (convolvedFib (n + 2) 1 : ℤ) := by
    rw [show n + 4 = (n + 2) + 2 by omega, coeff_X_sq_mul_add_two, coeff_convolvedFibPowerSeries]
  have hx3 :
      PowerSeries.coeff (n + 4) (PowerSeries.X ^ 3 * convolvedFibPowerSeries ℤ 1) =
        (convolvedFib (n + 1) 1 : ℤ) := by
    rw [show n + 4 = (n + 1) + 3 by omega, PowerSeries.coeff_X_pow_mul,
      coeff_convolvedFibPowerSeries]
  have hx4 :
      PowerSeries.coeff (n + 4) (PowerSeries.X ^ 4 * convolvedFibPowerSeries ℤ 1) =
        (convolvedFib n 1 : ℤ) := by
    rw [PowerSeries.coeff_X_pow_mul, coeff_convolvedFibPowerSeries]
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_ofNat_mul, coeff_convolvedFibPowerSeries, hx1, hx2, hx3, hx4,
    PowerSeries.coeff_X] at hcoeff
  have hne : n + 4 ≠ 1 := by omega
  simp only [hne, ↓reduceIte] at hcoeff
  linarith

/-- Ordinary generating function $f_k^{(s)}(z) = \sum_{n=1}^{\infty} \Phi_{n,k}^{(s)} z^n$ of the
$s$-fold convolved $k$-sections (`Sequences__1_.tex:371`). -/
def convolvedFibSectionPowerSeries (R : Type*) [Semiring R] (k s : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => (convolvedFibSection n k s : R)

/-- Unfolding equation for `convolvedFibSectionPowerSeries`. -/
theorem convolvedFibSectionPowerSeries_def (R : Type*) [Semiring R] (k s : ℕ) :
    convolvedFibSectionPowerSeries R k s =
      PowerSeries.mk fun n => (convolvedFibSection n k s : R) := by
  rw [convolvedFibSectionPowerSeries]

@[simp]
theorem coeff_convolvedFibSectionPowerSeries (R : Type*) [Semiring R] (k s n : ℕ) :
    PowerSeries.coeff n (convolvedFibSectionPowerSeries R k s) =
      (convolvedFibSection n k s : R) := by
  rw [convolvedFibSectionPowerSeries_def, PowerSeries.coeff_mk]

/-- Convolution product identity $\hat{f}_k(z) f_k^{(s)}(z) = z f_k^{(s+1)}(z)$ for convolved
$k$-sections (`Sequences__1_.tex:376`, `380`). -/
theorem fibSectionPowerSeries_mul_convolvedFibSectionPowerSeries
    (R : Type*) [Semiring R] (k s : ℕ) :
    fibSectionPowerSeries R k * convolvedFibSectionPowerSeries R k s =
      PowerSeries.X * convolvedFibSectionPowerSeries R k (s + 1) := by
  ext n
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (fibSectionPowerSeries R k) *
          PowerSeries.coeff b (convolvedFibSectionPowerSeries R k s)),
      Finset.sum_range_succ', Finset.sum_range_succ]
    simp [convolvedFibSection_succ_right]

/-- Functional equation $(1 - L_k z + (-1)^k z^2)^{s+1} f_k^{(s)}(z) = z$ for the $s$-fold
convolved $k$-section generating function when $k \ge 1$ (`Sequences__1_.tex:371`). -/
theorem charPoly_pow_mul_convolvedFibSectionPowerSeries
    (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (1 - PowerSeries.C (Nat.lucas k : R) * PowerSeries.X +
      PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2) ^ (s + 1) *
      convolvedFibSectionPowerSeries R k s = PowerSeries.X := by
  induction s with
  | zero =>
    simpa [convolvedFibSectionPowerSeries_def, fibSectionPowerSeries_def] using
      charPoly_mul_fibSectionPowerSeries R hk
  | succ s ih =>
    set P : PowerSeries R :=
      1 - PowerSeries.C (Nat.lucas k : R) * PowerSeries.X +
        PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2
    have hmul :
        P ^ (s + 2) * (PowerSeries.X * convolvedFibSectionPowerSeries R k (s + 1)) =
          PowerSeries.X * PowerSeries.X := by
      rw [← fibSectionPowerSeries_mul_convolvedFibSectionPowerSeries]
      calc
        P ^ (s + 2) * (fibSectionPowerSeries R k * convolvedFibSectionPowerSeries R k s)
          = (P * fibSectionPowerSeries R k) *
              (P ^ (s + 1) * convolvedFibSectionPowerSeries R k s) := by
            rw [pow_succ']
            ring
        _ = PowerSeries.X * PowerSeries.X := by
            rw [charPoly_mul_fibSectionPowerSeries R hk, ih]
    ext n
    have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hmul
    simpa [mul_left_comm] using hcoeff

/-! ### Higher-order linear recurrence operator $\Lambda_{k,s}$ -/

/-- Coefficients of $(1 - L_k z + (-1)^k z^2)^{s+1}$ vanish in degrees $m \ge 2s + 3$. -/
private lemma coeff_charPoly_pow_eq_zero (R : Type*) [CommRing R] (k s m : ℕ)
    (hm : 2 * s + 3 ≤ m) :
    PowerSeries.coeff m
      ((1 - PowerSeries.C (Nat.lucas k : R) * PowerSeries.X +
        PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2) ^ (s + 1)) = 0 := by
  induction s generalizing m with
  | zero =>
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
    have h0 : d + 3 ≠ 0 := by omega
    have h1 : d + 3 ≠ 1 := by omega
    have h2 : d + 3 ≠ 2 := by omega
    rw [pow_one, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, coeff_C_mul_X_sq, ite_eq_right_iff.mpr (fun h => absurd h h0),
      ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2)]
    ring
  | succ s ih =>
    set P : PowerSeries R :=
      1 - PowerSeries.C (Nat.lucas k : R) * PowerSeries.X +
        PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2
    rw [pow_succ]
    change PowerSeries.coeff m
      (P ^ (s + 1) *
        (1 - PowerSeries.C (Nat.lucas k : R) * PowerSeries.X +
          PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2)) = 0
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub]
    obtain ⟨d1, rfl⟩ : ∃ d1, m = d1 + 1 := ⟨m - 1, by omega⟩
    obtain ⟨d2, hd2⟩ : ∃ d2, d1 + 1 = d2 + 2 := ⟨d1 - 1, by omega⟩
    have h0 : PowerSeries.coeff (d1 + 1) (P ^ (s + 1)) = 0 := ih (d1 + 1) (by omega)
    have h1 :
        PowerSeries.coeff (d1 + 1)
          (P ^ (s + 1) * PowerSeries.C (Nat.lucas k : R) * PowerSeries.X) = 0 := by
      rw [coeff_mul_X_succ, PowerSeries.coeff_mul_C, ih d1 (by omega), zero_mul]
    have h2 :
        PowerSeries.coeff (d1 + 1)
          (P ^ (s + 1) * PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2) = 0 := by
      rw [hd2, coeff_mul_X_sq_add_two, PowerSeries.coeff_mul_C, ih d2 (by omega), zero_mul]
    rw [h0, h1, h2]
    ring

/-- The linear recurrence form $\Lambda_{k,s}$ associated with the characteristic polynomial
$(1 - L_k z + (-1)^k z^2)^{s+1}$ (`Sequences__1_.tex:484`), given by
$\Lambda_{k,s}(y_0, y_1, \dots, y_{2s+2}) =
\sum_{m=0}^{2s+2} [z^m](1 - L_k z + (-1)^k z^2)^{s+1} y_m$. -/
noncomputable def sectionRecurrenceForm (R : Type*) [CommRing R] (k s : ℕ) (y : ℕ → R) : R :=
  ∑ m ∈ Finset.range (2 * s + 3),
    PowerSeries.coeff m
      ((1 - PowerSeries.C (Nat.lucas k : R) * PowerSeries.X +
        PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2) ^ (s + 1)) * y m

/-- Unfolding equation for `sectionRecurrenceForm`. -/
theorem sectionRecurrenceForm_def (R : Type*) [CommRing R] (k s : ℕ) (y : ℕ → R) :
    sectionRecurrenceForm R k s y =
      ∑ m ∈ Finset.range (2 * s + 3),
        PowerSeries.coeff m
          ((1 - PowerSeries.C (Nat.lucas k : R) * PowerSeries.X +
            PowerSeries.C ((-1 : R) ^ k) * PowerSeries.X ^ 2) ^ (s + 1)) * y m := by
  rw [sectionRecurrenceForm]

/-- Higher-order linear recurrence of order $2s + 2$ satisfied by the convolved $k$-sections
$\Phi_{n,k}^{(s)}$ for all $k \ge 1$ and $n, s \ge 0$ (`Sequences__1_.tex:484-488`). -/
theorem convolvedFibSection_linear_recurrence {k : ℕ} (hk : 1 ≤ k) (s n : ℕ) :
    ∑ m ∈ Finset.range (2 * s + 3),
      PowerSeries.coeff m
        ((1 - PowerSeries.C (Nat.lucas k : ℤ) * PowerSeries.X +
          PowerSeries.C ((-1 : ℤ) ^ k) * PowerSeries.X ^ 2) ^ (s + 1)) *
        (convolvedFibSection (n + 2 * s + 2 - m) k s : ℤ) = 0 := by
  have h := congrArg (PowerSeries.coeff (n + 2 * s + 2))
    (charPoly_pow_mul_convolvedFibSectionPowerSeries ℤ hk s)
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b =>
        PowerSeries.coeff a
            ((1 - PowerSeries.C (Nat.lucas k : ℤ) * PowerSeries.X +
              PowerSeries.C ((-1 : ℤ) ^ k) * PowerSeries.X ^ 2) ^ (s + 1)) *
          PowerSeries.coeff b (convolvedFibSectionPowerSeries ℤ k s))] at h
  have hne : n + 2 * s + 2 ≠ 1 := by omega
  simp only [coeff_convolvedFibSectionPowerSeries, PowerSeries.coeff_X, hne, ↓reduceIte] at h
  rw [← h, Nat.succ_eq_add_one]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m _ hm_not
  rw [Finset.mem_range] at hm_not
  push Not at hm_not
  rw [coeff_charPoly_pow_eq_zero ℤ k s m hm_not, zero_mul]

/-- The linear recurrence form $\Lambda_{k,s}$ annihilates the shifted window
$m \mapsto \Phi_{n + 2s + 2 - m, k}^{(s)}$ (`Sequences__1_.tex:487`). -/
theorem sectionRecurrenceForm_convolvedFibSection_eq_zero {k : ℕ} (hk : 1 ≤ k) (s n : ℕ) :
    sectionRecurrenceForm ℤ k s (fun m => (convolvedFibSection (n + 2 * s + 2 - m) k s : ℤ)) =
      0 := by
  rw [sectionRecurrenceForm_def]
  exact convolvedFibSection_linear_recurrence hk s n

/-! ### Chebyshev polynomial generating functions and derivative representations -/

/-- Upper bound $\deg U_m \le m$ over any commutative ring $R$. -/
private lemma natDegree_chebyshevU_le (R : Type*) [CommRing R] (m : ℕ) :
    (Polynomial.Chebyshev.U R m).natDegree ≤ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.cast_one, Polynomial.Chebyshev.U_one]
    exact le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_le])
  | more m ih1 ih2 =>
    have hrec :
        Polynomial.Chebyshev.U R (m + 2 : ℕ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U R (m + 1 : ℕ) -
            Polynomial.Chebyshev.U R (m : ℕ) := by
      have h := Polynomial.Chebyshev.U_add_two R (m : ℤ)
      simp [Nat.cast_add] at h ⊢
    rw [hrec]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans ih1 (by omega)))
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h2x : (2 * Polynomial.X : Polynomial R).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_le])
    omega

/-- Any $(m + 1)$-st formal derivative of $U_m$ vanishes over any commutative ring $R$. -/
private lemma iterate_derivative_chebyshevU_eq_zero (R : Type*) [CommRing R] (m : ℕ) :
    Polynomial.derivative^[m + 1] (Polynomial.Chebyshev.U R m) = 0 :=
  Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le (natDegree_chebyshevU_le R m))

/-- Differentiated three-term recurrence for Chebyshev polynomials of the second kind:
$U_{m+2}^{(s+1)} = 2 X U_{m+1}^{(s+1)} + 2(s + 1) U_{m+1}^{(s)} - U_m^{(s+1)}$. -/
private lemma iterate_derivative_chebyshevU_add_two (R : Type*) [CommRing R] (m s : ℕ) :
    Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U R (m + 2 : ℕ)) =
      2 * Polynomial.X * Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U R (m + 1 : ℕ)) +
        2 * (s + 1 : Polynomial R) *
          Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (m + 1 : ℕ)) -
        Polynomial.derivative^[s + 1] (Polynomial.Chebyshev.U R (m : ℕ)) := by
  have hrec :
      Polynomial.Chebyshev.U R (m + 2 : ℕ) =
        ((2 : ℕ) : Polynomial R) * (Polynomial.X * Polynomial.Chebyshev.U R (m + 1 : ℕ)) -
          Polynomial.Chebyshev.U R (m : ℕ) := by
    have h := Polynomial.Chebyshev.U_add_two R (m : ℤ)
    have h' :
        Polynomial.Chebyshev.U R (m + 2 : ℕ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U R (m + 1 : ℕ) -
            Polynomial.Chebyshev.U R (m : ℕ) := by
      simp [Nat.cast_add] at h ⊢
    rw [h']
    push_cast
    ring
  rw [hrec, Polynomial.iterate_derivative_sub, Polynomial.iterate_derivative_natCast_mul,
    Polynomial.iterate_derivative_X_mul]
  push_cast
  ring

/-- Ordinary generating function $g(z, t) = \sum_{n=0}^{\infty} U_n(t) z^n$ of the Chebyshev
polynomials of the second kind (`Sequences__1_.tex:252`). -/
noncomputable def chebyshevUPowerSeries (R : Type*) [CommRing R] (t : R) : PowerSeries R :=
  PowerSeries.mk fun n => (Polynomial.Chebyshev.U R n).eval t

/-- Unfolding equation for `chebyshevUPowerSeries`. -/
theorem chebyshevUPowerSeries_def (R : Type*) [CommRing R] (t : R) :
    chebyshevUPowerSeries R t = PowerSeries.mk fun n => (Polynomial.Chebyshev.U R n).eval t := by
  rw [chebyshevUPowerSeries]

@[simp]
theorem coeff_chebyshevUPowerSeries (R : Type*) [CommRing R] (t : R) (n : ℕ) :
    PowerSeries.coeff n (chebyshevUPowerSeries R t) = (Polynomial.Chebyshev.U R n).eval t := by
  rw [chebyshevUPowerSeries_def, PowerSeries.coeff_mk]

/-- Functional equation $(1 - 2tz + z^2) g(z, t) = 1$ for the Chebyshev polynomial generating
function (`Sequences__1_.tex:252`). -/
theorem one_sub_two_C_X_add_X_sq_mul_chebyshevUPowerSeries (R : Type*) [CommRing R] (t : R) :
    (1 - 2 * PowerSeries.C t * PowerSeries.X + PowerSeries.X ^ 2) *
      chebyshevUPowerSeries R t = 1 := by
  ext n
  rcases n with _ | _ | m
  · simp
  · simp [add_mul, sub_mul, mul_assoc]
  · have hrec :
        Polynomial.Chebyshev.U R (m + 2 : ℕ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U R (m + 1 : ℕ) -
            Polynomial.Chebyshev.U R (m : ℕ) := by
      have h := Polynomial.Chebyshev.U_add_two R (m : ℤ)
      simp [Nat.cast_add] at h ⊢
    have heval :
        (Polynomial.Chebyshev.U R (m + 2 : ℕ)).eval t =
          2 * t * (Polynomial.Chebyshev.U R (m + 1 : ℕ)).eval t -
            (Polynomial.Chebyshev.U R (m : ℕ)).eval t := by
      rw [hrec]
      simp
    simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C_mul, coeff_X_mul_succ,
      coeff_X_sq_mul_add_two, coeff_chebyshevUPowerSeries, PowerSeries.coeff_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, heval]
    ring

/-- Shifted generating function $\sum_{j=1}^{\infty} U_{j+s-1}^{(s)}(t) z^j$ of the $s$-th
formal derivatives of Chebyshev polynomials of the second kind (`Sequences__1_.tex:281`). -/
noncomputable def chebyshevUDerivPowerSeries (R : Type*) [CommRing R] (t : R) (s : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | j + 1 => (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (j + s))).eval t

/-- Unfolding equation for `chebyshevUDerivPowerSeries`. -/
theorem chebyshevUDerivPowerSeries_def (R : Type*) [CommRing R] (t : R) (s : ℕ) :
    chebyshevUDerivPowerSeries R t s =
      PowerSeries.mk fun n =>
        match n with
        | 0 => 0
        | j + 1 => (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (j + s))).eval t := by
  rfl

@[simp]
theorem coeff_chebyshevUDerivPowerSeries_zero (R : Type*) [CommRing R] (t : R) (s : ℕ) :
    PowerSeries.coeff 0 (chebyshevUDerivPowerSeries R t s) = 0 := by
  rw [chebyshevUDerivPowerSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem coeff_chebyshevUDerivPowerSeries_succ (R : Type*) [CommRing R] (t : R) (s j : ℕ) :
    PowerSeries.coeff (j + 1) (chebyshevUDerivPowerSeries R t s) =
      (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (j + s))).eval t := by
  rw [chebyshevUDerivPowerSeries_def, PowerSeries.coeff_mk]

/-- Inductive recurrence $(1 - 2tz + z^2) D_{s+1}(z, t) = 2(s+1) D_s(z, t)$ for the Chebyshev
derivative generating functions. -/
theorem one_sub_two_C_X_add_X_sq_mul_chebyshevUDerivPowerSeries_succ
    (R : Type*) [CommRing R] (t : R) (s : ℕ) :
    (1 - 2 * PowerSeries.C t * PowerSeries.X + PowerSeries.X ^ 2) *
        chebyshevUDerivPowerSeries R t (s + 1) =
      PowerSeries.C (2 * (s + 1 : R)) * chebyshevUDerivPowerSeries R t s := by
  ext n
  rcases n with _ | _ | _ | m
  · simp
  · simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C_mul, coeff_X_mul_succ,
      coeff_X_sq_mul_one, coeff_chebyshevUDerivPowerSeries_succ,
      coeff_chebyshevUDerivPowerSeries_zero, zero_add, sub_zero, mul_zero]
    cases s with
    | zero =>
      have hu1 : ((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = (1 : ℤ) := by norm_num
      rw [hu1, Polynomial.Chebyshev.U_one]
      simp
    | succ s =>
      have hrec := iterate_derivative_chebyshevU_add_two R s (s + 1)
      have hz1 := iterate_derivative_chebyshevU_eq_zero R (s + 1)
      have hz2 :
          Polynomial.derivative^[s + 1 + 1] (Polynomial.Chebyshev.U R (s : ℕ)) = 0 := by
        rw [Function.iterate_succ_apply' Polynomial.derivative (s + 1),
          iterate_derivative_chebyshevU_eq_zero R s, Polynomial.derivative_zero]
      rw [hz1, hz2] at hrec
      have heval := congrArg (Polynomial.eval t) hrec
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_natCast, Polynomial.eval_one, mul_zero, zero_add, sub_zero] at heval
      have h0s : ((0 : ℕ) : ℤ) + ((s + 1 + 1 : ℕ) : ℤ) = ((s + 2 : ℕ) : ℤ) := by push_cast; ring
      have h0s1 : ((0 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h0s, h0s1, heval]
      ring
  · have hrec := iterate_derivative_chebyshevU_add_two R s s
    rw [iterate_derivative_chebyshevU_eq_zero R s] at hrec
    have heval := congrArg (Polynomial.eval t) hrec
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_natCast, Polynomial.eval_one, sub_zero] at heval
    simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C_mul, coeff_X_mul_succ,
      coeff_X_sq_mul_add_two, coeff_chebyshevUDerivPowerSeries_succ,
      coeff_chebyshevUDerivPowerSeries_zero, zero_add]
    have hs2 : ((1 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) = ((s + 2 : ℕ) : ℤ) := by push_cast; ring
    have hs1 : ((0 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) := by push_cast; ring
    have hs0 : ((1 : ℕ) : ℤ) + (s : ℤ) = ((s + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hs2, hs1, hs0, heval]
    ring
  · have hrec := iterate_derivative_chebyshevU_add_two R (m + s + 1) s
    have heval := congrArg (Polynomial.eval t) hrec
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.eval_one] at heval
    simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C_mul, coeff_X_mul_succ,
      coeff_X_sq_mul_add_two, coeff_chebyshevUDerivPowerSeries_succ]
    have ha : ((m + 2 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) = ((m + s + 1 + 2 : ℕ) : ℤ) := by
      push_cast; ring
    have hb : ((m + 1 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) = ((m + s + 1 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hc : ((m : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) = ((m + s + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hd : ((m + 2 : ℕ) : ℤ) + (s : ℤ) = ((m + s + 1 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [ha, hb, hc, hd, heval]
    ring

/-- Closed-form generating function identity (`Sequences__1_.tex:281`):
$(1 - 2tz + z^2)^{s+1} \sum_{j=1}^{\infty} U_{j+s-1}^{(s)}(t) z^j = 2^s s! z$. -/
theorem one_sub_two_C_X_add_X_sq_pow_mul_chebyshevUDerivPowerSeries
    (R : Type*) [CommRing R] (t : R) (s : ℕ) :
    (1 - 2 * PowerSeries.C t * PowerSeries.X + PowerSeries.X ^ 2) ^ (s + 1) *
        chebyshevUDerivPowerSeries R t s =
      PowerSeries.C ((2 : R) ^ s * (Nat.factorial s : R)) * PowerSeries.X := by
  induction s with
  | zero =>
    have hd0 :
        chebyshevUDerivPowerSeries R t 0 = PowerSeries.X * chebyshevUPowerSeries R t := by
      ext n
      rcases n with _ | j <;> simp
    rw [hd0, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, map_one, one_mul, pow_one,
      mul_comm PowerSeries.X, ← mul_assoc,
      one_sub_two_C_X_add_X_sq_mul_chebyshevUPowerSeries, one_mul]
  | succ s ih =>
    set Q : PowerSeries R := 1 - 2 * PowerSeries.C t * PowerSeries.X + PowerSeries.X ^ 2
    calc
      Q ^ (s + 2) * chebyshevUDerivPowerSeries R t (s + 1)
        = Q ^ (s + 1) * (Q * chebyshevUDerivPowerSeries R t (s + 1)) := by
          rw [pow_succ]
          ring
      _ = Q ^ (s + 1) * (PowerSeries.C (2 * (s + 1 : R)) * chebyshevUDerivPowerSeries R t s) := by
          rw [one_sub_two_C_X_add_X_sq_mul_chebyshevUDerivPowerSeries_succ]
      _ = PowerSeries.C (2 * (s + 1 : R)) * (Q ^ (s + 1) * chebyshevUDerivPowerSeries R t s) := by
          ring
      _ = PowerSeries.C (2 * (s + 1 : R)) *
            (PowerSeries.C ((2 : R) ^ s * (Nat.factorial s : R)) * PowerSeries.X) := by
          rw [ih]
      _ = PowerSeries.C ((2 : R) ^ (s + 1) * (Nat.factorial (s + 1) : R)) * PowerSeries.X := by
          rw [← mul_assoc, ← map_mul]
          congr 2
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring

/-! ### Chebyshev derivative representations of $\Phi_{n,k}^{(s)}$ and $F_n^{(s)}$ -/

/-- Substitution $F(z) \mapsto F(c z)$ on formal power series over a commutative semiring. -/
private noncomputable def scalePowerSeries {R : Type*} [CommSemiring R] (c : R)
    (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => c ^ n * PowerSeries.coeff n f

@[simp]
private lemma coeff_scalePowerSeries {R : Type*} [CommSemiring R] (c : R) (f : PowerSeries R)
    (n : ℕ) :
    PowerSeries.coeff n (scalePowerSeries c f) = c ^ n * PowerSeries.coeff n f := by
  rw [scalePowerSeries, PowerSeries.coeff_mk]

private lemma scalePowerSeries_mul {R : Type*} [CommSemiring R] (c : R) (f g : PowerSeries R) :
    scalePowerSeries c (f * g) = scalePowerSeries c f * scalePowerSeries c g := by
  ext n
  simp only [coeff_scalePowerSeries, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

private lemma scalePowerSeries_pow {R : Type*} [CommSemiring R] (c : R) (f : PowerSeries R)
    (m : ℕ) :
    scalePowerSeries c (f ^ m) = (scalePowerSeries c f) ^ m := by
  induction m with
  | zero =>
    ext n
    rcases n with _ | n
    · simp
    · simp
  | succ m ih =>
    rw [pow_succ, scalePowerSeries_mul, ih, pow_succ]

private lemma scalePowerSeries_chebyshevQuad {R : Type*} [CommRing R] (c t : R) :
    scalePowerSeries c (1 - 2 * PowerSeries.C t * PowerSeries.X + PowerSeries.X ^ 2) =
      1 - PowerSeries.C (2 * t * c) * PowerSeries.X +
        PowerSeries.C (c ^ 2) * PowerSeries.X ^ 2 := by
  have h2 : (2 : PowerSeries R) * PowerSeries.C t = PowerSeries.C (2 * t) := by
    rw [← map_ofNat (PowerSeries.C (R := R)) 2, ← map_mul]
  rw [h2]
  ext n
  rcases n with _ | _ | _ | m
  · simp
  · simp [PowerSeries.coeff_X_pow]
    ring
  · simp [PowerSeries.coeff_X_pow]
  · simp only [coeff_scalePowerSeries, map_add, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp

/-- Representation of convolved $k$-sections $\Phi_{n,k}^{(s)}$ for odd $k$ in terms of the $s$-th
derivative of the Chebyshev polynomial $U_{n+s-1}$ (`\eqref{eq20}`, odd $k$). -/
theorem coe_convolvedFibSection_eq_chebyshevU_odd {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k) (s : ℕ) :
    (convolvedFibSection n k s : ℂ) =
      ((-Complex.I) ^ (n - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
          ((Complex.I / 2) * (Nat.lucas k : ℂ)) := by
  set t : ℂ := (Complex.I / 2) * (Nat.lucas k : ℂ)
  set c : ℂ := -Complex.I
  set Q : PowerSeries ℂ :=
    1 - PowerSeries.C (Nat.lucas k : ℂ) * PowerSeries.X +
      PowerSeries.C ((-1 : ℂ) ^ k) * PowerSeries.X ^ 2
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hk)
  have hQ_scale :
      scalePowerSeries c (1 - 2 * PowerSeries.C t * PowerSeries.X + PowerSeries.X ^ 2) = Q := by
    rw [scalePowerSeries_chebyshevQuad]
    have h2tc : 2 * t * c = (Nat.lucas k : ℂ) := by
      dsimp [t, c]
      calc
        2 * (Complex.I / 2 * (Nat.lucas k : ℂ)) * -Complex.I
          = -(Complex.I ^ 2) * (Nat.lucas k : ℂ) := by ring
        _ = (Nat.lucas k : ℂ) := by
          rw [Complex.I_sq]
          ring
    have hc2 : c ^ 2 = (-1 : ℂ) ^ k := by
      dsimp [c]
      rw [Odd.neg_one_pow hk, neg_sq, Complex.I_sq]
    rw [h2tc, hc2]
  have hscaled := congrArg (scalePowerSeries c)
    (one_sub_two_C_X_add_X_sq_pow_mul_chebyshevUDerivPowerSeries ℂ t s)
  rw [scalePowerSeries_mul, scalePowerSeries_pow, hQ_scale] at hscaled
  have hrhs :
      scalePowerSeries c (PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ)) * PowerSeries.X) =
        PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c) * PowerSeries.X := by
    ext m
    rcases m with _ | _ | m
    · simp
    · simp [pow_one, mul_comm, mul_left_comm]
    · rw [show m + 1 + 1 = m + 2 by omega]
      have h1 :
          PowerSeries.coeff (m + 2)
            (PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ)) * PowerSeries.X) = 0 := by
        rw [coeff_mul_X_succ, PowerSeries.coeff_C]
        simp
      have h2 :
          PowerSeries.coeff (m + 2)
            (PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c) * PowerSeries.X) = 0 := by
        rw [coeff_mul_X_succ, PowerSeries.coeff_C]
        simp
      rw [coeff_scalePowerSeries, h1, h2]
      ring
  rw [hrhs] at hscaled
  have hleft :
      Q ^ (s + 1) *
          (PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c) *
            convolvedFibSectionPowerSeries ℂ k s) =
        PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c) * PowerSeries.X := by
    calc
      Q ^ (s + 1) *
          (PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c) *
            convolvedFibSectionPowerSeries ℂ k s)
        = PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c) *
            (Q ^ (s + 1) * convolvedFibSectionPowerSeries ℂ k s) := by ring
      _ = PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c) * PowerSeries.X := by
          rw [charPoly_pow_mul_convolvedFibSectionPowerSeries ℂ hk1 s]
  have hunit : IsUnit (Q ^ (s + 1)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [Q]
  have hseries :
      PowerSeries.C ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c) *
          convolvedFibSectionPowerSeries ℂ k s =
        scalePowerSeries c (chebyshevUDerivPowerSeries ℂ t s) :=
    hunit.mul_left_cancel (hleft.trans hscaled.symm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hseries
  simp only [PowerSeries.coeff_C_mul, coeff_convolvedFibSectionPowerSeries,
    coeff_scalePowerSeries, coeff_chebyshevUDerivPowerSeries_succ] at hcoeff
  have hpow : c ^ (m + 1) = c * c ^ m := by rw [pow_succ']
  rw [hpow] at hcoeff
  have hc_ne : c ≠ 0 := by simp [c]
  have hden_ne : (2 : ℂ) ^ s * (Nat.factorial s : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero s two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
  have hmul_eq :
      (2 : ℂ) ^ s * (Nat.factorial s : ℂ) * (convolvedFibSection (m + 1) k s : ℂ) =
        c ^ m * (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (m + s))).eval t := by
    apply mul_left_cancel₀ hc_ne
    calc
      c * ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * (convolvedFibSection (m + 1) k s : ℂ))
        = (2 : ℂ) ^ s * (Nat.factorial s : ℂ) * c * (convolvedFibSection (m + 1) k s : ℂ) := by
          ring
      _ = c * c ^ m *
            (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (m + s))).eval t := hcoeff
      _ = c * (c ^ m *
            (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (m + s))).eval t) := by
          ring
  have hidx1 : m + 1 - 1 = m := by omega
  have hidx2 : ((m + 1 : ℕ) : ℤ) + (s : ℤ) - 1 = ((m + s : ℕ) : ℤ) := by push_cast; ring
  rw [hidx1, hidx2]
  calc
    (convolvedFibSection (m + 1) k s : ℂ)
      = ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))⁻¹ *
          ((2 : ℂ) ^ s * (Nat.factorial s : ℂ) * (convolvedFibSection (m + 1) k s : ℂ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
    _ = ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))⁻¹ *
          (c ^ m * (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (m + s))).eval t) := by
        rw [hmul_eq]
    _ = c ^ m / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ)) *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (m + s))).eval t := by
        rw [div_eq_mul_inv]
        ring

/-- Representation of convolved $k$-sections $\Phi_{n,k}^{(s)}$ for even $k \ge 1$ in terms of the
$s$-th derivative of the Chebyshev polynomial $U_{n+s-1}$ over any characteristic-zero field
(`\eqref{eq20}`, even $k$). -/
theorem coe_convolvedFibSection_eq_chebyshevU_even {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk : Even k) (s : ℕ) :
    (convolvedFibSection n k s : K) =
      (1 / ((2 : K) ^ s * (Nat.factorial s : K))) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval
          ((1 / 2 : K) * (Nat.lucas k : K)) := by
  set Q : PowerSeries K :=
    1 - PowerSeries.C (Nat.lucas k : K) * PowerSeries.X +
      PowerSeries.C ((-1 : K) ^ k) * PowerSeries.X ^ 2
  have hQ_eq :
      1 - 2 * PowerSeries.C ((1 / 2 : K) * (Nat.lucas k : K)) * PowerSeries.X +
        PowerSeries.X ^ 2 = Q := by
    dsimp [Q]
    have h2 : (2 : K) * ((1 / 2 : K) * (Nat.lucas k : K)) = (Nat.lucas k : K) := by ring
    rw [← map_ofNat (PowerSeries.C (R := K)) 2, ← map_mul, h2, Even.neg_one_pow hk, map_one,
      one_mul]
  have hright := one_sub_two_C_X_add_X_sq_pow_mul_chebyshevUDerivPowerSeries K
    ((1 / 2 : K) * (Nat.lucas k : K)) s
  rw [hQ_eq] at hright
  have hleft :
      Q ^ (s + 1) *
          (PowerSeries.C ((2 : K) ^ s * (Nat.factorial s : K)) *
            convolvedFibSectionPowerSeries K k s) =
        PowerSeries.C ((2 : K) ^ s * (Nat.factorial s : K)) * PowerSeries.X := by
    calc
      Q ^ (s + 1) *
          (PowerSeries.C ((2 : K) ^ s * (Nat.factorial s : K)) *
            convolvedFibSectionPowerSeries K k s)
        = PowerSeries.C ((2 : K) ^ s * (Nat.factorial s : K)) *
            (Q ^ (s + 1) * convolvedFibSectionPowerSeries K k s) := by ring
      _ = PowerSeries.C ((2 : K) ^ s * (Nat.factorial s : K)) * PowerSeries.X := by
          rw [charPoly_pow_mul_convolvedFibSectionPowerSeries K hk1 s]
  have hunit : IsUnit (Q ^ (s + 1)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [Q]
  have hseries :
      PowerSeries.C ((2 : K) ^ s * (Nat.factorial s : K)) *
          convolvedFibSectionPowerSeries K k s =
        chebyshevUDerivPowerSeries K ((1 / 2 : K) * (Nat.lucas k : K)) s :=
    hunit.mul_left_cancel (hleft.trans hright.symm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hseries
  simp only [PowerSeries.coeff_C_mul, coeff_convolvedFibSectionPowerSeries,
    coeff_chebyshevUDerivPowerSeries_succ] at hcoeff
  have hden_ne : (2 : K) ^ s * (Nat.factorial s : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero s two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
  have hidx : ((m + 1 : ℕ) : ℤ) + (s : ℤ) - 1 = ((m + s : ℕ) : ℤ) := by push_cast; ring
  rw [hidx, one_div]
  calc
    (convolvedFibSection (m + 1) k s : K)
      = ((2 : K) ^ s * (Nat.factorial s : K))⁻¹ *
          ((2 : K) ^ s * (Nat.factorial s : K) * (convolvedFibSection (m + 1) k s : K)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
    _ = ((2 : K) ^ s * (Nat.factorial s : K))⁻¹ *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (m + s))).eval
            ((1 / 2 : K) * (Nat.lucas k : K)) := by
        rw [hcoeff]

/-- Representation of convolved Fibonacci numbers $F_n^{(s)}$ in terms of derivatives of Chebyshev
polynomials (`\eqref{eq11}`, $k = 1$ specialization). -/
theorem coe_convolvedFib_eq_chebyshevU {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (convolvedFib n s : ℂ) =
      ((-Complex.I) ^ (n - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
          (Complex.I / 2) := by
  have h := coe_convolvedFibSection_eq_chebyshevU_odd hn odd_one s
  simpa [convolvedFibSection_one_mid, Nat.lucas_one] using h

/-- Corrected representation of convolved $2$-sections $\Phi_{n,2}^{(s)}$
(repaired `\eqref{eq12}`, $k = 2$ specialization; agrees with $F_{2n}$ at $s = 0$). -/
theorem coe_convolvedFibSection_two_eq_chebyshevU {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (convolvedFibSection n 2 s : K) =
      (1 / ((2 : K) ^ s * (Nat.factorial s : K))) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U K (n + s - 1))).eval (3 / 2 : K) := by
  have h := coe_convolvedFibSection_eq_chebyshevU_even (K := K) hn (by omega) even_two s
  have hl2 : (Nat.lucas 2 : K) = 3 := by
    rw [Nat.lucas_two]
    norm_num
  have harg : (1 / 2 : K) * (Nat.lucas 2 : K) = (3 / 2 : K) := by
    rw [hl2]
    ring
  rwa [harg] at h

/-- Representation of odd $k$-sections $\Phi_{n,k}$ in terms of Chebyshev polynomials
(`\eqref{eq10}`, odd $k$, $s = 0$). -/
theorem coe_fibSection_eq_chebyshevU_odd {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k) :
    (fibSection n k : ℂ) =
      (-Complex.I) ^ (n - 1) *
        (Polynomial.Chebyshev.U ℂ (n - 1)).eval ((Complex.I / 2) * (Nat.lucas k : ℂ)) := by
  have h := coe_convolvedFibSection_eq_chebyshevU_odd hn hk 0
  simpa using h

/-- Representation of even $k$-sections $\Phi_{n,k}$ ($k \ge 1$) in terms of Chebyshev polynomials
(`\eqref{eq10}`, even $k$, $s = 0$). -/
theorem coe_fibSection_eq_chebyshevU_even {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk : Even k) :
    (fibSection n k : K) =
      (Polynomial.Chebyshev.U K (n - 1)).eval ((1 / 2 : K) * (Nat.lucas k : K)) := by
  have h := coe_convolvedFibSection_eq_chebyshevU_even (K := K) hn hk1 hk 0
  simpa using h

/-- Representation of Fibonacci numbers $F_n$ in terms of Chebyshev polynomials
(`\eqref{eq8}`, $k = 1, s = 0$). -/
theorem coe_fib_eq_chebyshevU {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℂ) =
      (-Complex.I) ^ (n - 1) * (Polynomial.Chebyshev.U ℂ (n - 1)).eval (Complex.I / 2) := by
  have h := coe_fibSection_eq_chebyshevU_odd hn odd_one
  simpa [fibSection_one_right, Nat.lucas_one] using h

/-- Representation of even-indexed Fibonacci numbers $F_{2n}$ in terms of Chebyshev polynomials
(`\eqref{eq9}`, $k = 2, s = 0$). -/
theorem coe_fib_two_mul_eq_chebyshevU {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (2 * n) : K) = (Polynomial.Chebyshev.U K (n - 1)).eval (3 / 2 : K) := by
  have h := coe_fibSection_eq_chebyshevU_even (K := K) hn (by omega) even_two
  have hl2 : (Nat.lucas 2 : K) = 3 := by
    rw [Nat.lucas_two]
    norm_num
  have harg : (1 / 2 : K) * (Nat.lucas 2 : K) = (3 / 2 : K) := by
    rw [hl2]
    ring
  rw [fibSection_two_right] at h
  rwa [harg] at h

end Papers.arxiv_2603_08636
