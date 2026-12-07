module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly M. Khamitov, Dmitriy Dmytryshyn,
   Alexander Stokolos, Daniel Gray, "Convolved Numbers of $k$-sections of the Fibonacci
   Sequence: Properties, Consequences", arXiv:2603.08636v2, https://arxiv.org/abs/2603.08636.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08636.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_08636.ChebyshevDerivatives
import Papers.arxiv_2603_08636.GeneratingFunctions

/-!
# Binet-Type Formulas and Explicit Representations for Convolved $k$-Sections

This module formalizes the Binet-type formulas and explicit Fibonacci, $k$-section, and Lucas
representations for the convolved Fibonacci numbers $F_n^{(s)}$ and the convolved $k$-sections
$\Phi_{n,k}^{(s)}$ from Section 2 and Section 4 of `arXiv:2603.08636v2`. All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_08636.coe_convolvedFib_eq_binet_sum` and
  `Papers.arxiv_2603_08636.coe_convolvedFib_eq_binet_alt`: Binet-type formulas ((17))
  for $F_n^{(s)}$.
- `Papers.arxiv_2603_08636.coe_convolvedFib_eq_sum_fib`: explicit Fibonacci representation
  ((18)) of $F_n^{(s)}$.
- `Papers.arxiv_2603_08636.coe_convolvedFibSection_eq_binet_sum` and
  `Papers.arxiv_2603_08636.coe_convolvedFibSection_eq_binet_alt`: Binet-type formulas for
  $\Phi_{n,k}^{(s)}$.
- `Papers.arxiv_2603_08636.coe_convolvedFibSection_eq_sum_fib` and
  `Papers.arxiv_2603_08636.coe_convolvedFibSection_eq_sum_fibSection`: explicit representations
  ((21)) of $\Phi_{n,k}^{(s)}$ via $F_{k(n+2s-2j)}$ and $\Phi_{n+2s-2j,k}$.
- `Papers.arxiv_2603_08636.fibSection_eq_sum_lucas`,
  `Papers.arxiv_2603_08636.convolvedFibSection_eq_sum_lucas`, and
  `Papers.arxiv_2603_08636.sum_lucas_eq_sum_fib`: explicit Lucas polynomial representations
  ((3), (22)) of $\Phi_{n,k}$ and $\Phi_{n,k}^{(s)}$.

## Source correspondence

Formalizes Section 2 (Eq. (3), lines 154–156) and Section 4 (Eqs. (17),
(18), (21), (22), lines 315–330 and 393–435) of `arXiv:2603.08636v2`
(`Sequences__1_.tex`).
-/

public section

namespace Papers.arxiv_2603_08636

open scoped goldenRatio

/-! ### Private golden ratio and complex root helpers -/

private lemma goldenRatio_add_inv : φ + φ⁻¹ = √5 := by
  rw [Real.inv_goldenRatio, ← sub_eq_add_neg, Real.goldenRatio_sub_goldenConj]

private lemma neg_goldenRatio_inv : (-φ)⁻¹ = ψ := by
  rw [inv_neg, Real.inv_goldenRatio, neg_neg]

private lemma one_add_goldenRatio_sq : 1 + φ ^ 2 = φ * (φ + φ⁻¹) := by
  calc
    1 + φ ^ 2 = φ * φ⁻¹ + φ ^ 2 := by rw [mul_inv_cancel₀ Real.goldenRatio_ne_zero]
    _ = φ * (φ + φ⁻¹) := by ring

private lemma goldenRatio_zpow_neg_natCast (m : ℕ) :
    φ ^ (-(m : ℤ)) = (φ ^ m)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma goldenRatio_zpow_neg_mul_sub_one (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    φ ^ (-(k * (n - 1) : ℤ)) = (φ ^ (k * (n - 1)))⁻¹ := by
  have h : -(k * (n - 1) : ℤ) = -((k * (n - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [h, goldenRatio_zpow_neg_natCast]

private lemma goldenRatio_zpow_neg_mul_add_two_mul (k n s : ℕ) :
    φ ^ (-(k * (n + 2 * s) : ℤ)) = (φ ^ (k * (n + 2 * s)))⁻¹ := by
  have h : -(k * (n + 2 * s) : ℤ) = -((k * (n + 2 * s) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [h, goldenRatio_zpow_neg_natCast]

private lemma fib_eq_goldenRatio_sub_inv (m : ℕ) :
    (Nat.fib m : ℝ) = (φ ^ m - (-φ)⁻¹ ^ m) / (φ + φ⁻¹) := by
  rw [Real.coe_fib_eq, neg_goldenRatio_inv, goldenRatio_add_inv]

private lemma neg_one_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n - 1) = -(-1 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, Nat.add_comm 1 m, pow_succ]
  ring

private lemma goldenRatio_pow_sub_neg_inv_pow_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    φ ^ k - (-φ)⁻¹ ^ k ≠ 0 := by
  have hfib : (Nat.fib k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  have hsum : φ + φ⁻¹ ≠ 0 := by
    rw [goldenRatio_add_inv]
    positivity
  have heq := fib_eq_goldenRatio_sub_inv k
  intro hzero
  rw [hzero, zero_div] at heq
  exact hfib heq

private lemma complex_I_mul_goldenRatio_pow_half_add_inv {k : ℕ} (hk : Odd k) :
    (1 / 2 : ℂ) * ((Complex.I * (φ : ℂ) ^ k) + (Complex.I * (φ : ℂ) ^ k)⁻¹) =
      (Complex.I / 2) * (Nat.lucas k : ℂ) := by
  have hinv : (Complex.I * (φ : ℂ) ^ k)⁻¹ = -Complex.I * ((φ : ℂ) ^ k)⁻¹ := by
    rw [mul_inv, Complex.inv_I]
  have hsub : (φ : ℂ) ^ k - ((φ : ℂ) ^ k)⁻¹ =
      (((φ ^ k - (φ⁻¹) ^ k : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_inv, inv_pow]
  have hluc : (Nat.lucas k : ℝ) = φ ^ k + (-φ)⁻¹ ^ k := coe_lucas_eq_inv_goldenRatio k
  have hneg : (-φ)⁻¹ ^ k = -(φ⁻¹) ^ k := by
    rw [inv_neg, hk.neg_pow]
  rw [hinv, show Complex.I * (φ : ℂ) ^ k + -Complex.I * ((φ : ℂ) ^ k)⁻¹ =
      Complex.I * ((φ : ℂ) ^ k - ((φ : ℂ) ^ k)⁻¹) by ring, hsub,
    ← Complex.ofReal_natCast, hluc, hneg, ← sub_eq_add_neg]
  ring

private lemma goldenRatio_pow_half_add_inv {k : ℕ} (hk : Even k) :
    (1 / 2 : ℝ) * (φ ^ k + (φ ^ k)⁻¹) = (1 / 2 : ℝ) * (Nat.lucas k : ℝ) := by
  have hluc := coe_lucas_eq_inv_goldenRatio k
  have hneg : (-φ)⁻¹ ^ k = (φ ^ k)⁻¹ := by
    rw [inv_neg, hk.neg_pow, inv_pow]
  rw [hluc, hneg]

/-! ### Binet-type formulas for $F_n^{(s)}$ (`\eqref{eq17}`) -/

/-- Binomial Binet-type expansion for the convolved Fibonacci numbers $F_n^{(s)}$
(`Sequences__1_.tex:315`):
$F_n^{(s)} = (-1)^{n-1} \varphi^{-n+1} \sum_{j=0}^{n-1} (-1)^j \binom{n+s-1-j}{s} \binom{s+j}{s}
\varphi^{2j}$. -/
theorem coe_convolvedFib_eq_binet_sum {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (convolvedFib n s : ℝ) =
      (-1 : ℝ) ^ (n - 1) * Real.goldenRatio ^ (-(n - 1 : ℤ)) *
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ j * (Nat.choose (n + s - 1 - j) s : ℝ) *
            (Nat.choose (s + j) s : ℝ) * Real.goldenRatio ^ (2 * j) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast]
  let w : ℂ := Complex.I * (φ : ℂ)
  have hw : w ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero)
  have hw_arg : (1 / 2 : ℂ) * (w + w⁻¹) = Complex.I / 2 := by
    have h1 := complex_I_mul_goldenRatio_pow_half_add_inv (Nat.odd_iff.mpr rfl : Odd 1)
    simpa [w, Nat.lucas_one] using h1
  have hcheb := coe_convolvedFib_eq_chebyshevU hn s
  have hsum := chebyshevUDeriv_half_add_inv_eq_sum (K := ℂ) hn s hw
  rw [hw_arg] at hsum
  have hmul_cheb :
      ((-Complex.I) ^ (n - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
          (Complex.I / 2) =
      (-Complex.I) ^ (n - 1) *
        ((1 / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
            (Complex.I / 2)) := by
    ring
  rw [hcheb, hmul_cheb, hsum]
  have hpre : (-Complex.I) ^ (n - 1) * w⁻¹ ^ (n - 1) =
      (-1 : ℂ) ^ (n - 1) * ((φ ^ (-(n - 1 : ℤ)) : ℝ) : ℂ) := by
    have h1 : (-Complex.I) * w⁻¹ = -(φ : ℂ)⁻¹ := by
      dsimp [w]
      rw [mul_inv, Complex.inv_I]
      calc
        (-Complex.I) * (-Complex.I * (φ : ℂ)⁻¹) = Complex.I ^ 2 * (φ : ℂ)⁻¹ := by ring
        _ = -(φ : ℂ)⁻¹ := by rw [Complex.I_sq]; ring
    have hexp : -(n - 1 : ℤ) = -((n - 1 : ℕ) : ℤ) := by omega
    rw [← mul_pow, h1, neg_eq_neg_one_mul, mul_pow, hexp, goldenRatio_zpow_neg_natCast,
      Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  rw [← mul_assoc, hpre]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_sum, Complex.ofReal_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw2j : w ^ (2 * j) = (-1 : ℂ) ^ j * (φ : ℂ) ^ (2 * j) := by
    dsimp [w]
    rw [mul_pow, pow_mul Complex.I 2 j, Complex.I_sq]
  rw [hw2j]
  ring

/-- Alternating Binet-type formula `\eqref{eq17}` for the convolved Fibonacci numbers $F_n^{(s)}$
(`Sequences__1_.tex:318-320`):
$F_n^{(s)} = \frac{\varphi^{-n+1}}{(1 + \varphi^2)^{2s+1}} \sum_{j=0}^{s} \binom{n+2s}{j}
\binom{n+s-1-j}{n-1} \left(-(-1)^n \varphi^{2j} + \varphi^{2(n+2s-j)}\right)$. -/
theorem coe_convolvedFib_eq_binet_alt {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (convolvedFib n s : ℝ) =
      (Real.goldenRatio ^ (-(n - 1 : ℤ)) / (1 + Real.goldenRatio ^ 2) ^ (2 * s + 1)) *
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (n + 2 * s) j : ℝ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (-(-1 : ℝ) ^ n * Real.goldenRatio ^ (2 * j) +
              Real.goldenRatio ^ (2 * (n + 2 * s - j))) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast]
  let w : ℂ := Complex.I * (φ : ℂ)
  have hw : w ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero)
  have hwsq : w ^ 2 = -(φ : ℂ) ^ 2 := by
    dsimp [w]
    rw [mul_pow, Complex.I_sq]
    ring
  have h1w2 : 1 - w ^ 2 = 1 + (φ : ℂ) ^ 2 := by
    rw [hwsq]
    ring
  have hw2 : w ^ 2 ≠ 1 := by
    intro h
    have hpos : (0 : ℝ) < 1 + φ ^ 2 := by positivity
    have h0 : 1 - w ^ 2 = 0 := sub_eq_zero.mpr h.symm
    rw [h1w2] at h0
    exact hpos.ne' (Complex.ofReal_eq_zero.mp (by exact_mod_cast h0))
  have hw_arg : (1 / 2 : ℂ) * (w + w⁻¹) = Complex.I / 2 := by
    have h1 := complex_I_mul_goldenRatio_pow_half_add_inv (Nat.odd_iff.mpr rfl : Odd 1)
    simpa [w, Nat.lucas_one] using h1
  have hcheb := coe_convolvedFib_eq_chebyshevU hn s
  have halt := chebyshevUDeriv_half_add_inv_eq_alt_sum (K := ℂ) hn s hw hw2
  rw [hw_arg] at halt
  have hmul_cheb :
      ((-Complex.I) ^ (n - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
        (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
          (Complex.I / 2) =
      (-Complex.I) ^ (n - 1) *
        ((1 / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
            (Complex.I / 2)) := by
    ring
  rw [hcheb, hmul_cheb, halt]
  have hpre : (-Complex.I) ^ (n - 1) * w⁻¹ ^ (n - 1) =
      (-1 : ℂ) ^ (n - 1) * ((φ ^ (-(n - 1 : ℤ)) : ℝ) : ℂ) := by
    have h1 : (-Complex.I) * w⁻¹ = -(φ : ℂ)⁻¹ := by
      dsimp [w]
      rw [mul_inv, Complex.inv_I]
      calc
        (-Complex.I) * (-Complex.I * (φ : ℂ)⁻¹) = Complex.I ^ 2 * (φ : ℂ)⁻¹ := by ring
        _ = -(φ : ℂ)⁻¹ := by rw [Complex.I_sq]; ring
    have hexp : -(n - 1 : ℤ) = -((n - 1 : ℕ) : ℤ) := by omega
    rw [← mul_pow, h1, neg_eq_neg_one_mul, mul_pow, hexp, goldenRatio_zpow_neg_natCast,
      Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  rw [← mul_assoc, ← mul_assoc, hpre, h1w2]
  have hrearr :
      (-1 : ℂ) ^ (n - 1) * ((φ ^ (-(n - 1 : ℤ)) : ℝ) : ℂ) *
          ((1 + (φ : ℂ) ^ 2) ^ (2 * s + 1))⁻¹ *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℂ) ^ j * (Nat.choose (n + 2 * s) j : ℂ) *
            (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
            (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j))) =
      (((φ ^ (-(n - 1 : ℤ)) : ℝ) : ℂ) / (1 + (φ : ℂ) ^ 2) ^ (2 * s + 1)) *
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (n + 2 * s) j : ℂ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
            ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j *
              (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j)))) := by
    rw [div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrearr, Complex.ofReal_mul]
  congr 1
  · simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
    congr 1
    have hw2j : w ^ (2 * j) = (-1 : ℂ) ^ j * (φ : ℂ) ^ (2 * j) := by
      rw [pow_mul, hwsq, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    have hw2m : w ^ (2 * (n + 2 * s - j)) =
        (-1 : ℂ) ^ (n + 2 * s - j) * (φ : ℂ) ^ (2 * (n + 2 * s - j)) := by
      rw [pow_mul, hwsq, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    have hsgn1 : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = -(-1 : ℂ) ^ n := by
      have hjj : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [mul_assoc, hjj, mul_one]
      exact_mod_cast neg_one_pow_sub_one hn
    have hsgn2 : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (n + 2 * s - j) = -1 := by
      rw [← pow_add, ← pow_add,
        show n - 1 + j + (n + 2 * s - j) = 2 * (n + s - 1) + 1 by omega,
        pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hw2j, hw2m, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one]
    calc
      (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j *
          ((-1 : ℂ) ^ j * (φ : ℂ) ^ (2 * j) -
            (-1 : ℂ) ^ (n + 2 * s - j) * (φ : ℂ) ^ (2 * (n + 2 * s - j)))
        = ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (φ : ℂ) ^ (2 * j) -
            ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (n + 2 * s - j)) *
              (φ : ℂ) ^ (2 * (n + 2 * s - j)) := by ring
      _ = -(-1 : ℂ) ^ n * (φ : ℂ) ^ (2 * j) + (φ : ℂ) ^ (2 * (n + 2 * s - j)) := by
        rw [hsgn1, hsgn2]
        ring

/-! ### Bridge identities and explicit Fibonacci formula `\eqref{eq18}` -/

/-- Prefactor identity linking `\eqref{eq17}` and `\eqref{eq18}` (`Sequences__1_.tex:327`, with
corrected exponent $-2s$):
$\frac{\varphi^{-n+1}}{(1 + \varphi^2)^{2s+1}} =
\frac{\varphi^{-n} \varphi^{-2s}}{(\varphi + \varphi^{-1})^{2s+1}}$. -/
theorem goldenRatio_binet_prefactor_eq (n s : ℕ) :
    Real.goldenRatio ^ (-(n - 1 : ℤ)) / (1 + Real.goldenRatio ^ 2) ^ (2 * s + 1) =
      (Real.goldenRatio ^ (-(n : ℤ)) * Real.goldenRatio ^ (-(2 * s : ℤ))) /
        (Real.goldenRatio + Real.goldenRatio⁻¹) ^ (2 * s + 1) := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hnum : φ ^ (-(n - 1 : ℤ)) = φ ^ (2 * s + 1) * (φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ))) := by
    rw [← zpow_natCast φ (2 * s + 1), ← zpow_add₀ hφ, ← zpow_add₀ hφ]
    congr 1
    push_cast
    ring
  rw [one_add_goldenRatio_sq, mul_pow, hnum, mul_div_mul_left _ _ (pow_ne_zero _ hφ)]

/-- Termwise Fibonacci Binet reduction (`Sequences__1_.tex:327`):
$\frac{-(-1)^n \varphi^{-(n + 2s - 2j)} + \varphi^{n + 2s - 2j}}{\varphi + \varphi^{-1}} =
F_{n + 2s - 2j}$. -/
theorem goldenRatio_binet_term_eq_fib {n s j : ℕ} (hj : j ≤ s) :
    (-(-1 : ℝ) ^ n * Real.goldenRatio ^ (-(n + 2 * s - 2 * j : ℤ)) +
        Real.goldenRatio ^ (n + 2 * s - 2 * j)) /
      (Real.goldenRatio + Real.goldenRatio⁻¹) =
      (Nat.fib (n + 2 * s - 2 * j) : ℝ) := by
  rw [fib_eq_goldenRatio_sub_inv]
  congr 1
  have hpar : (-1 : ℝ) ^ (n + 2 * s - 2 * j) = (-1 : ℝ) ^ n := by
    rw [show n + 2 * s - 2 * j = n + 2 * (s - j) by omega, pow_add,
      pow_mul (-1 : ℝ) 2 (s - j), neg_one_sq, one_pow, mul_one]
  have hexp : -(n + 2 * s - 2 * j : ℤ) = -((n + 2 * s - 2 * j : ℕ) : ℤ) := by omega
  have hneg : (-φ)⁻¹ ^ (n + 2 * s - 2 * j) =
      (-1 : ℝ) ^ n * φ ^ (-(n + 2 * s - 2 * j : ℤ)) := by
    rw [inv_neg, neg_eq_neg_one_mul, mul_pow, hpar, inv_pow, hexp, goldenRatio_zpow_neg_natCast]
  rw [hneg]
  ring

/-- Explicit representation `\eqref{eq18}` of the convolved Fibonacci numbers $F_n^{(s)}$ in terms
of ordinary Fibonacci numbers (`Sequences__1_.tex:324`):
$F_n^{(s)} = 5^{-s} \sum_{j=0}^{s} \binom{n+2s}{j} \binom{n+s-1-j}{n-1} F_{n+2s-2j}$. -/
theorem coe_convolvedFib_eq_sum_fib {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (convolvedFib n s : ℝ) =
      (5 : ℝ) ^ (-(s : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (n + 2 * s) j : ℝ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (Nat.fib (n + 2 * s - 2 * j) : ℝ) := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  rw [coe_convolvedFib_eq_binet_alt hn s, goldenRatio_binet_prefactor_eq n s]
  have h5s : ((φ + φ⁻¹) ^ (2 * s))⁻¹ = (5 : ℝ) ^ (-(s : ℤ)) := by
    rw [goldenRatio_add_inv, pow_mul, Real.sq_sqrt (by norm_num), zpow_neg, zpow_natCast]
  rw [pow_succ (φ + φ⁻¹) (2 * s), div_eq_mul_inv, mul_inv, ← h5s]
  calc
    φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ)) *
        (((φ + φ⁻¹) ^ (2 * s))⁻¹ * (φ + φ⁻¹)⁻¹) *
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (n + 2 * s) j : ℝ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (-(-1 : ℝ) ^ n * φ ^ (2 * j) + φ ^ (2 * (n + 2 * s - j)))
      = ((φ + φ⁻¹) ^ (2 * s))⁻¹ *
          ∑ j ∈ Finset.range (s + 1),
            (Nat.choose (n + 2 * s) j : ℝ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              ((φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ)) *
                (-(-1 : ℝ) ^ n * φ ^ (2 * j) + φ ^ (2 * (n + 2 * s - j)))) /
                (φ + φ⁻¹)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_eq_mul_inv]
        ring
    _ = ((φ + φ⁻¹) ^ (2 * s))⁻¹ *
          ∑ j ∈ Finset.range (s + 1),
            (Nat.choose (n + 2 * s) j : ℝ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              (Nat.fib (n + 2 * s - 2 * j) : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_range] at hj
        congr 1
        have hp1 : φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ)) * φ ^ (2 * j) =
            φ ^ (-(n + 2 * s - 2 * j : ℤ)) := by
          rw [← zpow_natCast φ (2 * j), ← zpow_add₀ hφ, ← zpow_add₀ hφ]
          congr 1
          omega
        have hp2 : φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ)) * φ ^ (2 * (n + 2 * s - j)) =
            φ ^ (n + 2 * s - 2 * j) := by
          rw [← zpow_natCast φ (2 * (n + 2 * s - j)), ← zpow_natCast φ (n + 2 * s - 2 * j),
            ← zpow_add₀ hφ, ← zpow_add₀ hφ]
          congr 1
          omega
        have hnum :
            φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ)) *
                (-(-1 : ℝ) ^ n * φ ^ (2 * j) + φ ^ (2 * (n + 2 * s - j))) =
              -(-1 : ℝ) ^ n * φ ^ (-(n + 2 * s - 2 * j : ℤ)) + φ ^ (n + 2 * s - 2 * j) := by
          calc
            φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ)) *
                (-(-1 : ℝ) ^ n * φ ^ (2 * j) + φ ^ (2 * (n + 2 * s - j)))
              = -(-1 : ℝ) ^ n * (φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ)) * φ ^ (2 * j)) +
                  (φ ^ (-(n : ℤ)) * φ ^ (-(2 * s : ℤ)) * φ ^ (2 * (n + 2 * s - j))) := by
                ring
            _ = -(-1 : ℝ) ^ n * φ ^ (-(n + 2 * s - 2 * j : ℤ)) + φ ^ (n + 2 * s - 2 * j) := by
              rw [hp1, hp2]
        rw [hnum]
        exact goldenRatio_binet_term_eq_fib (Nat.lt_succ_iff.mp hj)

/-! ### Binet-type formulas for $\Phi_{n,k}^{(s)}$ (`Sequences__1_.tex:393, 396`) -/

/-- Binomial Binet-type formula for the convolved $k$-sections $\Phi_{n,k}^{(s)}$
(`Sequences__1_.tex:393`):
$\Phi_{n,k}^{(s)} = (-1)^{k(n-1)} \varphi^{-k(n-1)} \sum_{j=0}^{n-1} (-1)^{jk}
\binom{n+s-1-j}{s} \binom{s+j}{s} \varphi^{2jk}$. -/
theorem coe_convolvedFibSection_eq_binet_sum {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection n k s : ℝ) =
      (-1 : ℝ) ^ (k * (n - 1)) * Real.goldenRatio ^ (-(k * (n - 1) : ℤ)) *
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (j * k) * (Nat.choose (n + s - 1 - j) s : ℝ) *
            (Nat.choose (s + j) s : ℝ) * Real.goldenRatio ^ (2 * j * k) := by
  rcases Nat.even_or_odd k with hkeven | hkodd
  · let w : ℝ := φ ^ k
    have hw : w ≠ 0 := pow_ne_zero k Real.goldenRatio_ne_zero
    have hcheb := coe_convolvedFibSection_eq_chebyshevU_even (K := ℝ) hn hk hkeven s
    have hsum := chebyshevUDeriv_half_add_inv_eq_sum (K := ℝ) hn s hw
    rw [goldenRatio_pow_half_add_inv hkeven] at hsum
    rw [hcheb, hsum]
    have hsgn0 : (-1 : ℝ) ^ (k * (n - 1)) = 1 := by
      rw [pow_mul, hkeven.neg_one_pow, one_pow]
    have hpre : w⁻¹ ^ (n - 1) = φ ^ (-(k * (n - 1) : ℤ)) := by
      dsimp [w]
      rw [inv_pow, ← pow_mul, goldenRatio_zpow_neg_mul_sub_one k hn]
    rw [hsgn0, one_mul, hpre]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsgnj : (-1 : ℝ) ^ (j * k) = 1 := by
      rw [mul_comm, pow_mul, hkeven.neg_one_pow, one_pow]
    have hw2j : w ^ (2 * j) = φ ^ (2 * j * k) := by
      dsimp [w]
      rw [← pow_mul]
      congr 1
      ring
    rw [hsgnj, one_mul, hw2j]
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_natCast]
    let w : ℂ := Complex.I * (φ : ℂ) ^ k
    have hw : w ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero k (Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero))
    have hcheb := coe_convolvedFibSection_eq_chebyshevU_odd hn hkodd s
    have hsum := chebyshevUDeriv_half_add_inv_eq_sum (K := ℂ) hn s hw
    rw [complex_I_mul_goldenRatio_pow_half_add_inv hkodd] at hsum
    have hmul_cheb :
        ((-Complex.I) ^ (n - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
            ((Complex.I / 2) * (Nat.lucas k : ℂ)) =
        (-Complex.I) ^ (n - 1) *
          ((1 / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
            (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
              ((Complex.I / 2) * (Nat.lucas k : ℂ))) := by
      ring
    rw [hcheb, hmul_cheb, hsum]
    have hpre : (-Complex.I) ^ (n - 1) * w⁻¹ ^ (n - 1) =
        (-1 : ℂ) ^ (k * (n - 1)) * ((φ ^ (-(k * (n - 1) : ℤ)) : ℝ) : ℂ) := by
      have h1 : (-Complex.I) * w⁻¹ = -((φ : ℂ) ^ k)⁻¹ := by
        dsimp [w]
        rw [mul_inv, Complex.inv_I]
        calc
          (-Complex.I) * (-Complex.I * ((φ : ℂ) ^ k)⁻¹) =
              Complex.I ^ 2 * ((φ : ℂ) ^ k)⁻¹ := by ring
          _ = -((φ : ℂ) ^ k)⁻¹ := by rw [Complex.I_sq]; ring
      rw [← mul_pow, h1, neg_eq_neg_one_mul, mul_pow, pow_mul (-1 : ℂ) k (n - 1),
        hkodd.neg_one_pow, inv_pow, ← pow_mul, goldenRatio_zpow_neg_mul_sub_one k hn,
        Complex.ofReal_inv, Complex.ofReal_pow]
    rw [← mul_assoc, hpre]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_sum, Complex.ofReal_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw2j : w ^ (2 * j) = (-1 : ℂ) ^ (j * k) * (φ : ℂ) ^ (2 * j * k) := by
      dsimp [w]
      rw [mul_pow, pow_mul Complex.I 2 j, Complex.I_sq, ← pow_mul (φ : ℂ) k (2 * j),
        mul_comm j k, pow_mul (-1 : ℂ) k j, hkodd.neg_one_pow,
        show k * (2 * j) = 2 * j * k by ring]
    rw [hw2j]
    ring

/-- Repaired alternating Binet-type formula for the convolved $k$-sections $\Phi_{n,k}^{(s)}$
(`Sequences__1_.tex:28, 396`, replacing $(\varphi^k + \varphi^{-k})^{2s+1}$ by
$(\varphi^k - (-\varphi)^{-k})^{2s+1}$):
$\Phi_{n,k}^{(s)} = \frac{\varphi^{-k(n+2s)}}{(\varphi^k - (-\varphi)^{-k})^{2s+1}}
\sum_{j=0}^{s} (-1)^{(k-1)j} \binom{n+2s}{j} \binom{n+s-1-j}{n-1}
\left(-(-1)^{kn} \varphi^{2kj} + \varphi^{2k(n+2s-j)}\right)$. -/
theorem coe_convolvedFibSection_eq_binet_alt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection n k s : ℝ) =
      (Real.goldenRatio ^ (-(k * (n + 2 * s) : ℤ)) /
          (Real.goldenRatio ^ k - (-Real.goldenRatio)⁻¹ ^ k) ^ (2 * s + 1)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
            (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (-(-1 : ℝ) ^ (k * n) * Real.goldenRatio ^ (2 * k * j) +
              Real.goldenRatio ^ (2 * k * (n + 2 * s - j))) := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hden : φ ^ k - (-φ)⁻¹ ^ k ≠ 0 := goldenRatio_pow_sub_neg_inv_pow_ne_zero hk
  rcases Nat.even_or_odd k with hkeven | hkodd
  · let w : ℝ := φ ^ k
    have hw : w ≠ 0 := pow_ne_zero k hφ
    have h1w2 : 1 - w ^ 2 = -(φ ^ k * (φ ^ k - (-φ)⁻¹ ^ k)) := by
      dsimp [w]
      have hneg : (-φ)⁻¹ ^ k = (φ ^ k)⁻¹ := by rw [inv_neg, hkeven.neg_pow, inv_pow]
      rw [hneg]
      calc
        1 - (φ ^ k) ^ 2 = φ ^ k * (φ ^ k)⁻¹ - (φ ^ k) ^ 2 := by rw [mul_inv_cancel₀ hw]
        _ = -(φ ^ k * (φ ^ k - (φ ^ k)⁻¹)) := by ring
    have hw2 : w ^ 2 ≠ 1 := by
      intro h
      have h0 : 1 - w ^ 2 = 0 := sub_eq_zero.mpr h.symm
      rw [h1w2, neg_eq_zero] at h0
      exact mul_ne_zero hw hden h0
    have hcheb := coe_convolvedFibSection_eq_chebyshevU_even (K := ℝ) hn hk hkeven s
    have halt := chebyshevUDeriv_half_add_inv_eq_alt_sum (K := ℝ) hn s hw hw2
    rw [goldenRatio_pow_half_add_inv hkeven] at halt
    rw [hcheb, halt]
    have hpre :
        w⁻¹ ^ (n - 1) * ((1 - w ^ 2) ^ (2 * s + 1))⁻¹ =
          -(φ ^ (-(k * (n + 2 * s) : ℤ)) / (φ ^ k - (-φ)⁻¹ ^ k) ^ (2 * s + 1)) := by
      rw [h1w2, neg_pow, Odd.neg_one_pow ⟨s, rfl⟩, mul_pow, neg_one_mul, inv_neg, mul_inv]
      have hpow : (φ ^ k)⁻¹ ^ (n - 1) * ((φ ^ k) ^ (2 * s + 1))⁻¹ =
          φ ^ (-(k * (n + 2 * s) : ℤ)) := by
        have hidx : k * (n - 1) + k * (2 * s + 1) = k * (n + 2 * s) := by
          have hn1 : (n - 1) + (2 * s + 1) = n + 2 * s := by omega
          calc
            k * (n - 1) + k * (2 * s + 1) = k * ((n - 1) + (2 * s + 1)) := by ring
            _ = k * (n + 2 * s) := by rw [hn1]
        rw [inv_pow, ← pow_mul, ← pow_mul, ← mul_inv, ← pow_add, hidx,
          goldenRatio_zpow_neg_mul_add_two_mul]
      dsimp [w]
      rw [div_eq_mul_inv]
      calc
        (φ ^ k)⁻¹ ^ (n - 1) * -(((φ ^ k) ^ (2 * s + 1))⁻¹ * ((φ ^ k - (-φ)⁻¹ ^ k) ^ (2 * s + 1))⁻¹)
          = -(((φ ^ k)⁻¹ ^ (n - 1) * ((φ ^ k) ^ (2 * s + 1))⁻¹) *
              ((φ ^ k - (-φ)⁻¹ ^ k) ^ (2 * s + 1))⁻¹) := by ring
        _ = -(φ ^ (-(k * (n + 2 * s) : ℤ)) * ((φ ^ k - (-φ)⁻¹ ^ k) ^ (2 * s + 1))⁻¹) := by
          rw [hpow]
    rw [hpre, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk1odd : Odd (k - 1) := by
      obtain ⟨m, rfl⟩ := hkeven
      exact ⟨m - 1, by omega⟩
    have hsgnj : (-1 : ℝ) ^ ((k - 1) * j) = (-1 : ℝ) ^ j := by
      rw [pow_mul, hk1odd.neg_one_pow]
    have hsgnkn : (-1 : ℝ) ^ (k * n) = 1 := by
      rw [pow_mul, hkeven.neg_one_pow, one_pow]
    have hw2j : w ^ (2 * j) = φ ^ (2 * k * j) := by
      dsimp [w]
      rw [← pow_mul]
      congr 1
      ring
    have hw2m : w ^ (2 * (n + 2 * s - j)) = φ ^ (2 * k * (n + 2 * s - j)) := by
      dsimp [w]
      rw [← pow_mul]
      congr 1
      ring
    rw [hsgnj, hsgnkn, hw2j, hw2m]
    ring
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_natCast]
    let w : ℂ := Complex.I * (φ : ℂ) ^ k
    have hw : w ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hφ))
    have hwsq : w ^ 2 = -(φ : ℂ) ^ (2 * k) := by
      dsimp [w]
      rw [mul_pow, Complex.I_sq, ← pow_mul, mul_comm k 2]
      ring
    have h1w2 : 1 - w ^ 2 = (φ : ℂ) ^ k * ((φ ^ k - (-φ)⁻¹ ^ k : ℝ) : ℂ) := by
      have hsub : (φ ^ k - (-φ)⁻¹ ^ k : ℝ) = φ ^ k + (φ ^ k)⁻¹ := by
        rw [inv_neg, hkodd.neg_pow, inv_pow, sub_neg_eq_add]
      rw [hwsq, hsub, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_pow]
      have hgk : (φ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hφ)
      have h2k : (φ : ℂ) ^ (2 * k) = (φ : ℂ) ^ k * (φ : ℂ) ^ k := by
        rw [show 2 * k = k + k by omega, pow_add]
      rw [h2k]
      calc
        1 - -((φ : ℂ) ^ k * (φ : ℂ) ^ k) =
            (φ : ℂ) ^ k * ((φ : ℂ) ^ k)⁻¹ + (φ : ℂ) ^ k * (φ : ℂ) ^ k := by
          rw [mul_inv_cancel₀ hgk]; ring
        _ = (φ : ℂ) ^ k * ((φ : ℂ) ^ k + ((φ : ℂ) ^ k)⁻¹) := by ring
    have hw2 : w ^ 2 ≠ 1 := by
      intro h
      have h0 : 1 - w ^ 2 = 0 := sub_eq_zero.mpr h.symm
      rw [h1w2] at h0
      have hφk : (φ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hφ)
      exact mul_ne_zero hφk (Complex.ofReal_ne_zero.mpr hden) h0
    have hcheb := coe_convolvedFibSection_eq_chebyshevU_odd hn hkodd s
    have halt := chebyshevUDeriv_half_add_inv_eq_alt_sum (K := ℂ) hn s hw hw2
    rw [complex_I_mul_goldenRatio_pow_half_add_inv hkodd] at halt
    have hmul_cheb :
        ((-Complex.I) ^ (n - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
            ((Complex.I / 2) * (Nat.lucas k : ℂ)) =
        (-Complex.I) ^ (n - 1) *
          ((1 / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
            (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (n + s - 1))).eval
              ((Complex.I / 2) * (Nat.lucas k : ℂ))) := by
      ring
    rw [hcheb, hmul_cheb, halt]
    have hpre :
        (-Complex.I) ^ (n - 1) * (w⁻¹ ^ (n - 1) * ((1 - w ^ 2) ^ (2 * s + 1))⁻¹) =
          (-1 : ℂ) ^ (n - 1) *
            (((φ ^ (-(k * (n + 2 * s) : ℤ)) : ℝ) : ℂ) /
              ((φ ^ k - (-φ)⁻¹ ^ k : ℝ) : ℂ) ^ (2 * s + 1)) := by
      have h1 : (-Complex.I) * w⁻¹ = -((φ : ℂ) ^ k)⁻¹ := by
        dsimp [w]
        rw [mul_inv, Complex.inv_I]
        calc
          (-Complex.I) * (-Complex.I * ((φ : ℂ) ^ k)⁻¹) =
              Complex.I ^ 2 * ((φ : ℂ) ^ k)⁻¹ := by ring
          _ = -((φ : ℂ) ^ k)⁻¹ := by rw [Complex.I_sq]; ring
      rw [← mul_assoc, ← mul_pow, h1, neg_eq_neg_one_mul, mul_pow, h1w2, mul_pow, mul_inv]
      have hpow : (((φ : ℂ) ^ k)⁻¹) ^ (n - 1) * (((φ : ℂ) ^ k) ^ (2 * s + 1))⁻¹ =
          ((φ ^ (-(k * (n + 2 * s) : ℤ)) : ℝ) : ℂ) := by
        have hr : (φ ^ k)⁻¹ ^ (n - 1) * ((φ ^ k) ^ (2 * s + 1))⁻¹ =
            φ ^ (-(k * (n + 2 * s) : ℤ)) := by
          have hidx : k * (n - 1) + k * (2 * s + 1) = k * (n + 2 * s) := by
            have hn1 : (n - 1) + (2 * s + 1) = n + 2 * s := by omega
            calc
              k * (n - 1) + k * (2 * s + 1) = k * ((n - 1) + (2 * s + 1)) := by ring
              _ = k * (n + 2 * s) := by rw [hn1]
          rw [inv_pow, ← pow_mul, ← pow_mul, ← mul_inv, ← pow_add, hidx,
            goldenRatio_zpow_neg_mul_add_two_mul]
        exact_mod_cast hr
      rw [div_eq_mul_inv]
      calc
        (-1 : ℂ) ^ (n - 1) * (((φ : ℂ) ^ k)⁻¹) ^ (n - 1) *
            ((((φ : ℂ) ^ k) ^ (2 * s + 1))⁻¹ * (((φ ^ k - (-φ)⁻¹ ^ k : ℝ) : ℂ) ^ (2 * s + 1))⁻¹)
          = (-1 : ℂ) ^ (n - 1) *
              (((((φ : ℂ) ^ k)⁻¹) ^ (n - 1) * (((φ : ℂ) ^ k) ^ (2 * s + 1))⁻¹) *
                (((φ ^ k - (-φ)⁻¹ ^ k : ℝ) : ℂ) ^ (2 * s + 1))⁻¹) := by ring
        _ = (-1 : ℂ) ^ (n - 1) *
              (((φ ^ (-(k * (n + 2 * s) : ℤ)) : ℝ) : ℂ) *
                (((φ ^ k - (-φ)⁻¹ ^ k : ℝ) : ℂ) ^ (2 * s + 1))⁻¹) := by rw [hpow]
    rw [← mul_assoc, hpre]
    have hrearr :
        (-1 : ℂ) ^ (n - 1) *
            (((φ ^ (-(k * (n + 2 * s) : ℤ)) : ℝ) : ℂ) /
              ((φ ^ k - (-φ)⁻¹ ^ k : ℝ) : ℂ) ^ (2 * s + 1)) *
          ∑ j ∈ Finset.range (s + 1),
            (-1 : ℂ) ^ j * (Nat.choose (n + 2 * s) j : ℂ) *
              (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
              (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j))) =
        (((φ ^ (-(k * (n + 2 * s) : ℤ)) : ℝ) : ℂ) /
            ((φ ^ k - (-φ)⁻¹ ^ k : ℝ) : ℂ) ^ (2 * s + 1)) *
          ∑ j ∈ Finset.range (s + 1),
            (Nat.choose (n + 2 * s) j : ℂ) * (Nat.choose (n + s - 1 - j) (n - 1) : ℂ) *
              ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j *
                (w ^ (2 * j) - w ^ (2 * (n + 2 * s - j)))) := by
      rw [div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hrearr, Complex.ofReal_mul]
    congr 1
    · simp only [Complex.ofReal_div, Complex.ofReal_pow]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hk1even : Even (k - 1) := by
        obtain ⟨m, rfl⟩ := hkodd
        exact ⟨m, by omega⟩
      have hsgnj : (-1 : ℂ) ^ ((k - 1) * j) = 1 := by
        rw [pow_mul, hk1even.neg_one_pow, one_pow]
      have hsgnkn : (-1 : ℂ) ^ (k * n) = (-1 : ℂ) ^ n := by
        rw [pow_mul, hkodd.neg_one_pow]
      have hw2j : w ^ (2 * j) = (-1 : ℂ) ^ j * (φ : ℂ) ^ (2 * k * j) := by
        rw [pow_mul, hwsq, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      have hw2m : w ^ (2 * (n + 2 * s - j)) =
          (-1 : ℂ) ^ (n + 2 * s - j) * (φ : ℂ) ^ (2 * k * (n + 2 * s - j)) := by
        rw [pow_mul, hwsq, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      have hsgn1 : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = -(-1 : ℂ) ^ (k * n) := by
        have hjj : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [mul_assoc, hjj, mul_one, hsgnkn]
        exact_mod_cast neg_one_pow_sub_one hn
      have hsgn2 : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (n + 2 * s - j) = -1 := by
        rw [← pow_add, ← pow_add,
          show n - 1 + j + (n + 2 * s - j) = 2 * (n + s - 1) + 1 by omega,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, hsgnj, one_mul, Complex.ofReal_natCast,
        Complex.ofReal_natCast, hw2j, hw2m, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one]
      congr 1
      calc
        (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j *
            ((-1 : ℂ) ^ j * (φ : ℂ) ^ (2 * k * j) -
              (-1 : ℂ) ^ (n + 2 * s - j) * (φ : ℂ) ^ (2 * k * (n + 2 * s - j)))
          = ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (φ : ℂ) ^ (2 * k * j) -
              ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (n + 2 * s - j)) *
                (φ : ℂ) ^ (2 * k * (n + 2 * s - j)) := by ring
        _ = -(-1 : ℂ) ^ (k * n) * (φ : ℂ) ^ (2 * k * j) +
              (φ : ℂ) ^ (2 * k * (n + 2 * s - j)) := by
          rw [hsgn1, hsgn2]
          ring

/-! ### Explicit representations of $\Phi_{n,k}^{(s)}$ and $\Phi_{n,k}$ -/

/-- Explicit representation `\eqref{eq21}` of the convolved $k$-sections $\Phi_{n,k}^{(s)}$ in
terms of Fibonacci numbers (`Sequences__1_.tex:401`):
$\Phi_{n,k}^{(s)} = 5^{-s} (F_k)^{-2s-1} \sum_{j=0}^{s} (-1)^{(k-1)j} \binom{n+2s}{j}
\binom{n+s-1-j}{n-1} F_{k(n+2s-2j)}$. -/
theorem coe_convolvedFibSection_eq_sum_fib {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection n k s : ℝ) =
      (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
            (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (Nat.fib (k * (n + 2 * s - 2 * j)) : ℝ) := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hdenk : φ ^ k - (-φ)⁻¹ ^ k = (φ + φ⁻¹) * (Nat.fib k : ℝ) := by
    have hsum : φ + φ⁻¹ ≠ 0 := by
      rw [goldenRatio_add_inv]
      positivity
    rw [fib_eq_goldenRatio_sub_inv k, mul_div_cancel₀ _ hsum]
  have h5s : ((φ + φ⁻¹) ^ (2 * s))⁻¹ = (5 : ℝ) ^ (-(s : ℤ)) := by
    rw [goldenRatio_add_inv, pow_mul, Real.sq_sqrt (by norm_num), zpow_neg, zpow_natCast]
  have hfkpow : ((Nat.fib k : ℝ) ^ (2 * s + 1))⁻¹ = (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) := by
    have hexp : -(2 * s + 1 : ℤ) = -((2 * s + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast]
  rw [coe_convolvedFibSection_eq_binet_alt hn hk s, hdenk, mul_pow,
    pow_succ (φ + φ⁻¹) (2 * s), div_eq_mul_inv, mul_inv, mul_inv, h5s, hfkpow]
  calc
    φ ^ (-(k * (n + 2 * s) : ℤ)) *
        (((5 : ℝ) ^ (-(s : ℤ)) * (φ + φ⁻¹)⁻¹) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ))) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
            (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (-(-1 : ℝ) ^ (k * n) * φ ^ (2 * k * j) + φ ^ (2 * k * (n + 2 * s - j)))
      = (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
          ∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
              (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              ((φ ^ (-(k * (n + 2 * s) : ℤ)) *
                (-(-1 : ℝ) ^ (k * n) * φ ^ (2 * k * j) + φ ^ (2 * k * (n + 2 * s - j)))) /
                (φ + φ⁻¹)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_eq_mul_inv]
        ring
    _ = (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
          ∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
              (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              (Nat.fib (k * (n + 2 * s - 2 * j)) : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_range] at hj
        congr 1
        set m : ℕ := n + 2 * s - 2 * j
        have hm : n + 2 * s = m + 2 * j := by omega
        have hp1 : φ ^ (-(k * (n + 2 * s) : ℤ)) * φ ^ (2 * k * j) =
            φ ^ (-(k * m : ℤ)) := by
          rw [← zpow_natCast φ (2 * k * j), ← zpow_add₀ hφ]
          congr 1
          have hkm : k * (n + 2 * s) = k * m + 2 * k * j := by rw [hm]; ring
          have hkmz := congrArg (Nat.cast (R := ℤ)) hkm
          push_cast at hkmz ⊢
          linarith
        have hp2 : φ ^ (-(k * (n + 2 * s) : ℤ)) * φ ^ (2 * k * (n + 2 * s - j)) =
            φ ^ (k * m) := by
          rw [← zpow_natCast φ (2 * k * (n + 2 * s - j)), ← zpow_natCast φ (k * m), ← zpow_add₀ hφ]
          congr 1
          have hkm : 2 * k * (n + 2 * s - j) = k * (n + 2 * s) + k * m := by
            have : 2 * (n + 2 * s - j) = (n + 2 * s) + m := by omega
            calc
              2 * k * (n + 2 * s - j) = k * (2 * (n + 2 * s - j)) := by ring
              _ = k * ((n + 2 * s) + m) := by rw [this]
              _ = k * (n + 2 * s) + k * m := by ring
          have hkmz := congrArg (Nat.cast (R := ℤ)) hkm
          push_cast at hkmz ⊢
          linarith
        have hpar : (-1 : ℝ) ^ (k * m) = (-1 : ℝ) ^ (k * n) := by
          have hkm : k * m = k * n + 2 * (k * (s - j)) := by
            have : m = n + 2 * (s - j) := by omega
            rw [this]
            ring
          rw [hkm, pow_add, pow_mul (-1 : ℝ) 2 (k * (s - j)), neg_one_sq, one_pow, mul_one]
        have hnum :
            φ ^ (-(k * (n + 2 * s) : ℤ)) *
                (-(-1 : ℝ) ^ (k * n) * φ ^ (2 * k * j) + φ ^ (2 * k * (n + 2 * s - j))) =
              φ ^ (k * m) - (-φ)⁻¹ ^ (k * m) := by
          have hexp : -(k * m : ℤ) = -((k * m : ℕ) : ℤ) := by push_cast; ring
          have hneg : (-φ)⁻¹ ^ (k * m) = (-1 : ℝ) ^ (k * n) * φ ^ (-(k * m : ℤ)) := by
            rw [inv_neg, neg_eq_neg_one_mul, mul_pow, hpar, inv_pow, hexp,
              goldenRatio_zpow_neg_natCast]
          calc
            φ ^ (-(k * (n + 2 * s) : ℤ)) *
                (-(-1 : ℝ) ^ (k * n) * φ ^ (2 * k * j) + φ ^ (2 * k * (n + 2 * s - j)))
              = -(-1 : ℝ) ^ (k * n) * (φ ^ (-(k * (n + 2 * s) : ℤ)) * φ ^ (2 * k * j)) +
                  (φ ^ (-(k * (n + 2 * s) : ℤ)) * φ ^ (2 * k * (n + 2 * s - j))) := by
                ring
            _ = -(-1 : ℝ) ^ (k * n) * φ ^ (-(k * m : ℤ)) + φ ^ (k * m) := by rw [hp1, hp2]
            _ = φ ^ (k * m) - (-φ)⁻¹ ^ (k * m) := by rw [hneg]; ring
        rw [hnum, ← fib_eq_goldenRatio_sub_inv (k * m)]

/-- Explicit representation of the convolved $k$-sections $\Phi_{n,k}^{(s)}$ in terms of
$k$-sections $\Phi_{n+2s-2j,k}$ (`Sequences__1_.tex:406`):
$\Phi_{n,k}^{(s)} = 5^{-s} (F_k)^{-2s} \sum_{j=0}^{s} (-1)^{(k-1)j} \binom{n+2s}{j}
\binom{n+s-1-j}{n-1} \Phi_{n+2s-2j,k}$. -/
theorem coe_convolvedFibSection_eq_sum_fibSection {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection n k s : ℝ) =
      (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
            (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (fibSection (n + 2 * s - 2 * j) k : ℝ) := by
  have hfk : (Nat.fib k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  rw [coe_convolvedFibSection_eq_sum_fib hn hk s]
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
          (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
          (Nat.fib (k * (n + 2 * s - 2 * j)) : ℝ) =
      (Nat.fib k : ℝ) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
            (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (fibSection (n + 2 * s - 2 * j) k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (Nat.fib (k * (n + 2 * s - 2 * j)) : ℝ) =
        (fibSection (n + 2 * s - 2 * j) k : ℝ) * (Nat.fib k : ℝ) := by
      rw [mul_comm k]
      exact_mod_cast (fibSection_mul_fib (n + 2 * s - 2 * j) k).symm
    rw [hmul]
    ring
  rw [hsum]
  have hpow : (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) * (Nat.fib k : ℝ) =
      (Nat.fib k : ℝ) ^ (-(2 * s : ℤ)) := by
    calc
      (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) * (Nat.fib k : ℝ)
        = (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) * (Nat.fib k : ℝ) ^ (1 : ℤ) := by rw [zpow_one]
      _ = (Nat.fib k : ℝ) ^ (-(2 * s : ℤ)) := by
        rw [← zpow_add₀ hfk]
        congr 1
        omega
  calc
    (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
        ((Nat.fib k : ℝ) *
          ∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
              (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              (fibSection (n + 2 * s - 2 * j) k : ℝ))
      = (5 : ℝ) ^ (-(s : ℤ)) * ((Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) * (Nat.fib k : ℝ)) *
          ∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
              (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              (fibSection (n + 2 * s - 2 * j) k : ℝ) := by ring
    _ = (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s : ℤ)) *
          ∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
              (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
              (fibSection (n + 2 * s - 2 * j) k : ℝ) := by rw [hpow]

/-- Explicit Lucas polynomial expansion of the convolved $k$-sections $\Phi_{n,k}^{(s)}$
(`Sequences__1_.tex:427`):
$\Phi_{n,k}^{(s)} = \sum_{j=0}^{\lfloor (n-1)/2 \rfloor} (-1)^{(k-1)j}
\binom{n+s-1-j}{j} \binom{n+s-1-2j}{s} (L_k)^{n-1-2j}$. -/
theorem convolvedFibSection_eq_sum_lucas {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection n k s : ℤ) =
      ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℤ) ^ ((k - 1) * j) * (Nat.choose (n + s - 1 - j) j : ℤ) *
          (Nat.choose (n + s - 1 - 2 * j) s : ℤ) *
          (Nat.lucas k : ℤ) ^ (n - 1 - 2 * j) := by
  apply Int.cast_injective (α := ℝ)
  have hsub : (n + s - 1 - s) / 2 + 1 = (n - 1) / 2 + 1 := by
    congr 1
    omega
  have hidxU : ((n + s - 1 : ℕ) : ℤ) = (n : ℤ) + (s : ℤ) - 1 := by omega
  rcases Nat.even_or_odd k with hkeven | hkodd
  · rw [Int.cast_natCast,
      coe_convolvedFibSection_eq_chebyshevU_even (K := ℝ) hn hk hkeven s, ← hidxU,
      iterate_derivative_chebyshevU_eval_eq_sum ℝ (n + s - 1) s ((1 / 2 : ℝ) * (Nat.lucas k : ℝ)),
      hsub]
    have hmul :
        (1 / ((2 : ℝ) ^ s * (Nat.factorial s : ℝ))) *
          ((Nat.factorial s : ℝ) *
            ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
              (-1 : ℝ) ^ j * (Nat.choose (n + s - 1 - j) j : ℝ) *
                (Nat.choose (n + s - 1 - 2 * j) s : ℝ) *
                (2 : ℝ) ^ (n + s - 1 - 2 * j) *
                ((1 / 2 : ℝ) * (Nat.lucas k : ℝ)) ^ (n + s - 1 - 2 * j - s)) =
        ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          ((Nat.factorial s : ℝ) / ((2 : ℝ) ^ s * (Nat.factorial s : ℝ))) *
            ((-1 : ℝ) ^ j * (Nat.choose (n + s - 1 - j) j : ℝ) *
              (Nat.choose (n + s - 1 - 2 * j) s : ℝ) *
              (2 : ℝ) ^ (n + s - 1 - 2 * j) *
              ((1 / 2 : ℝ) * (Nat.lucas k : ℝ)) ^ (n + s - 1 - 2 * j - s)) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hcast :
        (((∑ j ∈ Finset.range ((n - 1) / 2 + 1),
            (-1 : ℤ) ^ ((k - 1) * j) * (Nat.choose (n + s - 1 - j) j : ℤ) *
              (Nat.choose (n + s - 1 - 2 * j) s : ℤ) *
              (Nat.lucas k : ℤ) ^ (n - 1 - 2 * j)) : ℤ) : ℝ) =
        ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + s - 1 - j) j : ℝ) *
            (Nat.choose (n + s - 1 - 2 * j) s : ℝ) *
            (Nat.lucas k : ℝ) ^ (n - 1 - 2 * j) := by
      push_cast
      rfl
    rw [hmul, hcast]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hk1odd : Odd (k - 1) := by
      obtain ⟨m, rfl⟩ := hkeven
      exact ⟨m - 1, by omega⟩
    have hsgn : (-1 : ℝ) ^ ((k - 1) * j) = (-1 : ℝ) ^ j := by
      rw [pow_mul, hk1odd.neg_one_pow]
    have hidx1 : n + s - 1 - 2 * j - s = n - 1 - 2 * j := by omega
    have hpow2 : (2 : ℝ) ^ (n + s - 1 - 2 * j) = (2 : ℝ) ^ s * (2 : ℝ) ^ (n - 1 - 2 * j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsgn, hidx1, hpow2, mul_pow]
    have h2s : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
    have hfac : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    field_simp [h2s, hfac]
    have h2half : (2 : ℝ) ^ (n - 1 - 2 * j) * (1 / 2 : ℝ) ^ (n - 1 - 2 * j) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (Nat.choose (n + s - 1 - j) j : ℝ) * (Nat.choose (n + s - 1 - 2 * j) s : ℝ) *
          (2 : ℝ) ^ (n - 1 - 2 * j) * (1 / 2 : ℝ) ^ (n - 1 - 2 * j) *
          (Nat.lucas k : ℝ) ^ (n - 1 - 2 * j)
        = (Nat.choose (n + s - 1 - j) j : ℝ) * (Nat.choose (n + s - 1 - 2 * j) s : ℝ) *
            ((2 : ℝ) ^ (n - 1 - 2 * j) * (1 / 2 : ℝ) ^ (n - 1 - 2 * j)) *
            (Nat.lucas k : ℝ) ^ (n - 1 - 2 * j) := by ring
      _ = (Nat.choose (n + s - 1 - j) j : ℝ) * (Nat.choose (n + s - 1 - 2 * j) s : ℝ) *
            (Nat.lucas k : ℝ) ^ (n - 1 - 2 * j) := by rw [h2half, mul_one]
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast, Int.cast_natCast,
      coe_convolvedFibSection_eq_chebyshevU_odd hn hkodd s, ← hidxU,
      iterate_derivative_chebyshevU_eval_eq_sum ℂ (n + s - 1) s
        ((Complex.I / 2) * (Nat.lucas k : ℂ)),
      hsub, ← mul_assoc]
    have hmul :
        ((-Complex.I) ^ (n - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
          (Nat.factorial s : ℂ) *
            ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
              (-1 : ℂ) ^ j * (Nat.choose (n + s - 1 - j) j : ℂ) *
                (Nat.choose (n + s - 1 - 2 * j) s : ℂ) *
                (2 : ℂ) ^ (n + s - 1 - 2 * j) *
                ((Complex.I / 2) * (Nat.lucas k : ℂ)) ^ (n + s - 1 - 2 * j - s) =
        ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          ((Nat.factorial s : ℂ) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
            ((-Complex.I) ^ (n - 1) * (-1 : ℂ) ^ j *
              (Nat.choose (n + s - 1 - j) j : ℂ) *
              (Nat.choose (n + s - 1 - 2 * j) s : ℂ) *
              (2 : ℂ) ^ (n + s - 1 - 2 * j) *
              ((Complex.I / 2) * (Nat.lucas k : ℂ)) ^ (n + s - 1 - 2 * j - s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hmul]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hk1even : Even (k - 1) := by
      obtain ⟨m, rfl⟩ := hkodd
      exact ⟨m, by omega⟩
    have hsgnk : (-1 : ℂ) ^ ((k - 1) * j) = 1 := by
      rw [pow_mul, hk1even.neg_one_pow, one_pow]
    have hidx1 : n + s - 1 - 2 * j - s = n - 1 - 2 * j := by omega
    have hpow2 : (2 : ℂ) ^ (n + s - 1 - 2 * j) = (2 : ℂ) ^ s * (2 : ℂ) ^ (n - 1 - 2 * j) := by
      rw [← pow_add]
      congr 1
      omega
    have hidxn : n - 1 = (n - 1 - 2 * j) + 2 * j := by omega
    have hI : (-Complex.I) ^ (n - 1) * (-1 : ℂ) ^ j * Complex.I ^ (n - 1 - 2 * j) = 1 := by
      calc
        (-Complex.I) ^ (n - 1) * (-1 : ℂ) ^ j * Complex.I ^ (n - 1 - 2 * j)
          = (-Complex.I) ^ ((n - 1 - 2 * j) + 2 * j) * (-1 : ℂ) ^ j *
              Complex.I ^ (n - 1 - 2 * j) := by rw [← hidxn]
        _ = ((-Complex.I) * Complex.I) ^ (n - 1 - 2 * j) *
              ((-Complex.I) ^ 2) ^ j * (-1 : ℂ) ^ j := by
            rw [pow_add, pow_mul (-Complex.I) 2 j, mul_pow]
            ring
        _ = 1 := by
          have hII : -Complex.I * Complex.I = 1 := by
            rw [neg_mul, Complex.I_mul_I, neg_neg]
          have hIsq : (-Complex.I) ^ 2 = -1 := by
            rw [neg_sq, Complex.I_sq]
          rw [hII, hIsq, one_pow, one_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hsgnk, one_mul, hidx1, hpow2, mul_pow, div_pow]
    have h2s : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
    have h2m : (2 : ℂ) ^ (n - 1 - 2 * j) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hfac : (Nat.factorial s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    calc
      (Nat.factorial s : ℂ) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ)) *
          ((-Complex.I) ^ (n - 1) * (-1 : ℂ) ^ j *
            (Nat.choose (n + s - 1 - j) j : ℂ) *
            (Nat.choose (n + s - 1 - 2 * j) s : ℂ) *
            ((2 : ℂ) ^ s * (2 : ℂ) ^ (n - 1 - 2 * j)) *
            (Complex.I ^ (n - 1 - 2 * j) / (2 : ℂ) ^ (n - 1 - 2 * j) *
              (Nat.lucas k : ℂ) ^ (n - 1 - 2 * j)))
        = ((Nat.factorial s : ℂ) / (Nat.factorial s : ℂ)) *
            ((2 : ℂ) ^ s / (2 : ℂ) ^ s) *
            ((2 : ℂ) ^ (n - 1 - 2 * j) / (2 : ℂ) ^ (n - 1 - 2 * j)) *
            ((-Complex.I) ^ (n - 1) * (-1 : ℂ) ^ j * Complex.I ^ (n - 1 - 2 * j)) *
            (Nat.choose (n + s - 1 - j) j : ℂ) *
            (Nat.choose (n + s - 1 - 2 * j) s : ℂ) *
            (Nat.lucas k : ℂ) ^ (n - 1 - 2 * j) := by ring
      _ = (Nat.choose (n + s - 1 - j) j : ℂ) *
            (Nat.choose (n + s - 1 - 2 * j) s : ℂ) *
            (Nat.lucas k : ℂ) ^ (n - 1 - 2 * j) := by
          rw [div_self hfac, div_self h2s, div_self h2m, hI]
          ring

/-- Explicit Lucas polynomial expansion `\eqref{eq3}` of the $k$-sections $\Phi_{n,k}$
(`Sequences__1_.tex:155`):
$\Phi_{n,k} = \sum_{j=0}^{\lfloor (n-1)/2 \rfloor} (-1)^{(k-1)j} \binom{n-1-j}{j}
(L_k)^{n-1-2j}$. -/
theorem fibSection_eq_sum_lucas {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (fibSection n k : ℤ) =
      ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℤ) ^ ((k - 1) * j) * (Nat.choose (n - 1 - j) j : ℤ) *
          (Nat.lucas k : ℤ) ^ (n - 1 - 2 * j) := by
  have h := convolvedFibSection_eq_sum_lucas hn hk 0
  simpa using h

/-- Combinatorial identity `\eqref{eq22}` equating the Lucas polynomial sum and the Fibonacci
sum for $\Phi_{n,k}^{(s)}$ (`Sequences__1_.tex:432-434`):
$\sum_{j=0}^{\lfloor (n-1)/2 \rfloor} (-1)^{(k-1)j} \binom{n+s-1-j}{j} \binom{n+s-1-2j}{s}
(L_k)^{n-1-2j} = 5^{-s} (F_k)^{-2s-1} \sum_{j=0}^{s} (-1)^{(k-1)j} \binom{n+2s}{j}
\binom{n+s-1-j}{n-1} F_{k(n+2s-2j)}$. -/
theorem sum_lucas_eq_sum_fib {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (s : ℕ) :
    (∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + s - 1 - j) j : ℝ) *
          (Nat.choose (n + s - 1 - 2 * j) s : ℝ) *
          (Nat.lucas k : ℝ) ^ (n - 1 - 2 * j)) =
      (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (n + 2 * s) j : ℝ) *
            (Nat.choose (n + s - 1 - j) (n - 1) : ℝ) *
            (Nat.fib (k * (n + 2 * s - 2 * j)) : ℝ) := by
  have hluc := congrArg (Int.cast (R := ℝ)) (convolvedFibSection_eq_sum_lucas hn hk s)
  push_cast at hluc
  rw [← hluc, coe_convolvedFibSection_eq_sum_fib hn hk s]

end Papers.arxiv_2603_08636
