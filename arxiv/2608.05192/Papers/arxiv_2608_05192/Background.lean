module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Kumar Rathie, Feng Qi, Dongkyu Lim,
   "Extensions of several famous combinatorial identities via hypergeometric functions",
   arXiv:2608.05192 (v2), https://arxiv.org/abs/2608.05192. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Section 1 Background: Hypergeometric Summations, Gauss's Theorems, and Pochhammer Conversions

This module formalizes the Section 1.1, 1.2, and 1.4 conversion background of Rathie, Qi, and Lim
(`arXiv:2608.05192v2`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. Pochhammer duplication, factorial conversions, and the binomial/Catalan formulas
   `(1.22)`–`(1.26)` (`ringChoose_add_sub_one_eq_ascPochhammer`, `catalan_eq_ascPochhammer`).
2. Gauss's first summation theorem `(1.1)`, Gauss's second summation theorem `(1.2)`, and the
   extended Gauss summation theorem `(1.3)` (`extended_gauss_summation`).
-/

@[expose] public section

namespace Papers.arxiv_2608_05192

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology Real

/-! ### 1. Pochhammer, Binomial, and Catalan Conversions (`(1.22)`–`(1.26)`) -/

/-- For a non-pole parameter `d` (`d + m ≠ 0` for all `m`), `(d + 1)_k / (d)_k = 1 + k / d`. -/
theorem ascPochhammer_succ_div {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (k : ℕ) :
    (ascPochhammer ℂ k).eval (d + 1) / (ascPochhammer ℂ k).eval d = 1 + (k : ℂ) / d := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    exact hd m (by linear_combination hm)
  have hrel : d * (ascPochhammer ℂ k).eval (d + 1) = (d + k) * (ascPochhammer ℂ k).eval d := by
    rw [← Hypergeometric.ascPochhammer_eval_succ_left k d, ascPochhammer_succ_eval]; ring
  rw [div_eq_iff hdk]
  field_simp [hd0]
  linear_combination hrel

/-- Evaluation `(2)_k = (k + 1)!` in `ℂ`. -/
theorem ascPochhammer_eval_two (k : ℕ) : (ascPochhammer ℂ k).eval 2 = ((k + 1)! : ℂ) := by
  have h := factorial_mul_ascPochhammer ℂ 1 k
  norm_num [Nat.add_comm 1 k] at h
  exact h

/-- Evaluation `(3)_k = (k + 2)! / 2` in `ℂ`. -/
theorem ascPochhammer_eval_three (k : ℕ) : (ascPochhammer ℂ k).eval 3 = ((k + 2)! : ℂ) / 2 := by
  have h := factorial_mul_ascPochhammer ℂ 2 k
  norm_num [Nat.add_comm 2 k] at h
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
  linear_combination h

/-- Pochhammer duplication: `2 ^ (2 * k) * (x)_k * (x + 1/2)_k = (2 * x)_{2 * k}`. -/
theorem ascPochhammer_duplication (x : ℂ) (k : ℕ) :
    (2 : ℂ) ^ (2 * k) * (ascPochhammer ℂ k).eval x * (ascPochhammer ℂ k).eval (x + 1 / 2) =
      (ascPochhammer ℂ (2 * k)).eval (2 * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_add]
    have hfac : (2 : ℂ) ^ 2 * (x + k) * (x + 1 / 2 + k) =
        (2 * x + ↑(2 * k)) * (2 * x + ↑(2 * k + 1)) := by
      push_cast; ring
    calc (2 : ℂ) ^ (2 * k) * (2 : ℂ) ^ 2 * ((ascPochhammer ℂ k).eval x * (x + k)) *
          ((ascPochhammer ℂ k).eval (x + 1 / 2) * (x + 1 / 2 + k))
        = ((2 : ℂ) ^ (2 * k) * (ascPochhammer ℂ k).eval x *
            (ascPochhammer ℂ k).eval (x + 1 / 2)) *
            ((2 : ℂ) ^ 2 * (x + k) * (x + 1 / 2 + k)) := by ring
      _ = (ascPochhammer ℂ (2 * k)).eval (2 * x) *
            ((2 * x + ↑(2 * k)) * (2 * x + ↑(2 * k + 1))) := by rw [ih, hfac]
      _ = _ := by ring

/-- Even factorial formula `(2n)! = 2^{2n} n! (1/2)_n`. -/
theorem factorial_two_mul_eq (n : ℕ) :
    ((2 * n)! : ℂ) = (2 : ℂ) ^ (2 * n) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (1 / 2) := by
  have h := ascPochhammer_duplication (1 / 2 : ℂ) n
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    ascPochhammer_eval_one, ascPochhammer_eval_one] at h
  linear_combination -h

/-- Odd factorial formula `(2n + 1)! = 2^{2n} n! (3/2)_n`. -/
theorem factorial_two_mul_add_one_eq (n : ℕ) :
    ((2 * n + 1)! : ℂ) = (2 : ℂ) ^ (2 * n) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (3 / 2) := by
  have h := ascPochhammer_duplication (1 : ℂ) n
  rw [show (2 : ℂ) * 1 = 2 by norm_num, show (1 : ℂ) + 1 / 2 = 3 / 2 by norm_num,
    ascPochhammer_eval_one, ascPochhammer_eval_two] at h
  linear_combination -h

/-- Identity `(1.23)`a: `C(2n, n) = 2^{2n} * (1/2)_n / (1)_n`. -/
theorem centralBinom_eq_ascPochhammer (n : ℕ) :
    ((2 * n).choose n : ℂ) =
      (2 : ℂ) ^ (2 * n) * ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval 1) := by
  have hfac0 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega] at hfac0
  have hfac : (((2 * n).choose n * n ! * n ! : ℕ) : ℂ) = ((2 * n)! : ℂ) := by exact_mod_cast hfac0
  have hcast : ((2 * n).choose n : ℂ) * (n ! : ℂ) * (n ! : ℂ) = ((2 * n)! : ℂ) := by
    simpa [Nat.cast_mul] using hfac
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ascPochhammer_eval_one, mul_div_assoc', eq_div_iff hn_ne]
  have h2 := factorial_two_mul_eq n
  rw [← hcast] at h2
  have h3 : ((2 * n).choose n : ℂ) * (n ! : ℂ) * (n ! : ℂ) =
      ((2 : ℂ) ^ (2 * n) * (ascPochhammer ℂ n).eval (1 / 2)) * (n ! : ℂ) := by
    linear_combination h2
  exact mul_right_cancel₀ hn_ne h3

/-- Identity `(1.23)`b: `C(n, k) = (-1)^k * (-n)_k / (1)_k`. -/
theorem choose_eq_ascPochhammer (n k : ℕ) :
    (n.choose k : ℂ) =
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(n : ℂ)) / (ascPochhammer ℂ k).eval 1 := by
  rw [ascPochhammer_eval_one, mul_div_assoc,
    Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Identity `(1.24)`a: `C(k + n, k) = (n + 1)_k / (1)_k`. -/
theorem choose_add_eq_ascPochhammer (n k : ℕ) :
    ((k + n).choose k : ℂ) =
      (ascPochhammer ℂ k).eval ((n : ℂ) + 1) / (ascPochhammer ℂ k).eval 1 := by
  have hfac0 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + n)
  rw [Nat.add_sub_cancel_left] at hfac0
  have hfac : (((k + n).choose k * k ! * n ! : ℕ) : ℂ) = ((k + n)! : ℂ) := by exact_mod_cast hfac0
  have hcast : ((k + n).choose k : ℂ) * (k ! : ℂ) * (n ! : ℂ) = ((k + n)! : ℂ) := by
    simpa [Nat.cast_mul] using hfac
  have hpoch := factorial_mul_ascPochhammer ℂ n k
  rw [Nat.add_comm n k] at hpoch
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ascPochhammer_eval_one, eq_div_iff hk_ne]
  exact mul_right_cancel₀ hn_ne (by linear_combination hcast - hpoch)

/-- Identity `(1.24)`b: `C(n + 1, k + 1) = (-1)^k * (n + 1) * (-n)_k / (2)_k`. -/
theorem choose_succ_eq_ascPochhammer (n k : ℕ) :
    ((n + 1).choose (k + 1) : ℂ) =
      (-1 : ℂ) ^ k * (n + 1) * (ascPochhammer ℂ k).eval (-(n : ℂ)) /
        (ascPochhammer ℂ k).eval 2 := by
  have hsucc : (((n + 1) * n.choose k : ℕ) : ℂ) =
      (((n + 1).choose (k + 1) * (k + 1) : ℕ) : ℂ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  push_cast at hsucc
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    eq_div_iff (mul_ne_zero hk1_ne hk_ne)]
  have hch := choose_eq_ascPochhammer n k
  rw [ascPochhammer_eval_one, eq_div_iff hk_ne] at hch
  linear_combination (n + 1 : ℂ) * hch - (k ! : ℂ) * hsucc

/-- Identity `(1.25)`a: `Ring.choose (k + d) (k + 1) = d * (d + 1)_k / (2)_k`. -/
theorem ringChoose_add_succ_eq_ascPochhammer (d : ℂ) (k : ℕ) :
    Ring.choose ((k : ℂ) + d) (k + 1) =
      d * (ascPochhammer ℂ k).eval (d + 1) / (ascPochhammer ℂ k).eval 2 := by
  have hmc : Ring.choose ((k : ℂ) + d) (k + 1) = Ring.multichoose d (k + 1) := by
    rw [Ring.choose]; congr 1; push_cast; ring
  have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer d (k + 1)
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval,
    Hypergeometric.ascPochhammer_eval_succ_left k d, ← hmc] at hfac
  have hne : (((k + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  rw [ascPochhammer_eval_two, eq_div_iff hne]
  exact (mul_comm _ _).trans hfac

/-- Identity `(1.25)`b: `C(n, 2k) = (-n/2)_k * (-n/2 + 1/2)_k / ((1/2)_k * (1)_k)`. -/
theorem choose_two_mul_eq_ascPochhammer (n k : ℕ) :
    (n.choose (2 * k) : ℂ) =
      (ascPochhammer ℂ k).eval (-((n : ℂ) / 2)) *
          (ascPochhammer ℂ k).eval (-((n : ℂ) / 2) + 1 / 2) /
        ((ascPochhammer ℂ k).eval (1 / 2) * (ascPochhammer ℂ k).eval 1) := by
  have hnum := ascPochhammer_duplication (-((n : ℂ) / 2)) k
  rw [show (2 : ℂ) * (-((n : ℂ) / 2)) = -(n : ℂ) by ring] at hnum
  have h2k := factorial_two_mul_eq k
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hhalf_ne : (ascPochhammer ℂ k).eval (1 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hch := choose_eq_ascPochhammer n (2 * k)
  rw [show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul,
    ascPochhammer_eval_one] at hch
  rw [ascPochhammer_eval_one, hch, eq_div_iff (mul_ne_zero hhalf_ne hk_ne)]
  have h1 : (ascPochhammer ℂ (2 * k)).eval (-(n : ℂ)) / ((2 * k)! : ℂ) *
      ((ascPochhammer ℂ k).eval (1 / 2) * (k ! : ℂ)) =
      ((2 : ℂ) ^ (2 * k) * (k ! : ℂ) * (ascPochhammer ℂ k).eval (1 / 2)) / ((2 * k)! : ℂ) *
        ((ascPochhammer ℂ k).eval (-((n : ℂ) / 2)) *
          (ascPochhammer ℂ k).eval (-((n : ℂ) / 2) + 1 / 2)) := by
    rw [← hnum]; ring
  rw [h1, ← h2k, div_self (Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero), one_mul]

/-- Identity `(1.26)`a: `Ring.choose (k + d) k = (d + 1)_k / (1)_k`. -/
theorem ringChoose_add_eq_ascPochhammer (d : ℂ) (k : ℕ) :
    Ring.choose ((k : ℂ) + d) k =
      (ascPochhammer ℂ k).eval (d + 1) / (ascPochhammer ℂ k).eval 1 := by
  have hmc : Ring.choose ((k : ℂ) + d) k = Ring.multichoose (d + 1) k := by
    rw [Ring.choose]; congr 1; ring
  have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (d + 1) k
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval, ← hmc] at hfac
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ascPochhammer_eval_one, eq_div_iff hk_ne]
  exact (mul_comm _ _).trans hfac

/-- Shifted version of `(1.26)`a: `Ring.choose (k + d - 1) k = (d)_k / (1)_k`. -/
theorem ringChoose_add_sub_one_eq_ascPochhammer (d : ℂ) (k : ℕ) :
    Ring.choose ((k : ℂ) + d - 1) k =
      (ascPochhammer ℂ k).eval d / (ascPochhammer ℂ k).eval 1 := by
  simpa [sub_add_cancel, add_sub_assoc] using ringChoose_add_eq_ascPochhammer (d - 1) k

/-- Identity `(1.26)`b and `(1.22)`: `C_n = 2^{2n} * (1/2)_n / (2)_n`. -/
theorem catalan_eq_ascPochhammer (n : ℕ) :
    (catalan n : ℂ) =
      (2 : ℂ) ^ (2 * n) * ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval 2) := by
  have hcat : (((n + 1) * catalan n : ℕ) : ℂ) = ((2 * n).choose n : ℂ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  push_cast at hcat
  have hcb := centralBinom_eq_ascPochhammer n
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hk_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ascPochhammer_eval_one, mul_div_assoc', eq_div_iff hk_ne] at hcb
  rw [ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_div_assoc', eq_div_iff (mul_ne_zero hn1_ne hk_ne), ← mul_assoc,
    mul_comm (catalan n : ℂ), hcat, hcb]

/-! ### 2. Gauss's Summation Theorems (`(1.1)`–`(1.3)`) -/

/-- **Gauss's first summation theorem** `(1.1)`: for `c + n ≠ 0` (`∀ n : ℕ`) and
`0 < (c - a - b).re`, `₂F₁(a, b; c; 1) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`. -/
theorem gauss_first_summation {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    ordinaryHypergeometric a b c 1 =
      Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  rw [ordinaryHypergeometric_eq_tsum]
  simpa only [smul_eq_mul, one_pow, mul_one] using
    Complex.tsum_ordinaryHypergeometricCoefficient hc hcab

/-- Generalized `ₚF_q` form of Gauss's first summation theorem `(1.1)`. -/
theorem gauss_first_summation_generalized {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hcab : 0 < (c - a - b).re) :
    Hypergeometric.generalized ![a, b] ![c] 1 =
      Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  rw [Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]
  exact gauss_first_summation hc hcab

/-- **Extended Gauss summation theorem** `(1.3)`: for `c + 1 + n ≠ 0`, `d + n ≠ 0` (`∀ n : ℕ`),
and `0 < (c - a - b).re`,
`₃F₂(a, b, d + 1; c + 1, d; 1) =
(c - a - b + a * b / d) * Γ(c + 1) Γ(c - a - b) / (Γ(c - a + 1) Γ(c - b + 1))`. -/
theorem extended_gauss_summation {a b c d : ℂ} (hc : ∀ n : ℕ, c + 1 + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    Hypergeometric.generalized ![a, b, d + 1] ![c + 1, d] 1 =
      (c - a - b + a * b / d) *
        (Complex.Gamma (c + 1) * Complex.Gamma (c - a - b) /
          (Complex.Gamma (c - a + 1) * Complex.Gamma (c - b + 1))) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hc0 : c + 1 ≠ 0 := by simpa using hc 0
  have hc2 : ∀ n : ℕ, (c + 2) + n ≠ 0 := fun n heq ↦ by
    apply hc (n + 1); push_cast; linear_combination heq
  have hcab1 : 0 < (c + 1 - a - b).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hcab ⊢; linarith
  have hcab2 : 0 < (c + 2 - (a + 1) - (b + 1)).re := by
    simpa [show c + 2 - (a + 1) - (b + 1) = c - a - b by ring] using hcab
  have h1 := Complex.hasSum_ordinaryHypergeometricCoefficient hc hcab1
  have h2 := Complex.hasSum_ordinaryHypergeometricCoefficient hc2 hcab2
  have h2_shift : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
      a * b / (d * (c + 1)) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 2) (k - 1))
      (a * b / (d * (c + 1)) *
        (Complex.Gamma (c + 2) * Complex.Gamma (c + 2 - (a + 1) - (b + 1)) /
          (Complex.Gamma (c + 2 - (a + 1)) * Complex.Gamma (c + 2 - (b + 1))))) := by
    rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
    simpa only [↓reduceIte, sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel] using
      h2.mul_left (a * b / (d * (c + 1)))
  have hsum : HasSum (Hypergeometric.generalizedCoeff ![a, b, d + 1] ![c + 1, d] 1)
      (Complex.Gamma (c + 1) * Complex.Gamma (c + 1 - a - b) /
          (Complex.Gamma (c + 1 - a) * Complex.Gamma (c + 1 - b)) +
        a * b / (d * (c + 1)) *
          (Complex.Gamma (c + 2) * Complex.Gamma (c + 2 - (a + 1) - (b + 1)) /
            (Complex.Gamma (c + 2 - (a + 1)) * Complex.Gamma (c + 2 - (b + 1))))) := by
    refine (h1.add h2_shift).congr_fun fun k ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hd m (by linear_combination hm)
    have hck : (ascPochhammer ℂ k).eval (c + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hc m (by linear_combination hm)
    cases k with
    | zero => simp [ordinaryHypergeometricCoefficient]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        ordinaryHypergeometricCoefficient]
      have hds := ascPochhammer_succ_div hd (m + 1)
      have ha1 := Hypergeometric.ascPochhammer_eval_succ_left m a
      have hb1 := Hypergeometric.ascPochhammer_eval_succ_left m b
      have hc1 := Hypergeometric.ascPochhammer_eval_succ_left m (c + 1)
      have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hc_m : (ascPochhammer ℂ m).eval (c + 2) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact hc2 j (by linear_combination hj)
      rw [div_eq_iff hdk] at hds
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [show c + 1 + 1 = c + 2 by ring] at hc1
      rw [hds, ha1, hb1, hc1]
      push_cast
      field_simp [hd0, hc0, hm1_ne, hm_ne, hdk, hck, hc_m]
  rw [Hypergeometric.generalized_def, hsum.tsum_eq]
  have hcab_ne : c - a - b ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hcab; exact lt_irrefl 0 hcab
  have hGc2 : Complex.Gamma (c + 2) = (c + 1) * Complex.Gamma (c + 1) := by
    rw [show c + 2 = (c + 1) + 1 by ring, Complex.Gamma_add_one (c + 1) hc0]
  have hGcab1 : Complex.Gamma (c + 1 - a - b) = (c - a - b) * Complex.Gamma (c - a - b) := by
    rw [show c + 1 - a - b = (c - a - b) + 1 by ring, Complex.Gamma_add_one _ hcab_ne]
  rw [hGc2, hGcab1, show c + 2 - (a + 1) - (b + 1) = c - a - b by ring,
    show c + 2 - (a + 1) = c - a + 1 by ring, show c + 2 - (b + 1) = c - b + 1 by ring,
    show c + 1 - a = c - a + 1 by ring, show c + 1 - b = c - b + 1 by ring]
  field_simp [hd0, hc0]

/-- Remark after `(1.3)`: at `d = c`, `(1.3)` reduces to Gauss's first summation theorem `(1.1)`. -/
theorem extended_gauss_summation_eq_gauss_first {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hcab : 0 < (c - a - b).re) :
    Hypergeometric.generalized ![a, b, c + 1] ![c + 1, c] 1 =
      ordinaryHypergeometric a b c 1 := by
  have hc1 : ∀ n : ℕ, c + 1 + n ≠ 0 := fun n heq ↦ by
    apply hc (n + 1); push_cast; linear_combination heq
  have hc0 : c ≠ 0 := by simpa using hc 0
  rw [extended_gauss_summation hc1 hc hcab, gauss_first_summation hc hcab]
  rw [Complex.Gamma_add_one c hc0]
  by_cases hca : c - a = 0
  · have hac : a = c := (sub_eq_zero.mp hca).symm
    subst hac
    simp only [sub_self, zero_sub, zero_add, Complex.Gamma_one, one_mul, Complex.Gamma_zero,
      zero_mul, div_zero, mul_eq_zero, div_eq_zero_iff]
    left; field_simp [hc0]; ring
  by_cases hcb : c - b = 0
  · have hbc : b = c := (sub_eq_zero.mp hcb).symm
    subst hbc
    simp only [sub_sub_cancel_left, sub_self, zero_add, Complex.Gamma_one, mul_one,
      Complex.Gamma_zero, mul_zero, div_zero, mul_eq_zero, div_eq_zero_iff]
    left; field_simp [hc0]; ring
  rw [Complex.Gamma_add_one (c - a) hca, Complex.Gamma_add_one (c - b) hcb]
  have hnum : c - a - b + a * b / c = (c - a) * (c - b) / c := by
    field_simp [hc0]; ring
  rw [hnum]
  field_simp [hc0, hca, hcb]

private lemma iteratedDeriv_gauss_ode_zero {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {h : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) (hh : AnalyticOnNhd ℂ h U)
    (hode : ∀ z ∈ U, z * (1 - z) * deriv (deriv h) z + (c - (a + b + 1) * z) * deriv h z -
      a * b * h z = 0)
    (h0 : h 0 = 0) (n : ℕ) : iteratedDeriv n h 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using h0
    | succ m =>
      have h0U : (0 : ℂ) ∈ U := mem_of_mem_nhds hU
      have hfun : (fun z : ℂ ↦ z * (1 - z) * deriv (deriv h) z +
          (c - (a + b + 1) * z) * deriv h z - a * b * h z) =ᶠ[𝓝 (0 : ℂ)] 0 := by
        filter_upwards [hU] with z hz using hode z hz
      have hder : iteratedDeriv m (fun z : ℂ ↦ z * (1 - z) * deriv (deriv h) z +
          (c - (a + b + 1) * z) * deriv h z - a * b * h z) 0 = 0 := by
        rw [hfun.iteratedDeriv_eq]; simp
      have hh0 : ContDiffAt ℂ m h 0 := (hh 0 h0U).contDiffAt
      have hh1 : ContDiffAt ℂ m (deriv h) 0 := (hh.deriv 0 h0U).contDiffAt
      have hh2 : ContDiffAt ℂ m (deriv (deriv h)) 0 := (hh.deriv.deriv 0 h0U).contDiffAt
      have hp1 : ContDiffAt ℂ m (fun z : ℂ ↦ z * (1 - z)) 0 :=
        contDiffAt_id.mul (contDiffAt_const.sub contDiffAt_id)
      have hp2 : ContDiffAt ℂ m (fun z : ℂ ↦ c - (a + b + 1) * z) 0 :=
        contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
      have hA : ContDiffAt ℂ m (fun z ↦ z * (1 - z) * deriv (deriv h) z) 0 := hp1.mul hh2
      have hB : ContDiffAt ℂ m (fun z ↦ (c - (a + b + 1) * z) * deriv h z) 0 := hp2.mul hh1
      have hC : ContDiffAt ℂ m (fun z ↦ a * b * h z) 0 := contDiffAt_const.mul hh0
      rw [iteratedDeriv_fun_sub (hA.add hB) hC, iteratedDeriv_fun_add hA hB,
        iteratedDeriv_const_mul (a * b) hh0, ih m (by omega), mul_zero, sub_zero] at hder
      have htermA : iteratedDeriv m (fun z : ℂ ↦ z * (1 - z) * deriv (deriv h) z) 0 =
          (m : ℂ) * iteratedDeriv (m + 1) h 0 := by
        rw [iteratedDeriv_fun_mul hp1 hh2]
        cases m with
        | zero => simp
        | succ r =>
          rw [sum_eq_single 1]
          · have hd1 : deriv (fun z : ℂ ↦ z * (1 - z)) 0 = 1 := by
              have hda : HasDerivAt (fun z : ℂ ↦ z * (1 - z)) (1 * (1 - 0) + 0 * (-1)) 0 :=
                (hasDerivAt_id 0).mul ((hasDerivAt_id 0).const_sub 1)
              simpa using hda.deriv
            rw [Nat.choose_one_right, iteratedDeriv_one, hd1, mul_one, Nat.add_sub_cancel,
              ← iteratedDeriv_succ', ← iteratedDeriv_succ']
          · intro k hk hk1
            have hkm : k ≤ r + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
            cases k with
            | zero => simp
            | succ j =>
              cases j with
              | zero => exact absurd rfl hk1
              | succ t =>
                have hid0 : iteratedDeriv (r + 1 - (t + 2)) (deriv (deriv h)) 0 = 0 := by
                  rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
                  exact ih _ (by omega)
                rw [hid0, mul_zero]
          · intro h1; exact absurd (mem_range.mpr (by omega)) h1
      have htermB : iteratedDeriv m (fun z : ℂ ↦ (c - (a + b + 1) * z) * deriv h z) 0 =
          c * iteratedDeriv (m + 1) h 0 := by
        rw [iteratedDeriv_fun_mul hp2 hh1, sum_eq_single 0]
        · simp [← iteratedDeriv_succ']
        · intro k hk hk0
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hid0 : iteratedDeriv (m - k) (deriv h) 0 = 0 := by
            rw [← iteratedDeriv_succ']
            exact ih _ (by omega)
          rw [hid0, mul_zero]
        · intro h0'; exact absurd (mem_range.mpr (Nat.succ_pos m)) h0'
      rw [htermA, htermB] at hder
      have hfac : (c + (m : ℂ)) * iteratedDeriv (m + 1) h 0 = 0 := by linear_combination hder
      exact (mul_eq_zero.mp hfac).resolve_left (hc m)

/-- **Quadratic transformation for Gauss's second summation**: for `(a + b + 1)/2 ∉ ℤ_0^-` and
`x ∈ [0, 1/2)`,
`₂F₁(a, b; (a + b + 1)/2; x) = ₂F₁(a/2, b/2; (a + b + 1)/2; 4 x (1 - x))`. -/
theorem quadratic_transform_2F1 (a b : ℂ) (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    ordinaryHypergeometric a b ((a + b + 1) / 2) (x : ℂ) =
      ordinaryHypergeometric (a / 2) (b / 2) ((a + b + 1) / 2) ((4 * x * (1 - x) : ℝ) : ℂ) := by
  let c : ℂ := (a + b + 1) / 2
  let w : ℂ → ℂ := fun z ↦ 4 * z * (1 - z)
  let U : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ ‖w z‖ < 1}
  let f : ℂ → ℂ := ordinaryHypergeometric a b c
  let H : ℂ → ℂ := ordinaryHypergeometric (a / 2) (b / 2) c
  let g : ℂ → ℂ := fun z ↦ H (w z)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)).norm) continuous_const)
  have h0U : (0 : ℂ) ∈ U := by simp [U, w]
  have hf_ana : AnalyticOnNhd ℂ f U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c).mono fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hz.1
  have hH_ana : AnalyticOnNhd ℂ H (Metric.ball 0 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (a / 2) (b / 2) c
  have hw_ana : AnalyticOnNhd ℂ w U := fun z _ ↦
    (analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)
  have hg_ana : AnalyticOnNhd ℂ g U := fun z hz ↦
    (hH_ana (w z) (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)).comp (hw_ana z hz)
  have hode : ∀ z ∈ U, z * (1 - z) * deriv (deriv (fun u ↦ f u - g u)) z +
      (c - (a + b + 1) * z) * deriv (fun u ↦ f u - g u) z - a * b * (f z - g z) = 0 := by
    intro z hz
    have hfz_ode := ordinaryHypergeometric_ode a b hc hz.1
    have hHz_ode := ordinaryHypergeometric_ode (a / 2) (b / 2) hc hz.2
    have hdw : ∀ u : ℂ, HasDerivAt w (4 * (1 - 2 * u)) u := fun u ↦ by
      have h1 : HasDerivAt (fun t : ℂ ↦ 4 * t) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
      have h2 : HasDerivAt (fun t : ℂ ↦ 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
      exact (h1.mul h2).congr_deriv (by ring)
    have hdg : ∀ u ∈ U, HasDerivAt g (4 * (1 - 2 * u) * deriv H (w u)) u := fun u hu ↦ by
      have hHd := (hH_ana (w u)
        (by simpa [Metric.mem_ball, dist_zero_right] using hu.2)).differentiableAt
      exact (hHd.hasDerivAt.comp u (hdw u)).congr_deriv (by ring)
    have hdg_ev : deriv g =ᶠ[𝓝 z] fun u ↦ 4 * (1 - 2 * u) * deriv H (w u) := by
      filter_upwards [hU_open.mem_nhds hz] with u hu using (hdg u hu).deriv
    have hHd' : DifferentiableAt ℂ (deriv H) (w z) :=
      (hH_ana.deriv (w z)
        (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)).differentiableAt
    have hdHcomp : HasDerivAt (fun u ↦ deriv H (w u))
        (4 * (1 - 2 * z) * deriv (deriv H) (w z)) z :=
      (hHd'.hasDerivAt.comp z (hdw z)).congr_deriv (by ring)
    have hdlin : HasDerivAt (fun u : ℂ ↦ 4 * (1 - 2 * u)) (-8) z := by
      have h := ((hasDerivAt_id z).const_mul (2 : ℂ)).const_sub (1 : ℂ)
      exact (h.const_mul (4 : ℂ)).congr_deriv (by ring)
    have hd2g : HasDerivAt (deriv g)
        (-8 * deriv H (w z) + 16 * (1 - 2 * z) ^ 2 * deriv (deriv H) (w z)) z := by
      refine ((hdlin.mul hdHcomp).congr_of_eventuallyEq hdg_ev).congr_deriv ?_
      ring
    have hd_sub : deriv (fun u ↦ f u - g u) =ᶠ[𝓝 z] fun u ↦ deriv f u - deriv g u := by
      filter_upwards [hU_open.mem_nhds hz] with u hu
      exact deriv_sub (hf_ana u hu).differentiableAt (hg_ana u hu).differentiableAt
    have hd2_sub : deriv (deriv (fun u ↦ f u - g u)) z = deriv (deriv f) z - deriv (deriv g) z := by
      rw [hd_sub.deriv_eq]
      exact deriv_sub (hf_ana.deriv z hz).differentiableAt
        (hg_ana.deriv z hz).differentiableAt
    rw [hd2_sub, hd_sub.eq_of_nhds, (hdg z hz).deriv, hd2g.deriv]
    dsimp only [f, g, H, w, c] at hfz_ode hHz_ode ⊢
    linear_combination hfz_ode - 4 * hHz_ode
  have hfg_ana : AnalyticOnNhd ℂ (fun u ↦ f u - g u) U := hf_ana.sub hg_ana
  have hiter : ∀ n : ℕ, iteratedDeriv n (fun u ↦ f u - g u) 0 = 0 :=
    iteratedDeriv_gauss_ode_zero hc (hU_open.mem_nhds h0U) hfg_ana hode (by simp [f, g, H, w])
  have hord : analyticOrderAt (fun u ↦ f u - g u) 0 = ⊤ := by
    by_contra hne
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    have hle := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hfg_ana 0 h0U)
      (n := k + 1)).mpr fun i _ ↦ hiter i
    rw [← hk] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have hev : (fun u ↦ f u - g u) =ᶠ[𝓝 (0 : ℂ)] 0 := analyticOrderAt_eq_top.mp hord
  have hpath : ((fun t : ℝ ↦ (t : ℂ)) '' Set.Icc 0 x) ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 / 2 := ht.2.trans_lt hx1
    have hnorm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; linarith
    have hw_lt : 4 * t * (1 - t) < 1 := by
      have hne : 1 - 2 * t ≠ 0 := by linarith
      nlinarith [sq_pos_of_ne_zero hne]
    refine ⟨hnorm, ?_⟩
    dsimp only [w]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    exact hw_lt
  have hx_mem : (x : ℂ) ∈ connectedComponentIn U 0 :=
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, hx0⟩, Complex.ofReal_zero⟩ hpath ⟨x, ⟨hx0, le_rfl⟩, rfl⟩
  have hfg_eq := hfg_ana.mono (connectedComponentIn_subset U 0)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_connectedComponentIn
      (mem_connectedComponentIn h0U) hev hx_mem
  simpa [f, g, H, w, c] using sub_eq_zero.mp hfg_eq

/-- Left radial boundary limit `₂F₁(a, b; c; x) → Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`
as `x → 1⁻` for complex parameters `a, b, c`. -/
theorem complex_tendsto_ordinaryHypergeometric_one_left {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric a b c (x : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)))) := by
  rw [← Complex.tsum_ordinaryHypergeometricCoefficient hc hcab]
  have hdom : Tendsto (fun x : ℝ ↦ ∑' n : ℕ,
      ordinaryHypergeometricCoefficient a b c n * (x : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (Complex.summable_norm_ordinaryHypergeometricCoefficient hc hcab) (fun n ↦ ?_) ?_
    · have hpow : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ n) (𝓝[<] 1) (𝓝 ((1 : ℂ) ^ n)) :=
        ((Complex.continuous_ofReal.continuousAt.pow n).tendsto).mono_left nhdsWithin_le_nhds
      simpa using hpow.const_mul (ordinaryHypergeometricCoefficient a b c n)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  rw [ordinaryHypergeometric_eq_tsum]
  exact tsum_congr fun n ↦ by simp [smul_eq_mul]

/-- **Gauss's second summation theorem** `(1.2)`: for `(a + b + 1)/2 ∉ ℤ_0^-`,
`₂F₁(a, b; (a + b + 1)/2; 1/2) = Γ(1/2) Γ((a + b + 1)/2) / (Γ((a + 1)/2) Γ((b + 1)/2))`. -/
theorem gauss_second_summation (a b : ℂ) (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) :
    ordinaryHypergeometric a b ((a + b + 1) / 2) (1 / 2 : ℂ) =
      Complex.Gamma (1 / 2) * Complex.Gamma ((a + b + 1) / 2) /
        (Complex.Gamma ((a + 1) / 2) * Complex.Gamma ((b + 1) / 2)) := by
  let c : ℂ := (a + b + 1) / 2
  have hcab : 0 < (c - a / 2 - b / 2).re := by
    have : c - a / 2 - b / 2 = (1 / 2 : ℂ) := by dsimp [c]; ring
    rw [this]; norm_num
  have hlim_lhs : Tendsto (fun x : ℝ ↦ ordinaryHypergeometric a b c (x : ℂ))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (ordinaryHypergeometric a b c (1 / 2 : ℂ))) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ ordinaryHypergeometric a b c (x : ℂ)) (1 / 2 : ℝ) :=
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c ((1 / 2 : ℝ) : ℂ) (by
        simp [Metric.mem_ball, dist_zero_right]; norm_num)).continuousAt).comp
          Complex.continuous_ofReal.continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hw_tend : Tendsto (fun x : ℝ ↦ 4 * x * (1 - x)) (𝓝[<] (1 / 2 : ℝ)) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc0 : Continuous (fun x : ℝ ↦ 4 * x * (1 - x)) := by fun_prop
      convert (hc0.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds using 2
      norm_num
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      have hx1 : x < 1 / 2 := hx.2
      have hx_ne : 1 - 2 * x ≠ 0 := by linarith
      have hsq : 0 < (1 - 2 * x) * (1 - 2 * x) := mul_self_pos.mpr hx_ne
      change 4 * x * (1 - x) < 1
      linarith
  have hlim_rhs : Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (a / 2) (b / 2) c
      ((4 * x * (1 - x) : ℝ) : ℂ)) (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (Complex.Gamma c * Complex.Gamma (c - a / 2 - b / 2) /
        (Complex.Gamma (c - a / 2) * Complex.Gamma (c - b / 2)))) :=
    (complex_tendsto_ordinaryHypergeometric_one_left hc hcab).comp hw_tend
  have heq : (fun x : ℝ ↦ ordinaryHypergeometric a b c (x : ℂ)) =ᶠ[𝓝[<] (1 / 2 : ℝ)]
      fun x : ℝ ↦ ordinaryHypergeometric (a / 2) (b / 2) c ((4 * x * (1 - x) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact quadratic_transform_2F1 a b hc hx.1.le hx.2
  have hres := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' heq.symm)
  rw [show c - a / 2 - b / 2 = (1 / 2 : ℂ) by dsimp [c]; ring,
    show c - a / 2 = (b + 1) / 2 by dsimp [c]; ring,
    show c - b / 2 = (a + 1) / 2 by dsimp [c]; ring] at hres
  rw [hres]; ring

/-- Generalized `ₚF_q` form of Gauss's second summation theorem `(1.2)`. -/
theorem gauss_second_summation_generalized (a b : ℂ) (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) :
    Hypergeometric.generalized ![a, b] ![(a + b + 1) / 2] (1 / 2) =
      Complex.Gamma (1 / 2) * Complex.Gamma ((a + b + 1) / 2) /
        (Complex.Gamma ((a + 1) / 2) * Complex.Gamma ((b + 1) / 2)) := by
  rw [Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]
  exact gauss_second_summation a b hc

end

end Papers.arxiv_2608_05192
