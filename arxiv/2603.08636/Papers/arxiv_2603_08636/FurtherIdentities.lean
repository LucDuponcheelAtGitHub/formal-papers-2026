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
public import Papers.arxiv_2603_08636.GeneratingFunctions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_08636.BinetExplicit
import Papers.arxiv_2603_08636.DifferentialRecurrence

/-!
# Further Identities, Small-Index Closed Forms, and Source Discrepancy Counterexamples

This module completes the formalization of Sections 4 and 6 of `arXiv:2603.08636v2`
(`Sequences__1_.tex`), establishing:
1. Low-order specializations ($s = 1, 2$) for $F_n^{(s)}$ and $\Phi_{n,k}^{(s)}$, the combined
   recurrence (`Sequences__1_.tex:360`), and the polynomial formulas for $\Phi_{3,1}^{(s)}$,
   $\Phi_{3,2}^{(s)}$, and $\Phi_{3,3}^{(s)}$ (`Sequences__1_.tex:417`).
2. Closed-form expressions in $s$ for $F_1^{(s)}, \dots, F_5^{(s)}$ and the five resulting
   binomial-Fibonacci sum identities (`Sequences__1_.tex:516-531`).
3. Closed-form expressions in $s$ and $L_k$ for $\Phi_{1,k}^{(s)}, \dots, \Phi_{4,k}^{(s)}$
   (`Sequences__1_.tex:552`, with the corrected leading coefficient $\frac{1}{6}$ in
   $\Phi_{4,k}^{(s)}$), identities `\eqref{eq23}`–`\eqref{eq26}` (`Sequences__1_.tex:562-582`),
   power identities for $(F_k)^{2s+1}$ and $(F_k)^{2s}$ (`Sequences__1_.tex:566, 573`), and all
   twelve small-$s$ corollaries (`Sequences__1_.tex:586-625`).
4. Compiling counterexamples on genuine carriers for each mathematical discrepancy in
   `Sequences__1_.tex` (`README.md#formalization-notes`).

All results are proved unconditionally under standard Lean axioms.

## Source correspondence

Formalizes Section 4 lines 332–361, 411–417, and Section 6 lines 516–626 of `arXiv:2603.08636v2`
(`Sequences__1_.tex`).
-/

public section

namespace Papers.arxiv_2603_08636

open Polynomial
open scoped goldenRatio

/-! ### Helper identities -/

private lemma two_mul_choose_add_two' (s : ℕ) :
    2 * Nat.choose (s + 2) s = (s + 1) * (s + 2) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s + 1 + 2 = (s + 2) + 1 by omega, Nat.choose_succ_succ, mul_add]
    have h1 : Nat.choose (s + 2) (s + 1) = s + 2 := Nat.choose_succ_self_right (s + 1)
    nlinarith

private lemma six_mul_choose_add_three' (s : ℕ) :
    6 * Nat.choose (s + 3) s = (s + 1) * (s + 2) * (s + 3) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s + 1 + 3 = (s + 3) + 1 by omega, Nat.choose_succ_succ, mul_add]
    have h1 : 2 * Nat.choose (s + 3) (s + 1) = (s + 2) * (s + 3) := by
      simpa [Nat.add_assoc] using two_mul_choose_add_two' (s + 1)
    nlinarith

private lemma twentyfour_mul_choose_add_four (s : ℕ) :
    24 * Nat.choose (s + 4) s = (s + 1) * (s + 2) * (s + 3) * (s + 4) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s + 1 + 4 = (s + 4) + 1 by omega, Nat.choose_succ_succ, mul_add]
    have h1 : 6 * Nat.choose (s + 4) (s + 1) = (s + 2) * (s + 3) * (s + 4) := by
      simpa [Nat.add_assoc] using six_mul_choose_add_three' (s + 1)
    nlinarith

private lemma goldenRatio_add_inv' : φ + φ⁻¹ = √5 := by
  rw [Real.inv_goldenRatio, ← Real.goldenRatio_sub_goldenConj]
  ring

private lemma goldenRatio_sub_inv' : φ - φ⁻¹ = 1 := by
  rw [Real.inv_goldenRatio, ← Real.goldenRatio_add_goldenConj]
  ring

private lemma fib_three_val : Nat.fib 3 = 2 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.fib_add_two]
  norm_num

private lemma fib_four_val : Nat.fib 4 = 3 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, Nat.fib_add_two, show (2 : ℕ) = 0 + 2 by rfl,
    Nat.fib_add_two, fib_three_val]
  norm_num

private lemma fib_five_val : Nat.fib 5 = 5 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, Nat.fib_add_two, fib_three_val, fib_four_val]

private lemma lucas_two_val : Nat.lucas 2 = 3 := by
  rw [show (2 : ℕ) = 0 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_zero, Nat.lucas_one]

private lemma lucas_four_val : Nat.lucas 4 = 7 := by
  have hl3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_one, lucas_two_val]
  rw [show (4 : ℕ) = 2 + 2 by rfl, Nat.lucas_add_two, lucas_two_val, hl3]

private lemma lucas_six_val : Nat.lucas 6 = 18 := by
  have hl3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_one, lucas_two_val]
  have hl5 : Nat.lucas 5 = 11 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, Nat.lucas_add_two, hl3, lucas_four_val]
  rw [show (6 : ℕ) = 4 + 2 by rfl, Nat.lucas_add_two, lucas_four_val, hl5]

/-! ### Section 4 low-order specializations and combined recurrence -/

/-- Specialization of `\eqref{eq18}` at $s = 1$ (`Sequences__1_.tex:332`):
$F_n^{(1)} = \frac{1}{5}(n F_{n+2} + (n + 2) F_n)$ for $n \ge 1$. -/
theorem coe_convolvedFib_one_eq {n : ℕ} (hn : 1 ≤ n) :
    (convolvedFib n 1 : ℝ) =
      (1 / 5 : ℝ) * ((n : ℝ) * (Nat.fib (n + 2) : ℝ) + (n + 2 : ℝ) * (Nat.fib n : ℝ)) := by
  have h := coe_convolvedFib_eq_sum_fib hn 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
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
  simp only [Nat.cast_one, zpow_neg_one, mul_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero,
    hc0, mul_one, hc1, Nat.add_sub_cancel, Nat.choose_self] at h
  rw [h]
  ring

/-- Cleared-denominator $\mathbb{N}$ identity for $F_n^{(1)}$ (`Sequences__1_.tex:332`):
$5 F_n^{(1)} = n F_{n+2} + (n + 2) F_n$ for all $n \in \mathbb{N}$. -/
theorem five_mul_convolvedFib_one (n : ℕ) :
    5 * convolvedFib n 1 = n * Nat.fib (n + 2) + (n + 2) * Nat.fib n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have h := coe_convolvedFib_one_eq (Nat.one_le_iff_ne_zero.mpr hn0)
    exact_mod_cast (show (5 * (convolvedFib n 1 : ℝ)) =
        (n : ℝ) * (Nat.fib (n + 2) : ℝ) + ((n + 2 : ℕ) : ℝ) * (Nat.fib n : ℝ) by
      push_cast
      linarith)

/-- Specialization of `\eqref{eq18}` at $s = 2$ (`Sequences__1_.tex:334`):
$F_n^{(2)} = \frac{1}{25}\left(\frac{n(n+1)}{2} F_{n+4} + n(n+4) F_{n+2} +
\frac{(n+3)(n+4)}{2} F_n\right)$ for $n \ge 1$. -/
theorem coe_convolvedFib_two_eq {n : ℕ} (hn : 1 ≤ n) :
    (convolvedFib n 2 : ℝ) =
      (1 / 25 : ℝ) *
        (((n * (n + 1) : ℝ) / 2) * (Nat.fib (n + 4) : ℝ) +
          (n * (n + 4) : ℝ) * (Nat.fib (n + 2) : ℝ) +
          (((n + 3) * (n + 4) : ℝ) / 2) * (Nat.fib n : ℝ)) := by
  have h := coe_convolvedFib_eq_sum_fib hn 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    linarith
  have hc0 : (Nat.choose (n + 1) (n - 1) : ℝ) = ((n * (n + 1) : ℝ) / 2) := by
    have hsym : Nat.choose (n + 1) (n - 1) = Nat.choose ((n - 1) + 2) (n - 1) := by
      congr 1
      omega
    have hnat : ((2 * Nat.choose ((n - 1) + 2) (n - 1) : ℕ) : ℝ) =
        (((n - 1 + 1) * (n - 1 + 2) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_add_two' (n - 1)
    rw [hsym]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, hn1] at hnat
    calc
      (Nat.choose ((n - 1) + 2) (n - 1) : ℝ) =
          (2 * (Nat.choose ((n - 1) + 2) (n - 1) : ℝ)) / 2 := by ring
      _ = ((n * (n + 1) : ℝ) / 2) := by rw [hnat]; ring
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
      exact_mod_cast two_mul_choose_add_two' (n + 2)
    rw [hsym]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hnat
    calc
      (Nat.choose ((n + 2) + 2) (n + 2) : ℝ) =
          (2 * (Nat.choose ((n + 2) + 2) (n + 2) : ℝ)) / 2 := by ring
      _ = (((n + 3) * (n + 4) : ℝ) / 2) := by rw [hnat]; ring
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    show n + 2 - 1 = n + 1 by omega, show n + 2 * 2 = n + 4 by omega, hc0, mul_one, hc1,
    show n + 1 - 1 = n by omega, hc1', show n + 4 - 2 * 1 = n + 2 by omega, hc2,
    show n + 1 - 2 = n - 1 by omega, Nat.choose_self, show n + 4 - 2 * 2 = n by omega] at h
  rw [h]
  ring

/-- Combined recurrence for convolved Fibonacci numbers (`Sequences__1_.tex:360`), obtained by
substituting `\eqref{eq18}` for $F_{n+1}^{(s-1)}$ into `\eqref{eq19}` for $n \ge 1, s \ge 1$:
$F_n^{(s)} = \frac{1}{5^{s-1} s} \sum_{j=0}^{s-1} \binom{n+2s-1}{j} \binom{n+s-1-j}{n}
\left(F_{n+2s-2j-2}^{(1)} - \frac{2(s-1)}{5} F_{n+2s-2j-1}\right)$. -/
theorem coe_convolvedFib_recurrence_combined {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (convolvedFib n s : ℝ) =
      (1 / ((5 : ℝ) ^ (s - 1) * (s : ℝ))) *
        ∑ j ∈ Finset.range s,
          (Nat.choose (n + 2 * s - 1) j : ℝ) * (Nat.choose (n + s - 1 - j) n : ℝ) *
            ((convolvedFib (n + 2 * s - 2 * j - 2) 1 : ℝ) -
              ((2 * (s - 1 : ℝ)) / 5) * (Nat.fib (n + 2 * s - 2 * j - 1) : ℝ)) := by
  have h19 := coe_convolvedFib_recurrence_in_s hn hs
  have h18 := coe_convolvedFib_eq_sum_fib (n := n + 1) (by omega) (s - 1)
  have hsub_s : s - 1 + 1 = s := Nat.sub_add_cancel hs
  rw [hsub_s] at h18
  have hzpow : (5 : ℝ) ^ (-((s - 1 : ℕ) : ℤ)) = ((5 : ℝ) ^ (s - 1))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow] at h18
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h5_ne : (5 : ℝ) ^ (s - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h19, h18]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hidx1 : n + 1 + 2 * (s - 1) = n + 2 * s - 1 := by omega
  have hidx2 : n + 1 + (s - 1) - 1 - j = n + s - 1 - j := by omega
  have hidx3 : n + 1 - 1 = n := by omega
  have hidx4 : n + 2 * s - 1 - 2 * j = n + 2 * s - 2 * j - 1 := by omega
  rw [hidx1, hidx2, hidx3, hidx4]
  field_simp [hs_ne, h5_ne]
  ring

/-- Specialization of `\eqref{eq21}` at $s = 1$ (`Sequences__1_.tex:411`):
$\Phi_{n,k}^{(1)} = \frac{1}{5(F_k)^2}\left(n \Phi_{n+2,k} + (-1)^{k-1}(n+2) \Phi_{n,k}\right)$
for $n \ge 1, k \ge 1$. -/
theorem coe_convolvedFibSection_one_eq_formula {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (convolvedFibSection n k 1 : ℝ) =
      (1 / (5 * (Nat.fib k : ℝ) ^ 2)) *
        ((n : ℝ) * (fibSection (n + 2) k : ℝ) +
          (-1 : ℝ) ^ (k - 1) * (n + 2 : ℝ) * (fibSection n k : ℝ)) := by
  have h := coe_convolvedFibSection_eq_sum_fibSection hn hk 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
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
  simp only [Nat.cast_one, zpow_neg_one, mul_zero, Nat.choose_zero_right, Nat.sub_zero,
    hc0, mul_one, hc1, Nat.add_sub_cancel, Nat.choose_self] at h
  have hfk2 : (Nat.fib k : ℝ) ^ (-2 : ℤ) = ((Nat.fib k : ℝ) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by ring, zpow_neg, zpow_natCast]
  rw [h, hfk2]
  ring

/-- Specialization of `\eqref{eq21}` at $s = 2$ (`Sequences__1_.tex:414`):
$\Phi_{n,k}^{(2)} = \frac{1}{25(F_k)^4}\left(\frac{n(n+1)}{2} \Phi_{n+4,k} +
(-1)^{k-1} n(n+4) \Phi_{n+2,k} + \frac{(n+3)(n+4)}{2} \Phi_{n,k}\right)$ for $n \ge 1, k \ge 1$. -/
theorem coe_convolvedFibSection_two_eq_formula {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (convolvedFibSection n k 2 : ℝ) =
      (1 / (25 * (Nat.fib k : ℝ) ^ 4)) *
        (((n * (n + 1) : ℝ) / 2) * (fibSection (n + 4) k : ℝ) +
          (-1 : ℝ) ^ (k - 1) * (n * (n + 4) : ℝ) * (fibSection (n + 2) k : ℝ) +
          (((n + 3) * (n + 4) : ℝ) / 2) * (fibSection n k : ℝ)) := by
  have h := coe_convolvedFibSection_eq_sum_fibSection hn hk 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    linarith
  have hc0 : (Nat.choose (n + 1) (n - 1) : ℝ) = ((n * (n + 1) : ℝ) / 2) := by
    have hsym : Nat.choose (n + 1) (n - 1) = Nat.choose ((n - 1) + 2) (n - 1) := by
      congr 1
      omega
    have hnat : ((2 * Nat.choose ((n - 1) + 2) (n - 1) : ℕ) : ℝ) =
        (((n - 1 + 1) * (n - 1 + 2) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_add_two' (n - 1)
    rw [hsym]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, hn1] at hnat
    calc
      (Nat.choose ((n - 1) + 2) (n - 1) : ℝ) =
          (2 * (Nat.choose ((n - 1) + 2) (n - 1) : ℝ)) / 2 := by ring
      _ = ((n * (n + 1) : ℝ) / 2) := by rw [hnat]; ring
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
      exact_mod_cast two_mul_choose_add_two' (n + 2)
    rw [hsym]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hnat
    calc
      (Nat.choose ((n + 2) + 2) (n + 2) : ℝ) =
          (2 * (Nat.choose ((n + 2) + 2) (n + 2) : ℝ)) / 2 := by ring
      _ = (((n + 3) * (n + 4) : ℝ) / 2) := by rw [hnat]; ring
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    show n + 2 - 1 = n + 1 by omega, show n + 2 * 2 = n + 4 by omega, hc0, mul_one, hc1,
    show n + 1 - 1 = n by omega, hc1', show n + 4 - 2 * 1 = n + 2 by omega, hc2,
    show n + 1 - 2 = n - 1 by omega, Nat.choose_self, show n + 4 - 2 * 2 = n by omega,
    show (k - 1) * 2 = 2 * (k - 1) by ring, pow_mul, neg_one_sq, one_pow] at h
  have hfk4 : (Nat.fib k : ℝ) ^ (-(2 * ((2 : ℕ) : ℤ))) = ((Nat.fib k : ℝ) ^ 4)⁻¹ := by
    rw [show -(2 * ((2 : ℕ) : ℤ)) = -((4 : ℕ) : ℤ) by ring, zpow_neg, zpow_natCast]
  rw [h, hfk4]
  ring

/-! ### Section 6 small-$n$ closed forms for $F_n^{(s)}$ (`Sequences__1_.tex:516-531`) -/

/-- Closed form $F_1^{(s)} = 1$ for all $s \in \mathbb{N}$ (`Sequences__1_.tex:516`). -/
theorem convolvedFib_one_eq (s : ℕ) : convolvedFib 1 s = 1 :=
  convolvedFib_one_left s

/-- Closed form $F_2^{(s)} = s + 1$ for all $s \in \mathbb{N}$ (`Sequences__1_.tex:516`). -/
theorem convolvedFib_two_eq (s : ℕ) : convolvedFib 2 s = s + 1 :=
  convolvedFib_two_left s

/-- Cleared-denominator closed form $2 F_3^{(s)} = (s + 1)(s + 4)$ (`Sequences__1_.tex:516`). -/
theorem two_mul_convolvedFib_three_eq (s : ℕ) :
    2 * convolvedFib 3 s = (s + 1) * (s + 4) := by
  induction s with
  | zero =>
    simp [fib_three_val]
  | succ s ih =>
    rw [convolvedFib_succ_right, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.zero_add, Nat.reduceSub, Nat.reduceAdd, convolvedFib_two_eq,
      convolvedFib_one_eq]
    rw [Nat.fib_one, Nat.fib_two, fib_three_val]
    nlinarith

/-- Real closed form $F_3^{(s)} = \frac{1}{2}(s + 1)(s + 4)$ (`Sequences__1_.tex:516`). -/
theorem coe_convolvedFib_three_eq (s : ℕ) :
    (convolvedFib 3 s : ℝ) = (1 / 2 : ℝ) * (s + 1 : ℝ) * (s + 4 : ℝ) := by
  have h : ((2 * convolvedFib 3 s : ℕ) : ℝ) = (((s + 1) * (s + 4) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_convolvedFib_three_eq s
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
  linarith

/-- Cleared-denominator closed form $6 F_4^{(s)} = (s + 1)(s + 2)(s + 9)$
(`Sequences__1_.tex:516`). -/
theorem six_mul_convolvedFib_four_eq (s : ℕ) :
    6 * convolvedFib 4 s = (s + 1) * (s + 2) * (s + 9) := by
  induction s with
  | zero =>
    simp [fib_four_val]
  | succ s ih =>
    rw [convolvedFib_succ_right, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, Nat.reduceSub, Nat.reduceAdd, convolvedFib_two_eq,
      convolvedFib_one_eq]
    have h3 := two_mul_convolvedFib_three_eq s
    rw [Nat.fib_one, Nat.fib_two, fib_three_val, fib_four_val]
    nlinarith

/-- Real closed form $F_4^{(s)} = \frac{1}{6}(s + 1)(s + 2)(s + 9)$ (`Sequences__1_.tex:516`). -/
theorem coe_convolvedFib_four_eq (s : ℕ) :
    (convolvedFib 4 s : ℝ) = (1 / 6 : ℝ) * (s + 1 : ℝ) * (s + 2 : ℝ) * (s + 9 : ℝ) := by
  have h : ((6 * convolvedFib 4 s : ℕ) : ℝ) = (((s + 1) * (s + 2) * (s + 9) : ℕ) : ℝ) := by
    exact_mod_cast six_mul_convolvedFib_four_eq s
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
  linarith

/-- Cleared-denominator closed form $24 F_5^{(s)} = (s + 1)(s + 2)(s + 4)(s + 15)$
(`Sequences__1_.tex:516`). -/
theorem twentyfour_mul_convolvedFib_five_eq (s : ℕ) :
    24 * convolvedFib 5 s = (s + 1) * (s + 2) * (s + 4) * (s + 15) := by
  induction s with
  | zero =>
    simp [fib_five_val]
  | succ s ih =>
    rw [convolvedFib_succ_right, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, Nat.reduceSub, Nat.reduceAdd, convolvedFib_two_eq,
      convolvedFib_one_eq]
    have h3 := two_mul_convolvedFib_three_eq s
    have h4 := six_mul_convolvedFib_four_eq s
    rw [Nat.fib_one, Nat.fib_two, fib_three_val, fib_four_val, fib_five_val]
    nlinarith

/-- Real closed form $F_5^{(s)} = \frac{1}{24}(s + 1)(s + 2)(s + 4)(s + 15)$
(`Sequences__1_.tex:516`). -/
theorem coe_convolvedFib_five_eq (s : ℕ) :
    (convolvedFib 5 s : ℝ) =
      (1 / 24 : ℝ) * (s + 1 : ℝ) * (s + 2 : ℝ) * (s + 4 : ℝ) * (s + 15 : ℝ) := by
  have h :
      ((24 * convolvedFib 5 s : ℕ) : ℝ) =
        (((s + 1) * (s + 2) * (s + 4) * (s + 15) : ℕ) : ℝ) := by
    exact_mod_cast twentyfour_mul_convolvedFib_five_eq s
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
  linarith

/-- Binomial-Fibonacci sum identity for $n = 1$ (`Sequences__1_.tex:518`):
$5^{-s} \sum_{j=0}^s \binom{1 + 2s}{j} F_{1 + 2s - 2j} = 1$. -/
theorem sum_choose_fib_one (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) *
        ∑ j ∈ Finset.range (s + 1), (Nat.choose (1 + 2 * s) j : ℝ) *
          (Nat.fib (1 + 2 * s - 2 * j) : ℝ) = 1 := by
  have h := coe_convolvedFib_eq_sum_fib (n := 1) (by omega) s
  rw [convolvedFib_one_eq, Nat.cast_one] at h
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  exact h.symm

/-- Binomial-Fibonacci sum identity for $n = 2$ (`Sequences__1_.tex:521`):
$5^{-s} \sum_{j=0}^s \binom{2 + 2s}{j} (1 + s - j) F_{2 + 2s - 2j} = s + 1$. -/
theorem sum_choose_fib_two (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
            (Nat.fib (2 + 2 * s - 2 * j) : ℝ) = (s : ℝ) + 1 := by
  have h := coe_convolvedFib_eq_sum_fib (n := 2) (by omega) s
  rw [convolvedFib_two_eq, Nat.cast_add, Nat.cast_one] at h
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
            (Nat.fib (2 + 2 * s - 2 * j) : ℝ) =
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (2 + 2 * s) j : ℝ) * (Nat.choose (2 + s - 1 - j) (2 - 1) : ℝ) *
            (Nat.fib (2 + 2 * s - 2 * j) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hidx : 2 + s - 1 - j = 1 + s - j := by omega
    rw [hidx, Nat.choose_one_right]
    have hcast : ((1 + s - j : ℕ) : ℝ) = 1 + (s : ℝ) - (j : ℝ) := by
      have : ((1 + s - j : ℕ) : ℝ) + (j : ℝ) = 1 + (s : ℝ) := by
        exact_mod_cast (show 1 + s - j + j = 1 + s by omega)
      linarith
    rw [hcast]
  rw [hsum, h.symm]

/-- Binomial-Fibonacci sum identity for $n = 3$ (`Sequences__1_.tex:524`):
$5^{-s} \sum_{j=0}^s \binom{3 + 2s}{j} \binom{2 + s - j}{2} F_{3 + 2s - 2j} =
\frac{1}{2}(s + 1)(s + 4)$. -/
theorem sum_choose_fib_three (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (3 + 2 * s) j : ℝ) * (Nat.choose (2 + s - j) 2 : ℝ) *
            (Nat.fib (3 + 2 * s - 2 * j) : ℝ) =
      (1 / 2 : ℝ) * (s + 1 : ℝ) * (s + 4 : ℝ) := by
  have h := coe_convolvedFib_eq_sum_fib (n := 3) (by omega) s
  rw [coe_convolvedFib_three_eq] at h
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (3 + 2 * s) j : ℝ) * (Nat.choose (2 + s - j) 2 : ℝ) *
            (Nat.fib (3 + 2 * s - 2 * j) : ℝ) =
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (3 + 2 * s) j : ℝ) * (Nat.choose (3 + s - 1 - j) (3 - 1) : ℝ) *
            (Nat.fib (3 + 2 * s - 2 * j) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : 2 + s - j = 3 + s - 1 - j := by omega
    rw [hidx]
  rw [hsum, h.symm]

/-- Binomial-Fibonacci sum identity for $n = 4$ (`Sequences__1_.tex:527`):
$5^{-s} \sum_{j=0}^s \binom{4 + 2s}{j} \binom{3 + s - j}{3} F_{4 + 2s - 2j} =
\frac{1}{6}(s + 1)(s + 2)(s + 9)$. -/
theorem sum_choose_fib_four (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (4 + 2 * s) j : ℝ) * (Nat.choose (3 + s - j) 3 : ℝ) *
            (Nat.fib (4 + 2 * s - 2 * j) : ℝ) =
      (1 / 6 : ℝ) * (s + 1 : ℝ) * (s + 2 : ℝ) * (s + 9 : ℝ) := by
  have h := coe_convolvedFib_eq_sum_fib (n := 4) (by omega) s
  rw [coe_convolvedFib_four_eq] at h
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (4 + 2 * s) j : ℝ) * (Nat.choose (3 + s - j) 3 : ℝ) *
            (Nat.fib (4 + 2 * s - 2 * j) : ℝ) =
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (4 + 2 * s) j : ℝ) * (Nat.choose (4 + s - 1 - j) (4 - 1) : ℝ) *
            (Nat.fib (4 + 2 * s - 2 * j) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : 3 + s - j = 4 + s - 1 - j := by omega
    rw [hidx]
  rw [hsum, h.symm]

/-- Binomial-Fibonacci sum identity for $n = 5$ (`Sequences__1_.tex:530`):
$5^{-s} \sum_{j=0}^s \binom{5 + 2s}{j} \binom{4 + s - j}{4} F_{5 + 2s - 2j} =
\frac{1}{24}(s + 1)(s + 2)(s + 4)(s + 15)$. -/
theorem sum_choose_fib_five (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (5 + 2 * s) j : ℝ) * (Nat.choose (4 + s - j) 4 : ℝ) *
            (Nat.fib (5 + 2 * s - 2 * j) : ℝ) =
      (1 / 24 : ℝ) * (s + 1 : ℝ) * (s + 2 : ℝ) * (s + 4 : ℝ) * (s + 15 : ℝ) := by
  have h := coe_convolvedFib_eq_sum_fib (n := 5) (by omega) s
  rw [coe_convolvedFib_five_eq] at h
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (5 + 2 * s) j : ℝ) * (Nat.choose (4 + s - j) 4 : ℝ) *
            (Nat.fib (5 + 2 * s - 2 * j) : ℝ) =
        ∑ j ∈ Finset.range (s + 1),
          (Nat.choose (5 + 2 * s) j : ℝ) * (Nat.choose (5 + s - 1 - j) (5 - 1) : ℝ) *
            (Nat.fib (5 + 2 * s - 2 * j) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : 4 + s - j = 5 + s - 1 - j := by omega
    rw [hidx]
  rw [hsum, h.symm]

/-! ### Section 6 closed forms for $\Phi_{1,k}^{(s)}, \dots, \Phi_{4,k}^{(s)}$ and
`\eqref{eq23}`–`\eqref{eq26}` -/

/-- Closed form $\Phi_{1,k}^{(s)} = 1$ for $k \ge 1$ (`Sequences__1_.tex:552`). -/
theorem convolvedFibSection_one_eq {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    convolvedFibSection 1 k s = 1 :=
  convolvedFibSection_one_left hk s

/-- Closed form $\Phi_{2,k}^{(s)} = (s + 1) L_k$ for $k \ge 1$ (`Sequences__1_.tex:552`). -/
theorem convolvedFibSection_two_eq {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    convolvedFibSection 2 k s = (s + 1) * Nat.lucas k :=
  convolvedFibSection_two_left hk s

/-- Closed form for $\Phi_{3,k}^{(s)}$ (`Sequences__1_.tex:552`):
$\Phi_{3,k}^{(s)} = \frac{1}{2}(s + 1)(s + 2) L_{2k} + (s + 1)^2 (-1)^k$ for $k \ge 1$. -/
theorem coe_convolvedFibSection_three_eq {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection 3 k s : ℝ) =
      (1 / 2 : ℝ) * (s + 1 : ℝ) * (s + 2 : ℝ) * (Nat.lucas (2 * k) : ℝ) +
        (s + 1 : ℝ) ^ 2 * (-1 : ℝ) ^ k := by
  have h :=
    congrArg (Int.cast (R := ℝ)) (convolvedFibSection_eq_sum_lucas (n := 3) (by omega) hk s)
  have hsub : (3 - 1) / 2 + 1 = 2 := by omega
  rw [hsub, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hc0 : (Nat.choose (s + 2) s : ℝ) = ((s + 1 : ℝ) * (s + 2 : ℝ)) / 2 := by
    have hnat : ((2 * Nat.choose (s + 2) s : ℕ) : ℝ) = (((s + 1) * (s + 2) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_add_two' s
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hnat
    calc
      (Nat.choose (s + 2) s : ℝ) = (2 * (Nat.choose (s + 2) s : ℝ)) / 2 := by ring
      _ = ((s + 1 : ℝ) * (s + 2 : ℝ)) / 2 := by rw [hnat]
  have hc1 : (Nat.choose (s + 1) 1 : ℝ) = (s + 1 : ℝ) := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  push_cast at h
  simp only [mul_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    show 3 + s - 1 - 0 = s + 2 by omega, hc0, mul_one,
    show 3 + s - 1 - 1 = s + 1 by omega, hc1,
    show 3 + s - 1 - 2 * 1 = s by omega, Nat.choose_self] at h
  have hluc2k : (Nat.lucas (2 * k) : ℝ) = (Nat.lucas k : ℝ) ^ 2 - 2 * (-1 : ℝ) ^ k := by
    rw [coe_lucas_eq, coe_lucas_eq]
    have hmul : φ ^ k * ψ ^ k = (-1 : ℝ) ^ k := by
      rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
    calc
      φ ^ (2 * k) + ψ ^ (2 * k) = (φ ^ k) ^ 2 + (ψ ^ k) ^ 2 := by rw [pow_mul', pow_mul']
      _ = (φ ^ k + ψ ^ k) ^ 2 - 2 * (φ ^ k * ψ ^ k) := by ring
      _ = (φ ^ k + ψ ^ k) ^ 2 - 2 * (-1 : ℝ) ^ k := by rw [hmul]
  have hsgn : (-1 : ℝ) ^ (k - 1) = -(-1 : ℝ) ^ k := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk1, pow_succ]
    ring
  rw [h, hluc2k, hsgn]
  ring

/-- Polynomial formulas for $\Phi_{3,1}^{(s)}$, $\Phi_{3,2}^{(s)}$, and $\Phi_{3,3}^{(s)}$
(`Sequences__1_.tex:417`):
- $\Phi_{3,1}^{(s)} = \frac{1}{2}(s + 1)(s + 4)$,
- $\Phi_{3,2}^{(s)} = \frac{1}{2}(s + 1)(9s + 16)$,
- $\Phi_{3,3}^{(s)} = (s + 1)(8s + 17)$, and for $s = 1, \dots, 5$ the sequence takes values
  $50, 99, 164, 245, 342$ (OEIS A005570). -/
theorem convolvedFibSection_three_small_k (s : ℕ) :
    (2 * convolvedFibSection 3 1 s = (s + 1) * (s + 4)) ∧
      (2 * convolvedFibSection 3 2 s = (s + 1) * (9 * s + 16)) ∧
      (convolvedFibSection 3 3 s = (s + 1) * (8 * s + 17)) ∧
      ([1, 2, 3, 4, 5].map (convolvedFibSection 3 3) = [50, 99, 164, 245, 342]) := by
  have h1 := coe_convolvedFibSection_three_eq (k := 1) (by omega) s
  have h2 := coe_convolvedFibSection_three_eq (k := 2) (by omega) s
  have h3 := coe_convolvedFibSection_three_eq (k := 3) (by omega) s
  have hl2 : (Nat.lucas 2 : ℝ) = 3 := by exact_mod_cast lucas_two_val
  have hl4 : (Nat.lucas 4 : ℝ) = 7 := by exact_mod_cast lucas_four_val
  have hl6 : (Nat.lucas 6 : ℝ) = 18 := by exact_mod_cast lucas_six_val
  rw [hl2] at h1
  rw [hl4] at h2
  rw [hl6] at h3
  norm_num at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [convolvedFibSection_one_mid]
    exact_mod_cast (show (2 * (convolvedFib 3 s : ℝ)) =
        (((s + 1) * (s + 4) : ℕ) : ℝ) by rw [h1]; push_cast; ring)
  · exact_mod_cast (show (2 * (convolvedFibSection 3 2 s : ℝ)) =
        (((s + 1) * (9 * s + 16) : ℕ) : ℝ) by rw [h2]; push_cast; ring)
  · exact_mod_cast (show (convolvedFibSection 3 3 s : ℝ) =
        (((s + 1) * (8 * s + 17) : ℕ) : ℝ) by rw [h3]; push_cast; ring)
  · have hnat : ∀ r : ℕ, convolvedFibSection 3 3 r = (r + 1) * (8 * r + 17) := fun r => by
      have hr := coe_convolvedFibSection_three_eq (k := 3) (by omega) r
      rw [hl6] at hr
      norm_num at hr
      exact_mod_cast (show (convolvedFibSection 3 3 r : ℝ) =
          (((r + 1) * (8 * r + 17) : ℕ) : ℝ) by rw [hr]; push_cast; ring)
    simp [hnat]

/-- Closed form for $\Phi_{4,k}^{(s)}$ (`Sequences__1_.tex:552`, with corrected leading
coefficient $\frac{1}{6}$ matching `\eqref{eq26}`):
$\Phi_{4,k}^{(s)} = \frac{1}{6}(s + 1)(s + 2)(s + 3) (L_k)^3 - (s + 1)(s + 2) (-1)^k L_k$
for $k \ge 1$. -/
theorem coe_convolvedFibSection_four_eq {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection 4 k s : ℝ) =
      (1 / 6 : ℝ) * (s + 1 : ℝ) * (s + 2 : ℝ) * (s + 3 : ℝ) * (Nat.lucas k : ℝ) ^ 3 -
        (s + 1 : ℝ) * (s + 2 : ℝ) * (-1 : ℝ) ^ k * (Nat.lucas k : ℝ) := by
  rcases Nat.even_or_odd k with hkeven | hkodd
  · have hcheb :=
      coe_convolvedFibSection_eq_chebyshevU_even (K := ℝ) (n := 4) (by omega) hk hkeven s
    have heval := chebyshevUDeriv_three_add_eval (K := ℝ) s ((1 / 2 : ℝ) * (Nat.lucas k : ℝ))
    have hidx : ((4 : ℕ) : ℤ) + (s : ℤ) - 1 = 3 + (s : ℤ) := by push_cast; ring
    rw [hidx] at hcheb
    rw [hcheb, heval, hkeven.neg_one_pow (α := ℝ)]
    ring
  · apply Complex.ofReal_injective
    have hcheb := coe_convolvedFibSection_eq_chebyshevU_odd (n := 4) (by omega) hkodd s
    have heval := chebyshevUDeriv_three_add_eval (K := ℂ) s ((Complex.I / 2) * (Nat.lucas k : ℂ))
    have hidx : ((4 : ℕ) : ℤ) + (s : ℤ) - 1 = 3 + (s : ℤ) := by push_cast; ring
    rw [hidx] at hcheb
    have hmul :
        ((-Complex.I) ^ (4 - 1) / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
          (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (3 + (s : ℤ)))).eval
            ((Complex.I / 2) * (Nat.lucas k : ℂ)) =
        (-Complex.I) ^ 3 *
          ((1 / ((2 : ℂ) ^ s * (Nat.factorial s : ℂ))) *
            (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ (3 + (s : ℤ)))).eval
              ((Complex.I / 2) * (Nat.lucas k : ℂ))) := by
      ring
    push_cast
    rw [hcheb, hmul, heval]
    have hI3 : (-Complex.I) ^ 3 = Complex.I := by
      calc
        (-Complex.I) ^ 3 = -Complex.I ^ 2 * Complex.I := by ring
        _ = Complex.I := by rw [Complex.I_sq]; ring
    have hI3' : Complex.I ^ 3 = -Complex.I := by
      calc
        Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [hI3, mul_sub, mul_pow, div_pow, hI3']
    rw [hkodd.neg_one_pow (α := ℂ)]
    have hIsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      Complex.I *
          (4 / 3 * ((s : ℂ) + 1) * ((s : ℂ) + 2) * ((s : ℂ) + 3) *
            (-Complex.I / 2 ^ 3 * (Nat.lucas k : ℂ) ^ 3)) -
        Complex.I * (2 * ((s : ℂ) + 1) * ((s : ℂ) + 2) * (Complex.I / 2 * (Nat.lucas k : ℂ)))
        = (-(Complex.I * Complex.I)) *
            ((1 / 6 : ℂ) * ((s : ℂ) + 1) * ((s : ℂ) + 2) * ((s : ℂ) + 3) *
              (Nat.lucas k : ℂ) ^ 3) -
          (Complex.I * Complex.I) * (((s : ℂ) + 1) * ((s : ℂ) + 2) * (Nat.lucas k : ℂ)) := by
          ring
      _ = 1 / 6 * ((s : ℂ) + 1) * ((s : ℂ) + 2) * ((s : ℂ) + 3) * (Nat.lucas k : ℂ) ^ 3 -
            ((s : ℂ) + 1) * ((s : ℂ) + 2) * -1 * (Nat.lucas k : ℂ) := by
          rw [hIsq]
          ring

/-- Identity `\eqref{eq23}` (`Sequences__1_.tex:562`) for $k \ge 1, s \in \mathbb{N}$:
$5^{-s} (F_k)^{-2s-1} \sum_{j=0}^s (-1)^{(k-1)j} \binom{1 + 2s}{j} F_{k(1 + 2s - 2j)} = 1$. -/
theorem eq23_identity {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (1 + 2 * s) j : ℝ) *
            (Nat.fib (k * (1 + 2 * s - 2 * j)) : ℝ) = 1 := by
  have h := coe_convolvedFibSection_eq_sum_fib (n := 1) (by omega) hk s
  rw [convolvedFibSection_one_eq hk, Nat.cast_one] at h
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  exact h.symm

/-- Odd-power identity for Fibonacci numbers (`Sequences__1_.tex:566`) for
$k \ge 1, s \in \mathbb{N}$:
$(F_k)^{2s+1} = 5^{-s} \sum_{j=0}^s (-1)^{(k-1)j} \binom{1 + 2s}{j} F_{k(1 + 2s - 2j)}$. -/
theorem fib_pow_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (Nat.fib k : ℝ) ^ (2 * s + 1) =
      (5 : ℝ) ^ (-(s : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (1 + 2 * s) j : ℝ) *
            (Nat.fib (k * (1 + 2 * s - 2 * j)) : ℝ) := by
  have h := eq23_identity hk s
  have hfk : (Nat.fib k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  have hfkpow : (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) = ((Nat.fib k : ℝ) ^ (2 * s + 1))⁻¹ := by
    have hexp : -(2 * s + 1 : ℤ) = -((2 * s + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hfkpow] at h
  have hpow_ne : (Nat.fib k : ℝ) ^ (2 * s + 1) ≠ 0 := pow_ne_zero _ hfk
  apply mul_left_cancel₀ (inv_ne_zero hpow_ne)
  calc
    ((Nat.fib k : ℝ) ^ (2 * s + 1))⁻¹ * (Nat.fib k : ℝ) ^ (2 * s + 1) = 1 :=
      inv_mul_cancel₀ hpow_ne
    _ = (5 : ℝ) ^ (-(s : ℤ)) * ((Nat.fib k : ℝ) ^ (2 * s + 1))⁻¹ *
          ∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (1 + 2 * s) j : ℝ) *
              (Nat.fib (k * (1 + 2 * s - 2 * j)) : ℝ) := h.symm
    _ = ((Nat.fib k : ℝ) ^ (2 * s + 1))⁻¹ *
          ((5 : ℝ) ^ (-(s : ℤ)) *
            ∑ j ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (1 + 2 * s) j : ℝ) *
                (Nat.fib (k * (1 + 2 * s - 2 * j)) : ℝ)) := by ring

/-- Identity `\eqref{eq24}` (`Sequences__1_.tex:569`) for $k \ge 1, s \in \mathbb{N}$:
$5^{-s} (F_k)^{-2s-1} \sum_{j=0}^s (-1)^{(k-1)j} \binom{2 + 2s}{j} (1 + s - j)
F_{k(2 + 2s - 2j)} = (s + 1) L_k$. -/
theorem eq24_identity {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
            (Nat.fib (k * (2 + 2 * s - 2 * j)) : ℝ) =
      (s + 1 : ℝ) * (Nat.lucas k : ℝ) := by
  have h := coe_convolvedFibSection_eq_sum_fib (n := 2) (by omega) hk s
  rw [convolvedFibSection_two_eq hk] at h
  push_cast at h
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
            (Nat.fib (k * (2 + 2 * s - 2 * j)) : ℝ) =
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) *
            (Nat.choose (2 + s - 1 - j) (2 - 1) : ℝ) *
            (Nat.fib (k * (2 + 2 * s - 2 * j)) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hidx : 2 + s - 1 - j = 1 + s - j := by omega
    rw [hidx, Nat.choose_one_right]
    have hcast : ((1 + s - j : ℕ) : ℝ) = 1 + (s : ℝ) - (j : ℝ) := by
      have : ((1 + s - j : ℕ) : ℝ) + (j : ℝ) = 1 + (s : ℝ) := by
        exact_mod_cast (show 1 + s - j + j = 1 + s by omega)
      linarith
    rw [hcast]
  rw [hsum, h.symm]

/-- Even-power identity for Fibonacci numbers (`Sequences__1_.tex:573`) for
$k \ge 1, s \in \mathbb{N}$:
$(F_k)^{2s} = \frac{5^{-s}}{(s + 1) F_{2k}} \sum_{j=0}^s (-1)^{(k-1)j} \binom{2 + 2s}{j}
(1 + s - j) F_{2k(1 + s - j)}$. -/
theorem fib_pow_two_mul {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (Nat.fib k : ℝ) ^ (2 * s) =
      ((5 : ℝ) ^ (-(s : ℤ)) / ((s + 1 : ℝ) * (Nat.fib (2 * k) : ℝ))) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
            (Nat.fib (2 * k * (1 + s - j)) : ℝ) := by
  have h := eq24_identity hk s
  have hfk : (Nat.fib k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  have hf2k : (Nat.fib (2 * k) : ℝ) = (Nat.fib k : ℝ) * (Nat.lucas k : ℝ) := by
    exact_mod_cast Nat.fib_two_mul_eq_fib_mul_lucas k
  have hf2k_ne : (Nat.fib (2 * k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
  have hfkpow :
      (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) =
        (((Nat.fib k : ℝ) ^ (2 * s)) * (Nat.fib k : ℝ))⁻¹ := by
    have hexp : -(2 * s + 1 : ℤ) = -((2 * s + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, pow_succ]
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
            (Nat.fib (k * (2 + 2 * s - 2 * j)) : ℝ) =
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
            (Nat.fib (2 * k * (1 + s - j)) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hidx : k * (2 + 2 * s - 2 * j) = 2 * k * (1 + s - j) := by
      have : 2 + 2 * s - 2 * j = 2 * (1 + s - j) := by omega
      rw [this]
      ring
    rw [hidx]
  rw [hfkpow, hsum] at h
  have hpow_ne : (Nat.fib k : ℝ) ^ (2 * s) ≠ 0 := pow_ne_zero _ hfk
  apply mul_left_cancel₀ (mul_ne_zero hs1_ne hf2k_ne)
  calc
    ((s + 1 : ℝ) * (Nat.fib (2 * k) : ℝ)) * (Nat.fib k : ℝ) ^ (2 * s)
      = ((Nat.fib k : ℝ) ^ (2 * s) * (Nat.fib k : ℝ)) * ((s + 1 : ℝ) * (Nat.lucas k : ℝ)) := by
          rw [hf2k]
          ring
    _ = ((Nat.fib k : ℝ) ^ (2 * s) * (Nat.fib k : ℝ)) *
          ((5 : ℝ) ^ (-(s : ℤ)) * (((Nat.fib k : ℝ) ^ (2 * s)) * (Nat.fib k : ℝ))⁻¹ *
            ∑ j ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
                (Nat.fib (2 * k * (1 + s - j)) : ℝ)) := by rw [← h]
    _ = (((Nat.fib k : ℝ) ^ (2 * s) * (Nat.fib k : ℝ)) *
          (((Nat.fib k : ℝ) ^ (2 * s)) * (Nat.fib k : ℝ))⁻¹) *
          ((5 : ℝ) ^ (-(s : ℤ)) *
            ∑ j ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
                (Nat.fib (2 * k * (1 + s - j)) : ℝ)) := by ring
    _ = ((s + 1 : ℝ) * (Nat.fib (2 * k) : ℝ)) *
          (((5 : ℝ) ^ (-(s : ℤ)) / ((s + 1 : ℝ) * (Nat.fib (2 * k) : ℝ))) *
            ∑ j ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (2 + 2 * s) j : ℝ) * (1 + s - j : ℝ) *
                (Nat.fib (2 * k * (1 + s - j)) : ℝ)) := by
          rw [mul_inv_cancel₀ (mul_ne_zero hpow_ne hfk), one_mul]
          field_simp [hs1_ne, hf2k_ne]

/-- Identity `\eqref{eq25}` (`Sequences__1_.tex:576-577`) for $k \ge 1, s \in \mathbb{N}$:
$5^{-s} (F_k)^{-2s-1} \sum_{j=0}^s (-1)^{(k-1)j} \binom{3 + 2s}{j} \binom{2 + s - j}{2}
F_{k(3 + 2s - 2j)} = \frac{1}{2}(s + 1)(s + 2) L_{2k} + (s + 1)^2 (-1)^k$. -/
theorem eq25_identity {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (3 + 2 * s) j : ℝ) *
            (Nat.choose (2 + s - j) 2 : ℝ) *
            (Nat.fib (k * (3 + 2 * s - 2 * j)) : ℝ) =
      (1 / 2 : ℝ) * (s + 1 : ℝ) * (s + 2 : ℝ) * (Nat.lucas (2 * k) : ℝ) +
        (s + 1 : ℝ) ^ 2 * (-1 : ℝ) ^ k := by
  have h := coe_convolvedFibSection_eq_sum_fib (n := 3) (by omega) hk s
  rw [coe_convolvedFibSection_three_eq hk] at h
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (3 + 2 * s) j : ℝ) *
            (Nat.choose (2 + s - j) 2 : ℝ) *
            (Nat.fib (k * (3 + 2 * s - 2 * j)) : ℝ) =
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (3 + 2 * s) j : ℝ) *
            (Nat.choose (3 + s - 1 - j) (3 - 1) : ℝ) *
            (Nat.fib (k * (3 + 2 * s - 2 * j)) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : 2 + s - j = 3 + s - 1 - j := by omega
    rw [hidx]
  rw [hsum, h.symm]

/-- Identity `\eqref{eq26}` (`Sequences__1_.tex:580-581`) for $k \ge 1, s \in \mathbb{N}$:
$5^{-s} (F_k)^{-2s-1} \sum_{j=0}^s (-1)^{(k-1)j} \binom{4 + 2s}{j} \binom{3 + s - j}{3}
F_{k(4 + 2s - 2j)} = \frac{1}{6}(s + 1)(s + 2)(s + 3) (L_k)^3 - (s + 1)(s + 2) (-1)^k L_k$. -/
theorem eq26_identity {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (5 : ℝ) ^ (-(s : ℤ)) * (Nat.fib k : ℝ) ^ (-(2 * s + 1 : ℤ)) *
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (4 + 2 * s) j : ℝ) *
            (Nat.choose (3 + s - j) 3 : ℝ) *
            (Nat.fib (k * (4 + 2 * s - 2 * j)) : ℝ) =
      (1 / 6 : ℝ) * (s + 1 : ℝ) * (s + 2 : ℝ) * (s + 3 : ℝ) * (Nat.lucas k : ℝ) ^ 3 -
        (s + 1 : ℝ) * (s + 2 : ℝ) * (-1 : ℝ) ^ k * (Nat.lucas k : ℝ) := by
  have h := coe_convolvedFibSection_eq_sum_fib (n := 4) (by omega) hk s
  rw [coe_convolvedFibSection_four_eq hk] at h
  have hsum :
      ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (4 + 2 * s) j : ℝ) *
            (Nat.choose (3 + s - j) 3 : ℝ) *
            (Nat.fib (k * (4 + 2 * s - 2 * j)) : ℝ) =
        ∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ ((k - 1) * j) * (Nat.choose (4 + 2 * s) j : ℝ) *
            (Nat.choose (4 + s - 1 - j) (4 - 1) : ℝ) *
            (Nat.fib (k * (4 + 2 * s - 2 * j)) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : 3 + s - j = 4 + s - 1 - j := by omega
    rw [hidx]
  rw [hsum, h.symm]

/-! ### Section 6 small-$s$ corollaries (`Sequences__1_.tex:586-625`) -/

/-- Corollaries of `\eqref{eq23}` and `\eqref{eq24}` for $s = 1, 2, 3$
(`Sequences__1_.tex:586, 589, 592, 595`). -/
theorem eq23_eq24_small_s {k : ℕ} (hk : 1 ≤ k) :
    ((Nat.fib (2 * k) : ℝ) * (Nat.fib k : ℝ) ^ 2 =
        (1 / 5 : ℝ) *
          ((Nat.fib (4 * k) : ℝ) + 2 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (2 * k) : ℝ))) ∧
      ((Nat.fib (2 * k) : ℝ) * (Nat.fib k : ℝ) ^ 4 =
        (1 / 25 : ℝ) *
          ((Nat.fib (6 * k) : ℝ) + 4 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (4 * k) : ℝ) +
            5 * (Nat.fib (2 * k) : ℝ))) ∧
      ((Nat.fib (2 * k) : ℝ) * (Nat.fib k : ℝ) ^ 6 =
        (1 / 125 : ℝ) *
          ((Nat.fib (8 * k) : ℝ) + 6 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (6 * k) : ℝ) +
            14 * (Nat.fib (4 * k) : ℝ) + 14 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (2 * k) : ℝ))) ∧
      ((Nat.lucas k : ℝ) =
        ((Nat.fib (4 * k) : ℝ) - 2 * (-1 : ℝ) ^ k * (Nat.fib (2 * k) : ℝ)) /
          ((Nat.fib (3 * k) : ℝ) - 3 * (-1 : ℝ) ^ k * (Nat.fib k : ℝ))) ∧
      ((Nat.lucas k : ℝ) =
        ((Nat.fib (6 * k) : ℝ) - 4 * (-1 : ℝ) ^ k * (Nat.fib (4 * k) : ℝ) +
            5 * (Nat.fib (2 * k) : ℝ)) /
          ((Nat.fib (5 * k) : ℝ) - 5 * (-1 : ℝ) ^ k * (Nat.fib (3 * k) : ℝ) +
            10 * (Nat.fib k : ℝ))) := by
  have h24_1 := fib_pow_two_mul hk 1
  have h24_2 := fib_pow_two_mul hk 2
  have h24_3 := fib_pow_two_mul hk 3
  have h23_1 := fib_pow_two_mul_add_one hk 1
  have h23_2 := fib_pow_two_mul_add_one hk 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h24_1 h23_1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h24_2 h23_2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h24_3
  norm_num [Nat.choose] at h24_1 h24_2 h24_3 h23_1 h23_2
  have hf2k_ne : (Nat.fib (2 * k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  have hfk_ne : (Nat.fib k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  have hsgn : (-1 : ℝ) ^ (k - 1) = -(-1 : ℝ) ^ k := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk1, pow_succ]
    ring
  have hsgn3 : (-1 : ℝ) ^ ((k - 1) * 3) = (-1 : ℝ) ^ (k - 1) := by
    rw [mul_comm (k - 1) 3, pow_mul, show (-1 : ℝ) ^ (3 : ℕ) = -1 by norm_num]
  rw [hsgn3] at h24_3
  have hf2k_luc : (Nat.fib (2 * k) : ℝ) = (Nat.fib k : ℝ) * (Nat.lucas k : ℝ) := by
    exact_mod_cast Nat.fib_two_mul_eq_fib_mul_lucas k
  have heq1 : (Nat.fib (2 * k) : ℝ) * (Nat.fib k : ℝ) ^ 2 =
      (1 / 5 : ℝ) *
        ((Nat.fib (4 * k) : ℝ) + 2 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (2 * k) : ℝ)) := by
    rw [show 2 * k * 2 = 4 * k by ring] at h24_1
    rw [h24_1]
    field_simp [hf2k_ne]
    ring
  have heq2 : (Nat.fib (2 * k) : ℝ) * (Nat.fib k : ℝ) ^ 4 =
      (1 / 25 : ℝ) *
        ((Nat.fib (6 * k) : ℝ) + 4 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (4 * k) : ℝ) +
          5 * (Nat.fib (2 * k) : ℝ)) := by
    rw [show 2 * k * 3 = 6 * k by ring, show 2 * k * 2 = 4 * k by ring] at h24_2
    rw [h24_2]
    field_simp [hf2k_ne]
    ring
  have heq3 : (Nat.fib (2 * k) : ℝ) * (Nat.fib k : ℝ) ^ 6 =
      (1 / 125 : ℝ) *
        ((Nat.fib (8 * k) : ℝ) + 6 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (6 * k) : ℝ) +
          14 * (Nat.fib (4 * k) : ℝ) + 14 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (2 * k) : ℝ)) := by
    rw [show 2 * k * 4 = 8 * k by ring, show 2 * k * 3 = 6 * k by ring,
      show 2 * k * 2 = 4 * k by ring] at h24_3
    rw [h24_3]
    field_simp [hf2k_ne]
    ring
  have hf3_eq : (Nat.fib k : ℝ) ^ 3 =
      (1 / 5 : ℝ) * ((Nat.fib (3 * k) : ℝ) - 3 * (-1 : ℝ) ^ k * (Nat.fib k : ℝ)) := by
    rw [show k * 3 = 3 * k by ring, hsgn] at h23_1
    rw [h23_1]
    ring
  have hf5_eq : (Nat.fib k : ℝ) ^ 5 =
      (1 / 25 : ℝ) *
        ((Nat.fib (5 * k) : ℝ) - 5 * (-1 : ℝ) ^ k * (Nat.fib (3 * k) : ℝ) +
          10 * (Nat.fib k : ℝ)) := by
    rw [show k * 5 = 5 * k by ring, show k * 3 = 3 * k by ring, hsgn] at h23_2
    rw [h23_2]
    ring
  refine ⟨heq1, heq2, heq3, ?_, ?_⟩
  · have hden_ne : (Nat.fib (3 * k) : ℝ) - 3 * (-1 : ℝ) ^ k * (Nat.fib k : ℝ) ≠ 0 := by
      intro h0
      have : (Nat.fib k : ℝ) ^ 3 = 0 := by rw [hf3_eq, h0]; ring
      exact pow_ne_zero 3 hfk_ne this
    rw [eq_div_iff hden_ne]
    calc
      (Nat.lucas k : ℝ) * ((Nat.fib (3 * k) : ℝ) - 3 * (-1 : ℝ) ^ k * (Nat.fib k : ℝ))
        = (Nat.lucas k : ℝ) * (5 * (Nat.fib k : ℝ) ^ 3) := by rw [hf3_eq]; ring
      _ = 5 * (((Nat.fib k : ℝ) * (Nat.lucas k : ℝ)) * (Nat.fib k : ℝ) ^ 2) := by ring
      _ = 5 * ((Nat.fib (2 * k) : ℝ) * (Nat.fib k : ℝ) ^ 2) := by rw [← hf2k_luc]
      _ = (Nat.fib (4 * k) : ℝ) - 2 * (-1 : ℝ) ^ k * (Nat.fib (2 * k) : ℝ) := by
          rw [heq1, hsgn]
          ring
  · have hden_ne :
        (Nat.fib (5 * k) : ℝ) - 5 * (-1 : ℝ) ^ k * (Nat.fib (3 * k) : ℝ) +
          10 * (Nat.fib k : ℝ) ≠ 0 := by
      intro h0
      have : (Nat.fib k : ℝ) ^ 5 = 0 := by rw [hf5_eq, h0]; ring
      exact pow_ne_zero 5 hfk_ne this
    rw [eq_div_iff hden_ne]
    calc
      (Nat.lucas k : ℝ) *
          ((Nat.fib (5 * k) : ℝ) - 5 * (-1 : ℝ) ^ k * (Nat.fib (3 * k) : ℝ) +
            10 * (Nat.fib k : ℝ))
        = (Nat.lucas k : ℝ) * (25 * (Nat.fib k : ℝ) ^ 5) := by rw [hf5_eq]; ring
      _ = 25 * (((Nat.fib k : ℝ) * (Nat.lucas k : ℝ)) * (Nat.fib k : ℝ) ^ 4) := by ring
      _ = 25 * ((Nat.fib (2 * k) : ℝ) * (Nat.fib k : ℝ) ^ 4) := by rw [← hf2k_luc]
      _ = (Nat.fib (6 * k) : ℝ) - 4 * (-1 : ℝ) ^ k * (Nat.fib (4 * k) : ℝ) +
            5 * (Nat.fib (2 * k) : ℝ) := by
          rw [heq2, hsgn]
          ring

/-- Corollaries of `\eqref{eq25}` for $s = 0, 1, 2, 3$ (`Sequences__1_.tex:601, 604, 607, 610`). -/
theorem eq25_small_s {k : ℕ} (hk : 1 ≤ k) :
    ((Nat.fib (3 * k) : ℝ) / (Nat.fib k : ℝ) = (Nat.lucas (2 * k) : ℝ) + (-1 : ℝ) ^ k) ∧
      ((3 * (Nat.fib (5 * k) : ℝ) + 5 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (3 * k) : ℝ)) /
          (5 * (Nat.fib k : ℝ) ^ 3) =
        3 * (Nat.lucas (2 * k) : ℝ) + 4 * (-1 : ℝ) ^ k) ∧
      ((2 * (Nat.fib (7 * k) : ℝ) + 7 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (5 * k) : ℝ) +
          7 * (Nat.fib (3 * k) : ℝ)) / (25 * (Nat.fib k : ℝ) ^ 5) =
        2 * (Nat.lucas (2 * k) : ℝ) + 3 * (-1 : ℝ) ^ k) ∧
      ((5 * (Nat.fib (9 * k) : ℝ) + 27 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (7 * k) : ℝ) +
          54 * (Nat.fib (5 * k) : ℝ) + 42 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (3 * k) : ℝ)) /
          (125 * (Nat.fib k : ℝ) ^ 7) =
        5 * (Nat.lucas (2 * k) : ℝ) + 8 * (-1 : ℝ) ^ k) := by
  have h0 := eq25_identity hk 0
  have h1 := eq25_identity hk 1
  have h2 := eq25_identity hk 2
  have h3 := eq25_identity hk 3
  rw [Finset.sum_range_one] at h0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h3
  norm_num [Nat.choose] at h0 h1 h2 h3
  have hsgn3 : (-1 : ℝ) ^ ((k - 1) * 3) = (-1 : ℝ) ^ (k - 1) := by
    rw [mul_comm (k - 1) 3, pow_mul, show (-1 : ℝ) ^ (3 : ℕ) = -1 by norm_num]
  rw [hsgn3] at h3
  have hfk : (Nat.fib k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show k * 3 = 3 * k by ring] at h0
    linarith [show (Nat.fib (3 * k) : ℝ) / (Nat.fib k : ℝ) =
        (Nat.fib k : ℝ)⁻¹ * (Nat.fib (3 * k) : ℝ) by ring]
  · rw [show k * 5 = 5 * k by ring, show k * 3 = 3 * k by ring] at h1
    rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hfk))]
    calc
      3 * (Nat.fib (5 * k) : ℝ) + 5 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (3 * k) : ℝ)
        = (5 * (Nat.fib k : ℝ) ^ 3) *
            (1 / 5 * ((Nat.fib k : ℝ) ^ 3)⁻¹ *
              (3 * (Nat.fib (5 * k) : ℝ) + (-1 : ℝ) ^ (k - 1) * 5 * (Nat.fib (3 * k) : ℝ))) := by
          field_simp [hfk]
      _ = (3 * (Nat.lucas (2 * k) : ℝ) + 4 * (-1 : ℝ) ^ k) * (5 * (Nat.fib k : ℝ) ^ 3) := by
          rw [h1]
          ring
  · rw [show k * 7 = 7 * k by ring, show k * 5 = 5 * k by ring,
      show k * 3 = 3 * k by ring] at h2
    rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 5 hfk))]
    calc
      2 * (Nat.fib (7 * k) : ℝ) + 7 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (5 * k) : ℝ) +
          7 * (Nat.fib (3 * k) : ℝ)
        = (25 * (Nat.fib k : ℝ) ^ 5) *
            (1 / 25 * ((Nat.fib k : ℝ) ^ 5)⁻¹ *
              (6 * (Nat.fib (7 * k) : ℝ) + (-1 : ℝ) ^ (k - 1) * 7 * 3 * (Nat.fib (5 * k) : ℝ) +
                21 * (Nat.fib (3 * k) : ℝ))) / 3 := by
          field_simp [hfk]
          ring
      _ = (2 * (Nat.lucas (2 * k) : ℝ) + 3 * (-1 : ℝ) ^ k) * (25 * (Nat.fib k : ℝ) ^ 5) := by
          rw [h2]
          ring
  · rw [show k * 9 = 9 * k by ring, show k * 7 = 7 * k by ring,
      show k * 5 = 5 * k by ring, show k * 3 = 3 * k by ring] at h3
    rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 7 hfk))]
    calc
      5 * (Nat.fib (9 * k) : ℝ) + 27 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (7 * k) : ℝ) +
          54 * (Nat.fib (5 * k) : ℝ) + 42 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (3 * k) : ℝ)
        = (125 * (Nat.fib k : ℝ) ^ 7) *
            (1 / 125 * ((Nat.fib k : ℝ) ^ 7)⁻¹ *
              (10 * (Nat.fib (9 * k) : ℝ) + (-1 : ℝ) ^ (k - 1) * 9 * 6 * (Nat.fib (7 * k) : ℝ) +
                108 * (Nat.fib (5 * k) : ℝ) + (-1 : ℝ) ^ (k - 1) * 84 * (Nat.fib (3 * k) : ℝ))) /
            2 := by
          field_simp [hfk]
          ring
      _ = (5 * (Nat.lucas (2 * k) : ℝ) + 8 * (-1 : ℝ) ^ k) * (125 * (Nat.fib k : ℝ) ^ 7) := by
          rw [h3]
          ring

/-- Corollaries of `\eqref{eq26}` for $s = 0, 1, 2, 3$ (`Sequences__1_.tex:616, 619, 622, 625`). -/
theorem eq26_small_s {k : ℕ} (hk : 1 ≤ k) :
    ((Nat.fib (4 * k) : ℝ) / (Nat.fib k : ℝ) =
        (Nat.lucas k : ℝ) ^ 3 - 2 * (-1 : ℝ) ^ k * (Nat.lucas k : ℝ)) ∧
      ((2 * (Nat.fib (6 * k) : ℝ) + 3 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (4 * k) : ℝ)) /
          (5 * (Nat.fib k : ℝ) ^ 3) =
        2 * (Nat.lucas k : ℝ) ^ 3 - 3 * (-1 : ℝ) ^ k * (Nat.lucas k : ℝ)) ∧
      ((5 * (Nat.fib (8 * k) : ℝ) + 16 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (6 * k) : ℝ) +
          14 * (Nat.fib (4 * k) : ℝ)) / (25 * (Nat.fib k : ℝ) ^ 5) =
        5 * (Nat.lucas k : ℝ) ^ 3 - 6 * (-1 : ℝ) ^ k * (Nat.lucas k : ℝ)) ∧
      (((Nat.fib (10 * k) : ℝ) + 5 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (8 * k) : ℝ) +
          9 * (Nat.fib (6 * k) : ℝ) + 6 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (4 * k) : ℝ)) /
          (125 * (Nat.fib k : ℝ) ^ 7) =
        (Nat.lucas k : ℝ) ^ 3 - (-1 : ℝ) ^ k * (Nat.lucas k : ℝ)) := by
  have h0 := eq26_identity hk 0
  have h1 := eq26_identity hk 1
  have h2 := eq26_identity hk 2
  have h3 := eq26_identity hk 3
  rw [Finset.sum_range_one] at h0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h3
  norm_num [Nat.choose] at h0 h1 h2 h3
  have hsgn3 : (-1 : ℝ) ^ ((k - 1) * 3) = (-1 : ℝ) ^ (k - 1) := by
    rw [mul_comm (k - 1) 3, pow_mul, show (-1 : ℝ) ^ (3 : ℕ) = -1 by norm_num]
  rw [hsgn3] at h3
  have hfk : (Nat.fib k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show k * 4 = 4 * k by ring] at h0
    linarith [show (Nat.fib (4 * k) : ℝ) / (Nat.fib k : ℝ) =
        (Nat.fib k : ℝ)⁻¹ * (Nat.fib (4 * k) : ℝ) by ring]
  · rw [show k * 6 = 6 * k by ring, show k * 4 = 4 * k by ring] at h1
    rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hfk))]
    calc
      2 * (Nat.fib (6 * k) : ℝ) + 3 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (4 * k) : ℝ)
        = (5 * (Nat.fib k : ℝ) ^ 3) *
            (1 / 5 * ((Nat.fib k : ℝ) ^ 3)⁻¹ *
              (4 * (Nat.fib (6 * k) : ℝ) + (-1 : ℝ) ^ (k - 1) * 6 * (Nat.fib (4 * k) : ℝ))) /
            2 := by
          field_simp [hfk]
          ring
      _ = (2 * (Nat.lucas k : ℝ) ^ 3 - 3 * (-1 : ℝ) ^ k * (Nat.lucas k : ℝ)) *
            (5 * (Nat.fib k : ℝ) ^ 3) := by
          rw [h1]
          ring
  · rw [show k * 8 = 8 * k by ring, show k * 6 = 6 * k by ring,
      show k * 4 = 4 * k by ring] at h2
    rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 5 hfk))]
    calc
      5 * (Nat.fib (8 * k) : ℝ) + 16 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (6 * k) : ℝ) +
          14 * (Nat.fib (4 * k) : ℝ)
        = (25 * (Nat.fib k : ℝ) ^ 5) *
            (1 / 25 * ((Nat.fib k : ℝ) ^ 5)⁻¹ *
              (10 * (Nat.fib (8 * k) : ℝ) + (-1 : ℝ) ^ (k - 1) * 8 * 4 * (Nat.fib (6 * k) : ℝ) +
                28 * (Nat.fib (4 * k) : ℝ))) / 2 := by
          field_simp [hfk]
          ring
      _ = (5 * (Nat.lucas k : ℝ) ^ 3 - 6 * (-1 : ℝ) ^ k * (Nat.lucas k : ℝ)) *
            (25 * (Nat.fib k : ℝ) ^ 5) := by
          rw [h2]
          ring
  · rw [show k * 10 = 10 * k by ring, show k * 8 = 8 * k by ring,
      show k * 6 = 6 * k by ring, show k * 4 = 4 * k by ring] at h3
    rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 7 hfk))]
    calc
      (Nat.fib (10 * k) : ℝ) + 5 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (8 * k) : ℝ) +
          9 * (Nat.fib (6 * k) : ℝ) + 6 * (-1 : ℝ) ^ (k - 1) * (Nat.fib (4 * k) : ℝ)
        = (125 * (Nat.fib k : ℝ) ^ 7) *
            (1 / 125 * ((Nat.fib k : ℝ) ^ 7)⁻¹ *
              (20 * (Nat.fib (10 * k) : ℝ) +
                (-1 : ℝ) ^ (k - 1) * 10 * 10 * (Nat.fib (8 * k) : ℝ) +
                180 * (Nat.fib (6 * k) : ℝ) +
                (-1 : ℝ) ^ (k - 1) * 120 * (Nat.fib (4 * k) : ℝ))) / 20 := by
          field_simp [hfk]
          ring
      _ = ((Nat.lucas k : ℝ) ^ 3 - (-1 : ℝ) ^ k * (Nat.lucas k : ℝ)) *
            (125 * (Nat.fib k : ℝ) ^ 7) := by
          rw [h3]
          ring

/-! ### Counterexamples for source discrepancies (`README.md#formalization-notes`) -/

/-- Counterexample for `\eqref{eq7}` (`Sequences__1_.tex:231`): at $n = 1$, $L_1 = 1$, whereas
$\varphi^1 - (-\varphi)^{-1} = \varphi + \varphi^{-1} = \sqrt{5} \neq 1$. -/
theorem erratum_eq7_counterexample :
    (Nat.lucas 1 : ℝ) ≠ Real.goldenRatio ^ (1 : ℕ) - (-Real.goldenRatio)⁻¹ ^ (1 : ℕ) := by
  rw [coe_lucas_eq 1]
  simp only [pow_one, inv_neg, sub_neg_eq_add]
  intro h
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (√5 : ℝ) = 1 := by
    linarith [goldenRatio_add_inv', Real.goldenRatio_add_goldenConj]
  rw [h1] at h5sq
  norm_num at h5sq

/-- Counterexample for `Sequences__1_.tex:246`: the $k = 0$ characteristic factor
$1 - L_0 z + (-1)^0 z^2 = 1 - 2z + z^2$ differs from $1 - z - z^2$, and
$\hat{f}_1(z) \neq \hat{f}_2(z)$ (e.g. at $z^2$, $\Phi_{2,1} = 1 \neq 3 = F_4 = \Phi_{2,2}$). -/
theorem erratum_section_index_shift_counterexample :
    (1 - PowerSeries.C (Nat.lucas 0 : ℤ) * PowerSeries.X +
        PowerSeries.C ((-1 : ℤ) ^ 0) * PowerSeries.X ^ 2 ≠
      1 - PowerSeries.X - PowerSeries.X ^ 2) ∧
      fibSectionPowerSeries ℤ 1 ≠ fibSectionPowerSeries ℤ 2 := by
  constructor
  · intro h
    have hcoeff := congrArg (PowerSeries.coeff 1) h
    have hl0 : (Nat.lucas 0 : ℤ) = 2 := by
      rw [Nat.lucas_zero]
      norm_num
    simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, hl0, pow_zero, map_one, one_mul] at hcoeff
    norm_num [PowerSeries.coeff_X_pow] at hcoeff
  · intro h
    have hcoeff := congrArg (PowerSeries.coeff 2) h
    simp only [coeff_fibSectionPowerSeries, fibSection_one_right, fibSection_two_right,
      Nat.reduceMul, fib_four_val] at hcoeff
    norm_num [Nat.fib] at hcoeff

/-- Counterexample for `Sequences__1_.tex:256`: omitting the $j = 0$ term in the explicit
expansion of $U_n(t)$ yields $0$ at $n = 1$, whereas $U_1(t) = 2t$ (e.g. at $t = 1$,
$U_1(1) = 2 \neq 0$). -/
theorem erratum_chebyshev_lower_limit_counterexample :
    (Polynomial.Chebyshev.U ℝ 1).eval 1 ≠
      ∑ j ∈ Finset.Icc 1 (1 / 2),
        (-1 : ℝ) ^ j * (Nat.choose (1 - j) j : ℝ) * (2 * (1 : ℝ)) ^ (1 - 2 * j) := by
  have hemp : Finset.Icc 1 (1 / 2) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
  rw [hemp, Finset.sum_empty, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  norm_num

/-- Counterexample for `\eqref{eq12}` (`Sequences__1_.tex:289`): at $n = 2, s = 0$, the printed
formula $\frac{(-i)^{n-1}}{2^s s!} U_{n+s-1}^{(s)}(3/2)$ evaluates to $-3i \neq 3 = F_4$. -/
theorem erratum_eq12_counterexample :
    (((-Complex.I) ^ (2 - 1) / ((2 : ℂ) ^ 0 * (Nat.factorial 0 : ℂ))) *
        (Polynomial.derivative^[0] (Polynomial.Chebyshev.U ℂ (2 + 0 - 1))).eval (3 / 2 : ℂ)) ≠
      (Nat.fib (2 * 2) : ℂ) := by
  simp only [Nat.reduceSub, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, Function.iterate_zero_apply, Int.reduceAdd, Int.reduceSub,
    Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Nat.reduceMul]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

/-- Counterexample for `Sequences__1_.tex:327`: at $n = 1, s = 1$, the printed equation
$\frac{\varphi^{-n+1}}{(1+\varphi^2)^{2s+1}} =
\frac{\varphi^{-n}\varphi^{-s}}{(\varphi+\varphi^{-1})^{2s}(\varphi+\varphi^{-1})}$ fails. -/
theorem erratum_binet_prefactor_counterexample :
    Real.goldenRatio ^ (-(1 - 1 : ℤ)) / (1 + Real.goldenRatio ^ 2) ^ (2 * 1 + 1) ≠
      (Real.goldenRatio ^ (-(1 : ℤ)) * Real.goldenRatio ^ (-(1 : ℤ))) /
        ((Real.goldenRatio + Real.goldenRatio⁻¹) ^ (2 * 1) *
          (Real.goldenRatio + Real.goldenRatio⁻¹)) := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hsum_ne : φ + φ⁻¹ ≠ 0 := by
    rw [goldenRatio_add_inv']
    positivity
  intro h
  have hpre := goldenRatio_binet_prefactor_eq 1 1
  simp only [Nat.cast_one] at hpre
  rw [h, ← pow_succ] at hpre
  have hnum := (div_left_inj₀ (pow_ne_zero (2 * 1 + 1) hsum_ne)).mp hpre
  have h1 := mul_left_cancel₀ (zpow_ne_zero (-1 : ℤ) hφ) hnum
  have h2 : φ ^ (-(1 : ℤ)) = φ ^ (-(2 : ℤ)) := by
    simpa [mul_one] using h1
  have h3 := congrArg (fun x : ℝ => x * φ ^ (2 : ℤ)) h2
  rw [← zpow_add₀ hφ, ← zpow_add₀ hφ] at h3
  simp only [neg_add_cancel, zpow_zero, show (-1 : ℤ) + 2 = 1 by ring, zpow_one] at h3
  linarith [Real.one_lt_goldenRatio]

/-- Counterexample for `Sequences__1_.tex:28, 396`: for even $k = 2$, $n = 1$, $s = 0$, the
printed denominator $(\varphi^k + \varphi^{-k})^{2s+1}$ gives
$\frac{\sqrt{5}}{3} \neq 1 = \Phi_{1,2}^{(0)}$. -/
theorem erratum_even_k_binet_denom_counterexample :
    (Real.goldenRatio ^ (-(2 * (1 + 2 * 0) : ℤ)) /
        (Real.goldenRatio ^ (2 : ℕ) + Real.goldenRatio⁻¹ ^ (2 : ℕ)) ^ (2 * 0 + 1)) *
      (-(-1 : ℝ) ^ (2 * 1) * Real.goldenRatio ^ (2 * 2 * 0) +
        Real.goldenRatio ^ (2 * 2 * (1 + 2 * 0 - 0))) ≠
      (convolvedFibSection 1 2 0 : ℝ) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hden : φ ^ (2 : ℕ) + φ⁻¹ ^ (2 : ℕ) = 3 := by
    have hsum := goldenRatio_add_inv'
    calc
      φ ^ (2 : ℕ) + φ⁻¹ ^ (2 : ℕ) = (φ + φ⁻¹) ^ 2 - 2 * (φ * φ⁻¹) := by ring
      _ = (√5) ^ 2 - 2 * 1 := by rw [hsum, mul_inv_cancel₀ hφ]
      _ = 3 := by rw [h5]; ring
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, pow_zero, mul_one]
  rw [hden, pow_one, show -(2 * (1 + 2 * 0) : ℤ) = -2 by ring,
    show -(-1 : ℝ) ^ (2 * 1) = -1 by norm_num, show 2 * 2 = 4 by ring]
  have hnum :
      φ ^ (-(2 : ℤ)) * (-1 + φ ^ 4) = √5 := by
    have h4 : φ ^ (-(2 : ℤ)) * φ ^ 4 = φ ^ (2 : ℕ) := by
      rw [← zpow_natCast φ 4, ← zpow_add₀ hφ]
      norm_num
    have hm2 : φ ^ (-(2 : ℤ)) = φ⁻¹ ^ (2 : ℕ) := by
      rw [show -(2 : ℤ) = -((2 : ℕ) : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]
    calc
      φ ^ (-(2 : ℤ)) * (-1 + φ ^ 4)
        = φ ^ (-(2 : ℤ)) * φ ^ 4 - φ ^ (-(2 : ℤ)) := by ring
      _ = φ ^ (2 : ℕ) - φ⁻¹ ^ (2 : ℕ) := by rw [h4, hm2]
      _ = (φ + φ⁻¹) * (φ - φ⁻¹) := by ring
      _ = √5 * 1 := by rw [goldenRatio_add_inv', goldenRatio_sub_inv']
      _ = √5 := by ring
  rw [div_mul_eq_mul_div, hnum]
  simp only [convolvedFibSection_zero_right, fibSection_one (by omega : 1 ≤ 2), Nat.cast_one]
  intro h
  have hsq : (√5 / 3) ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h
  rw [div_pow, h5] at hsq
  norm_num at hsq

/-- Counterexample for `Sequences__1_.tex:421`: $\Phi_{5,3}^{(1)} = 1475 \neq 1476$. -/
theorem erratum_phi_five_three_one_counterexample :
    convolvedFibSection 5 3 1 ≠ 1476 := by
  have htab := congrArg (fun l : List ℕ => l.getD 4 0) convolvedFibSection_table3_s1
  simp at htab
  omega

/-- Counterexample for `Sequences__1_.tex:552`: at $k = 1, s = 0$, the printed formula
$\frac{1}{2}(s+1)(s+2)(s+3)(L_k)^3 - (s+1)(s+2)(-1)^k L_k$ gives $5 \neq 3 = \Phi_{4,1}^{(0)}$. -/
theorem erratum_phi_four_k_coeff_counterexample :
    ((1 / 2 : ℝ) * (0 + 1 : ℝ) * (0 + 2 : ℝ) * (0 + 3 : ℝ) * (Nat.lucas 1 : ℝ) ^ 3 -
        (0 + 1 : ℝ) * (0 + 2 : ℝ) * (-1 : ℝ) ^ (1 : ℕ) * (Nat.lucas 1 : ℝ)) ≠
      (convolvedFibSection 4 1 0 : ℝ) := by
  rw [Nat.lucas_one]
  simp only [Nat.cast_one, convolvedFibSection_zero_right, fibSection_one_right, fib_four_val]
  norm_num

end Papers.arxiv_2603_08636
