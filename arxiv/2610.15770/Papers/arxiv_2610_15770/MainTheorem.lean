module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khady Faye, Bernadette Faye, "Tribonacci
   numbers that are palindromic concatenations of two distinct repdigits", arXiv:2610.15770,
   https://arxiv.org/abs/2610.15770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15770.AbsoluteBound
public import Papers.arxiv_2610_15770.Preliminaries
public import Papers.arxiv_2610_15770.RepdigitPalindrome

import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_15770.ReductionTools
import Papers.arxiv_2610_15770.ThetaConvergents

/-!
# Reduced Bounds, Finite Verification, and Main Non-Existence Theorem

This module completes the formalization of Khady Faye and Bernadette Faye, *Tribonacci numbers that
are palindromic concatenations of two distinct repdigits* (`arXiv:2610.15770v1`), in Lean with
standard axioms (plus the imported `PaperLib.Real.matveev_linearForm_log` pillar for Matveev's
linear-forms-in-logarithms theorem via `AbsoluteBound`):

1. **Step 1 exponential bound reduction (`ℓ ≤ 36`)**: unconditional elimination of the exponential
   inequality $|\Lambda_1(n, N, d_1)| < 12 \cdot 10^{-\ell}$ for $n \le 2 \times 10^{32}$,
   $N \ge 3$, $\ell \ge 37$, and $1 \le d_1 \le 9$, a concrete inhabited non-vacuity benchmark at
   $(n, N, \ell, d_1) = (11, 3, 37, 2)$, and the deduced bound $\ell \le 36$ on every putative
   solution.
2. **Step 2 exponential bound reduction (`ℓ + m ≤ 38`, `n < 295`)**: unconditional elimination of
   the exponential inequality $|\Gamma_2(n, \ell, m, d_1, d_2)| < 22 \cdot 10^{-(\ell+m)}$ for
   $n \le 2 \times 10^{32}$, $1 \le \ell \le 36$, $m \ge 1$, $\ell + m \ge 39$,
   $1 \le d_1 \le 9$, $0 \le d_2 \le 9$, and $d_1 \ne d_2$, a concrete non-vacuity benchmark at
   $(n, \ell, m, d_1, d_2) = (11, 1, 38, 2, 7)$, the combined reduced bounds $\ell + m \le 38$,
   $m \le 37$, and $2\ell + m \le 74$ (proved without requiring $d_1 \ne d_2$ by handling the
   equal-digit case via $\Lambda_1$), the truncated index relation $|n - 3.778583\,(2\ell + m)| < 2$
   on solutions, and the explicit index bound $n < 295$.
3. **Linear-time Tribonacci evaluator, exhaustive search, and main classification theorem**: a
   tail-recursive linear-time evaluator `tribonacciFast` proved equal to `tribonacci`, certified
   verification over $0 \le n < 295$ split into two bounded finite ranges (`0..149` and
   `150..294`), and the main theorem establishing that no Tribonacci number is a palindromic
   concatenation of two distinct decimal repdigits.

## Main declarations

- `Papers.arxiv_2610_15770.not_abs_tribonacciLambda1_lt_of_ge_37`,
  `Papers.arxiv_2610_15770.not_abs_tribonacciLambda1_lt_benchmark`,
  `Papers.arxiv_2610_15770.ell_le_36_of_solution`: Step 1 exponential reduction and $\ell \le 36$.
- `Papers.arxiv_2610_15770.not_abs_tribonacciGamma2_lt_of_ge_39`,
  `Papers.arxiv_2610_15770.not_abs_tribonacciGamma2_lt_benchmark`,
  `Papers.arxiv_2610_15770.ell_add_m_le_38_of_solution`,
  `Papers.arxiv_2610_15770.abs_sub_3_778583_mul_lt_two_of_solution`,
  `Papers.arxiv_2610_15770.index_lt_295_of_solution`: Step 2 exponential reduction,
  $\ell + m \le 38$, $m \le 37$, $2\ell + m \le 74$, $|n - 3.778583\,(2\ell + m)| < 2$, and
  $n < 295$.
- `Papers.arxiv_2610_15770.tribonacciFast`,
  `Papers.arxiv_2610_15770.tribonacciFast_eq_tribonacci`,
  `Papers.arxiv_2610_15770.not_isPalindromicRepdigitConcat_tribonacci_of_lt_295`: fast
  linear-time evaluator and exhaustive finite search for $n < 295$.
- `Papers.arxiv_2610_15770.not_isPalindromicRepdigitConcat_tribonacci`,
  `Papers.arxiv_2610_15770.not_exists_tribonacci_isPalindromicRepdigitConcat`,
  `Papers.arxiv_2610_15770.tribonacci_ne_palindromicRepdigitConcat`,
  `Papers.arxiv_2610_15770.search_range_nonvacuity_witness`: main non-existence theorems and
  3-digit non-vacuity sanity witness.

## Source correspondence

- `tribonacci_palindrome_concatenation_v4.tex`:
  - Section 1, Theorem 1.1 (lines 169–172).
  - Section 3.1, Lemma 3.1 (lines 381–388, specialized via `2\ell + m \le 74`).
  - Section 3.2, Lemma 3.5 (lines 664–667), Lemma 3.6 (lines 689–692), and reduced bound
    $n < 295$ (lines 703–705).
  - Section 3.3 (lines 707–715): exhaustive search over $n < 295$ completing Theorem 1.1.

## Formalization notes

None in this module (see `ReductionTools.lean` and `AbsoluteBound.lean` for the boundary and
truncation notes on earlier lemmas).
-/

public section

namespace Papers.arxiv_2610_15770

/-! ### 1. Step 1 Exponential Elimination and Reduced Bound `ℓ ≤ 36` -/

private lemma index_le_two_mul_ten_pow_32_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    n ≤ 2 * 10 ^ 32 := by
  have hn_ub := (final_absolute_bounds_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol).1
  have hn_lt : (n : ℝ) < ((2 * 10 ^ 32 : ℕ) : ℝ) :=
    hn_ub.trans (by norm_num : (1.3e32 : ℝ) < ((2 * 10 ^ 32 : ℕ) : ℝ))
  exact (Nat.cast_lt.mp hn_lt).le

/-- Unconditional Step 1 exponential elimination: for every $n \le 2 \times 10^{32}$,
$N \ge 3$, $\ell \ge 37$, and $1 \le d_1 \le 9$, the first multiplicative linear form cannot
satisfy $|\Lambda_1(n, N, d_1)| < 12 \cdot 10^{-\ell}$. -/
theorem not_abs_tribonacciLambda1_lt_of_ge_37 {n N ℓ d₁ : ℕ}
    (hn_le : n ≤ 2 * 10 ^ 32) (hN : 3 ≤ N) (hℓ : 37 ≤ ℓ)
    (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) :
    ¬ |tribonacciLambda1 n N d₁| < 12 * (10 : ℝ) ^ (-(ℓ : ℤ)) := by
  intro hΛ
  set z₁ : ℝ := Real.log (9 * tribonacciGAlpha / (d₁ : ℝ)) +
    (n : ℝ) * Real.log tribonacciAlpha - (N : ℝ) * Real.log 10
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁_ge
  have hC_pos : 0 < 9 * tribonacciGAlpha / (d₁ : ℝ) :=
    div_pos (mul_pos (by norm_num) tribonacciGAlpha_pos) hd₁_pos
  have hαn_pos : 0 < tribonacciAlpha ^ n := pow_pos tribonacciAlpha_pos n
  have h10N_pos : (0 : ℝ) < (10 : ℝ) ^ (-(N : ℤ)) := by positivity
  have hz₁_log :
      z₁ = Real.log ((9 * tribonacciGAlpha / (d₁ : ℝ)) *
        tribonacciAlpha ^ n * (10 : ℝ) ^ (-(N : ℤ))) := by
    dsimp [z₁]
    rw [Real.log_mul (mul_pos hC_pos hαn_pos).ne' h10N_pos.ne',
      Real.log_mul hC_pos.ne' hαn_pos.ne', Real.log_pow, Real.log_zpow,
      Int.cast_neg, Int.cast_natCast]
    ring
  have hexp_eq : Real.exp z₁ - 1 = tribonacciLambda1 n N d₁ := by
    rw [hz₁_log, Real.exp_log (mul_pos (mul_pos hC_pos hαn_pos) h10N_pos), tribonacciLambda1_def]
  have hz₁_ne : z₁ ≠ 0 := by
    intro hz0
    apply tribonacciLambda1_ne_zero hN hd₁_ge
    rw [← hexp_eq, hz0, Real.exp_zero, sub_self]
  have hpow_le : (10 : ℝ) ^ (-(ℓ : ℤ)) ≤ (10 : ℝ) ^ (-37 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hexp_half : |Real.exp z₁ - 1| < 1 / 2 := by
    rw [hexp_eq]
    calc |tribonacciLambda1 n N d₁|
        < 12 * (10 : ℝ) ^ (-(ℓ : ℤ)) := hΛ
      _ ≤ 12 * (10 : ℝ) ^ (-37 : ℤ) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ < 1 / 2 := by norm_num
  have hz₁_lt_two := abs_sub_lt_two_mul_abs_exp_sub_one hz₁_ne hexp_half
  rw [hexp_eq] at hz₁_lt_two
  have hrpow_eq : (10 : ℝ) ^ (-(ℓ : ℤ)) = (10 : ℝ) ^ (-(ℓ : ℝ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  have hz₁_lt : |z₁| < 24 * (10 : ℝ) ^ (-(ℓ : ℝ)) := by
    rw [← hrpow_eq]
    linarith
  exact not_step1_log_form_of_ge_37 hn_le hℓ hd₁_ge hd₁_le
    ⟨abs_pos.mpr hz₁_ne, hz₁_lt⟩

/-- Concrete non-vacuity benchmark for `not_abs_tribonacciLambda1_lt_of_ge_37` at $n = 11$,
$N = 3$, $\ell = 37$, and $d_1 = 2$ (corresponding to $T_{11} = 274$). -/
theorem not_abs_tribonacciLambda1_lt_benchmark :
    ¬ |tribonacciLambda1 11 3 2| < 12 * (10 : ℝ) ^ (-(37 : ℤ)) :=
  not_abs_tribonacciLambda1_lt_of_ge_37 (n := 11) (N := 3) (ℓ := 37) (d₁ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every solution to `tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m` with $\ell, m \ge 1$,
$1 \le d_1 \le 9$, and $d_2 \le 9$ satisfies $\ell \le 36$. -/
theorem ell_le_36_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    ℓ ≤ 36 := by
  by_contra! hℓ_gt
  have hn_le := index_le_two_mul_ten_pow_32_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hΛ := abs_tribonacciLambda1_lt_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  exact not_abs_tribonacciLambda1_lt_of_ge_37 hn_le (by omega) (by omega) hd₁_ge hd₁_le hΛ

/-! ### 2. Step 2 Exponential Elimination, `ℓ + m ≤ 38`, and Reduced Index Bound `n < 295` -/

/-- Unconditional Step 2 exponential elimination: for every $n \le 2 \times 10^{32}$,
$1 \le \ell \le 36$, $m \ge 1$, $\ell + m \ge 39$, $1 \le d_1 \le 9$, $0 \le d_2 \le 9$, and
$d_1 \ne d_2$, the second multiplicative linear form cannot satisfy
$|\Gamma_2(n, \ell, m, d_1, d_2)| < 22 \cdot 10^{-(\ell + m)}$. -/
theorem not_abs_tribonacciGamma2_lt_of_ge_39 {n ℓ m d₁ d₂ : ℕ}
    (hn_le : n ≤ 2 * 10 ^ 32) (hℓ_ge : 1 ≤ ℓ) (hℓ_le : ℓ ≤ 36)
    (hm : 1 ≤ m) (hℓm : 39 ≤ ℓ + m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hd_ne : d₁ ≠ d₂) :
    ¬ |tribonacciGamma2 n ℓ m d₁ d₂| < 22 * (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) := by
  intro hΓ
  set k : ℕ := ℓ + m
  set z₂ : ℝ := Real.log (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) +
    (n : ℝ) * Real.log tribonacciAlpha - (k : ℝ) * Real.log 10
  have hM_pos : (0 : ℝ) < (tribonacciM d₁ d₂ ℓ : ℝ) :=
    Int.cast_pos.mpr (tribonacciM_pos hd₁_ge hℓ_ge)
  have hC₂_pos : 0 < 9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ) :=
    div_pos (mul_pos (by norm_num) tribonacciGAlpha_pos) hM_pos
  have hαn_pos : 0 < tribonacciAlpha ^ n := pow_pos tribonacciAlpha_pos n
  have h10k_pos : (0 : ℝ) < (10 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hz₂_log :
      z₂ = Real.log ((9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) *
        tribonacciAlpha ^ n * (10 : ℝ) ^ (-(k : ℤ))) := by
    dsimp [z₂]
    rw [Real.log_mul (mul_pos hC₂_pos hαn_pos).ne' h10k_pos.ne',
      Real.log_mul hC₂_pos.ne' hαn_pos.ne', Real.log_pow, Real.log_zpow,
      Int.cast_neg, Int.cast_natCast]
    ring
  have hexp_eq : Real.exp z₂ - 1 = tribonacciGamma2 n ℓ m d₁ d₂ := by
    rw [hz₂_log, Real.exp_log (mul_pos (mul_pos hC₂_pos hαn_pos) h10k_pos), tribonacciGamma2_def]
  have hz₂_ne : z₂ ≠ 0 := by
    intro hz0
    apply tribonacciGamma2_ne_zero hℓ_ge hm hd₁_ge
    rw [← hexp_eq, hz0, Real.exp_zero, sub_self]
  have hpow_le : (10 : ℝ) ^ (-(k : ℤ)) ≤ (10 : ℝ) ^ (-39 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hexp_half : |Real.exp z₂ - 1| < 1 / 2 := by
    rw [hexp_eq]
    calc |tribonacciGamma2 n ℓ m d₁ d₂|
        < 22 * (10 : ℝ) ^ (-(k : ℤ)) := hΓ
      _ ≤ 22 * (10 : ℝ) ^ (-39 : ℤ) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ < 1 / 2 := by norm_num
  have hz₂_lt_two := abs_sub_lt_two_mul_abs_exp_sub_one hz₂_ne hexp_half
  rw [hexp_eq] at hz₂_lt_two
  have hrpow_eq : (10 : ℝ) ^ (-(k : ℤ)) = (10 : ℝ) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  have hz₂_lt : |z₂| < 44 * (10 : ℝ) ^ (-(k : ℝ)) := by
    rw [← hrpow_eq]
    linarith
  exact not_step2_log_form_of_ge_39 hn_le hℓ_ge hℓ_le hℓm hd₁_ge hd₁_le hd₂_le hd_ne
    ⟨abs_pos.mpr hz₂_ne, hz₂_lt⟩

/-- Concrete non-vacuity benchmark for `not_abs_tribonacciGamma2_lt_of_ge_39` at
$(n, \ell, m, d_1, d_2) = (11, 1, 38, 2, 7)$. -/
theorem not_abs_tribonacciGamma2_lt_benchmark :
    ¬ |tribonacciGamma2 11 1 38 2 7| < 22 * (10 : ℝ) ^ (-((1 + 38 : ℕ) : ℤ)) :=
  not_abs_tribonacciGamma2_lt_of_ge_39 (n := 11) (ℓ := 1) (m := 38) (d₁ := 2) (d₂ := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Every solution to `tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m` with $\ell, m \ge 1$,
$1 \le d_1 \le 9$, and $d_2 \le 9$ satisfies $\ell + m \le 38$, $m \le 37$, and
$2\ell + m \le 74$. -/
theorem ell_add_m_le_38_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    ℓ + m ≤ 38 ∧ m ≤ 37 ∧ 2 * ℓ + m ≤ 74 := by
  have hℓ36 := ell_le_36_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hn_ge := one_le_of_eq_palindromicRepdigitConcat hℓ hm hd₁_ge hsol
  have hn_le := index_le_two_mul_ten_pow_32_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hℓm38 : ℓ + m ≤ 38 := by
    by_contra! hℓm_gt
    rcases eq_or_ne d₁ d₂ with rfl | hd_ne
    · have hexp :
          tribonacciLambda1 n (2 * ℓ + m) d₁ =
            -(9 * tribonacciError n + (d₁ : ℝ)) / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m)) := by
        rw [tribonacciLambda1_eq_expansion hd₁_ge hsol]
        ring
      have hd₁R : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁_ge
      have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by linarith
      have herr := abs_lt.mp (abs_tribonacciError_lt hn_ge)
      have hnum_lt : |9 * tribonacciError n + (d₁ : ℝ)| < 12 * (d₁ : ℝ) := by
        rw [abs_lt]
        constructor <;> linarith
      have h10N_pos : (0 : ℝ) < (10 : ℝ) ^ (2 * ℓ + m) := by positivity
      have hΛ_lt :
          |tribonacciLambda1 n (2 * ℓ + m) d₁| <
            12 * (10 : ℝ) ^ (-((2 * ℓ + m : ℕ) : ℤ)) := by
        rw [hexp, abs_div, abs_neg, abs_mul, abs_of_pos hd₁_pos, abs_of_pos h10N_pos,
          zpow_neg, zpow_natCast, div_lt_iff₀ (mul_pos hd₁_pos h10N_pos)]
        calc |9 * tribonacciError n + (d₁ : ℝ)|
            < 12 * (d₁ : ℝ) := hnum_lt
          _ = 12 * ((10 : ℝ) ^ (2 * ℓ + m))⁻¹ * ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m)) := by
              field_simp [h10N_pos.ne']
      exact not_abs_tribonacciLambda1_lt_of_ge_37 hn_le (by omega) (by omega)
        hd₁_ge hd₁_le hΛ_lt
    · have hΓ := abs_tribonacciGamma2_lt_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
      exact not_abs_tribonacciGamma2_lt_of_ge_39 hn_le hℓ hℓ36 hm (by omega)
        hd₁_ge hd₁_le hd₂_le hd_ne hΓ
  exact ⟨hℓm38, by omega, by omega⟩

/-- Every solution to `tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m` with $\ell, m \ge 1$,
$1 \le d_1 \le 9$, and $d_2 \le 9$ satisfies the six-decimal index approximation
$|n - 3.778583\,(2\ell + m)| < 2$. -/
theorem abs_sub_3_778583_mul_lt_two_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    |(n : ℝ) - 3.778583 * (2 * ℓ + m : ℕ)| < 2 := by
  have hn_ge := one_le_of_eq_palindromicRepdigitConcat hℓ hm hd₁_ge hsol
  have hN74 := (ell_add_m_le_38_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol).2.2
  have hlo : 10 ^ (2 * ℓ + m - 1) ≤ tribonacci n := by
    rw [hsol]
    exact ten_pow_le_palindromicRepdigitConcat hd₁_ge hℓ hm
  have hhi : tribonacci n < 10 ^ (2 * ℓ + m) := by
    rw [hsol]
    exact palindromicRepdigitConcat_lt_ten_pow hd₁_le hd₂_le hℓ hm
  exact abs_sub_3_778583_mul_lt_two_of_le_6000 hn_ge (by omega) (by omega) hlo hhi

/-- Every solution to `tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m` with $\ell, m \ge 1$,
$1 \le d_1 \le 9$, and $d_2 \le 9$ satisfies $n < 295$. -/
theorem index_lt_295_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    n < 295 := by
  have hn_lin := index_lt_7_5572_mul_add_5_5_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hℓm38 := (ell_add_m_le_38_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol).1
  have hℓmR : (ℓ : ℝ) + (m : ℝ) ≤ 38 := by exact_mod_cast hℓm38
  have hnR : (n : ℝ) < (295 : ℝ) := by linarith
  exact_mod_cast hnR

/-! ### 3. Fast Linear-Time Tribonacci Evaluator and Exhaustive Search (`n < 295`) -/

/-- Tail-recursive accumulator step for `tribonacciFast`, advancing `(a, b, c)` to
`(b, c, c + b + a)` `n` times while forcing the next accumulator value at each iteration. -/
@[expose] def tribonacciFastLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, _, _ => a
  | n + 1, a, b, c =>
    match c + b + a with
    | 0 => tribonacciFastLoop n b c 0
    | m + 1 => tribonacciFastLoop n b c (m + 1)

/-- Tail-recursive linear-time evaluator computing the $n$-th Tribonacci number $T_n$. -/
@[expose] def tribonacciFast (n : ℕ) : ℕ :=
  tribonacciFastLoop n 0 1 1

/-- Definitional unfolding of `tribonacciFast`. -/
theorem tribonacciFast_def (n : ℕ) :
    tribonacciFast n = tribonacciFastLoop n 0 1 1 :=
  rfl

private lemma tribonacciFastLoop_succ (n a b c : ℕ) :
    tribonacciFastLoop (n + 1) a b c = tribonacciFastLoop n b c (c + b + a) := by
  simp only [tribonacciFastLoop]
  rcases c + b + a with _ | m <;> rfl

private lemma tribonacciFastLoop_eq_tribonacci :
    ∀ n k : ℕ,
      tribonacciFastLoop n (tribonacci k) (tribonacci (k + 1)) (tribonacci (k + 2)) =
        tribonacci (k + n)
  | 0, k => by simp [tribonacciFastLoop]
  | n + 1, k => by
    rw [tribonacciFastLoop_succ, ← tribonacci_add_three k]
    have h := tribonacciFastLoop_eq_tribonacci n (k + 1)
    rwa [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega,
      show k + 1 + n = k + (n + 1) by omega] at h

/-- Exact agreement between the linear-time evaluator `tribonacciFast` and `tribonacci` for all
$n \in \mathbb{N}$. -/
theorem tribonacciFast_eq_tribonacci (n : ℕ) :
    tribonacciFast n = tribonacci n := by
  have h := tribonacciFastLoop_eq_tribonacci n 0
  simpa [tribonacciFast_def, tribonacci_zero, tribonacci_one, tribonacci_two] using h

private def tribonacciVal150 : ℕ := 1675137847457464624579806022955356304277
private def tribonacciVal151 : ℕ := 3081058855986474528462647721608166932600
private def tribonacciVal152 : ℕ := 5666950745851218113403197059813412778324

private lemma tribonacciFast_150_151_152 :
    tribonacciFast 150 = tribonacciVal150 ∧
      tribonacciFast 151 = tribonacciVal151 ∧
      tribonacciFast 152 = tribonacciVal152 := by
  decide

private lemma tribonacciFast_add_150 (k : ℕ) :
    tribonacciFast (k + 150) =
      tribonacciFastLoop k tribonacciVal150 tribonacciVal151 tribonacciVal152 := by
  obtain ⟨h150, h151, h152⟩ := tribonacciFast_150_151_152
  rw [tribonacciFast_eq_tribonacci] at h150 h151 h152 ⊢
  rw [← h150, ← h151, ← h152, Nat.add_comm k 150]
  exact (tribonacciFastLoop_eq_tribonacci k 150).symm

private def digitsSmall : ℕ → ℕ → Option (List ℕ)
  | 0, X => if X == 0 then some [] else none
  | k + 1, X =>
    if X == 0 then some []
    else
      match digitsSmall k (X / 10) with
      | some ds => some ((X % 10) :: ds)
      | none => none

private lemma digits_eq_of_digitsSmall_eq_some :
    ∀ {k X : ℕ} {ds : List ℕ}, digitsSmall k X = some ds → Nat.digits 10 X = ds
  | 0, X, ds, h => by
    simp only [digitsSmall] at h
    cases hX : X == 0 <;> rw [hX] at h
    · simp at h
    · simp only [↓reduceIte, Option.some.injEq] at h
      obtain rfl : X = 0 := beq_iff_eq.mp hX
      rw [← h, Nat.digits_zero]
  | k + 1, X, ds, h => by
    simp only [digitsSmall] at h
    cases hX : X == 0 <;> rw [hX] at h
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hX_ne : X ≠ 0 := beq_eq_false_iff_ne.mp hX
      cases hrec : digitsSmall k (X / 10) with
      | none =>
        rw [hrec] at h
        simp at h
      | some ds' =>
        rw [hrec, Option.some.injEq] at h
        rw [← h, Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero hX_ne),
          digits_eq_of_digitsSmall_eq_some hrec]
    · simp only [↓reduceIte, Option.some.injEq] at h
      obtain rfl : X = 0 := beq_iff_eq.mp hX
      rw [← h, Nat.digits_zero]

private def digitsFuel : ℕ → ℕ → Option (List ℕ)
  | 0, X => digitsSmall 6 X
  | k + 1, X =>
    if (X / 1000000) == 0 then digitsSmall 6 X
    else
      match digitsFuel k (X / 1000000) with
      | some ds =>
        some ((X % 10) :: ((X / 10) % 10) :: ((X / 100) % 10) ::
          ((X / 1000) % 10) :: ((X / 10000) % 10) :: ((X / 100000) % 10) :: ds)
      | none => none

private lemma digits_six_step {X : ℕ} (hX : 1000000 ≤ X) :
    Nat.digits 10 X =
      (X % 10) :: ((X / 10) % 10) :: ((X / 100) % 10) ::
        ((X / 1000) % 10) :: ((X / 10000) % 10) :: ((X / 100000) % 10) ::
        Nat.digits 10 (X / 1000000) := by
  have d0 := Nat.digits_of_two_le_of_pos (b := 10) (n := X) (by decide) (by omega)
  have d1 := Nat.digits_of_two_le_of_pos (b := 10) (n := X / 10) (by decide) (by omega)
  have d2 := Nat.digits_of_two_le_of_pos (b := 10) (n := X / 100) (by decide) (by omega)
  have d3 := Nat.digits_of_two_le_of_pos (b := 10) (n := X / 1000) (by decide) (by omega)
  have d4 := Nat.digits_of_two_le_of_pos (b := 10) (n := X / 10000) (by decide) (by omega)
  have d5 := Nat.digits_of_two_le_of_pos (b := 10) (n := X / 100000) (by decide) (by omega)
  rw [show (X / 10) / 10 = X / 100 by omega] at d1
  rw [show (X / 100) / 10 = X / 1000 by omega] at d2
  rw [show (X / 1000) / 10 = X / 10000 by omega] at d3
  rw [show (X / 10000) / 10 = X / 100000 by omega] at d4
  rw [show (X / 100000) / 10 = X / 1000000 by omega] at d5
  rw [d0, d1, d2, d3, d4, d5]

private lemma digits_eq_of_digitsFuel_eq_some :
    ∀ {k X : ℕ} {ds : List ℕ}, digitsFuel k X = some ds → Nat.digits 10 X = ds
  | 0, X, ds, h => digits_eq_of_digitsSmall_eq_some h
  | k + 1, X, ds, h => by
    simp only [digitsFuel] at h
    cases hsmall : (X / 1000000) == 0 <;> rw [hsmall] at h
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hge : 1000000 ≤ X := by
        have hne : X / 1000000 ≠ 0 := beq_eq_false_iff_ne.mp hsmall
        omega
      cases hrec : digitsFuel k (X / 1000000) with
      | none =>
        rw [hrec] at h
        simp at h
      | some ds' =>
        rw [hrec, Option.some.injEq] at h
        rw [← h, digits_six_step hge, digits_eq_of_digitsFuel_eq_some hrec]
    · simp only [↓reduceIte] at h
      exact digits_eq_of_digitsSmall_eq_some h

private def checkNotPalindromicFuel (k X : ℕ) : Bool :=
  match digitsFuel k X with
  | some ds => !isPalindromicRepdigitConcatList ds
  | none => false

private lemma isPalindromicRepdigitConcatBool_eq_false_of_checkFuel {k X : ℕ}
    (h : checkNotPalindromicFuel k X = true) :
    isPalindromicRepdigitConcatBool X = false := by
  simp only [checkNotPalindromicFuel] at h
  cases hfuel : digitsFuel k X with
  | none =>
    rw [hfuel] at h
    simp at h
  | some ds =>
    rw [hfuel, Bool.not_eq_true'] at h
    rw [isPalindromicRepdigitConcatBool_def, digits_eq_of_digitsFuel_eq_some hfuel, h]

private lemma check_tribonacci_range_0_150 :
    ∀ i : Fin 150, checkNotPalindromicFuel 15 (tribonacciFast i.1) = true := by
  decide

private lemma check_tribonacci_range_150_225 :
    ∀ i : Fin 75,
      checkNotPalindromicFuel 15
        (tribonacciFastLoop i.1 tribonacciVal150 tribonacciVal151 tribonacciVal152) = true := by
  decide

private lemma check_tribonacci_range_225_295 :
    ∀ i : Fin 70,
      checkNotPalindromicFuel 15
        (tribonacciFastLoop (i.1 + 75)
          tribonacciVal150 tribonacciVal151 tribonacciVal152) = true := by
  decide

private lemma check_tribonacci_range_150_295 :
    ∀ i : Fin 145,
      checkNotPalindromicFuel 15
        (tribonacciFastLoop i.1 tribonacciVal150 tribonacciVal151 tribonacciVal152) = true := by
  intro i
  rcases lt_or_ge i.1 75 with hi | hi
  · exact check_tribonacci_range_150_225 ⟨i.1, hi⟩
  · have hcert := check_tribonacci_range_225_295 ⟨i.1 - 75, by omega⟩
    dsimp only at hcert
    rwa [Nat.sub_add_cancel hi] at hcert

/-- Exhaustive verification over the reduced index range: for every $n < 295$, the Tribonacci
number $T_n$ is not a palindromic concatenation of two distinct decimal repdigits. -/
theorem not_isPalindromicRepdigitConcat_tribonacci_of_lt_295 {n : ℕ} (hn : n < 295) :
    ¬ IsPalindromicRepdigitConcat (tribonacci n) := by
  rw [← tribonacciFast_eq_tribonacci, ← isPalindromicRepdigitConcatBool_eq_false_iff]
  rcases lt_or_ge n 150 with hn150 | hn150
  · exact isPalindromicRepdigitConcatBool_eq_false_of_checkFuel
      (check_tribonacci_range_0_150 ⟨n, hn150⟩)
  · have hsub : n - 150 < 145 := by omega
    have hcert := check_tribonacci_range_150_295 ⟨n - 150, hsub⟩
    dsimp only at hcert
    rw [← tribonacciFast_add_150 (n - 150), Nat.sub_add_cancel hn150] at hcert
    exact isPalindromicRepdigitConcatBool_eq_false_of_checkFuel hcert

/-! ### 4. Main Classification Theorem and Non-Vacuity Witness -/

/-- No Tribonacci number $T_n$ ($n \in \mathbb{N}$) is a palindromic concatenation of two distinct
decimal repdigits. -/
theorem not_isPalindromicRepdigitConcat_tribonacci (n : ℕ) :
    ¬ IsPalindromicRepdigitConcat (tribonacci n) := by
  intro h
  obtain ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, _, hℓ, hm, hsol⟩ :=
    isPalindromicRepdigitConcat_iff_exists_eq.mp h
  exact not_isPalindromicRepdigitConcat_tribonacci_of_lt_295
    (index_lt_295_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol) h

/-- There does not exist an index $n \ge 1$ whose Tribonacci number $T_n$ is a palindromic
concatenation of two distinct decimal repdigits. -/
theorem not_exists_tribonacci_isPalindromicRepdigitConcat :
    ¬ ∃ n ≥ 1, IsPalindromicRepdigitConcat (tribonacci n) := by
  rintro ⟨n, _, h⟩
  exact not_isPalindromicRepdigitConcat_tribonacci n h

/-- Algebraic Diophantine form of the main theorem: for all $n \in \mathbb{N}$, block lengths
$\ell, m \ge 1$, and distinct decimal digits $1 \le d_1 \le 9$, $0 \le d_2 \le 9$ ($d_1 \ne d_2$),
$T_n \ne d_1 R_\ell (10^{\ell + m} + 1) + d_2 R_m 10^\ell$. -/
theorem tribonacci_ne_palindromicRepdigitConcat {n d₁ d₂ ℓ m : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hd_ne : d₁ ≠ d₂) :
    tribonacci n ≠ palindromicRepdigitConcat d₁ d₂ ℓ m := by
  intro hsol
  exact not_isPalindromicRepdigitConcat_tribonacci n
    (isPalindromicRepdigitConcat_iff_exists_eq.mpr
      ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, hd_ne, hℓ, hm, hsol⟩)

/-- Three-digit non-vacuity sanity witness in the search range: $T_{10} = 149$, the neighboring
Padovan value $151$ satisfies `IsPalindromicRepdigitConcat`, and $T_{10}$ does not. -/
theorem search_range_nonvacuity_witness :
    tribonacci 10 = 149 ∧
      IsPalindromicRepdigitConcat 151 ∧
      ¬ IsPalindromicRepdigitConcat (tribonacci 10) := by
  refine ⟨?_, isPalindromicRepdigitConcat_151, not_isPalindromicRepdigitConcat_tribonacci 10⟩
  rw [← tribonacciFast_eq_tribonacci]
  decide

end Papers.arxiv_2610_15770
