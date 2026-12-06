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

public import Papers.arxiv_2610_15770.Preliminaries
public import Papers.arxiv_2610_15770.RepdigitPalindrome

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_15770.ReductionTools

/-!
# Linear Forms in Logarithms and Absolute Upper Bounds on `(n, ℓ, m)`

This module formalizes the Diophantine size relations, the two linear forms in logarithms
$\Lambda_1$ and $\Gamma_2$, their algebraic conjugate non-vanishing proofs, their Matveev lower
bounds, and the resulting absolute upper bounds on $(n, \ell, m)$ from Section 3.1 of Khady Faye
and Bernadette Faye, *Tribonacci numbers that are palindromic concatenations of two distinct
repdigits* (`arXiv:2610.15770v1`), under standard Lean axioms (plus the imported
`PaperLib.Real.matveev_linearForm_log` pillar for Matveev's linear-forms-in-logarithms theorem).

Because the main result of the paper establishes that no Tribonacci number is a palindromic
concatenation of two distinct repdigits, every analytic and Diophantine-approximation engine in
this module is first proved unconditionally (without assuming the solution equation
`tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m`) and accompanied by concrete inhabited
benchmarks before specializing to putative solutions:

1. **Logarithms of $\alpha$ and $g(\alpha)$, and the digit-length index relation**:
   - Sharp rational enclosures $0.609377 < \log \alpha < 0.609378$,
     $1.0899 < -\log g(\alpha) < 1.0900$, and
     $3.778583 < \frac{\log 10}{\log \alpha} < 3.778584$.
   - Unconditional index-vs-digits inequality $|n - \frac{\log 10}{\log \alpha} N| < 2$ for all
     $n \ge 1$ and $N \ge 3$ with $10^{N-1} \le T_n < 10^N$, the bounded-range truncated form
     $|n - 3.778583\, N| < 2$ for $3 \le N \le 6000$ (inhabited at $(n, N) = (11, 3)$, $T_{11} =
     274$), a large-$N$ counterexample to the unrounded constant $3.778583$ at $N = 10^7$, and
     solution consequences $2\ell + m < n$, $\ell + m < n$, $4 \le n$, and
     $n < 7.5572\,(\ell + m) + 5.5$.
2. **First linear form $\Lambda_1$ and logarithmic bound on $\ell$**:
   - Definition of $\Lambda_1 = \frac{9 g(\alpha)}{d_1} \alpha^n 10^{-N} - 1$, its exact expansion
     and upper bound $|\Lambda_1| < 12 \cdot 10^{-\ell}$ on solutions, unconditional non-vanishing
     $\Lambda_1 \ne 0$ for $N \ge 3$ and $d_1 \ge 1$ via `tribonacciConjHom`, unconditional Matveev
     lower bound $\log |\Lambda_1| \ge -1.94 \times 10^{14} (1 + \log n)$ for $3 \le N \le n$ and
     $1 \le d_1 \le 9$, and the bound $\ell < F(n)$.
3. **Second linear form $\Gamma_2$ and absolute bounds on $(n, \ell, m)$**:
   - Definition of $\Gamma_2 = \frac{9 g(\alpha)}{M(\ell)} \alpha^n 10^{-(\ell+m)} - 1$, its exact
     expansion and upper bound $|\Gamma_2| < 22 \cdot 10^{-(\ell+m)}$ on solutions, unconditional
     non-vanishing $\Gamma_2 \ne 0$ for $\ell, m, d_1 \ge 1$, unconditional Matveev lower bound in
     terms of $H(n)$, the bound $\ell + m < G(n)$, the elementary analytic bootstrap showing that
     $n < 7.5572\, G(n) + 5.5$ forces $n < 1.3 \times 10^{32}$, and the resulting absolute bounds
     $n < 1.3 \times 10^{32}$, $\ell < 6.4 \times 10^{15}$, and $\ell + m < 1.7 \times 10^{31}$.

## Main declarations

- `Papers.arxiv_2610_15770.log_tribonacciAlpha_bounds`,
  `Papers.arxiv_2610_15770.neg_log_tribonacciGAlpha_bounds`,
  `Papers.arxiv_2610_15770.three_point_778583_lt_log_ten_div_log_alpha`,
  `Papers.arxiv_2610_15770.not_log_ten_div_log_alpha_lt_3_778583`,
  `Papers.arxiv_2610_15770.log_ten_div_log_alpha_lt_3_778584`.
- `Papers.arxiv_2610_15770.abs_sub_log_ten_div_log_alpha_mul_lt_two`,
  `Papers.arxiv_2610_15770.abs_sub_3_778583_mul_lt_two_of_le_6000`,
  `Papers.arxiv_2610_15770.exists_ten_pow_bounds_and_not_abs_sub_3_778583_lt_two`,
  `Papers.arxiv_2610_15770.abs_sub_log_ten_div_log_alpha_lt_two_of_solution`,
  `Papers.arxiv_2610_15770.digitLen_lt_index_of_solution`,
  `Papers.arxiv_2610_15770.index_lt_7_5572_mul_add_5_5_of_solution`.
- `Papers.arxiv_2610_15770.tribonacciLambda1`,
  `Papers.arxiv_2610_15770.tribonacciLambda1_eq_expansion`,
  `Papers.arxiv_2610_15770.abs_tribonacciLambda1_lt_of_solution`,
  `Papers.arxiv_2610_15770.tribonacciLambda1_ne_zero`,
  `Papers.arxiv_2610_15770.log_abs_tribonacciLambda1_ge`,
  `Papers.arxiv_2610_15770.tribonacciBoundF`,
  `Papers.arxiv_2610_15770.ell_lt_tribonacciBoundF_of_solution`.
- `Papers.arxiv_2610_15770.tribonacciGamma2`,
  `Papers.arxiv_2610_15770.tribonacciGamma2_eq_expansion`,
  `Papers.arxiv_2610_15770.abs_tribonacciGamma2_lt_of_solution`,
  `Papers.arxiv_2610_15770.tribonacciGamma2_ne_zero`,
  `Papers.arxiv_2610_15770.tribonacciBoundH`,
  `Papers.arxiv_2610_15770.tribonacciBoundG`,
  `Papers.arxiv_2610_15770.log_abs_tribonacciGamma2_ge`,
  `Papers.arxiv_2610_15770.ell_add_m_lt_tribonacciBoundG_of_solution`,
  `Papers.arxiv_2610_15770.lt_1_3e32_of_lt_boundG`,
  `Papers.arxiv_2610_15770.final_absolute_bounds_of_solution`.

## Source correspondence

- `tribonacci_palindrome_concatenation_v4.tex`, Section 3.1
  (lines 367–619):
  - Eqs. (8) and (9) (lines 371–377).
  - Lemma 3.1 (lines 381–401).
  - First linear form Eqs. (10)–(14) and Lemma 3.2 (lines 405–473).
  - Lemma 3.3 (Eq. (15), lines 494–511; multiplier `tribonacciM` imported from
    `RepdigitPalindrome.lean`).
  - Second linear form Eqs. (16)–(19) and Lemma 3.4 (lines 513–618).

## Formalization notes

- In Lemma 3.1 (line 387 of `arXiv:2610.15770v1`), the 6-decimal truncation of
  $\frac{\log 10}{\log \alpha} = 3.778583422789\ldots$ is written with a strict upper inequality
  $\frac{\log 10}{\log \alpha} < 3.778583$ (and in line 398, $-\log g(\alpha) = 1.08996542\ldots$
  is written $< 1.0899$). In fact $3.778583 < \frac{\log 10}{\log \alpha} < 3.778584$
  (`three_point_778583_lt_log_ten_div_log_alpha`, `not_log_ten_div_log_alpha_lt_3_778583`,
  `log_ten_div_log_alpha_lt_3_778584`) and $1.0899 < -\log g(\alpha) < 1.0900$
  (`neg_log_tribonacciGAlpha_bounds`). With the exact ratio $\frac{\log 10}{\log \alpha}$, the
  inequality $|n - \frac{\log 10}{\log \alpha} N| < 2$ holds unconditionally for all $n \ge 1$ and
  $N \ge 3$ with $10^{N-1} \le T_n < 10^N$ (`abs_sub_log_ten_div_log_alpha_mul_lt_two`), whereas
  with the truncated constant $3.778583$ it holds for $3 \le N \le 6000$
  (`abs_sub_3_778583_mul_lt_two_of_le_6000`) and fails at large $N$ such as $N = 10^7$
  (`exists_ten_pow_bounds_and_not_abs_sub_3_778583_lt_two`). All downstream consequences used in
  the paper ($2\ell + m < n$ and $n < 7.5572\,(\ell + m) + 5.5$, since $2 \times 3.778584 =
  7.557168 < 7.5572$) hold unconditionally.
-/

public section

namespace Papers.arxiv_2610_15770

/-! ### 1. Sharp Enclosures for `log α`, `-log g(α)`, and `log 10 / log α` -/

private lemma tribonacciAlpha_bounds_9digit :
    (1.839286755 : ℝ) < tribonacciAlpha ∧ tribonacciAlpha < 1.839286756 :=
  ⟨tribonacciAlpha_gt_of_eval_neg (by norm_num) (by norm_num),
    tribonacciAlpha_lt_of_eval_pos (by norm_num)⟩

private lemma tribonacciGAlpha_bounds_6digit :
    (0.336228 : ℝ) < tribonacciGAlpha ∧ tribonacciGAlpha < 0.336229 := by
  obtain ⟨hl, hu⟩ := tribonacciAlpha_bounds_9digit
  rw [tribonacciGAlpha_eq_basis]
  constructor <;> nlinarith

private lemma bounds_of_scaled78 {x lo hi : ℝ} {L78 Mlo Mhi k : ℕ}
    (h78 : (L78 : ℝ) / (10 : ℝ) ^ 78 < x ∧ x < ((L78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78)
    (hd1 : Mlo * 10 ^ k < L78) (hd2 : L78 + 1 < Mhi * 10 ^ k)
    (hlo : lo * (10 : ℝ) ^ 78 = (Mlo : ℝ) * (10 : ℝ) ^ k)
    (hhi : hi * (10 : ℝ) ^ 78 = (Mhi : ℝ) * (10 : ℝ) ^ k) :
    lo < x ∧ x < hi := by
  obtain ⟨hl, hu⟩ := h78
  have hd1R : ((Mlo * 10 ^ k : ℕ) : ℝ) < (L78 : ℝ) := by exact_mod_cast hd1
  have hd2R : ((L78 + 1 : ℕ) : ℝ) < ((Mhi * 10 ^ k : ℕ) : ℝ) := by exact_mod_cast hd2
  constructor
  · refine (?_ : lo < (L78 : ℝ) / (10 : ℝ) ^ 78).trans hl
    rw [lt_div_iff₀ (by positivity)]
    push_cast at hd1R
    linarith
  · refine hu.trans ?_
    rw [div_lt_iff₀ (by positivity)]
    push_cast at hd2R ⊢
    linarith

private lemma log_three_bounds_10digit :
    (1.0986122886 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.0986122887 :=
  bounds_of_scaled78 (Mlo := 10986122886) (Mhi := 10986122887) (k := 68)
    log_three_scaled78_bounds (by decide) (by decide) (by norm_num) (by norm_num)

private lemma log_five_bounds_10digit :
    (1.6094379124 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.6094379125 :=
  bounds_of_scaled78 (Mlo := 16094379124) (Mhi := 16094379125) (k := 68)
    log_five_scaled78_bounds (by decide) (by decide) (by norm_num) (by norm_num)

private lemma log_ten_bounds_9digit :
    (2.302585092 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.302585094 :=
  bounds_of_scaled78 (Mlo := 2302585092) (Mhi := 2302585094) (k := 69)
    log_ten_scaled78_bounds (by decide) (by decide) (by norm_num) (by norm_num)

/-- Nine-decimal enclosure $0.609377863 < \log \alpha < 0.609377865$ obtained from
$\alpha = \frac{9}{5} \cdot \frac{1 + u}{1 - u}$ and the scaled `atanh` enclosure engine. -/
theorem log_tribonacciAlpha_bounds_tight :
    (0.609377863 : ℝ) < Real.log tribonacciAlpha ∧
      Real.log tribonacciAlpha < 0.609377865 := by
  obtain ⟨hα_lo, hα_hi⟩ := tribonacciAlpha_bounds_9digit
  set y : ℝ := (5 / 9 : ℝ) * tribonacciAlpha
  have hy_pos : 0 < y := by positivity [tribonacciAlpha_pos]
  have hy_lo : ((107951798 : ℕ) : ℝ) / ((10000000000 : ℕ) : ℝ) ≤ (y - 1) / (y + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    dsimp [y]
    linarith
  have hy_hi : (y - 1) / (y + 1) ≤ ((107951802 : ℕ) : ℝ) / ((10000000000 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    dsimp [y]
    linarith
  obtain ⟨hat_lo, hat_hi⟩ := atanh_enclosure_of_abs_sub_le (by decide : 107951802 < 10000000000)
    hy_pos hy_lo hy_hi 4 (10 ^ 12)
  have hd_lo : 21591198342 ≤ atanhLbScaled 107951798 10000000000 4 (10 ^ 12) := by decide
  have hd_hi : atanhUbScaled 107951802 10000000000 4 (10 ^ 12) ≤ 21591199152 := by decide
  have hd_loR : (21591198342 : ℝ) ≤
      (atanhLbScaled 107951798 10000000000 4 (10 ^ 12) : ℝ) := by exact_mod_cast hd_lo
  have hd_hiR : (atanhUbScaled 107951802 10000000000 4 (10 ^ 12) : ℝ) ≤
      21591199152 := by exact_mod_cast hd_hi
  have hS : ((10 ^ 12 : ℕ) : ℝ) = (10 : ℝ) ^ 12 := by norm_num
  rw [hS] at hat_lo hat_hi
  have hdecomp : Real.log tribonacciAlpha = 2 * Real.log 3 - Real.log 5 + Real.log y := by
    have hα_eq : tribonacciAlpha = (3 : ℝ) ^ 2 / 5 * y := by
      dsimp [y]
      ring
    rw [hα_eq, Real.log_mul (by positivity) hy_pos.ne', Real.log_div (by positivity) (by norm_num),
      Real.log_pow]
    norm_num
  obtain ⟨h3_lo, h3_hi⟩ := log_three_bounds_10digit
  obtain ⟨h5_lo, h5_hi⟩ := log_five_bounds_10digit
  rw [hdecomp]
  constructor <;> linarith

/-- Six-decimal enclosure $0.609377 < \log \alpha < 0.609378$ for the Tribonacci dominant root. -/
theorem log_tribonacciAlpha_bounds :
    (0.609377 : ℝ) < Real.log tribonacciAlpha ∧ Real.log tribonacciAlpha < 0.609378 := by
  obtain ⟨hl, hu⟩ := log_tribonacciAlpha_bounds_tight
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity $0 < \log \alpha$. -/
theorem log_tribonacciAlpha_pos : 0 < Real.log tribonacciAlpha :=
  Real.log_pos one_lt_tribonacciAlpha

/-- Five-decimal enclosure $1.08996 < -\log g(\alpha) < 1.08997$ obtained from
$3 g(\alpha) = \frac{1 + v}{1 - v}$ and `atanh_enclosure_of_abs_sub_le`. -/
theorem neg_log_tribonacciGAlpha_bounds_tight :
    (1.08996 : ℝ) < -Real.log tribonacciGAlpha ∧ -Real.log tribonacciGAlpha < 1.08997 := by
  obtain ⟨hg_lo, hg_hi⟩ := tribonacciGAlpha_bounds_6digit
  set y : ℝ := 3 * tribonacciGAlpha
  have hy_pos : 0 < y := by positivity [tribonacciGAlpha_pos]
  have hy_lo : ((43232 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) ≤ (y - 1) / (y + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    dsimp [y]
    linarith
  have hy_hi : (y - 1) / (y + 1) ≤ ((43248 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    dsimp [y]
    linarith
  obtain ⟨hat_lo, hat_hi⟩ := atanh_enclosure_of_abs_sub_le (by decide : 43248 < 10000000)
    hy_pos hy_lo hy_hi 3 (10 ^ 8)
  have hd_lo : 864644 ≤ atanhLbScaled 43232 10000000 3 (10 ^ 8) := by decide
  have hd_hi : atanhUbScaled 43248 10000000 3 (10 ^ 8) ≤ 864972 := by decide
  have hd_loR : (864644 : ℝ) ≤ (atanhLbScaled 43232 10000000 3 (10 ^ 8) : ℝ) := by
    exact_mod_cast hd_lo
  have hd_hiR : (atanhUbScaled 43248 10000000 3 (10 ^ 8) : ℝ) ≤ 864972 := by
    exact_mod_cast hd_hi
  have hS : ((10 ^ 8 : ℕ) : ℝ) = (10 : ℝ) ^ 8 := by norm_num
  rw [hS] at hat_lo hat_hi
  have hdecomp : -Real.log tribonacciGAlpha = Real.log 3 - Real.log y := by
    have hy_log : Real.log y = Real.log 3 + Real.log tribonacciGAlpha := by
      dsimp [y]
      exact Real.log_mul (by norm_num) tribonacciGAlpha_pos.ne'
    linarith
  rw [hdecomp]
  constructor <;> linarith [log_three_gt, log_three_lt]

/-- Four-decimal enclosure $1.0899 < -\log g(\alpha) < 1.0900$. -/
theorem neg_log_tribonacciGAlpha_bounds :
    (1.0899 : ℝ) < -Real.log tribonacciGAlpha ∧ -Real.log tribonacciGAlpha < 1.0900 := by
  obtain ⟨hl, hu⟩ := neg_log_tribonacciGAlpha_bounds_tight
  exact ⟨by linarith, by linarith⟩

/-- Strict lower bound $3.778583 < \frac{\log 10}{\log \alpha}$ showing that the six-decimal value
$3.778583$ truncates $\frac{\log 10}{\log \alpha} = 3.77858342\ldots$ from below. -/
theorem three_point_778583_lt_log_ten_div_log_alpha :
    (3.778583 : ℝ) < Real.log 10 / Real.log tribonacciAlpha := by
  rw [lt_div_iff₀ log_tribonacciAlpha_pos]
  linarith [log_ten_bounds_9digit.1, log_tribonacciAlpha_bounds_tight.2]

/-- Refutation of the reversed truncation inequality $\frac{\log 10}{\log \alpha} < 3.778583$. -/
theorem not_log_ten_div_log_alpha_lt_3_778583 :
    ¬ Real.log 10 / Real.log tribonacciAlpha < 3.778583 :=
  not_lt.mpr three_point_778583_lt_log_ten_div_log_alpha.le

/-- Strict upper bound $\frac{\log 10}{\log \alpha} < 3.778584$. -/
theorem log_ten_div_log_alpha_lt_3_778584 :
    Real.log 10 / Real.log tribonacciAlpha < 3.778584 := by
  rw [div_lt_iff₀ log_tribonacciAlpha_pos]
  linarith [log_ten_bounds_9digit.2, log_tribonacciAlpha_bounds_tight.1]

/-! ### 2. Unconditional Digit-Length Index Relation and Solution Specializations -/

private lemma abs_sub_log_ten_div_log_alpha_mul_lt_tight {n N : ℕ}
    (hn : 1 ≤ n) (hN : 3 ≤ N) (hlo : 10 ^ (N - 1) ≤ tribonacci n)
    (hhi : tribonacci n < 10 ^ N) :
    |(n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * (N : ℝ)| < 1.997 := by
  have hloR : (10 : ℝ) ^ (N - 1) ≤ (tribonacci n : ℝ) := by exact_mod_cast hlo
  have hhiR : (tribonacci n : ℝ) < (10 : ℝ) ^ N := by exact_mod_cast hhi
  have hbinet := tribonacci_binet n
  have herr := abs_lt.mp (abs_tribonacciError_lt hn)
  have hpow_lo : (100 : ℝ) ≤ (10 : ℝ) ^ (N - 1) := by
    have hN1 : 2 ≤ N - 1 := by omega
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 10) hN1
  have hpow_hi : (1000 : ℝ) ≤ (10 : ℝ) ^ N := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 10) hN
  have hga_lo : 0.996 * (10 : ℝ) ^ (N - 1) < tribonacciGAlpha * tribonacciAlpha ^ n := by
    linarith
  have hga_hi : tribonacciGAlpha * tribonacciAlpha ^ n < 1.0004 * (10 : ℝ) ^ N := by
    linarith
  have hprod_pos : 0 < tribonacciGAlpha * tribonacciAlpha ^ n :=
    mul_pos tribonacciGAlpha_pos (pow_pos tribonacciAlpha_pos n)
  have hlog_prod : Real.log (tribonacciGAlpha * tribonacciAlpha ^ n) =
      Real.log tribonacciGAlpha + (n : ℝ) * Real.log tribonacciAlpha := by
    rw [Real.log_mul tribonacciGAlpha_pos.ne' (pow_pos tribonacciAlpha_pos n).ne', Real.log_pow]
  have hlog_996 : -0.00402 < Real.log 0.996 := by
    have h1 : (1.00402 : ℝ)⁻¹ < 0.996 := by norm_num
    have h2 : Real.log ((1.00402 : ℝ)⁻¹) < Real.log 0.996 :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_inv] at h2
    have h3 : Real.log 1.00402 ≤ 1.00402 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hlog_10004 : Real.log 1.0004 ≤ 0.0004 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.0004)]
  have hlog_lo := Real.log_lt_log (by positivity) hga_lo
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlog_prod,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hlog_lo
  have hlog_hi := Real.log_lt_log hprod_pos hga_hi
  rw [hlog_prod, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_hi
  obtain ⟨hg_lo, hg_hi⟩ := neg_log_tribonacciGAlpha_bounds_tight
  obtain ⟨hα_lo, _⟩ := log_tribonacciAlpha_bounds_tight
  have h10_hi := log_ten_bounds_9digit.2
  have hdiff_lo : -1.2167 < (n : ℝ) * Real.log tribonacciAlpha - (N : ℝ) * Real.log 10 := by
    linarith
  have hdiff_hi : (n : ℝ) * Real.log tribonacciAlpha - (N : ℝ) * Real.log 10 < 1.0904 := by
    linarith
  have hα_pos := log_tribonacciAlpha_pos
  have hrew :
      ((n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * (N : ℝ)) *
        Real.log tribonacciAlpha =
        (n : ℝ) * Real.log tribonacciAlpha - (N : ℝ) * Real.log 10 := by
    field_simp [hα_pos.ne']
  rw [abs_lt]
  exact ⟨(mul_lt_mul_iff_left₀ hα_pos).mp (by linarith),
    (mul_lt_mul_iff_left₀ hα_pos).mp (by linarith)⟩

/-- Unconditional digit-length index bound: for any $n \ge 1$ and $N \ge 3$ such that $T_n$ has
$N$ decimal digits ($10^{N-1} \le T_n < 10^N$), we have
$|n - \frac{\log 10}{\log \alpha} N| < 2$. -/
theorem abs_sub_log_ten_div_log_alpha_mul_lt_two {n N : ℕ}
    (hn : 1 ≤ n) (hN : 3 ≤ N) (hlo : 10 ^ (N - 1) ≤ tribonacci n)
    (hhi : tribonacci n < 10 ^ N) :
    |(n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * (N : ℝ)| < 2 :=
  (abs_sub_log_ten_div_log_alpha_mul_lt_tight hn hN hlo hhi).trans (by norm_num)

/-- Truncated six-decimal index bound valid on $3 \le N \le 6000$: whenever $1 \le n$, $3 \le N \le
6000$, and $10^{N-1} \le T_n < 10^N$, we have $|n - 3.778583\, N| < 2$. -/
theorem abs_sub_3_778583_mul_lt_two_of_le_6000 {n N : ℕ}
    (hn : 1 ≤ n) (hN : 3 ≤ N) (hN_ub : N ≤ 6000)
    (hlo : 10 ^ (N - 1) ≤ tribonacci n) (hhi : tribonacci n < 10 ^ N) :
    |(n : ℝ) - 3.778583 * (N : ℝ)| < 2 := by
  have htight := abs_sub_log_ten_div_log_alpha_mul_lt_tight hn hN hlo hhi
  have hNR : (N : ℝ) ≤ 6000 := by exact_mod_cast hN_ub
  have hNN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hub8 : Real.log 10 / Real.log tribonacciAlpha < 3.77858344 := by
    rw [div_lt_iff₀ log_tribonacciAlpha_pos]
    linarith [log_ten_bounds_9digit.2, log_tribonacciAlpha_bounds_tight.1]
  have hgap :
      |((Real.log 10 / Real.log tribonacciAlpha) - 3.778583) * (N : ℝ)| < 0.003 := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr three_point_778583_lt_log_ten_div_log_alpha),
      abs_of_nonneg hNN]
    nlinarith
  have htri :
      |(n : ℝ) - 3.778583 * (N : ℝ)| ≤
        |(n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * (N : ℝ)| +
          |((Real.log 10 / Real.log tribonacciAlpha) - 3.778583) * (N : ℝ)| := by
    have heq :
        (n : ℝ) - 3.778583 * (N : ℝ) =
          ((n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * (N : ℝ)) +
            ((Real.log 10 / Real.log tribonacciAlpha) - 3.778583) * (N : ℝ) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith

private lemma tribonacci_four : tribonacci 4 = 4 := by
  rw [show 4 = 1 + 3 by rfl, tribonacci_add_three, tribonacci_three, tribonacci_two,
    tribonacci_one]

private lemma tribonacci_eleven : tribonacci 11 = 274 := by
  have h3 := tribonacci_three
  have h4 := tribonacci_four
  have h5 : tribonacci 5 = 7 := by
    rw [show 5 = 2 + 3 by rfl, tribonacci_add_three, h4, h3, tribonacci_two]
  have h6 : tribonacci 6 = 13 := by rw [show 6 = 3 + 3 by rfl, tribonacci_add_three, h5, h4, h3]
  have h7 : tribonacci 7 = 24 := by rw [show 7 = 4 + 3 by rfl, tribonacci_add_three, h6, h5, h4]
  have h8 : tribonacci 8 = 44 := by rw [show 8 = 5 + 3 by rfl, tribonacci_add_three, h7, h6, h5]
  have h9 : tribonacci 9 = 81 := by rw [show 9 = 6 + 3 by rfl, tribonacci_add_three, h8, h7, h6]
  have h10 : tribonacci 10 = 149 := by rw [show 10 = 7 + 3 by rfl, tribonacci_add_three, h9, h8, h7]
  rw [show 11 = 8 + 3 by rfl, tribonacci_add_three, h10, h9, h8]

/-- Concrete inhabited witness for `abs_sub_3_778583_mul_lt_two_of_le_6000` at $n = 11$, $N = 3$
($T_{11} = 274 \in [100, 1000)$). -/
theorem abs_sub_3_778583_mul_lt_two_eleven_three :
    10 ^ (3 - 1) ≤ tribonacci 11 ∧ tribonacci 11 < 10 ^ 3 ∧
      |(11 : ℝ) - 3.778583 * (3 : ℝ)| < 2 := by
  have hlo : 10 ^ (3 - 1) ≤ tribonacci 11 := by rw [tribonacci_eleven]; decide
  have hhi : tribonacci 11 < 10 ^ 3 := by rw [tribonacci_eleven]; decide
  exact ⟨hlo, hhi,
    abs_sub_3_778583_mul_lt_two_of_le_6000 (by decide) (by decide) (by decide) hlo hhi⟩

private lemma add_two_le_tribonacci_add_three (m : ℕ) :
    m + 2 ≤ tribonacci (m + 3) := by
  induction m with
  | zero =>
    rw [zero_add, zero_add, tribonacci_three]
  | succ k ih =>
    have hpos : 1 ≤ tribonacci (k + 1) := tribonacci_pos (by omega)
    rw [show k + 1 + 3 = (k + 1) + 3 by rfl, tribonacci_add_three,
      show k + 1 + 2 = k + 3 by omega]
    omega

/-- Every decimal digit length $N \ge 3$ is realized by at least one Tribonacci number $T_n$
($10^{N-1} \le T_n < 10^N$). -/
theorem exists_tribonacci_in_ten_pow_range {N : ℕ} (hN : 3 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ 10 ^ (N - 1) ≤ tribonacci n ∧ tribonacci n < 10 ^ N := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ 10 ^ (N - 1) ≤ tribonacci n := by
    refine ⟨10 ^ (N - 1) + 3, Nat.le_add_left 1 _, ?_⟩
    exact (Nat.le_add_right _ 2).trans (add_two_le_tribonacci_add_three (10 ^ (N - 1)))
  set n := Nat.find hex
  obtain ⟨hn1, hlo⟩ : 1 ≤ n ∧ 10 ^ (N - 1) ≤ tribonacci n := Nat.find_spec hex
  have h100 : 100 ≤ 10 ^ (N - 1) := by
    have h2 : 2 ≤ N - 1 := by omega
    exact (by decide : 100 ≤ 10 ^ 2).trans (Nat.pow_le_pow_right (by decide) h2)
  have hn5 : 5 ≤ n := by
    rcases lt_or_ge n 5 with hlt | hge
    · exfalso
      have hsmall : tribonacci n ≤ 4 := by
        rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with h | h | h | h
        · rw [h, tribonacci_one]; decide
        · rw [h, tribonacci_two]; decide
        · rw [h, tribonacci_three]; decide
        · rw [h, tribonacci_four]
      omega
    · exact hge
  have hmin1 : tribonacci (n - 1) < 10 ^ (N - 1) := by
    by_contra! hge
    exact Nat.find_min hex (m := n - 1) (by omega) ⟨by omega, hge⟩
  have hmin2 : tribonacci (n - 2) < 10 ^ (N - 1) := by
    by_contra! hge
    exact Nat.find_min hex (m := n - 2) (by omega) ⟨by omega, hge⟩
  have hmin3 : tribonacci (n - 3) < 10 ^ (N - 1) := by
    by_contra! hge
    exact Nat.find_min hex (m := n - 3) (by omega) ⟨by omega, hge⟩
  have hrec := tribonacci_rec (n := n) (by omega)
  have h10N : 10 ^ N = 10 * 10 ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  exact ⟨n, hn1, hlo, by omega⟩

/-- Counterexample showing that the unrounded six-decimal constant $3.778583$ cannot replace
$\frac{\log 10}{\log \alpha}$ uniformly for all $N \ge 3$: at $N = 10^7$, there exists $n \ge 1$
with $10^{N-1} \le T_n < 10^N$ and $|n - 3.778583\, N| \ge 2$. -/
theorem exists_ten_pow_bounds_and_not_abs_sub_3_778583_lt_two :
    ∃ n N : ℕ, 1 ≤ n ∧ 3 ≤ N ∧ 10 ^ (N - 1) ≤ tribonacci n ∧ tribonacci n < 10 ^ N ∧
      ¬ |(n : ℝ) - 3.778583 * (N : ℝ)| < 2 := by
  obtain ⟨n, hn1, hlo, hhi⟩ := exists_tribonacci_in_ten_pow_range (N := 10 ^ 7) (by decide)
  refine ⟨n, 10 ^ 7, hn1, by decide, hlo, hhi, ?_⟩
  intro hlt
  have hexact := abs_sub_log_ten_div_log_alpha_mul_lt_two hn1 (by decide) hlo hhi
  have hratio_gt : (3.77858341 : ℝ) < Real.log 10 / Real.log tribonacciAlpha := by
    rw [lt_div_iff₀ log_tribonacciAlpha_pos]
    linarith [log_ten_bounds_9digit.1, log_tribonacciAlpha_bounds_tight.2]
  have hNR : ((10 ^ 7 : ℕ) : ℝ) = 1e7 := by norm_num
  rw [hNR] at hlt hexact
  have htri :
      ((Real.log 10 / Real.log tribonacciAlpha) - 3.778583) * 1e7 ≤
        |(n : ℝ) - 3.778583 * 1e7| +
          |(n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * 1e7| := by
    have heq :
        ((Real.log 10 / Real.log tribonacciAlpha) - 3.778583) * 1e7 =
          ((n : ℝ) - 3.778583 * 1e7) -
            ((n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * 1e7) := by ring
    calc ((Real.log 10 / Real.log tribonacciAlpha) - 3.778583) * 1e7
        ≤ |((Real.log 10 / Real.log tribonacciAlpha) - 3.778583) * 1e7| := le_abs_self _
      _ = |((n : ℝ) - 3.778583 * 1e7) -
            ((n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * 1e7)| := by rw [heq]
      _ ≤ |(n : ℝ) - 3.778583 * 1e7| +
            |(n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * 1e7| := abs_sub _ _
  linarith

/-- Any index $n$ satisfying $T_n = \mathrm{palindromicRepdigitConcat}(d_1, d_2, \ell, m)$ with
$\ell, m, d_1 \ge 1$ satisfies $1 \le n$. -/
theorem one_le_of_eq_palindromicRepdigitConcat {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    1 ≤ n := by
  have h101 := one_hundred_one_le_palindromicRepdigitConcat (d₂ := d₂) hd₁_ge hℓ hm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [tribonacci_zero] at hsol
    omega
  · exact hn

/-- Solution specialization of the digit-length index bound: every solution to
`tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m` with $1 \le \ell, m$ and $1 \le d_1 \le 9$,
$d_2 \le 9$ satisfies $|n - \frac{\log 10}{\log \alpha} (2\ell + m)| < 2$. -/
theorem abs_sub_log_ten_div_log_alpha_lt_two_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    |(n : ℝ) - (Real.log 10 / Real.log tribonacciAlpha) * (2 * ℓ + m : ℕ)| < 2 := by
  have hn := one_le_of_eq_palindromicRepdigitConcat hℓ hm hd₁_ge hsol
  have hlo : 10 ^ (2 * ℓ + m - 1) ≤ tribonacci n := by
    rw [hsol]
    exact ten_pow_le_palindromicRepdigitConcat hd₁_ge hℓ hm
  have hhi : tribonacci n < 10 ^ (2 * ℓ + m) := by
    rw [hsol]
    exact palindromicRepdigitConcat_lt_ten_pow hd₁_le hd₂_le hℓ hm
  exact abs_sub_log_ten_div_log_alpha_mul_lt_two hn (by omega) hlo hhi

/-- On every solution, the total decimal digit length $N = 2\ell + m$ is strictly smaller than the
Tribonacci index $n$. -/
theorem digitLen_lt_index_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    2 * ℓ + m < n := by
  have habs := (abs_lt.mp
    (abs_sub_log_ten_div_log_alpha_lt_two_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol)).1
  have hratio := three_point_778583_lt_log_ten_div_log_alpha
  have hN3 : (3 : ℝ) ≤ ((2 * ℓ + m : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * ℓ + m by omega)
  have hltR : ((2 * ℓ + m : ℕ) : ℝ) < (n : ℝ) := by nlinarith
  exact_mod_cast hltR

/-- On every solution, $\ell + m < n$. -/
theorem ell_add_m_lt_index_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    ℓ + m < n := by
  have h := digitLen_lt_index_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  omega

/-- On every solution, $4 \le n$. -/
theorem four_le_index_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    4 ≤ n := by
  have h := digitLen_lt_index_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  omega

/-- Linear upper bound $n < 7.5572\,(\ell + m) + 5.5$ (in fact $< 7.5572\,(\ell + m) + 2$) relating
the Tribonacci index $n$ to $\ell + m$ on every solution. -/
theorem index_lt_7_5572_mul_add_5_5_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    (n : ℝ) < 7.5572 * (ℓ + m : ℝ) + 5.5 := by
  have habs := (abs_lt.mp
    (abs_sub_log_ten_div_log_alpha_lt_two_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol)).2
  have hratio := log_ten_div_log_alpha_lt_3_778584
  have hN_le : ((2 * ℓ + m : ℕ) : ℝ) ≤ 2 * (ℓ + m : ℝ) := by
    push_cast
    linarith
  have hN_nn : (0 : ℝ) ≤ ((2 * ℓ + m : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### 3. First Linear Form `Λ₁`, Matveev Lower Bound, and Bound `ℓ < F(n)` -/

/-- First multiplicative linear form $\Lambda_1(n, N, d_1) = \frac{9 g(\alpha)}{d_1} \alpha^n
10^{-N} - 1$. -/
noncomputable def tribonacciLambda1 (n N d₁ : ℕ) : ℝ :=
  (9 * tribonacciGAlpha / (d₁ : ℝ)) * tribonacciAlpha ^ n * (10 : ℝ) ^ (-(N : ℤ)) - 1

/-- Definitional unfolding of `tribonacciLambda1`. -/
theorem tribonacciLambda1_def (n N d₁ : ℕ) :
    tribonacciLambda1 n N d₁ =
      (9 * tribonacciGAlpha / (d₁ : ℝ)) * tribonacciAlpha ^ n * (10 : ℝ) ^ (-(N : ℤ)) - 1 := by
  rfl

/-- Exact algebraic expansion of $\Lambda_1(n, 2\ell + m, d_1)$ on any solution to
`tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m`. -/
theorem tribonacciLambda1_eq_expansion {n ℓ m d₁ d₂ : ℕ}
    (hd₁_ge : 1 ≤ d₁) (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    tribonacciLambda1 n (2 * ℓ + m) d₁ =
      ((d₂ : ℝ) - d₁) / d₁ * (10 : ℝ) ^ (-(ℓ : ℤ)) +
        ((d₁ : ℝ) - d₂) / d₁ * (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) -
        (9 * tribonacciError n + d₁) / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m)) := by
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁_ge
  have hmain9 :
      9 * (tribonacci n : ℝ) + d₁ =
        (d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m) + ((d₂ : ℝ) - d₁) * (10 : ℝ) ^ (ℓ + m) +
          ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ := by
    exact_mod_cast nine_mul_add_eq_of_eq_palindromicRepdigitConcat hsol
  rw [tribonacci_binet n] at hmain9
  have h9ga :
      9 * tribonacciGAlpha * tribonacciAlpha ^ n =
        (d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m) + ((d₂ : ℝ) - d₁) * (10 : ℝ) ^ (ℓ + m) +
          ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - (9 * tribonacciError n + d₁) := by
    linarith
  have hz1 : (10 : ℝ) ^ (-(2 * ℓ + m : ℕ) : ℤ) = ((10 : ℝ) ^ (2 * ℓ + m))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hz2 : (10 : ℝ) ^ (-(ℓ : ℤ)) = ((10 : ℝ) ^ ℓ)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hz3 : (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) = ((10 : ℝ) ^ (ℓ + m))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hpowN : (10 : ℝ) ^ (2 * ℓ + m) = (10 : ℝ) ^ ℓ * (10 : ℝ) ^ (ℓ + m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [tribonacciLambda1_def, hz1, hz2, hz3]
  have hmul :
      (9 * tribonacciGAlpha / (d₁ : ℝ)) * tribonacciAlpha ^ n * ((10 : ℝ) ^ (2 * ℓ + m))⁻¹ =
        (9 * tribonacciGAlpha * tribonacciAlpha ^ n) /
          ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m)) := by
    ring
  rw [hmul, h9ga, hpowN]
  have h10ℓ : (10 : ℝ) ^ ℓ ≠ 0 := by positivity
  have h10ℓm : (10 : ℝ) ^ (ℓ + m) ≠ 0 := by positivity
  field_simp [hd₁_pos.ne', h10ℓ, h10ℓm]
  ring

/-- Upper bound $|\Lambda_1(n, 2\ell + m, d_1)| < 12 \cdot 10^{-\ell}$ on every solution. -/
theorem abs_tribonacciLambda1_lt_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    |tribonacciLambda1 n (2 * ℓ + m) d₁| < 12 * (10 : ℝ) ^ (-(ℓ : ℤ)) := by
  have hn := one_le_of_eq_palindromicRepdigitConcat hℓ hm hd₁_ge hsol
  rw [tribonacciLambda1_eq_expansion hd₁_ge hsol]
  have hd₁_lo : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁_ge
  have hd₁_hi : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁_le
  have hd₂_lo : (0 : ℝ) ≤ d₂ := Nat.cast_nonneg d₂
  have hd₂_hi : (d₂ : ℝ) ≤ 9 := by exact_mod_cast hd₂_le
  have hdiff_abs : |(d₂ : ℝ) - d₁| ≤ 9 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_div : |((d₂ : ℝ) - d₁) / d₁| ≤ 9 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < d₁), div_le_iff₀ (by linarith)]
    nlinarith
  have hdiff_div' : |((d₁ : ℝ) - d₂) / d₁| ≤ 9 := by
    have heq : ((d₁ : ℝ) - d₂) / d₁ = -(((d₂ : ℝ) - d₁) / d₁) := by ring
    rw [heq, abs_neg]
    exact hdiff_div
  have hz_pos : (0 : ℝ) < (10 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
  have hz_lm_pos : (0 : ℝ) < (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) := by positivity
  have hz_m : (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) ≤ (1 / 10 : ℝ) * (10 : ℝ) ^ (-(ℓ : ℤ)) := by
    have hm_pow : (10 : ℝ) ≤ (10 : ℝ) ^ m := by
      exact_mod_cast (by decide : 10 ≤ 10 ^ 1).trans (Nat.pow_le_pow_right (by decide) hm)
    have hm_inv : (10 : ℝ) ^ (-(m : ℤ)) ≤ 1 / 10 := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by norm_num) hm_pow
    rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_right hm_inv hz_pos.le
  have herr := abs_tribonacciError_lt hn
  have h9err : |9 * tribonacciError n + d₁| < 4.6 * d₁ := by
    have herr_bounds := abs_lt.mp herr
    rw [abs_lt]
    constructor <;> linarith
  have hpow_split :
      ((10 : ℝ) ^ (2 * ℓ + m))⁻¹ ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ (-(ℓ : ℤ)) := by
    have hℓm_pow : (100 : ℝ) ≤ (10 : ℝ) ^ (ℓ + m) := by
      exact_mod_cast (by decide : 100 ≤ 10 ^ 2).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hpowN : (10 : ℝ) ^ (2 * ℓ + m) = (10 : ℝ) ^ (ℓ + m) * (10 : ℝ) ^ ℓ := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpowN, mul_inv, zpow_neg, zpow_natCast]
    gcongr
    rw [one_div]
    exact inv_anti₀ (by norm_num) hℓm_pow
  have ht1 : |((d₂ : ℝ) - d₁) / d₁ * (10 : ℝ) ^ (-(ℓ : ℤ))| ≤ 9 * (10 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [abs_mul, abs_of_pos hz_pos]
    exact mul_le_mul_of_nonneg_right hdiff_div hz_pos.le
  have ht2 :
      |((d₁ : ℝ) - d₂) / d₁ * (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ))| ≤
        0.9 * (10 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [abs_mul, abs_of_pos hz_lm_pos]
    have h1 := mul_le_mul hdiff_div' hz_m hz_lm_pos.le (by norm_num)
    linarith
  have ht3 :
      |(9 * tribonacciError n + d₁) / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m))| <
        0.046 * (10 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < d₁),
      abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ (2 * ℓ + m)), div_mul_eq_div_mul_one_div,
      one_div]
    have hq : |9 * tribonacciError n + d₁| / (d₁ : ℝ) < 4.6 :=
      (div_lt_iff₀ (by linarith)).mpr h9err
    have h1 :
        (|9 * tribonacciError n + d₁| / (d₁ : ℝ)) * ((10 : ℝ) ^ (2 * ℓ + m))⁻¹ <
          4.6 * ((1 / 100 : ℝ) * (10 : ℝ) ^ (-(ℓ : ℤ))) := by
      calc (|9 * tribonacciError n + d₁| / (d₁ : ℝ)) * ((10 : ℝ) ^ (2 * ℓ + m))⁻¹
          < 4.6 * ((10 : ℝ) ^ (2 * ℓ + m))⁻¹ :=
            mul_lt_mul_of_pos_right hq (by positivity)
        _ ≤ 4.6 * ((1 / 100 : ℝ) * (10 : ℝ) ^ (-(ℓ : ℤ))) :=
            mul_le_mul_of_nonneg_left hpow_split (by norm_num)
    linarith
  have htri :
      |((d₂ : ℝ) - d₁) / d₁ * (10 : ℝ) ^ (-(ℓ : ℤ)) +
          ((d₁ : ℝ) - d₂) / d₁ * (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) -
          (9 * tribonacciError n + d₁) / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m))| ≤
        |((d₂ : ℝ) - d₁) / d₁ * (10 : ℝ) ^ (-(ℓ : ℤ))| +
          |((d₁ : ℝ) - d₂) / d₁ * (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ))| +
          |(9 * tribonacciError n + d₁) / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m))| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Unconditional non-vanishing $\Lambda_1(n, N, d_1) \ne 0$ for all $N \ge 3$ and $d_1 \ge 1$,
proved by mapping $9 g(\alpha) \alpha^n = d_1 \cdot 10^N$ in $\mathbb{Q}(\alpha)$ to $\mathbb{C}$
via `tribonacciConjHom`. -/
theorem tribonacciLambda1_ne_zero {n N d₁ : ℕ} (hN : 3 ≤ N) (hd₁_ge : 1 ≤ d₁) :
    tribonacciLambda1 n N d₁ ≠ 0 := by
  intro h0
  rw [tribonacciLambda1_def, zpow_neg, zpow_natCast] at h0
  have hd₁_ne : (d₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd₁_ge).ne'
  have h10N_ne : (10 : ℝ) ^ N ≠ 0 := by positivity
  have hreal : 9 * tribonacciGAlpha * tribonacciAlpha ^ n = (d₁ : ℝ) * (10 : ℝ) ^ N := by
    have hmul :
        (9 * tribonacciGAlpha / (d₁ : ℝ)) * tribonacciAlpha ^ n * ((10 : ℝ) ^ N)⁻¹ = 1 :=
      sub_eq_zero.mp h0
    field_simp [hd₁_ne, h10N_ne] at hmul
    linarith
  have hfield :
      (9 : tribonacciField) * tribonacciGAlphaField * tribonacciAlphaField ^ n =
        (d₁ : tribonacciField) * (10 : tribonacciField) ^ N := by
    apply Subtype.ext
    push_cast
    rw [coe_tribonacciGAlphaField, coe_tribonacciAlphaField]
    exact hreal
  have hconj := congrArg tribonacciConjHom hfield
  simp only [map_mul, map_pow, map_ofNat, map_natCast, tribonacciConjHom_gAlpha,
    tribonacciConjHom_alpha] at hconj
  have hnorm := congrArg norm hconj
  have hlt := norm_nine_mul_tribonacciGBeta_mul_pow_lt n
  rw [hnorm, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat] at hlt
  have hd₁R : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁_ge
  have h10NR : (1000 : ℝ) ≤ (10 : ℝ) ^ N := by
    exact_mod_cast (by decide : 1000 ≤ 10 ^ 3).trans (Nat.pow_le_pow_right (by decide) hN)
  nlinarith

private lemma absLogHeight₁_natCast {k : ℕ} (hk : 1 ≤ k) :
    NumberField.absLogHeight₁ (k : ℝ) = Real.log (k : ℝ) := by
  have hmap := NumberField.absLogHeight₁_map (Rat.castHom ℝ) (k : ℚ)
  rw [Rat.coe_castHom, Rat.cast_natCast] at hmap
  rw [hmap]
  have hq : (k : ℚ) = ((k : ℤ) : ℚ) / (1 : ℕ) := by simp
  rw [hq, absLogHeight₁_rat_eq_log_max zero_lt_one (Int.gcd_one_right _)]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Int.cast_natCast, Nat.cast_one, abs_of_nonneg (by positivity), max_eq_left hkR]

private lemma absLogHeight₁_tribonacciField (x : tribonacciField) :
    NumberField.absLogHeight₁ x = NumberField.absLogHeight₁ (x : ℝ) := by
  simpa using (NumberField.absLogHeight₁_map tribonacciField.val.toRingHom x).symm

private lemma absLogHeight₁_nine_mul_gAlpha_div_le {m : ℕ} (hm : 1 ≤ m) :
    NumberField.absLogHeight₁
        ((9 * tribonacciGAlphaField / (m : tribonacciField) : tribonacciField) : ℝ) ≤
      Real.log 9 + Real.log 44 / 3 + Real.log (m : ℝ) := by
  have hNF : NumberField tribonacciField := {}
  have hcoe9 : ((9 : tribonacciField) : ℝ) = 9 := rfl
  rw [← absLogHeight₁_tribonacciField]
  have hdiv :
      NumberField.absLogHeight₁
          (9 * tribonacciGAlphaField / (m : tribonacciField) : tribonacciField) ≤
        NumberField.absLogHeight₁ (9 : tribonacciField) +
          NumberField.absLogHeight₁ tribonacciGAlphaField +
          NumberField.absLogHeight₁ (m : tribonacciField) :=
    (absLogHeight₁_div_le _ _).trans (add_le_add (absLogHeight₁_mul_le _ _) le_rfl)
  have h9 : NumberField.absLogHeight₁ (9 : tribonacciField) = Real.log 9 := by
    rw [absLogHeight₁_tribonacciField, hcoe9]
    simpa using absLogHeight₁_natCast (k := 9) (by decide)
  have hga : NumberField.absLogHeight₁ tribonacciGAlphaField = Real.log 44 / 3 := by
    rw [absLogHeight₁_tribonacciField, coe_tribonacciGAlphaField]
    exact absLogHeight₁_tribonacciGAlpha
  have hm_ht : NumberField.absLogHeight₁ (m : tribonacciField) = Real.log (m : ℝ) := by
    rw [absLogHeight₁_tribonacciField]
    push_cast
    exact absLogHeight₁_natCast hm
  linarith

private lemma matveev_A_alpha :
    max (3 * NumberField.absLogHeight₁ (tribonacciAlphaField : ℝ))
        (max |Real.log (tribonacciAlphaField : ℝ)| 0.16) ≤
      Real.log tribonacciAlpha := by
  rw [coe_tribonacciAlphaField, absLogHeight₁_tribonacciAlpha, abs_of_pos log_tribonacciAlpha_pos]
  exact max_le (by linarith) (max_le le_rfl (by linarith [log_tribonacciAlpha_bounds.1]))

private lemma matveev_A_ten :
    max (3 * NumberField.absLogHeight₁ ((10 : tribonacciField) : ℝ))
        (max |Real.log ((10 : tribonacciField) : ℝ)| 0.16) ≤
      3 * Real.log 10 := by
  have hcoe10 : ((10 : tribonacciField) : ℝ) = 10 := rfl
  rw [hcoe10]
  have h10 : NumberField.absLogHeight₁ (10 : ℝ) = Real.log 10 := by
    simpa using absLogHeight₁_natCast (k := 10) (by decide)
  rw [h10, abs_of_pos (Real.log_pos (by norm_num))]
  exact max_le le_rfl (max_le (by linarith [log_ten_gt]) (by linarith [log_ten_gt]))

private lemma matveev_cubic_three_const_lt :
    1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 * (1 + Real.log 3) < 2.705e12 := by
  have hrpow : (3 : ℝ) ^ (4.5 : ℝ) = 81 * Real.sqrt 3 := by
    have hsplit : (4.5 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
    norm_num
  have hsqrt3 : Real.sqrt 3 < 1.732051 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlog3_nn : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3 := log_three_lt
  rw [hrpow]
  nlinarith

private def fin3Vec {α : Type*} (x₀ x₁ x₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨_ + 2, _⟩ => x₂

@[simp] private lemma fin3Vec_zero {α : Type*} (x₀ x₁ x₂ : α) :
    fin3Vec x₀ x₁ x₂ 0 = x₀ := rfl

@[simp] private lemma fin3Vec_one {α : Type*} (x₀ x₁ x₂ : α) :
    fin3Vec x₀ x₁ x₂ 1 = x₁ := rfl

@[simp] private lemma fin3Vec_two {α : Type*} (x₀ x₁ x₂ : α) :
    fin3Vec x₀ x₁ x₂ 2 = x₂ := rfl

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => by omega

/-- Unconditional Matveev lower bound on $\Lambda_1$: for all $1 \le n$, $3 \le N \le n$, and
$1 \le d_1 \le 9$, we have $\log |\Lambda_1(n, N, d_1)| \ge -1.94 \times 10^{14} (1 + \log n)$. -/
theorem log_abs_tribonacciLambda1_ge {n N d₁ : ℕ}
    (hn : 1 ≤ n) (hN : 3 ≤ N) (hNn : N ≤ n) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) :
    -1.94e14 * (1 + Real.log (n : ℝ)) ≤ Real.log |tribonacciLambda1 n N d₁| := by
  have hcoe9 : ((9 : tribonacciField) : ℝ) = 9 := rfl
  have hcoe10 : ((10 : tribonacciField) : ℝ) = 10 := rfl
  let γ : Fin 3 → tribonacciField :=
    fin3Vec tribonacciAlphaField 10 (9 * tribonacciGAlphaField / (d₁ : tribonacciField))
  let b : Fin 3 → ℤ := fin3Vec (n : ℤ) (-(N : ℤ)) 1
  let A : Fin 3 → ℝ := fin3Vec (Real.log tribonacciAlpha) (3 * Real.log 10) 17
  have hprod_eq : (∏ i : Fin 3, (γ i : ℝ) ^ b i) - 1 = tribonacciLambda1 n N d₁ := by
    rw [Fin.prod_univ_three, tribonacciLambda1_def]
    simp only [γ, b, fin3Vec_zero, fin3Vec_one, fin3Vec_two]
    push_cast
    rw [hcoe9, hcoe10, coe_tribonacciAlphaField, coe_tribonacciGAlphaField, zpow_natCast, zpow_one]
    ring
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    refine forall_fin3 ?_ ?_ ?_
    · simpa [γ] using tribonacciAlpha_pos
    · simp only [γ, fin3Vec_one, hcoe10]
      norm_num
    · simp only [γ, fin3Vec_two]
      push_cast
      rw [hcoe9, coe_tribonacciGAlphaField]
      have hd₁R : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁_ge
      positivity [tribonacciGAlpha_pos]
  have hb_ne : ∀ i : Fin 3, b i ≠ 0 := by
    refine forall_fin3 ?_ ?_ ?_
    · simp only [b, fin3Vec_zero]; omega
    · simp only [b, fin3Vec_one]; omega
    · simp only [b, fin3Vec_two]; decide
  have hΛ : (∏ i : Fin 3, (γ i : ℝ) ^ b i) - 1 ≠ 0 := by
    rw [hprod_eq]
    exact tribonacciLambda1_ne_zero hN hd₁_ge
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ (n : ℝ) := by
    refine forall_fin3 ?_ ?_ ?_
    · simp only [b, fin3Vec_zero, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact le_rfl
    · simp only [b, fin3Vec_one, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
      exact_mod_cast hNn
    · simp only [b, fin3Vec_two, Int.cast_one, abs_one]
      exact_mod_cast hn
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ tribonacciField : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    rw [finrank_tribonacciField, Nat.cast_ofNat]
    refine forall_fin3 ?_ ?_ ?_
    · simp only [γ, A, fin3Vec_zero]
      exact matveev_A_alpha
    · simp only [γ, A, fin3Vec_one]
      exact matveev_A_ten
    · simp only [γ, A, fin3Vec_two]
      have hht := absLogHeight₁_nine_mul_gAlpha_div_le hd₁_ge
      have hlog9 : Real.log 9 = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      have hd₁_log : Real.log (d₁ : ℝ) ≤ 2 * Real.log 3 := by
        have hd₁9 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁_le
        linarith [Real.log_le_log (Nat.cast_pos.mpr hd₁_ge) hd₁9]
      have hht17 :
          3 * NumberField.absLogHeight₁
            ((9 * tribonacciGAlphaField / (d₁ : tribonacciField) : tribonacciField) : ℝ) ≤ 17 := by
        linarith [log_three_lt, log_forty_four_lt]
      have hlog_abs_le :
          |Real.log ((9 * tribonacciGAlphaField / (d₁ : tribonacciField) :
              tribonacciField) : ℝ)| ≤ 17 := by
        push_cast; rw [hcoe9, coe_tribonacciGAlphaField]
        obtain ⟨hga_lo, hga_hi⟩ := tribonacciGAlpha_bounds
        have hd₁_lo : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁_ge
        have hd₁_hi : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁_le
        have hval_lo : (1 / 3 : ℝ) < 9 * tribonacciGAlpha / (d₁ : ℝ) := by
          rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
        have hval_hi : 9 * tribonacciGAlpha / (d₁ : ℝ) < 9 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        have hlog_lo : -Real.log 3 < Real.log (9 * tribonacciGAlpha / (d₁ : ℝ)) := by
          have h := Real.log_lt_log (by norm_num) hval_lo
          rwa [one_div, Real.log_inv] at h
        have hlog_hi : Real.log (9 * tribonacciGAlpha / (d₁ : ℝ)) < 2 * Real.log 3 := by
          have h := Real.log_lt_log (by positivity) hval_hi
          rwa [hlog9] at h
        exact abs_le.mpr ⟨by linarith [log_three_lt], by linarith [log_three_lt]⟩
      exact max_le hht17 (max_le hlog_abs_le (by norm_num))
  have hmat := matveev_linearForm_bound (by decide : 1 ≤ 3) tribonacciField γ b (n : ℝ) A
    hγ_pos hb_ne hΛ hB hA
  rw [hprod_eq, finrank_tribonacciField, Nat.cast_ofNat, Fin.prod_univ_three] at hmat
  simp only [A, fin3Vec_zero, fin3Vec_one, fin3Vec_two] at hmat
  have hbase := matveev_cubic_three_const_lt
  have hlogn_nn : 0 ≤ 1 + Real.log (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_nonneg hn1]
  have h10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hprodA_lt : Real.log tribonacciAlpha * (3 * Real.log 10) * 17 < 71.57 := by
    have h1 : Real.log tribonacciAlpha * (3 * Real.log 10) < 0.609378 * (3 * 2.302586) :=
      mul_lt_mul'' log_tribonacciAlpha_bounds.2 (by linarith [log_ten_lt])
        log_tribonacciAlpha_pos.le (by positivity)
    linarith
  have hprodA_pos : 0 < Real.log tribonacciAlpha * (3 * Real.log 10) * 17 := by
    positivity [log_tribonacciAlpha_pos]
  have hcoeff_lt :
      1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 * (1 + Real.log 3) *
        (Real.log tribonacciAlpha * (3 * Real.log 10) * 17) < 1.94e14 := by
    have h := mul_lt_mul'' hbase hprodA_lt (by positivity) hprodA_pos.le
    linarith
  have hlhs_le :
      -1.94e14 * (1 + Real.log (n : ℝ)) ≤
        -1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 * (1 + Real.log 3) *
          (1 + Real.log (n : ℝ)) *
          (Real.log tribonacciAlpha * (3 * Real.log 10) * 17) := by
    nlinarith
  exact hlhs_le.trans hmat.le

/-- Concrete non-vacuity benchmark for `log_abs_tribonacciLambda1_ge` at $n = 11$, $N = 3$,
$d_1 = 2$ (corresponding to $T_{11} = 274$). -/
theorem log_abs_tribonacciLambda1_ge_eleven_three_two :
    -1.94e14 * (1 + Real.log (11 : ℝ)) ≤ Real.log |tribonacciLambda1 11 3 2| :=
  log_abs_tribonacciLambda1_ge (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Logarithmic upper-bound function $F(n) := \frac{\log 12 + 1.94 \times 10^{14} (1 + \log n)}
{\log 10}$ bounding the outer repdigit block length $\ell$. -/
noncomputable def tribonacciBoundF (n : ℕ) : ℝ :=
  (Real.log 12 + 1.94e14 * (1 + Real.log (n : ℝ))) / Real.log 10

/-- Definitional unfolding of `tribonacciBoundF`. -/
theorem tribonacciBoundF_def (n : ℕ) :
    tribonacciBoundF n = (Real.log 12 + 1.94e14 * (1 + Real.log (n : ℝ))) / Real.log 10 := by
  rfl

/-- Logarithmic bound $\ell < F(n)$ on the outer repdigit block length of every solution. -/
theorem ell_lt_tribonacciBoundF_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    (ℓ : ℝ) < tribonacciBoundF n := by
  have hn := one_le_of_eq_palindromicRepdigitConcat hℓ hm hd₁_ge hsol
  have hNn := (digitLen_lt_index_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol).le
  have hne := tribonacciLambda1_ne_zero (n := n) (N := 2 * ℓ + m) (by omega) hd₁_ge
  have hub := abs_tribonacciLambda1_lt_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hlb := log_abs_tribonacciLambda1_ge hn (by omega) hNn hd₁_ge hd₁_le
  have hlog_ub := Real.log_lt_log (abs_pos.mpr hne) hub
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_zpow, Int.cast_neg,
    Int.cast_natCast] at hlog_ub
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [tribonacciBoundF_def, lt_div_iff₀ hlog10_pos]
  linarith

/-! ### 4. Second Linear Form `Γ₂`, Bootstrap Inequality, and Final Absolute Bounds -/

/-- Second multiplicative linear form $\Gamma_2(n, \ell, m, d_1, d_2) =
\frac{9 g(\alpha)}{M(\ell)} \alpha^n 10^{-(\ell+m)} - 1$. -/
noncomputable def tribonacciGamma2 (n ℓ m d₁ d₂ : ℕ) : ℝ :=
  (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) * tribonacciAlpha ^ n *
    (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) - 1

/-- Definitional unfolding of `tribonacciGamma2`. -/
theorem tribonacciGamma2_def (n ℓ m d₁ d₂ : ℕ) :
    tribonacciGamma2 n ℓ m d₁ d₂ =
      (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) * tribonacciAlpha ^ n *
        (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) - 1 := by
  rfl

/-- Exact algebraic expansion of $\Gamma_2$ on any solution to
`tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m`. -/
theorem tribonacciGamma2_eq_expansion {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hd₁_ge : 1 ≤ d₁)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    tribonacciGamma2 n ℓ m d₁ d₂ =
      (-9 * tribonacciError n + ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁) /
        ((tribonacciM d₁ d₂ ℓ : ℝ) * (10 : ℝ) ^ (ℓ + m)) := by
  have hM_pos : (0 : ℝ) < (tribonacciM d₁ d₂ ℓ : ℝ) := by
    exact_mod_cast tribonacciM_pos (d₂ := d₂) hd₁_ge hℓ
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (ℓ + m) := by positivity
  have hid :
      9 * (tribonacci n : ℝ) - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ + d₁ =
        (10 : ℝ) ^ (ℓ + m) * (tribonacciM d₁ d₂ ℓ : ℝ) := by
    exact_mod_cast nine_mul_sub_add_eq_of_eq_palindromicRepdigitConcat hsol
  rw [tribonacci_binet n] at hid
  have h9ga :
      9 * tribonacciGAlpha * tribonacciAlpha ^ n =
        (tribonacciM d₁ d₂ ℓ : ℝ) * (10 : ℝ) ^ (ℓ + m) +
          (-9 * tribonacciError n + ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁) := by
    linarith
  rw [tribonacciGamma2_def, zpow_neg, zpow_natCast]
  have hmul :
      (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) * tribonacciAlpha ^ n *
          ((10 : ℝ) ^ (ℓ + m))⁻¹ =
        (9 * tribonacciGAlpha * tribonacciAlpha ^ n) /
          ((tribonacciM d₁ d₂ ℓ : ℝ) * (10 : ℝ) ^ (ℓ + m)) := by
    ring
  rw [hmul, h9ga]
  field_simp [hM_pos.ne', h10_pos.ne']
  ring

/-- Upper bound $|\Gamma_2(n, \ell, m, d_1, d_2)| < 22 \cdot 10^{-(\ell+m)}$ on every solution. -/
theorem abs_tribonacciGamma2_lt_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    |tribonacciGamma2 n ℓ m d₁ d₂| < 22 * (10 : ℝ) ^ (-((ℓ + m : ℕ) : ℤ)) := by
  have hn := one_le_of_eq_palindromicRepdigitConcat hℓ hm hd₁_ge hsol
  rw [tribonacciGamma2_eq_expansion hℓ hd₁_ge hsol]
  have hM_lo := half_ten_pow_le_tribonacciM (d₂ := d₂) hd₁_ge hℓ
  have h10ℓ_lo : (10 : ℝ) ≤ (10 : ℝ) ^ ℓ := by
    exact_mod_cast (by decide : 10 ≤ 10 ^ 1).trans (Nat.pow_le_pow_right (by decide) hℓ)
  have hM_pos : (0 : ℝ) < (tribonacciM d₁ d₂ ℓ : ℝ) := by linarith
  have h10ℓm_pos : (0 : ℝ) < (10 : ℝ) ^ (ℓ + m) := by positivity
  have hd₁_lo : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁_ge
  have hd₁_hi : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁_le
  have hd₂_lo : (0 : ℝ) ≤ d₂ := Nat.cast_nonneg d₂
  have hd₂_hi : (d₂ : ℝ) ≤ 9 := by exact_mod_cast hd₂_le
  have herr := abs_lt.mp (abs_tribonacciError_lt hn)
  have hnum_lt : |-9 * tribonacciError n + ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁| <
      11 * (10 : ℝ) ^ ℓ := by
    rw [abs_lt]
    constructor <;> nlinarith
  rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_pos h10ℓm_pos, zpow_neg, zpow_natCast,
    div_lt_iff₀ (mul_pos hM_pos h10ℓm_pos)]
  calc |-9 * tribonacciError n + ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁|
      < 11 * (10 : ℝ) ^ ℓ := hnum_lt
    _ = 22 * ((10 : ℝ) ^ ℓ / 2) := by ring
    _ ≤ 22 * (tribonacciM d₁ d₂ ℓ : ℝ) := mul_le_mul_of_nonneg_left hM_lo (by norm_num)
    _ = 22 * ((10 : ℝ) ^ (ℓ + m))⁻¹ * ((tribonacciM d₁ d₂ ℓ : ℝ) * (10 : ℝ) ^ (ℓ + m)) := by
      field_simp [h10ℓm_pos.ne']

/-- Unconditional non-vanishing $\Gamma_2(n, \ell, m, d_1, d_2) \ne 0$ for all $\ell, m, d_1 \ge
1$, proved via `tribonacciConjHom`. -/
theorem tribonacciGamma2_ne_zero {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) :
    tribonacciGamma2 n ℓ m d₁ d₂ ≠ 0 := by
  intro h0
  rw [tribonacciGamma2_def, zpow_neg, zpow_natCast] at h0
  have hM_pos : (0 : ℝ) < (tribonacciM d₁ d₂ ℓ : ℝ) := by
    exact_mod_cast tribonacciM_pos (d₂ := d₂) hd₁_ge hℓ
  have h10_ne : (10 : ℝ) ^ (ℓ + m) ≠ 0 := by positivity
  have hreal :
      9 * tribonacciGAlpha * tribonacciAlpha ^ n =
        (tribonacciM d₁ d₂ ℓ : ℝ) * (10 : ℝ) ^ (ℓ + m) := by
    have hmul :
        (9 * tribonacciGAlpha / (tribonacciM d₁ d₂ ℓ : ℝ)) * tribonacciAlpha ^ n *
          ((10 : ℝ) ^ (ℓ + m))⁻¹ = 1 :=
      sub_eq_zero.mp h0
    field_simp [hM_pos.ne', h10_ne] at hmul
    linarith
  have hfield :
      (9 : tribonacciField) * tribonacciGAlphaField * tribonacciAlphaField ^ n =
        (tribonacciM d₁ d₂ ℓ : tribonacciField) * (10 : tribonacciField) ^ (ℓ + m) := by
    apply Subtype.ext
    push_cast
    rw [coe_tribonacciGAlphaField, coe_tribonacciAlphaField]
    exact hreal
  have hconj := congrArg tribonacciConjHom hfield
  simp only [map_mul, map_pow, map_ofNat, map_intCast, tribonacciConjHom_gAlpha,
    tribonacciConjHom_alpha] at hconj
  have hnorm := congrArg norm hconj
  have hlt := norm_nine_mul_tribonacciGBeta_mul_pow_lt n
  rw [hnorm, norm_mul, norm_pow, Complex.norm_intCast, abs_of_pos hM_pos,
    Complex.norm_ofNat] at hlt
  have hM_ge9 : (9 : ℝ) ≤ (tribonacciM d₁ d₂ ℓ : ℝ) := by
    have hsub : (10 : ℝ) ^ ℓ - 1 ≤ (tribonacciM d₁ d₂ ℓ : ℝ) := by
      exact_mod_cast ten_pow_sub_one_le_tribonacciM (d₂ := d₂) hd₁_ge
    have h10ℓ : (10 : ℝ) ≤ (10 : ℝ) ^ ℓ := by
      exact_mod_cast (by decide : 10 ≤ 10 ^ 1).trans (Nat.pow_le_pow_right (by decide) hℓ)
    linarith
  have h100 : (100 : ℝ) ≤ (10 : ℝ) ^ (ℓ + m) := by
    exact_mod_cast (by decide : 100 ≤ 10 ^ 2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  nlinarith

/-- Height upper-bound function $H(n) := \log 9 + \frac{\log 44}{3} + (F(n) + 1) \log 10$ bounding
$h(9 g(\alpha) / M(\ell))$ when $\ell < F(n)$. -/
noncomputable def tribonacciBoundH (n : ℕ) : ℝ :=
  Real.log 9 + Real.log 44 / 3 + (tribonacciBoundF n + 1) * Real.log 10

/-- Definitional unfolding of `tribonacciBoundH`. -/
theorem tribonacciBoundH_def (n : ℕ) :
    tribonacciBoundH n =
      Real.log 9 + Real.log 44 / 3 + (tribonacciBoundF n + 1) * Real.log 10 := by
  rfl

/-- Combined logarithmic bound function
$G(n) := \frac{\log 22 + 2.71 \times 10^{12} (1 + \log n)(3 H(n)) \log \alpha \, (3 \log 10)}
{\log 10}$ bounding $\ell + m$. -/
noncomputable def tribonacciBoundG (n : ℕ) : ℝ :=
  (Real.log 22 + 2.71e12 * (1 + Real.log (n : ℝ)) * (3 * tribonacciBoundH n) *
    Real.log tribonacciAlpha * (3 * Real.log 10)) / Real.log 10

/-- Definitional unfolding of `tribonacciBoundG`. -/
theorem tribonacciBoundG_def (n : ℕ) :
    tribonacciBoundG n =
      (Real.log 22 + 2.71e12 * (1 + Real.log (n : ℝ)) * (3 * tribonacciBoundH n) *
        Real.log tribonacciAlpha * (3 * Real.log 10)) / Real.log 10 := by
  rfl

/-- Unconditional Matveev lower bound on $\Gamma_2$ whenever $1 \le n$, $1 \le \ell, m$,
$\ell + m \le n$, $1 \le d_1 \le 9$, $d_2 \le 9$, and $\ell < F(n)$. -/
theorem log_abs_tribonacciGamma2_ge {n ℓ m d₁ d₂ : ℕ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hℓm : ℓ + m ≤ n)
    (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hℓF : (ℓ : ℝ) < tribonacciBoundF n) :
    -2.71e12 * (1 + Real.log (n : ℝ)) * (3 * tribonacciBoundH n) *
      Real.log tribonacciAlpha * (3 * Real.log 10) ≤
      Real.log |tribonacciGamma2 n ℓ m d₁ d₂| := by
  have hcoe9 : ((9 : tribonacciField) : ℝ) = 9 := rfl
  have hcoe10 : ((10 : tribonacciField) : ℝ) = 10 := rfl
  have hM_pos_int := tribonacciM_pos (d₂ := d₂) hd₁_ge hℓ
  let Mnat : ℕ := (tribonacciM d₁ d₂ ℓ).toNat
  have hMnat_eq : (Mnat : ℤ) = tribonacciM d₁ d₂ ℓ := Int.toNat_of_nonneg hM_pos_int.le
  have hMnat_ge9 : 9 ≤ Mnat := by
    have hsub := ten_pow_sub_one_le_tribonacciM (d₂ := d₂) (ℓ := ℓ) hd₁_ge
    have h10ℓ : (10 : ℤ) ≤ 10 ^ ℓ := by
      exact_mod_cast (by decide : 10 ≤ 10 ^ 1).trans (Nat.pow_le_pow_right (by decide) hℓ)
    omega
  have hMnat_ub : Mnat ≤ 10 ^ (ℓ + 1) := by
    have hub := tribonacciM_le_ten_pow_succ hd₁_le hd₂_le hℓ
    rw [← hMnat_eq] at hub
    exact_mod_cast hub
  let γ : Fin 3 → tribonacciField :=
    fin3Vec (9 * tribonacciGAlphaField / (Mnat : tribonacciField)) tribonacciAlphaField 10
  let b : Fin 3 → ℤ := fin3Vec 1 (n : ℤ) (-((ℓ + m : ℕ) : ℤ))
  let A : Fin 3 → ℝ := fin3Vec (3 * tribonacciBoundH n) (Real.log tribonacciAlpha) (3 * Real.log 10)
  have hMnatR : (Mnat : ℝ) = (tribonacciM d₁ d₂ ℓ : ℝ) := by exact_mod_cast hMnat_eq
  have hprod_eq : (∏ i : Fin 3, (γ i : ℝ) ^ b i) - 1 = tribonacciGamma2 n ℓ m d₁ d₂ := by
    rw [Fin.prod_univ_three, tribonacciGamma2_def]
    simp only [γ, b, fin3Vec_zero, fin3Vec_one, fin3Vec_two]
    push_cast
    rw [hcoe9, hcoe10, coe_tribonacciGAlphaField, coe_tribonacciAlphaField, hMnatR, zpow_one,
      zpow_natCast]
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    refine forall_fin3 ?_ ?_ ?_
    · simp only [γ, fin3Vec_zero]
      push_cast
      rw [hcoe9, coe_tribonacciGAlphaField]
      have hMR : (0 : ℝ) < Mnat := Nat.cast_pos.mpr (by omega)
      positivity [tribonacciGAlpha_pos]
    · simpa [γ] using tribonacciAlpha_pos
    · simp only [γ, fin3Vec_two, hcoe10]
      norm_num
  have hb_ne : ∀ i : Fin 3, b i ≠ 0 := by
    refine forall_fin3 ?_ ?_ ?_
    · simp only [b, fin3Vec_zero]; decide
    · simp only [b, fin3Vec_one]; omega
    · simp only [b, fin3Vec_two]; omega
  have hΛ : (∏ i : Fin 3, (γ i : ℝ) ^ b i) - 1 ≠ 0 := by
    rw [hprod_eq]
    exact tribonacciGamma2_ne_zero hℓ hm hd₁_ge
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ (n : ℝ) := by
    refine forall_fin3 ?_ ?_ ?_
    · simp only [b, fin3Vec_zero, Int.cast_one, abs_one]
      exact_mod_cast hn
    · simp only [b, fin3Vec_one, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact le_rfl
    · simp only [b, fin3Vec_two, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ℓ + m))]
      exact_mod_cast hℓm
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogM_le : Real.log (Mnat : ℝ) < (tribonacciBoundF n + 1) * Real.log 10 := by
    have hle1 : Real.log (Mnat : ℝ) ≤ Real.log ((10 : ℝ) ^ (ℓ + 1)) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hMnat_ub)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hle1
    exact hle1.trans_lt (mul_lt_mul_of_pos_right (by linarith) hlog10_pos)
  have hH_pos : 1 < tribonacciBoundH n := by
    rw [tribonacciBoundH_def]
    have hlog9 : 2 < Real.log 9 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [log_three_gt]
    have hlog44 : 0 < Real.log 44 := Real.log_pos (by norm_num)
    have hF_pos : 0 < tribonacciBoundF n := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    nlinarith
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ tribonacciField : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    rw [finrank_tribonacciField, Nat.cast_ofNat]
    refine forall_fin3 ?_ ?_ ?_
    · simp only [γ, A, fin3Vec_zero]
      have hht := absLogHeight₁_nine_mul_gAlpha_div_le (m := Mnat) (by omega)
      have hht_le :
          3 * NumberField.absLogHeight₁
            ((9 * tribonacciGAlphaField / (Mnat : tribonacciField) : tribonacciField) : ℝ) ≤
            3 * tribonacciBoundH n := by
        rw [tribonacciBoundH_def]
        linarith
      have hlog_abs_le :
          |Real.log ((9 * tribonacciGAlphaField / (Mnat : tribonacciField) :
              tribonacciField) : ℝ)| ≤ 3 * tribonacciBoundH n := by
        push_cast
        rw [hcoe9, coe_tribonacciGAlphaField]
        obtain ⟨hga_lo, hga_hi⟩ := tribonacciGAlpha_bounds
        have hMR_ge9 : (9 : ℝ) ≤ Mnat := by exact_mod_cast hMnat_ge9
        have hval_lt1 : 9 * tribonacciGAlpha / (Mnat : ℝ) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        have hval_gt_inv : (Mnat : ℝ)⁻¹ < 9 * tribonacciGAlpha / (Mnat : ℝ) := by
          rw [inv_eq_one_div]
          exact div_lt_div_of_pos_right (by linarith) (by linarith)
        have hlog_neg : Real.log (9 * tribonacciGAlpha / (Mnat : ℝ)) < 0 :=
          Real.log_neg (by positivity) hval_lt1
        have hlog_gt : -Real.log (Mnat : ℝ) < Real.log (9 * tribonacciGAlpha / (Mnat : ℝ)) := by
          have h := Real.log_lt_log (by positivity) hval_gt_inv
          rwa [Real.log_inv] at h
        rw [abs_of_neg hlog_neg, tribonacciBoundH_def]
        have hlog9_nn : 0 < Real.log 9 := Real.log_pos (by norm_num)
        have hlog44_nn : 0 < Real.log 44 := Real.log_pos (by norm_num)
        linarith
      exact max_le hht_le (max_le hlog_abs_le (by linarith))
    · simp only [γ, A, fin3Vec_one]
      exact matveev_A_alpha
    · simp only [γ, A, fin3Vec_two]
      exact matveev_A_ten
  have hmat := matveev_linearForm_bound (by decide : 1 ≤ 3) tribonacciField γ b (n : ℝ) A
    hγ_pos hb_ne hΛ hB hA
  rw [hprod_eq, finrank_tribonacciField, Nat.cast_ofNat, Fin.prod_univ_three] at hmat
  simp only [A, fin3Vec_zero, fin3Vec_one, fin3Vec_two] at hmat
  have hbase := matveev_cubic_three_const_lt
  have hlogn_nn : 0 ≤ 1 + Real.log (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_nonneg hn1]
  have hprodA_pos : 0 < (3 * tribonacciBoundH n) * Real.log tribonacciAlpha * (3 * Real.log 10) :=
    mul_pos (mul_pos (by linarith) log_tribonacciAlpha_pos) (by positivity)
  have hlhs_le :
      -2.71e12 * (1 + Real.log (n : ℝ)) * (3 * tribonacciBoundH n) *
          Real.log tribonacciAlpha * (3 * Real.log 10) ≤
        -1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 * (1 + Real.log 3) *
          (1 + Real.log (n : ℝ)) *
          ((3 * tribonacciBoundH n) * Real.log tribonacciAlpha * (3 * Real.log 10)) := by
    nlinarith [mul_nonneg hlogn_nn hprodA_pos.le]
  exact hlhs_le.trans hmat.le

/-- Concrete non-vacuity benchmark for `log_abs_tribonacciGamma2_ge` at $(n, \ell, m, d_1, d_2) =
(11, 1, 1, 2, 7)$. -/
theorem log_abs_tribonacciGamma2_ge_benchmark :
    -2.71e12 * (1 + Real.log (11 : ℝ)) * (3 * tribonacciBoundH 11) *
      Real.log tribonacciAlpha * (3 * Real.log 10) ≤
      Real.log |tribonacciGamma2 11 1 1 2 7| := by
  refine log_abs_tribonacciGamma2_ge (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  rw [tribonacciBoundF_def, Nat.cast_one, lt_div_iff₀ (Real.log_pos (by norm_num))]
  have hlog11_nn : 0 ≤ Real.log (11 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog12_pos : 0 < Real.log 12 := Real.log_pos (by norm_num)
  linarith [log_ten_lt]

/-- Combined block-length bound $\ell + m < G(n)$ on every solution. -/
theorem ell_add_m_lt_tribonacciBoundG_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    (ℓ + m : ℝ) < tribonacciBoundG n := by
  have hn := one_le_of_eq_palindromicRepdigitConcat hℓ hm hd₁_ge hsol
  have hℓm := (ell_add_m_lt_index_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol).le
  have hℓF := ell_lt_tribonacciBoundF_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hne := tribonacciGamma2_ne_zero (n := n) (d₂ := d₂) hℓ hm hd₁_ge
  have hub := abs_tribonacciGamma2_lt_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hlb := log_abs_tribonacciGamma2_ge hn hℓ hm hℓm hd₁_ge hd₁_le hd₂_le hℓF
  have hlog_ub := Real.log_lt_log (abs_pos.mpr hne) hub
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_zpow, Int.cast_neg,
    Int.cast_natCast, Nat.cast_add] at hlog_ub
  rw [tribonacciBoundG_def, lt_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

private lemma tribonacciBoundH_eq_simplified (n : ℕ) :
    tribonacciBoundH n =
      Real.log 9 + Real.log 44 / 3 + Real.log 12 + Real.log 10 +
        1.94e14 * (1 + Real.log (n : ℝ)) := by
  have h10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [tribonacciBoundH_def, tribonacciBoundF_def]
  field_simp [h10]; ring

private lemma tribonacciBoundG_eq_simplified (n : ℕ) :
    tribonacciBoundG n =
      Real.log 22 / Real.log 10 +
        9 * 2.71e12 * Real.log tribonacciAlpha * (1 + Real.log (n : ℝ)) * tribonacciBoundH n := by
  have h10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [tribonacciBoundG_def]; field_simp [h10]; ring

private lemma log_nine_lt : Real.log 9 < 2.1973 := by
  rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; linarith [log_three_lt]

private lemma tribonacciBoundH_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tribonacciBoundH n := by
  rw [tribonacciBoundH_eq_simplified]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have h9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have h44 : 0 < Real.log 44 := Real.log_pos (by norm_num)
  have h12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  linarith

private lemma log_twenty_two_div_log_ten_lt : Real.log 22 / Real.log 10 < 2 := by
  rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith [log_twenty_two_lt, log_ten_gt]

/-- Quadratic logarithmic simplification $7.5572\, G(n) + 5.5 < 2.18 \times 10^{28} (1 + \log n)^2$
for all $n \ge 1$. -/
theorem seven_5572_mul_tribonacciBoundG_add_lt {n : ℕ} (hn : 1 ≤ n) :
    7.5572 * tribonacciBoundG n + 5.5 < 2.18e28 * (1 + Real.log (n : ℝ)) ^ 2 := by
  set L : ℝ := 1 + Real.log (n : ℝ)
  have hL1 : 1 ≤ L := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [L]; linarith [Real.log_nonneg hn1]
  have hH_lt : tribonacciBoundH n < (1.94e14 + 9) * L := by
    rw [tribonacciBoundH_eq_simplified]
    have hconst : Real.log 9 + Real.log 44 / 3 + Real.log 12 + Real.log 10 < 9 := by
      linarith [log_nine_lt, log_forty_four_lt, log_twelve_lt, log_ten_lt]
    dsimp [L] at hL1 ⊢; nlinarith
  have hH_pos := tribonacciBoundH_pos hn
  have hlog22_div := log_twenty_two_div_log_ten_lt
  rw [tribonacciBoundG_eq_simplified]
  change 7.5572 * (Real.log 22 / Real.log 10 +
    9 * 2.71e12 * Real.log tribonacciAlpha * L * tribonacciBoundH n) + 5.5 < 2.18e28 * L ^ 2
  have hα_pos := log_tribonacciAlpha_pos
  have hα_ub := log_tribonacciAlpha_bounds.2
  have hterm :
      (9 * 2.71e12 * Real.log tribonacciAlpha) * (L * tribonacciBoundH n) <
        (9 * 2.71e12 * 0.609378) * ((1.94e14 + 9) * L ^ 2) := by
    have h1 : 9 * 2.71e12 * Real.log tribonacciAlpha < 9 * 2.71e12 * 0.609378 := by linarith
    have h2 : L * tribonacciBoundH n < (1.94e14 + 9) * L ^ 2 := by nlinarith
    exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  nlinarith

private lemma log_1_3e32_lt_74 : Real.log (1.3e32 : ℝ) < 74 := by
  have hlt : (1.3e32 : ℝ) < (4 / 3 : ℝ) * (10 : ℝ) ^ 32 := by norm_num
  have hlog := Real.log_lt_log (by norm_num) hlt
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log_two_lt, log_three_gt, log_ten_lt]

/-- Unconditional analytic bootstrap: for any $n \ge 1$, if $n < 7.5572\, G(n) + 5.5$, then
$n < 1.3 \times 10^{32}$. -/
theorem lt_1_3e32_of_lt_boundG {n : ℕ} (hn : 1 ≤ n)
    (h : (n : ℝ) < 7.5572 * tribonacciBoundG n + 5.5) :
    (n : ℝ) < 1.3e32 := by
  by_contra! hge
  have hquad := h.trans (seven_5572_mul_tribonacciBoundG_add_lt hn)
  set x : ℝ := (n : ℝ)
  set t : ℝ := x / 1.3e32
  have ht1 : 1 ≤ t := (one_le_div (by norm_num)).mpr hge
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  set s : ℝ := t ^ (1 / 10 : ℝ)
  have hs1 : 1 ≤ s := Real.one_le_rpow ht1 (by norm_num)
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hs10 : s ^ (10 : ℕ) = t := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
  have hx_eq : x = 1.3e32 * s ^ (10 : ℕ) := by rw [hs10]; dsimp [t]; ring
  have hlogx : 1 + Real.log x < 75 * s := by
    rw [hx_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    have hlog0 := log_1_3e32_lt_74
    push_cast; linarith
  have hlogx_nn : 0 ≤ 1 + Real.log x := by
    have hx1 : 1 ≤ x := by linarith
    linarith [Real.log_nonneg hx1]
  have hsq : (1 + Real.log x) ^ 2 < 5625 * s ^ (2 : ℕ) := by
    have h1 : (1 + Real.log x) ^ 2 < (75 * s) ^ 2 :=
      pow_lt_pow_left₀ hlogx hlogx_nn (by decide)
    linarith [show (75 * s) ^ 2 = 5625 * s ^ (2 : ℕ) by ring]
  have hs2_le_s10 : s ^ (2 : ℕ) ≤ s ^ (10 : ℕ) := pow_le_pow_right₀ hs1 (by decide)
  rw [hs10] at hs2_le_s10
  have hcontrad : 2.18e28 * (1 + Real.log x) ^ 2 < x := by
    calc 2.18e28 * (1 + Real.log x) ^ 2
        < 2.18e28 * (5625 * s ^ (2 : ℕ)) := by linarith
      _ ≤ 2.18e28 * (5625 * t) := by linarith
      _ = 1.22625e32 * t := by ring
      _ < 1.3e32 * t := by linarith
      _ = x := by dsimp [t]; ring
  linarith

/-- Whenever $1 \le n$ and $n < 1.3 \times 10^{32}$, the outer block bound satisfies
$F(n) < 6.4 \times 10^{15}$. -/
theorem tribonacciBoundF_lt_6_4e15_of_lt {n : ℕ} (hn : 1 ≤ n) (hn_ub : (n : ℝ) < 1.3e32) :
    tribonacciBoundF n < 6.4e15 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogn : 1 + Real.log (n : ℝ) < 75 := by
    linarith [Real.log_lt_log hn_pos hn_ub, log_1_3e32_lt_74]
  rw [tribonacciBoundF_def, div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith [log_twelve_lt, log_ten_gt]

/-- Whenever $1 \le n$ and $n < 1.3 \times 10^{32}$, the combined block bound satisfies
$G(n) < 1.7 \times 10^{31}$. -/
theorem tribonacciBoundG_lt_1_7e31_of_lt {n : ℕ} (hn : 1 ≤ n) (hn_ub : (n : ℝ) < 1.3e32) :
    tribonacciBoundG n < 1.7e31 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL_nn : 1 ≤ 1 + Real.log (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_nonneg hn1]
  have hL_ub : 1 + Real.log (n : ℝ) < 75 := by
    linarith [Real.log_lt_log hn_pos hn_ub, log_1_3e32_lt_74]
  have hH_ub : tribonacciBoundH n < 9 + 1.94e14 * 75 := by
    rw [tribonacciBoundH_eq_simplified]
    linarith [log_nine_lt, log_forty_four_lt, log_twelve_lt, log_ten_lt]
  have hH_pos := tribonacciBoundH_pos hn
  have hlog22_div := log_twenty_two_div_log_ten_lt
  rw [tribonacciBoundG_eq_simplified]
  have hprod1 : (1 + Real.log (n : ℝ)) * tribonacciBoundH n < 75 * (9 + 1.94e14 * 75) :=
    mul_lt_mul'' hL_ub hH_ub (by linarith) hH_pos.le
  have hprod2 :
      (9 * 2.71e12 * Real.log tribonacciAlpha) * ((1 + Real.log (n : ℝ)) * tribonacciBoundH n) <
        (9 * 2.71e12 * 0.609378) * (75 * (9 + 1.94e14 * 75)) := by
    have h1 : 9 * 2.71e12 * Real.log tribonacciAlpha < 9 * 2.71e12 * 0.609378 := by
      linarith [log_tribonacciAlpha_bounds.2]
    exact mul_lt_mul'' h1 hprod1 (by positivity [log_tribonacciAlpha_pos]) (by positivity)
  linarith

/-- Final absolute upper bounds on any putative solution to
`tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m` with $1 \le \ell, m$, $1 \le d_1 \le 9$, and
$d_2 \le 9$: $n < 1.3 \times 10^{32}$, $\ell < 6.4 \times 10^{15}$, and
$\ell + m < 1.7 \times 10^{31}$. -/
theorem final_absolute_bounds_of_solution {n ℓ m d₁ d₂ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9)
    (hsol : tribonacci n = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    (n : ℝ) < 1.3e32 ∧ (ℓ : ℝ) < 6.4e15 ∧ (ℓ + m : ℝ) < 1.7e31 := by
  have hn := one_le_of_eq_palindromicRepdigitConcat hℓ hm hd₁_ge hsol
  have hℓF := ell_lt_tribonacciBoundF_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hℓmG := ell_add_m_lt_tribonacciBoundG_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hn_lin := index_lt_7_5572_mul_add_5_5_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol
  have hn_ub : (n : ℝ) < 1.3e32 :=
    lt_1_3e32_of_lt_boundG hn (hn_lin.trans (by linarith))
  exact ⟨hn_ub, hℓF.trans (tribonacciBoundF_lt_6_4e15_of_lt hn hn_ub),
    hℓmG.trans (tribonacciBoundG_lt_1_7e31_of_lt hn hn_ub)⟩

/-- Predicate-level corollary: if $T_n$ is a palindromic concatenation of two distinct repdigits,
then $n < 1.3 \times 10^{32}$. -/
theorem index_lt_1_3e32_of_isPalindromicRepdigitConcat {n : ℕ}
    (h : IsPalindromicRepdigitConcat (tribonacci n)) :
    (n : ℝ) < 1.3e32 := by
  obtain ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, _, hℓ, hm, hsol⟩ :=
    isPalindromicRepdigitConcat_iff_exists_eq.mp h
  exact (final_absolute_bounds_of_solution hℓ hm hd₁_ge hd₁_le hd₂_le hsol).1

end Papers.arxiv_2610_15770
