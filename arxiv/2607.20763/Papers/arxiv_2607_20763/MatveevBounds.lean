module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep
   Demirkol Ozkaya, Ilker Inam, "On a Diophantine Equation with Jacobsthal and Fibonacci
   Numbers", arXiv:2607.20763v1, https://arxiv.org/abs/2607.20763, DOI:
   https://doi.org/10.15672/hujms.1823402. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20763.Preliminaries

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Matveev Linear-Form Bounds and Upper Bound on $m$ (Lemma 4.2)

This module formalizes the three Binet decompositions and applications of Matveev's theorem
(`PaperLib.Real.mul_log_sub_log_lt_of_matveev`, derived from
`PaperLib.NumberField.matveev_linearForm_log`) in
Section 4 of `arXiv:2607.20763v1`, culminating in the explicit upper bound $m < 5.93 \times 10^{42}$
on all positive-integer solutions of $F_k F_l F_m = J_n$:

- Definitions and Binet-derived exponential upper bounds for the three multiplicative forms
  $\Lambda_1, \Lambda_2, \Lambda_3$ (`lambdaOne`, `lambdaTwo`, `lambdaThree`,
  `abs_lambdaOne_le`, `abs_lambdaTwo_lt`, `abs_lambdaThree_lt`).
- Nonvanishing of $\Lambda_1, \Lambda_2, \Lambda_3$ over $\mathbb{Q}(\varphi)$
  (`lambdaOne_ne_zero`, `lambdaTwo_ne_zero`, `lambdaThree_ne_zero`).
- Sequential Matveev bounds isolating $k \log \varphi$, $l \log \varphi$, and $m \log \varphi$
  (`stepOne_fib_index_bound`, `stepTwo_fib_index_bound`, `stepThree_fib_index_bound`).
- Proof of Lemma 4.2 (`max_index_lt_bound_of_le` and `max_index_lt_bound`): every positive-integer
  solution $(k, l, m, n)$ of $F_k F_l F_m = J_n$ satisfies $m < 5.93 \times 10^{42}$.

## Main declarations

- `lambdaOne`, `lambdaTwo`, `lambdaThree`: the three multiplicative linear forms minus one.
- `abs_lambdaOne_le`, `abs_lambdaTwo_lt`, `abs_lambdaThree_lt`: exponential Binet upper bounds.
- `lambdaOne_ne_zero`, `lambdaTwo_ne_zero`, `lambdaThree_ne_zero`: nonvanishing of $\Lambda_i$.
- `stepOne_fib_index_bound`, `stepTwo_fib_index_bound`, `stepThree_fib_index_bound`:
  sequential Matveev bounds on $k \log \varphi$, $l \log \varphi$, and $m \log \varphi$.
- `max_index_lt_bound_of_le`, `max_index_lt_bound`: Lemma 4.2 ($m < 5.93 \times 10^{42}$).

## Source correspondence

- `Hjms-arxiv.tex`: invoked via
  `PaperLib.Real.mul_log_sub_log_lt_of_matveev` (`PaperLib.NumberField.matveev_linearForm_log`)
  inside `stepOne_fib_index_bound`, `stepTwo_fib_index_bound`, `stepThree_fib_index_bound`.
- `Hjms-arxiv.tex`: `lambdaOne`, `lambdaOne_def`, `abs_lambdaOne_le`, `lambdaOne_ne_zero`.
- `Hjms-arxiv.tex`: `lambdaTwo`, `lambdaTwo_def`, `abs_lambdaTwo_lt`, `lambdaTwo_ne_zero`.
- `Hjms-arxiv.tex`: `lambdaThree`, `lambdaThree_def`, `abs_lambdaThree_lt`, `lambdaThree_ne_zero`.
- `Hjms-arxiv.tex`:
  `stepOne_fib_index_bound`, `stepTwo_fib_index_bound`, `stepThree_fib_index_bound`,
  `max_index_lt_bound_of_le`, `max_index_lt_bound`.

## Formalization Notes

Theorem 3.1 (`Hjms-arxiv.tex`, line 105) prints
$\Lambda := \alpha_1^{b_1}\cdots\alpha_t^{b_t}$ omitting `- 1`; the formalization invokes the
repaired Matveev form `PaperLib.Real.mulLinearFormSubOne` (`erratum_matveev_missing_sub_one` in
`MainTheorem.lean`). In Section 4 (`Hjms-arxiv.tex`, lines 108–109), the text also prints
$(k - l)\log\alpha$ for $(k - 1)\log\alpha$ in bounding $h(3F_k/5)$
(`erratum_stepTwo_height_exponent_typo`) and substitutes $4.23 \times 10^{24}$ after setting
$A_3'' = 4.25 \times 10^{24}(1 + \log(3m))^2$ (`erratum_stepThree_matveev_coeff_gt`), which is
repaired here using the admissible sharper parameters $A_1'' = 1.3863$ and $A_2'' = 0.4813$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_20763

/-! ### Definitions and Binet bounds for $\Lambda_1, \Lambda_2, \Lambda_3$ -/

/-- The first multiplicative form $\Lambda_1 = \frac{2^n \cdot 5\sqrt{5}}{3 \alpha^{k+l+m}} - 1$. -/
@[expose] noncomputable def lambdaOne (k l m n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) - 1

/-- Definitional equality for `lambdaOne`. -/
@[simp, grind =]
theorem lambdaOne_def (k l m n : ℕ) :
    lambdaOne k l m n =
      (2 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) - 1 := rfl

/-- The second multiplicative form $\Lambda_2 = 1 - \frac{2^n \alpha^{-(l+m)} \cdot 5}{3 F_k}$. -/
@[expose] noncomputable def lambdaTwo (k l m n : ℕ) : ℝ :=
  1 - (2 : ℝ) ^ n * Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) * 5 / (3 * (Nat.fib k : ℝ))

/-- Definitional equality for `lambdaTwo`. -/
@[simp, grind =]
theorem lambdaTwo_def (k l m n : ℕ) :
    lambdaTwo k l m n =
      1 - (2 : ℝ) ^ n * Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) * 5 / (3 * (Nat.fib k : ℝ)) := rfl

/-- The third multiplicative form
$\Lambda_3 = \frac{2^n \alpha^{-m} \sqrt{5}}{3 F_k F_l} - 1$. -/
@[expose] noncomputable def lambdaThree (k l m n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * Real.goldenRatio ^ (-(m : ℤ)) * Real.sqrt 5 /
    (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ)) - 1

/-- Definitional equality for `lambdaThree`. -/
@[simp, grind =]
theorem lambdaThree_def (k l m n : ℕ) :
    lambdaThree k l m n =
      (2 : ℝ) ^ n * Real.goldenRatio ^ (-(m : ℤ)) * Real.sqrt 5 /
        (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ)) - 1 := rfl

private lemma goldenConj_div_goldenRatio_pow (r : ℕ) :
    (Real.goldenConj / Real.goldenRatio) ^ r =
      (-1 : ℝ) ^ r * Real.goldenRatio ^ (-(2 * (r : ℤ))) := by
  have hdiv : Real.goldenConj / Real.goldenRatio = (-1 : ℝ) * Real.goldenRatio ^ (-2 : ℤ) := by
    have hconj : Real.goldenConj = -Real.goldenRatio⁻¹ := by
      linarith [Real.inv_goldenRatio]
    rw [hconj, div_eq_mul_inv, neg_mul, ← mul_inv, ← sq, zpow_neg,
      show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    ring
  rw [hdiv, mul_pow, ← zpow_natCast (Real.goldenRatio ^ (-2 : ℤ)), ← zpow_mul, neg_mul]

private lemma abs_goldenConj_div_goldenRatio_pow (r : ℕ) :
    |(Real.goldenConj / Real.goldenRatio) ^ r| = Real.goldenRatio ^ (-(2 * (r : ℤ))) := by
  rw [goldenConj_div_goldenRatio_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (zpow_pos Real.goldenRatio_pos _)]

private lemma fib_cast_eq_goldenRatio_pow_mul_sub (r : ℕ) :
    (Nat.fib r : ℝ) =
      Real.goldenRatio ^ r * (1 - (Real.goldenConj / Real.goldenRatio) ^ r) / Real.sqrt 5 := by
  rw [Real.coe_fib_eq]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  congr 1
  rw [mul_sub, mul_one, div_pow Real.goldenConj, mul_div_cancel₀ _ (pow_ne_zero r hφ)]

private lemma goldenRatio_zpow_le {a b : ℤ} (hab : a ≤ b) :
    Real.goldenRatio ^ a ≤ Real.goldenRatio ^ b :=
  zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le hab

private lemma sqrt_five_lt_bound : Real.sqrt 5 < (2.2361 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma one_point_six_one_eight_lt_goldenRatio : (1.618 : ℝ) < Real.goldenRatio := by
  have h5 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [Real.goldenRatio]
  linarith

/-- Binet upper bound $|\Lambda_1| \le 10.73 \cdot \alpha^{-2k}$ for $1 \le k \le l \le m$. -/
theorem abs_lambdaOne_le {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n)
    (hkl : k ≤ l) (hlm : l ≤ m) :
    |lambdaOne k l m n| ≤ 10.73 * Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
  obtain ⟨hk, _, _, _, heq⟩ := h
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
  set uk : ℝ := (Real.goldenConj / Real.goldenRatio) ^ k
  set ul : ℝ := (Real.goldenConj / Real.goldenRatio) ^ l
  set um : ℝ := (Real.goldenConj / Real.goldenRatio) ^ m
  have hprod_fib :
      (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) =
        Real.goldenRatio ^ (k + l + m) * ((1 - uk) * (1 - ul) * (1 - um)) / (5 * Real.sqrt 5) := by
    rw [fib_cast_eq_goldenRatio_pow_mul_sub k, fib_cast_eq_goldenRatio_pow_mul_sub l,
      fib_cast_eq_goldenRatio_pow_mul_sub m]
    have hsqrt3 : Real.sqrt 5 * Real.sqrt 5 * Real.sqrt 5 = 5 * Real.sqrt 5 := by
      have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      rw [h5]
    rw [pow_add, pow_add]
    calc
      Real.goldenRatio ^ k * (1 - uk) / Real.sqrt 5 *
          (Real.goldenRatio ^ l * (1 - ul) / Real.sqrt 5) *
          (Real.goldenRatio ^ m * (1 - um) / Real.sqrt 5)
        = (Real.goldenRatio ^ k * Real.goldenRatio ^ l * Real.goldenRatio ^ m) *
            ((1 - uk) * (1 - ul) * (1 - um)) / (Real.sqrt 5 * Real.sqrt 5 * Real.sqrt 5) := by ring
      _ = Real.goldenRatio ^ k * Real.goldenRatio ^ l * Real.goldenRatio ^ m *
            ((1 - uk) * (1 - ul) * (1 - um)) / (5 * Real.sqrt 5) := by rw [hsqrt3]
  have hcast :
      (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
    rw [← jacobsthal_eq_closed_form n]
    exact_mod_cast heq
  have hkey :
      (1 - uk) * (1 - ul) * (1 - um) =
        (2 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) -
          (-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) := by
    rw [hprod_fib] at hcast
    have hφ_pow_ne : Real.goldenRatio ^ (k + l + m) ≠ 0 := pow_ne_zero _ hφ.ne'
    have h5s_ne : (5 * Real.sqrt 5 : ℝ) ≠ 0 := by positivity
    field_simp [hφ_pow_ne, h5s_ne] at hcast ⊢
    linarith
  have hlam :
      lambdaOne k l m n =
        (-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) -
          uk - ul - um + uk * ul + uk * um + ul * um - uk * ul * um := by
    rw [lambdaOne_def]
    linarith [hkey, show (1 - uk) * (1 - ul) * (1 - um) =
      1 - uk - ul - um + uk * ul + uk * um + ul * um - uk * ul * um by ring]
  have h2k : Real.goldenRatio ^ (-(((k + l + m : ℕ) : ℤ))) ≤
      Real.goldenRatio ^ (-(2 * (k : ℤ))) :=
    goldenRatio_zpow_le (by omega)
  have huk : |uk| = Real.goldenRatio ^ (-(2 * (k : ℤ))) := abs_goldenConj_div_goldenRatio_pow k
  have hul : |ul| ≤ Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
    rw [abs_goldenConj_div_goldenRatio_pow]; exact goldenRatio_zpow_le (by omega)
  have hum : |um| ≤ Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
    rw [abs_goldenConj_div_goldenRatio_pow]; exact goldenRatio_zpow_le (by omega)
  have hukl : |uk * ul| ≤ Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
    rw [abs_mul, abs_goldenConj_div_goldenRatio_pow, abs_goldenConj_div_goldenRatio_pow,
      ← zpow_add₀ hφ.ne']
    exact goldenRatio_zpow_le (by omega)
  have hukm : |uk * um| ≤ Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
    rw [abs_mul, abs_goldenConj_div_goldenRatio_pow, abs_goldenConj_div_goldenRatio_pow,
      ← zpow_add₀ hφ.ne']
    exact goldenRatio_zpow_le (by omega)
  have hulm : |ul * um| ≤ Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
    rw [abs_mul, abs_goldenConj_div_goldenRatio_pow, abs_goldenConj_div_goldenRatio_pow,
      ← zpow_add₀ hφ.ne']
    exact goldenRatio_zpow_le (by omega)
  have huklm : |uk * ul * um| ≤ Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
    rw [abs_mul, abs_mul, abs_goldenConj_div_goldenRatio_pow, abs_goldenConj_div_goldenRatio_pow,
      abs_goldenConj_div_goldenRatio_pow, ← zpow_add₀ hφ.ne', ← zpow_add₀ hφ.ne']
    exact goldenRatio_zpow_le (by omega)
  have hfirst :
      |(-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m))| ≤
        (5 * Real.sqrt 5 / 3) * Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 5 * Real.sqrt 5),
      abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.goldenRatio ^ (k + l + m))]
    have heq_lhs :
        5 * Real.sqrt 5 / (3 * Real.goldenRatio ^ (k + l + m)) =
          (5 * Real.sqrt 5 / 3) * Real.goldenRatio ^ (-((k + l + m : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [heq_lhs]
    exact mul_le_mul_of_nonneg_left h2k (by positivity)
  have htri :
      |lambdaOne k l m n| ≤
        |(-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m))| +
          |uk| + |ul| + |um| + |uk * ul| + |uk * um| + |ul * um| + |uk * ul * um| := by
    rw [hlam]
    have h1 := abs_sub ((-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) -
      uk - ul - um + uk * ul + uk * um + ul * um) (uk * ul * um)
    have h2 := abs_add_le ((-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) -
      uk - ul - um + uk * ul + uk * um) (ul * um)
    have h3 := abs_add_le ((-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) -
      uk - ul - um + uk * ul) (uk * um)
    have h4 := abs_add_le ((-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) -
      uk - ul - um) (uk * ul)
    have h5 := abs_sub ((-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) -
      uk - ul) um
    have h6 := abs_sub ((-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m)) -
      uk) ul
    have h7 := abs_sub ((-1 : ℝ) ^ n * (5 * Real.sqrt 5) / (3 * Real.goldenRatio ^ (k + l + m))) uk
    linarith
  have hconst : 5 * Real.sqrt 5 / 3 + 7 ≤ (10.73 : ℝ) := by
    linarith [sqrt_five_lt_bound]
  have hsum :
      (5 * Real.sqrt 5 / 3 + 7) * Real.goldenRatio ^ (-(2 * (k : ℤ))) ≤
        10.73 * Real.goldenRatio ^ (-(2 * (k : ℤ))) :=
    mul_le_mul_of_nonneg_right hconst (zpow_nonneg hφ.le _)
  linarith

/-- Binet upper bound $|\Lambda_2| < 3.84 \cdot \alpha^{-2l}$ for $1 \le k$ and $l < m$. -/
theorem abs_lambdaTwo_lt {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n) (hlm : l < m) :
    |lambdaTwo k l m n| < 3.84 * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
  obtain ⟨hk, hl, _, _, heq⟩ := h
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hfk_pos : (1 : ℝ) ≤ (Nat.fib k : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hk
  set ul : ℝ := (Real.goldenConj / Real.goldenRatio) ^ l
  set um : ℝ := (Real.goldenConj / Real.goldenRatio) ^ m
  have hprod_fib :
      (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) =
        (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m) * ((1 - ul) * (1 - um)) / 5 := by
    rw [fib_cast_eq_goldenRatio_pow_mul_sub l, fib_cast_eq_goldenRatio_pow_mul_sub m]
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    rw [pow_add]
    calc
      (Nat.fib k : ℝ) * (Real.goldenRatio ^ l * (1 - ul) / Real.sqrt 5) *
          (Real.goldenRatio ^ m * (1 - um) / Real.sqrt 5)
        = (Nat.fib k : ℝ) * (Real.goldenRatio ^ l * Real.goldenRatio ^ m) *
            ((1 - ul) * (1 - um)) / (Real.sqrt 5 * Real.sqrt 5) := by ring
      _ = (Nat.fib k : ℝ) * (Real.goldenRatio ^ l * Real.goldenRatio ^ m) *
            ((1 - ul) * (1 - um)) / 5 := by rw [h5]
  have hcast :
      (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
    rw [← jacobsthal_eq_closed_form n]
    exact_mod_cast heq
  have hkey :
      (1 - ul) * (1 - um) =
        (2 : ℝ) ^ n * Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) * 5 / (3 * (Nat.fib k : ℝ)) -
          (-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m)) := by
    rw [hprod_fib] at hcast
    have hφ_pow_ne : Real.goldenRatio ^ (l + m) ≠ 0 := pow_ne_zero _ hφ.ne'
    have hfk_ne : (Nat.fib k : ℝ) ≠ 0 := by linarith
    have hzpow :
        Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) = (Real.goldenRatio ^ (l + m))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hzpow]
    field_simp [hφ_pow_ne, hfk_ne] at hcast ⊢
    linarith
  have hlam :
      lambdaTwo k l m n =
        ul + um - ul * um -
          (-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m)) := by
    rw [lambdaTwo_def]
    linarith [hkey, show (1 - ul) * (1 - um) = 1 - ul - um + ul * um by ring]
  have hul : |ul| = Real.goldenRatio ^ (-(2 * (l : ℤ))) := abs_goldenConj_div_goldenRatio_pow l
  have hum : |um| ≤ Real.goldenRatio ^ (-2 : ℤ) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
    rw [abs_goldenConj_div_goldenRatio_pow, ← zpow_add₀ hφ.ne']
    exact goldenRatio_zpow_le (by omega)
  have hulm : |ul * um| ≤ Real.goldenRatio ^ (-4 : ℤ) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
    rw [abs_mul, abs_goldenConj_div_goldenRatio_pow, abs_goldenConj_div_goldenRatio_pow,
      ← zpow_add₀ hφ.ne', ← zpow_add₀ hφ.ne']
    exact goldenRatio_zpow_le (by omega)
  have hlast :
      |(-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m))| ≤
        (5 / (3 * Real.goldenRatio)) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 5),
      abs_of_pos (by positivity : (0 : ℝ) < 3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m))]
    have hden_ge :
        3 * Real.goldenRatio * Real.goldenRatio ^ (2 * (l : ℤ)) ≤
          3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m) := by
      have hpow_ge :
          Real.goldenRatio * Real.goldenRatio ^ (2 * (l : ℤ)) ≤ Real.goldenRatio ^ (l + m) := by
        rw [← zpow_one_add₀ hφ.ne', ← zpow_natCast]
        exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
      have h1 : 3 * (Real.goldenRatio * Real.goldenRatio ^ (2 * (l : ℤ))) ≤
          3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m) := by
        calc
          3 * (Real.goldenRatio * Real.goldenRatio ^ (2 * (l : ℤ)))
              ≤ 3 * (Nat.fib k : ℝ) * (Real.goldenRatio * Real.goldenRatio ^ (2 * (l : ℤ))) := by
                nlinarith [mul_pos hφ (zpow_pos hφ (2 * (l : ℤ)))]
          _ ≤ 3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m) := by
                nlinarith
      linarith
    have hdiv :
        5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m)) ≤
          5 / (3 * Real.goldenRatio * Real.goldenRatio ^ (2 * (l : ℤ))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    have heq_rhs :
        5 / (3 * Real.goldenRatio * Real.goldenRatio ^ (2 * (l : ℤ))) =
          (5 / (3 * Real.goldenRatio)) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
      rw [zpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
      ring
    linarith
  have htri :
      |lambdaTwo k l m n| ≤
        |ul| + |um| + |ul * um| +
          |(-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m))| := by
    rw [hlam]
    have h1 := abs_sub (ul + um - ul * um)
      ((-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m)))
    have h2 := abs_sub (ul + um) (ul * um)
    have h3 := abs_add_le ul um
    linarith
  have hφ_gt : (1.618 : ℝ) < Real.goldenRatio := one_point_six_one_eight_lt_goldenRatio
  have hφ_m2 : Real.goldenRatio ^ (-2 : ℤ) < (0.382 : ℝ) := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
      inv_lt_comm₀ (pow_pos hφ 2) (by norm_num)]
    nlinarith
  have hφ_m4 : Real.goldenRatio ^ (-4 : ℤ) < (0.146 : ℝ) := by
    have hsq : Real.goldenRatio ^ (-4 : ℤ) = (Real.goldenRatio ^ (-2 : ℤ)) ^ 2 := by
      rw [← zpow_natCast (Real.goldenRatio ^ (-2 : ℤ)), ← zpow_mul]
      rfl
    rw [hsq]
    nlinarith [zpow_pos hφ (-2)]
  have h5_div : 5 / (3 * Real.goldenRatio) < (1.031 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hconst_lt :
      1 + Real.goldenRatio ^ (-2 : ℤ) + Real.goldenRatio ^ (-4 : ℤ) +
        5 / (3 * Real.goldenRatio) < (3.84 : ℝ) := by
    linarith
  calc
    |lambdaTwo k l m n|
        ≤ (1 + Real.goldenRatio ^ (-2 : ℤ) + Real.goldenRatio ^ (-4 : ℤ) +
            5 / (3 * Real.goldenRatio)) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
          linarith
    _ < 3.84 * Real.goldenRatio ^ (-(2 * (l : ℤ))) :=
          mul_lt_mul_of_pos_right hconst_lt (zpow_pos hφ _)

/-- Binet upper bound $|\Lambda_3| < 1.125 \cdot \alpha^{-m}$ for $1 \le k, l$ and $3 \le m$. -/
theorem abs_lambdaThree_lt {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n) (hm3 : 3 ≤ m) :
    |lambdaThree k l m n| < 1.125 * Real.goldenRatio ^ (-(m : ℤ)) := by
  obtain ⟨hk, hl, _, _, heq⟩ := h
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hfk_pos : (1 : ℝ) ≤ (Nat.fib k : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hk
  have hfl_pos : (1 : ℝ) ≤ (Nat.fib l : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hl
  set um : ℝ := (Real.goldenConj / Real.goldenRatio) ^ m
  have hprod_fib :
      (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) =
        (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m * (1 - um) / Real.sqrt 5 := by
    rw [fib_cast_eq_goldenRatio_pow_mul_sub m]
    ring
  have hcast :
      (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
    rw [← jacobsthal_eq_closed_form n]
    exact_mod_cast heq
  have hkey :
      1 - um =
        (2 : ℝ) ^ n * Real.goldenRatio ^ (-(m : ℤ)) * Real.sqrt 5 /
            (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ)) -
          (-1 : ℝ) ^ n * Real.sqrt 5 /
            (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m) := by
    rw [hprod_fib] at hcast
    have hφ_pow_ne : Real.goldenRatio ^ m ≠ 0 := pow_ne_zero _ hφ.ne'
    have hfk_ne : (Nat.fib k : ℝ) ≠ 0 := by linarith
    have hfl_ne : (Nat.fib l : ℝ) ≠ 0 := by linarith
    have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
    have hzpow : Real.goldenRatio ^ (-(m : ℤ)) = (Real.goldenRatio ^ m)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hzpow]
    field_simp [hφ_pow_ne, hfk_ne, hfl_ne, hsqrt_ne] at hcast ⊢
    linarith
  have hlam :
      lambdaThree k l m n =
        (-1 : ℝ) ^ n * Real.sqrt 5 /
            (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m) - um := by
    rw [lambdaThree_def]
    linarith
  have hum : |um| ≤ Real.goldenRatio ^ (-3 : ℤ) * Real.goldenRatio ^ (-(m : ℤ)) := by
    rw [abs_goldenConj_div_goldenRatio_pow, ← zpow_add₀ hφ.ne']
    exact goldenRatio_zpow_le (by omega)
  have hfirst :
      |(-1 : ℝ) ^ n * Real.sqrt 5 /
          (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m)| ≤
        (Real.sqrt 5 / 3) * Real.goldenRatio ^ (-(m : ℤ)) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 5),
      abs_of_pos (by positivity :
        (0 : ℝ) < 3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m)]
    have hden_ge :
        3 * Real.goldenRatio ^ m ≤
          3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m := by
      have h1 : (1 : ℝ) ≤ (Nat.fib k : ℝ) * (Nat.fib l : ℝ) := by nlinarith
      nlinarith [pow_pos hφ m]
    have hdiv :
        Real.sqrt 5 / (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m) ≤
          Real.sqrt 5 / (3 * Real.goldenRatio ^ m) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have heq_rhs :
        Real.sqrt 5 / (3 * Real.goldenRatio ^ m) =
          (Real.sqrt 5 / 3) * Real.goldenRatio ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    linarith
  have htri :
      |lambdaThree k l m n| ≤
        |(-1 : ℝ) ^ n * Real.sqrt 5 /
          (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m)| + |um| := by
    rw [hlam]
    exact abs_sub _ _
  have hφ_gt : (1.618 : ℝ) < Real.goldenRatio := one_point_six_one_eight_lt_goldenRatio
  have hφ_m3 : Real.goldenRatio ^ (-3 : ℤ) < (0.237 : ℝ) := by
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast,
      inv_lt_comm₀ (pow_pos hφ 3) (by norm_num)]
    have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
      calc
        Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio := by ring
        _ = (Real.goldenRatio + 1) * Real.goldenRatio := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
        _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring
    linarith
  have hconst_lt : Real.sqrt 5 / 3 + Real.goldenRatio ^ (-3 : ℤ) < (1.125 : ℝ) := by
    linarith [sqrt_five_lt_bound]
  calc
    |lambdaThree k l m n|
        ≤ (Real.sqrt 5 / 3 + Real.goldenRatio ^ (-3 : ℤ)) * Real.goldenRatio ^ (-(m : ℤ)) := by
          linarith
    _ < 1.125 * Real.goldenRatio ^ (-(m : ℤ)) :=
          mul_lt_mul_of_pos_right hconst_lt (zpow_pos hφ _)

/-! ### Nonvanishing of $\Lambda_1, \Lambda_2, \Lambda_3$ -/

/-- Nonvanishing $\Lambda_1 \ne 0$ for all positive indices $k, l, m, n$. -/
theorem lambdaOne_ne_zero {k l m n : ℕ} (hk : 0 < k) :
    lambdaOne k l m n ≠ 0 := by
  intro h0
  rw [lambdaOne_def, sub_eq_zero] at h0
  have hden_ne : (3 * Real.goldenRatio ^ (k + l + m) : ℝ) ≠ 0 := by
    positivity [Real.goldenRatio_pos]
  have hmul : (2 : ℝ) ^ n * (5 * Real.sqrt 5) = 3 * Real.goldenRatio ^ (k + l + m) := by
    simpa using (div_eq_iff hden_ne).mp h0
  have hcontra :
      ((3 : ℚ) : ℝ) * Real.goldenRatio ^ (k + l + m) =
        (((5 * (2 : ℚ) ^ n : ℚ) : ℝ)) * Real.sqrt 5 := by
    push_cast
    linarith
  exact rat_mul_goldenRatio_pow_ne_ratCast_mul_sqrt_five (by norm_num : (3 : ℚ) ≠ 0)
    (by omega : 1 ≤ k + l + m) hcontra

/-- Nonvanishing $\Lambda_2 \ne 0$ for all positive indices $k, l, m, n$. -/
theorem lambdaTwo_ne_zero {k l m n : ℕ} (hk : 0 < k) (hl : 0 < l) :
    lambdaTwo k l m n ≠ 0 := by
  intro h0
  rw [lambdaTwo_def, sub_eq_zero] at h0
  have hfk_pos : 0 < Nat.fib k := Nat.fib_pos.mpr hk
  have hden_ne : (3 * (Nat.fib k : ℝ) : ℝ) ≠ 0 := by positivity
  have hmul : (2 : ℝ) ^ n * Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) * 5 =
      3 * (Nat.fib k : ℝ) := by
    simpa using (div_eq_iff hden_ne).mp h0.symm
  have hφ_pow_ne : Real.goldenRatio ^ (l + m) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hmul2 :
      (((3 * (Nat.fib k : ℚ) : ℚ) : ℝ)) * Real.goldenRatio ^ (l + m) =
        (((5 * (2 : ℚ) ^ n : ℚ) : ℝ)) := by
    have hzpow : Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) * Real.goldenRatio ^ (l + m) = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ hφ_pow_ne]
    push_cast
    calc
      3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + m)
          = (2 : ℝ) ^ n * Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) * 5 *
              Real.goldenRatio ^ (l + m) := by rw [hmul]
      _ = 5 * (2 : ℝ) ^ n *
            (Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) * Real.goldenRatio ^ (l + m)) := by ring
      _ = 5 * (2 : ℝ) ^ n := by rw [hzpow, mul_one]
  exact rat_mul_goldenRatio_pow_ne_ratCast
    (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hfk_pos.ne'))
    (by omega : 1 ≤ l + m) hmul2

/-- Nonvanishing $\Lambda_3 \ne 0$ for all positive indices $k, l, m, n$. -/
theorem lambdaThree_ne_zero {k l m n : ℕ} (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) :
    lambdaThree k l m n ≠ 0 := by
  intro h0
  rw [lambdaThree_def, sub_eq_zero] at h0
  have hfk_pos : 0 < Nat.fib k := Nat.fib_pos.mpr hk
  have hfl_pos : 0 < Nat.fib l := Nat.fib_pos.mpr hl
  have hden_ne : (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) : ℝ) ≠ 0 := by positivity
  have hmul : (2 : ℝ) ^ n * Real.goldenRatio ^ (-(m : ℤ)) * Real.sqrt 5 =
      3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) := by
    simpa using (div_eq_iff hden_ne).mp h0
  have hφ_pow_ne : Real.goldenRatio ^ m ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hmul2 :
      (((3 * (Nat.fib k : ℚ) * (Nat.fib l : ℚ) : ℚ) : ℝ)) * Real.goldenRatio ^ m =
        ((((2 : ℚ) ^ n : ℚ) : ℝ)) * Real.sqrt 5 := by
    have hzpow : Real.goldenRatio ^ (-(m : ℤ)) * Real.goldenRatio ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ hφ_pow_ne]
    push_cast
    calc
      3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * Real.goldenRatio ^ m
          = (2 : ℝ) ^ n * Real.goldenRatio ^ (-(m : ℤ)) * Real.sqrt 5 *
              Real.goldenRatio ^ m := by rw [hmul]
      _ = (2 : ℝ) ^ n * (Real.goldenRatio ^ (-(m : ℤ)) * Real.goldenRatio ^ m) *
            Real.sqrt 5 := by ring
      _ = (2 : ℝ) ^ n * Real.sqrt 5 := by rw [hzpow, mul_one]
  exact rat_mul_goldenRatio_pow_ne_ratCast_mul_sqrt_five
    (mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hfk_pos.ne'))
      (Nat.cast_ne_zero.mpr hfl_pos.ne')) hm hmul2

/-! ### Sequential applications of Matveev's theorem and Lemma 4.2 -/

private lemma three_rpow_four_point_five_lt : (3 : ℝ) ^ (4.5 : ℝ) < 140.296116 := by
  have hsq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 = 19683 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpos : 0 ≤ (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_nonneg (by norm_num) _
  nlinarith

private lemma matveev_prefactor_lt :
    1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 * (1 + Real.log 2) <
      969741354000 := by
  have h1 : (3 : ℝ) ^ (4.5 : ℝ) < 140.296116 := three_rpow_four_point_five_lt
  have h2 : 1 + Real.log 2 < 1.6931471808 := by linarith [log_two_lt]
  have h3 : 0 < 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  nlinarith

private lemma log_fifteen_lt : Real.log 15 < 2.71 := by
  have h15 : (15 : ℝ) = 3 * 5 := by norm_num
  rw [h15, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_three_sqrt_five_lt : Real.log (3 * Real.sqrt 5) < 1.91 := by
  have h5 : Real.log (Real.sqrt 5) = Real.log 5 / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
    ring
  rw [Real.log_mul (by norm_num) (by positivity), h5]
  linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_one_two_five_lt : Real.log 125 < 4.83 := by
  have h125 : (125 : ℝ) = 5 ^ 3 := by norm_num
  rw [h125, Real.log_pow]
  push_cast
  linarith [Real.log_five_lt_d9]

private lemma goldenField_height_bound_two {c₀ : ℝ} (hc₀ : 1.3863 ≤ c₀) :
    max ((Module.finrank ℚ goldenField : ℝ) * NumberField.absLogHeight₁ (2 : ℝ))
      (max |Real.log 2| 0.16) ≤ c₀ := by
  rw [finrank_goldenField, Nat.cast_ofNat, two_mul_absLogHeight₁_two,
    abs_of_pos (Real.log_pos one_lt_two)]
  refine max_le ?_ (max_le ?_ (by linarith))
  · linarith [log_two_lt]
  · linarith [log_two_lt]

private lemma goldenField_height_bound_goldenRatio {c₁ : ℝ} (hc₁ : 0.4813 ≤ c₁) :
    max ((Module.finrank ℚ goldenField : ℝ) * NumberField.absLogHeight₁ Real.goldenRatio)
      (max |Real.log Real.goldenRatio| 0.16) ≤ c₁ := by
  rw [finrank_goldenField, Nat.cast_ofNat, two_mul_absLogHeight₁_goldenRatio,
    abs_of_pos (Real.log_pos Real.one_lt_goldenRatio)]
  refine max_le ?_ (max_le ?_ (by linarith))
  · linarith [log_goldenRatio_lt]
  · linarith [log_goldenRatio_lt]

private lemma fin3_matveev_height_bound {γ : Fin 3 → goldenField} {c₀ c₁ A₂ : ℝ}
    (hγ₀ : (γ 0 : ℝ) = 2) (hγ₁ : (γ 1 : ℝ) = Real.goldenRatio)
    (hc₀ : 1.3863 ≤ c₀) (hc₁ : 0.4813 ≤ c₁)
    (hA₂ :
      max (2 * NumberField.absLogHeight₁ (γ 2 : ℝ))
        (max |Real.log (γ 2 : ℝ)| 0.16) ≤ A₂) :
    ∀ i : Fin 3,
      max ((Module.finrank ℚ goldenField : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ ![c₀, c₁, A₂] i := by
  intro i
  fin_cases i
  · simpa [hγ₀] using goldenField_height_bound_two hc₀
  · simpa [hγ₁] using goldenField_height_bound_goldenRatio hc₁
  · change max ((Module.finrank ℚ goldenField : ℝ) * NumberField.absLogHeight₁ (γ 2 : ℝ))
      (max |Real.log (γ 2 : ℝ)| 0.16) ≤ A₂
    rw [finrank_goldenField, Nat.cast_ofNat]
    exact hA₂

/-- First Matveev bound: $k \log \varphi < 1.596 \times 10^{12} (1 + \log(3m))$ for
$1 \le k \le l \le m$. -/
theorem stepOne_fib_index_bound {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n)
    (hkl : k ≤ l) (hlm : l ≤ m) :
    (k : ℝ) * Real.log Real.goldenRatio <
      1.596 * 10 ^ 12 * (1 + Real.log (3 * (m : ℝ))) := by
  obtain ⟨hk, hl, hm, hn, heq⟩ := h
  have : FiniteDimensional ℚ goldenField := finiteDimensional_goldenField
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  let γ₀ : goldenField := ⟨2, goldenField.algebraMap_mem 2⟩
  let γ₁ : goldenField :=
    ⟨Real.goldenRatio, IntermediateField.mem_adjoin_simple_self ℚ Real.goldenRatio⟩
  let γ₂ : goldenField :=
    ⟨5 * Real.sqrt 5 / 3, goldenField.div_mem
      (goldenField.mul_mem (goldenField.algebraMap_mem 5) sqrt_five_mem_goldenField)
      (goldenField.algebraMap_mem 3)⟩
  let γ : Fin 3 → goldenField := ![γ₀, γ₁, γ₂]
  let b : Fin 3 → ℤ := ![(n : ℤ), -((k + l + m : ℕ) : ℤ), 1]
  let A : Fin 3 → ℝ := ![1.39, 0.49, 4.83]
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i; fin_cases i
    · change (0 : ℝ) < 2; norm_num
    · exact hφ
    · change 0 < 5 * Real.sqrt 5 / 3; positivity
  have hmul_eq :
      PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) = lambdaOne k l m n := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three, lambdaOne_def]
    change (2 : ℝ) ^ (n : ℤ) * Real.goldenRatio ^ (-((k + l + m : ℕ) : ℤ)) *
        (5 * Real.sqrt 5 / 3) ^ (1 : ℤ) - 1 = _
    rw [zpow_natCast, zpow_neg, zpow_natCast, zpow_one]
    ring
  have hΛ : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hmul_eq]; exact lambdaOne_ne_zero hk
  have hn_le_sum : n ≤ k + l + m := by
    have hub := (index_linear_bounds ⟨hk, hl, hm, hn, heq⟩).2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hratio : Real.log Real.goldenRatio / Real.log 2 < 1 := by
      rw [div_lt_iff₀ hlog2]; linarith [log_goldenRatio_lt, log_two_gt]
    have hsum_nn : (0 : ℝ) ≤ ((k + l + m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hn_lt : (n : ℝ) < ((k + l + m : ℕ) : ℝ) := by nlinarith
    exact (Nat.cast_lt.mp hn_lt).le
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ ((k + l + m : ℕ) : ℝ) := by
    intro i; fin_cases i
    · change |(((n : ℤ) : ℝ))| ≤ ((k + l + m : ℕ) : ℝ)
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hn_le_sum
    · change |(((-((k + l + m : ℕ) : ℤ)) : ℤ) : ℝ)| ≤ ((k + l + m : ℕ) : ℝ)
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    · change |((1 : ℤ) : ℝ)| ≤ ((k + l + m : ℕ) : ℝ)
      rw [Int.cast_one, abs_one]
      exact_mod_cast (by omega : 1 ≤ k + l + m)
  have hA₂ :
      max (2 * NumberField.absLogHeight₁ (γ 2 : ℝ))
        (max |Real.log (γ 2 : ℝ)| 0.16) ≤ 4.83 := by
    change max (2 * NumberField.absLogHeight₁ (5 * Real.sqrt 5 / 3))
      (max |Real.log (5 * Real.sqrt 5 / 3)| 0.16) ≤ 4.83
    rw [two_mul_absLogHeight₁_five_sqrt_five_div_three]
    have hgt1 : 1 < 5 * Real.sqrt 5 / 3 := by
      have h5 : 1 < Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hlt125 : 5 * Real.sqrt 5 / 3 < 125 := by linarith [sqrt_five_lt_bound]
    rw [abs_of_pos (Real.log_pos hgt1)]
    refine max_le log_one_two_five_lt.le (max_le ?_ (by norm_num))
    exact (Real.log_lt_log (by positivity) hlt125).le.trans log_one_two_five_lt.le
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ goldenField : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i :=
    fin3_matveev_height_bound rfl rfl (by norm_num) (by norm_num) hA₂
  have hub :
      |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| ≤
        10.73 * Real.goldenRatio ^ (-(2 * (k : ℝ))) := by
    rw [hmul_eq]
    have h1 := abs_lambdaOne_le ⟨hk, hl, hm, hn, heq⟩ hkl hlm
    have hrpow : Real.goldenRatio ^ (-(2 * (k : ℤ))) = Real.goldenRatio ^ (-(2 * (k : ℝ))) := by
      rw [show -(2 * (k : ℝ)) = ((-(2 * (k : ℤ)) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast]
    rwa [← hrpow]
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev goldenField hγ_pos hΛ hB hA
    (by norm_num : (0 : ℝ) < 10.73) hφ hub
  have hprod_val : ∏ i : Fin 3, A i = 1.39 * (0.49 * 4.83) := by
    rw [Fin.prod_univ_three]
    change (1.39 : ℝ) * 0.49 * 4.83 = 1.39 * (0.49 * 4.83)
    ring
  rw [finrank_goldenField, PaperLib.Real.matveevLowerBoundRHS_def, hprod_val] at hmat
  push_cast at hmat
  have hlog_sum_le :
      Real.log ((k + l + m : ℕ) : ℝ) ≤ Real.log (3 * (m : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast (by omega : k + l + m ≤ 3 * m)
  have hprod_A : (1.39 : ℝ) * (0.49 * 4.83) = 3.289713 := by norm_num
  have hrhs_lt :
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
          (1 + Real.log 2) * (1 + Real.log ((k + l + m : ℕ) : ℝ)) * (1.39 * (0.49 * 4.83)) <
        3.191 * 10 ^ 12 * (1 + Real.log (3 * (m : ℝ))) := by
    have hpre := matveev_prefactor_lt
    have h1 :
        1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
            (1 + Real.log 2) * (1.39 * (0.49 * 4.83)) < 3.191 * 10 ^ 12 := by
      rw [hprod_A]
      nlinarith
    have h1log3m_pos : 0 < 1 + Real.log (3 * (m : ℝ)) := by
      have : 1 ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * m)
      linarith [Real.log_nonneg this]
    calc
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
          (1 + Real.log 2) * (1 + Real.log ((k + l + m : ℕ) : ℝ)) * (1.39 * (0.49 * 4.83))
        = (1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
            (1 + Real.log 2) * (1.39 * (0.49 * 4.83))) * (1 + Real.log ((k + l + m : ℕ) : ℝ)) := by
          ring
      _ ≤ (1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
            (1 + Real.log 2) * (1.39 * (0.49 * 4.83))) * (1 + Real.log (3 * (m : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < 3.191 * 10 ^ 12 * (1 + Real.log (3 * (m : ℝ))) :=
          mul_lt_mul_of_pos_right h1 h1log3m_pos
  have hlog1073 : Real.log 10.73 ≤ 9.73 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10.73)]
  have h1log3m_ge1 : 1 ≤ 1 + Real.log (3 * (m : ℝ)) := by
    have : 1 ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * m)
    linarith [Real.log_nonneg this]
  have h2k_lt : 2 * (k : ℝ) * Real.log Real.goldenRatio <
      3.192 * 10 ^ 12 * (1 + Real.log (3 * (m : ℝ))) := by
    have hmat' : 2 * (k : ℝ) * Real.log Real.goldenRatio - Real.log 10.73 <
        3.191 * 10 ^ 12 * (1 + Real.log (3 * (m : ℝ))) := by
      have hcast_eq : (((k : ℝ) + (l : ℝ) + (m : ℝ))) = ((k + l + m : ℕ) : ℝ) := by push_cast; ring
      rw [hcast_eq] at hmat
      exact hmat.trans hrhs_lt
    linarith
  linarith

private lemma abs_lambdaTwo_le_general {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n)
    (hlm : l ≤ m) :
    |lambdaTwo k l m n| ≤ 4.05 * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
  rcases eq_or_lt_of_le hlm with rfl | hlt
  · obtain ⟨hk, hl, _, _, heq⟩ := h
    have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have hfk_pos : (1 : ℝ) ≤ (Nat.fib k : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hk
    set ul : ℝ := (Real.goldenConj / Real.goldenRatio) ^ l
    have hprod_fib :
        (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib l : ℝ) =
          (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l) * ((1 - ul) * (1 - ul)) / 5 := by
      rw [fib_cast_eq_goldenRatio_pow_mul_sub l]
      have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      rw [pow_add]
      calc
        (Nat.fib k : ℝ) * (Real.goldenRatio ^ l * (1 - ul) / Real.sqrt 5) *
            (Real.goldenRatio ^ l * (1 - ul) / Real.sqrt 5)
          = (Nat.fib k : ℝ) * (Real.goldenRatio ^ l * Real.goldenRatio ^ l) *
              ((1 - ul) * (1 - ul)) / (Real.sqrt 5 * Real.sqrt 5) := by ring
        _ = (Nat.fib k : ℝ) * (Real.goldenRatio ^ l * Real.goldenRatio ^ l) *
              ((1 - ul) * (1 - ul)) / 5 := by rw [h5]
    have hcast :
        (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib l : ℝ) = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
      rw [← jacobsthal_eq_closed_form n]
      exact_mod_cast heq
    have hkey :
        (1 - ul) * (1 - ul) =
          (2 : ℝ) ^ n * Real.goldenRatio ^ (-((l + l : ℕ) : ℤ)) * 5 / (3 * (Nat.fib k : ℝ)) -
            (-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l)) := by
      rw [hprod_fib] at hcast
      have hφ_pow_ne : Real.goldenRatio ^ (l + l) ≠ 0 := pow_ne_zero _ hφ.ne'
      have hfk_ne : (Nat.fib k : ℝ) ≠ 0 := by linarith
      have hzpow :
          Real.goldenRatio ^ (-((l + l : ℕ) : ℤ)) = (Real.goldenRatio ^ (l + l))⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      rw [hzpow]
      field_simp [hφ_pow_ne, hfk_ne] at hcast ⊢
      linarith
    have hlam :
        lambdaTwo k l l n =
          ul + ul - ul * ul -
            (-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l)) := by
      rw [lambdaTwo_def]
      linarith [hkey, show (1 - ul) * (1 - ul) = 1 - ul - ul + ul * ul by ring]
    have hul : |ul| = Real.goldenRatio ^ (-(2 * (l : ℤ))) := abs_goldenConj_div_goldenRatio_pow l
    have hulm : |ul * ul| ≤ Real.goldenRatio ^ (-2 : ℤ) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
      rw [abs_mul, abs_goldenConj_div_goldenRatio_pow, ← zpow_add₀ hφ.ne', ← zpow_add₀ hφ.ne']
      exact goldenRatio_zpow_le (by omega)
    have hlast :
        |(-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l))| ≤
          (5 / 3) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (by positivity : (0 : ℝ) < 3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l))]
      have hpow_eq : Real.goldenRatio ^ (l + l) = Real.goldenRatio ^ (2 * (l : ℤ)) := by
        rw [← zpow_natCast]; congr 1; push_cast; ring
      rw [hpow_eq]
      have hden_ge : 3 * Real.goldenRatio ^ (2 * (l : ℤ)) ≤
          3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (2 * (l : ℤ)) := by
        nlinarith [zpow_pos hφ (2 * (l : ℤ))]
      have hdiv :
          5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (2 * (l : ℤ))) ≤
            5 / (3 * Real.goldenRatio ^ (2 * (l : ℤ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
      have heq_rhs :
          5 / (3 * Real.goldenRatio ^ (2 * (l : ℤ))) =
            (5 / 3) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
        rw [zpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      linarith
    have htri :
        |lambdaTwo k l l n| ≤
          |ul| + |ul| + |ul * ul| +
            |(-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l))| := by
      rw [hlam]
      have h1 := abs_sub (ul + ul - ul * ul)
        ((-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l)))
      have h2 := abs_sub (ul + ul) (ul * ul)
      have h3 := abs_add_le ul ul
      linarith
    have hφ_gt : (1.618 : ℝ) < Real.goldenRatio := one_point_six_one_eight_lt_goldenRatio
    have hφ_m2 : Real.goldenRatio ^ (-2 : ℤ) < (0.382 : ℝ) := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
        inv_lt_comm₀ (pow_pos hφ 2) (by norm_num)]
      nlinarith
    have hconst_le : 1 + 1 + Real.goldenRatio ^ (-2 : ℤ) + 5 / 3 ≤ (4.05 : ℝ) := by linarith
    calc
      |lambdaTwo k l l n|
          ≤ (1 + 1 + Real.goldenRatio ^ (-2 : ℤ) + 5 / 3) *
              Real.goldenRatio ^ (-(2 * (l : ℤ))) := by linarith
      _ ≤ 4.05 * Real.goldenRatio ^ (-(2 * (l : ℤ))) :=
          mul_le_mul_of_nonneg_right hconst_le (zpow_nonneg hφ.le _)
  · exact (abs_lambdaTwo_lt h hlt).le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg Real.goldenRatio_pos.le _))

/-- Second Matveev bound: $l \log \varphi < 1.06 \times 10^{24} (1 + \log(3m))^2$ for
$1 \le k \le l \le m$. -/
theorem stepTwo_fib_index_bound {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n)
    (hkl : k ≤ l) (hlm : l ≤ m) :
    (l : ℝ) * Real.log Real.goldenRatio <
      1.06 * 10 ^ 24 * (1 + Real.log (3 * (m : ℝ))) ^ 2 := by
  obtain ⟨hk, hl, hm, hn, heq⟩ := h
  have : FiniteDimensional ℚ goldenField := finiteDimensional_goldenField
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hfk_pos : 0 < Nat.fib k := Nat.fib_pos.mpr hk
  let γ₀ : goldenField := ⟨2, goldenField.algebraMap_mem 2⟩
  let γ₁ : goldenField :=
    ⟨Real.goldenRatio, IntermediateField.mem_adjoin_simple_self ℚ Real.goldenRatio⟩
  let γ₂ : goldenField :=
    ⟨3 * (Nat.fib k : ℝ) / 5, goldenField.div_mem
      (goldenField.mul_mem (goldenField.algebraMap_mem 3) (goldenField.algebraMap_mem (Nat.fib k)))
      (goldenField.algebraMap_mem 5)⟩
  let γ : Fin 3 → goldenField := ![γ₀, γ₁, γ₂]
  let b : Fin 3 → ℤ := ![(n : ℤ), -((l + m : ℕ) : ℤ), -1]
  let A₂ : ℝ := 3.193 * 10 ^ 12 * (1 + Real.log (3 * (m : ℝ)))
  let A : Fin 3 → ℝ := ![1.39, 0.49, A₂]
  have h1log3m_ge1 : 1 ≤ 1 + Real.log (3 * (m : ℝ)) := by
    have : 1 ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * m)
    linarith [Real.log_nonneg this]
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i; fin_cases i
    · change (0 : ℝ) < 2; norm_num
    · exact hφ
    · change 0 < 3 * (Nat.fib k : ℝ) / 5; positivity
  have hmul_eq :
      PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) = -lambdaTwo k l m n := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three, lambdaTwo_def]
    change (2 : ℝ) ^ (n : ℤ) * Real.goldenRatio ^ (-((l + m : ℕ) : ℤ)) *
        (3 * (Nat.fib k : ℝ) / 5) ^ (-1 : ℤ) - 1 = _
    rw [zpow_natCast, zpow_neg_one]
    have hfk_ne : (Nat.fib k : ℝ) ≠ 0 := by positivity
    field_simp [hfk_ne]
    ring
  have hΛ : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hmul_eq]; exact neg_ne_zero.mpr (lambdaTwo_ne_zero hk hl)
  have hn_lt_3m : n < 3 * m := index_lt_three_mul ⟨hk, hl, hm, hn, heq⟩ hkl hlm
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ 3 * (m : ℝ) := by
    intro i; fin_cases i
    · change |((n : ℤ) : ℝ)| ≤ 3 * (m : ℝ)
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hn_lt_3m.le
    · change |((-((l + m : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 3 * (m : ℝ)
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : l + m ≤ 3 * m)
    · change |((-1 : ℤ) : ℝ)| ≤ 3 * (m : ℝ)
      rw [Int.cast_neg, Int.cast_one, abs_neg, abs_one]
      exact_mod_cast (by omega : 1 ≤ 3 * m)
  have hk_step := stepOne_fib_index_bound ⟨hk, hl, hm, hn, heq⟩ hkl hlm
  have hA₂ :
      max (2 * NumberField.absLogHeight₁ (γ 2 : ℝ))
        (max |Real.log (γ 2 : ℝ)| 0.16) ≤ A₂ := by
    change max (2 * NumberField.absLogHeight₁ (3 * (Nat.fib k : ℝ) / 5))
      (max |Real.log (3 * (Nat.fib k : ℝ) / 5)| 0.16) ≤ A₂
    have hht := two_mul_absLogHeight₁_three_fib_div_five hk
    have hlogφ_nn : 0 ≤ Real.log Real.goldenRatio := (Real.log_pos Real.one_lt_goldenRatio).le
    have hht_le_A₂ : 2 * NumberField.absLogHeight₁ (3 * (Nat.fib k : ℝ) / 5) ≤ A₂ := by
      dsimp [A₂]
      have h15 : 2 * Real.log 15 < 5.42 := by linarith [log_fifteen_lt]
      have hk_sub :
          ((k : ℝ) - 1) * Real.log Real.goldenRatio ≤ (k : ℝ) * Real.log Real.goldenRatio := by
        nlinarith
      nlinarith
    have hlog_abs_le : |Real.log (3 * (Nat.fib k : ℝ) / 5)| ≤ A₂ := by
      have hfk_ge1 : (1 : ℝ) ≤ (Nat.fib k : ℝ) := by exact_mod_cast hfk_pos
      have hfk_le := fib_cast_le_goldenRatio_zpow_sub_one hk
      rcases le_or_gt 1 (3 * (Nat.fib k : ℝ) / 5) with hge1 | hlt1
      · rw [abs_of_nonneg (Real.log_nonneg hge1)]
        have hle15 : 3 * (Nat.fib k : ℝ) / 5 ≤ 15 * Real.goldenRatio ^ ((k : ℤ) - 1) := by
          have hpow_ge1 : (1 : ℝ) ≤ Real.goldenRatio ^ ((k : ℤ) - 1) := by
            have hnn : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
            obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hnn
            rw [hr, zpow_natCast]
            exact one_le_pow₀ Real.one_lt_goldenRatio.le
          nlinarith
        have hlog_le :
            Real.log (3 * (Nat.fib k : ℝ) / 5) ≤
              Real.log 15 + ((k : ℝ) - 1) * Real.log Real.goldenRatio := by
          calc
            Real.log (3 * (Nat.fib k : ℝ) / 5)
                ≤ Real.log (15 * Real.goldenRatio ^ ((k : ℤ) - 1)) :=
                  Real.log_le_log (by positivity) hle15
            _ = Real.log 15 + ((k : ℝ) - 1) * Real.log Real.goldenRatio := by
                  rw [Real.log_mul (by norm_num) (zpow_ne_zero _ hφ.ne'),
                    Real.log_zpow, Int.cast_sub, Int.cast_natCast, Int.cast_one]
        have h15 : Real.log 15 < 2.71 := log_fifteen_lt
        have hk_sub :
            ((k : ℝ) - 1) * Real.log Real.goldenRatio ≤ (k : ℝ) * Real.log Real.goldenRatio := by
          nlinarith
        dsimp [A₂]; nlinarith
      · rw [abs_of_neg (Real.log_neg (by positivity) hlt1), ← Real.log_inv]
        have hinv_le : (3 * (Nat.fib k : ℝ) / 5)⁻¹ ≤ 5 / 3 := by
          rw [inv_div]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have hlog_inv : Real.log ((3 * (Nat.fib k : ℝ) / 5)⁻¹) ≤ Real.log 15 :=
          Real.log_le_log (by positivity) (hinv_le.trans (by norm_num))
        dsimp [A₂]
        nlinarith [log_fifteen_lt]
    have h016 : (0.16 : ℝ) ≤ A₂ := by dsimp [A₂]; nlinarith
    exact max_le hht_le_A₂ (max_le hlog_abs_le h016)
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ goldenField : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i :=
    fin3_matveev_height_bound rfl rfl (by norm_num) (by norm_num) hA₂
  have hub :
      |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| ≤
        4.05 * Real.goldenRatio ^ (-(2 * (l : ℝ))) := by
    rw [hmul_eq, abs_neg]
    have h1 := abs_lambdaTwo_le_general ⟨hk, hl, hm, hn, heq⟩ hlm
    have hrpow : Real.goldenRatio ^ (-(2 * (l : ℤ))) = Real.goldenRatio ^ (-(2 * (l : ℝ))) := by
      rw [show -(2 * (l : ℝ)) = ((-(2 * (l : ℤ)) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    rwa [← hrpow]
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev goldenField hγ_pos hΛ hB hA
    (by norm_num : (0 : ℝ) < 4.05) hφ hub
  have hprod_val : ∏ i : Fin 3, A i = 1.39 * (0.49 * A₂) := by
    rw [Fin.prod_univ_three]
    change (1.39 : ℝ) * 0.49 * A₂ = 1.39 * (0.49 * A₂)
    ring
  rw [finrank_goldenField, PaperLib.Real.matveevLowerBoundRHS_def, hprod_val] at hmat
  push_cast at hmat
  have hprod_A : (1.39 : ℝ) * (0.49 * (3.193 * 10 ^ 12)) = 2174752300000 := by norm_num
  have hrhs_lt :
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
          (1 + Real.log 2) * (1 + Real.log (3 * (m : ℝ))) * (1.39 * (0.49 * A₂)) <
        2.109 * 10 ^ 24 * (1 + Real.log (3 * (m : ℝ))) ^ 2 := by
    have hpre := matveev_prefactor_lt
    have h1 :
        1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
            (1 + Real.log 2) * (1.39 * (0.49 * (3.193 * 10 ^ 12))) < 2.109 * 10 ^ 24 := by
      rw [hprod_A]
      nlinarith
    have hsq_pos : 0 < (1 + Real.log (3 * (m : ℝ))) ^ 2 := by positivity
    calc
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
          (1 + Real.log 2) * (1 + Real.log (3 * (m : ℝ))) * (1.39 * (0.49 * A₂))
        = (1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
            (1 + Real.log 2) * (1.39 * (0.49 * (3.193 * 10 ^ 12)))) *
            (1 + Real.log (3 * (m : ℝ))) ^ 2 := by dsimp [A₂]; ring
      _ < 2.109 * 10 ^ 24 * (1 + Real.log (3 * (m : ℝ))) ^ 2 :=
          mul_lt_mul_of_pos_right h1 hsq_pos
  have hlog405 : Real.log 4.05 ≤ 3.05 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4.05)]
  have h2l_lt : 2 * (l : ℝ) * Real.log Real.goldenRatio <
      2.11 * 10 ^ 24 * (1 + Real.log (3 * (m : ℝ))) ^ 2 := by
    nlinarith [hmat.trans hrhs_lt]
  nlinarith [one_le_pow₀ h1log3m_ge1 (n := 2)]

/-- Third Matveev bound: $m \log \varphi < 2.8 \times 10^{36} (1 + \log(3m))^3$ for
$1 \le k \le l \le m$ with $3 \le m$. -/
theorem stepThree_fib_index_bound {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n)
    (hkl : k ≤ l) (hlm : l ≤ m) (hm3 : 3 ≤ m) :
    (m : ℝ) * Real.log Real.goldenRatio <
      2.8 * 10 ^ 36 * (1 + Real.log (3 * (m : ℝ))) ^ 3 := by
  obtain ⟨hk, hl, hm, hn, heq⟩ := h
  have : FiniteDimensional ℚ goldenField := finiteDimensional_goldenField
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hfk_pos : 0 < Nat.fib k := Nat.fib_pos.mpr hk
  have hfl_pos : 0 < Nat.fib l := Nat.fib_pos.mpr hl
  let γ₀ : goldenField := ⟨2, goldenField.algebraMap_mem 2⟩
  let γ₁ : goldenField :=
    ⟨Real.goldenRatio, IntermediateField.mem_adjoin_simple_self ℚ Real.goldenRatio⟩
  let γ₂ : goldenField :=
    ⟨3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5,
      goldenField.div_mem
        (goldenField.mul_mem
          (goldenField.mul_mem (goldenField.algebraMap_mem 3)
            (goldenField.algebraMap_mem (Nat.fib k)))
          (goldenField.algebraMap_mem (Nat.fib l)))
        sqrt_five_mem_goldenField⟩
  let γ : Fin 3 → goldenField := ![γ₀, γ₁, γ₂]
  let b : Fin 3 → ℤ := ![(n : ℤ), -(m : ℤ), -1]
  let A₃ : ℝ := 4.25 * 10 ^ 24 * (1 + Real.log (3 * (m : ℝ))) ^ 2
  let A : Fin 3 → ℝ := ![1.3863, 0.4813, A₃]
  have h1log3m_ge1 : 1 ≤ 1 + Real.log (3 * (m : ℝ)) := by
    have : 1 ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * m)
    linarith [Real.log_nonneg this]
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i; fin_cases i
    · change (0 : ℝ) < 2; norm_num
    · exact hφ
    · change 0 < 3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5; positivity
  have hmul_eq :
      PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) = lambdaThree k l m n := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three, lambdaThree_def]
    change (2 : ℝ) ^ (n : ℤ) * Real.goldenRatio ^ (-(m : ℤ)) *
        (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5) ^ (-1 : ℤ) - 1 = _
    rw [zpow_natCast, zpow_neg_one]
    have hfk_ne : (Nat.fib k : ℝ) ≠ 0 := by positivity
    have hfl_ne : (Nat.fib l : ℝ) ≠ 0 := by positivity
    have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [hfk_ne, hfl_ne, hsqrt_ne]
  have hΛ : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hmul_eq]; exact lambdaThree_ne_zero hk hl hm
  have hn_lt_3m : n < 3 * m := index_lt_three_mul ⟨hk, hl, hm, hn, heq⟩ hkl hlm
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ 3 * (m : ℝ) := by
    intro i; fin_cases i
    · change |((n : ℤ) : ℝ)| ≤ 3 * (m : ℝ)
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hn_lt_3m.le
    · change |((-(m : ℤ) : ℤ) : ℝ)| ≤ 3 * (m : ℝ)
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : m ≤ 3 * m)
    · change |((-1 : ℤ) : ℝ)| ≤ 3 * (m : ℝ)
      rw [Int.cast_neg, Int.cast_one, abs_neg, abs_one]
      exact_mod_cast (by omega : 1 ≤ 3 * m)
  have hl_step := stepTwo_fib_index_bound ⟨hk, hl, hm, hn, heq⟩ hkl hlm
  have hA₃ :
      max (2 * NumberField.absLogHeight₁ (γ 2 : ℝ))
        (max |Real.log (γ 2 : ℝ)| 0.16) ≤ A₃ := by
    change
      max (2 * NumberField.absLogHeight₁ (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5))
        (max |Real.log (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5)| 0.16) ≤ A₃
    have hht := two_mul_absLogHeight₁_three_fib_mul_fib_div_sqrt_five hk hl
    have hlogφ_nn : 0 ≤ Real.log Real.goldenRatio := (Real.log_pos Real.one_lt_goldenRatio).le
    have hk_sub :
        ((k : ℝ) - 1) * Real.log Real.goldenRatio ≤ (k : ℝ) * Real.log Real.goldenRatio := by
      nlinarith
    have hl_sub :
        ((l : ℝ) - 1) * Real.log Real.goldenRatio ≤ (l : ℝ) * Real.log Real.goldenRatio := by
      nlinarith
    have hkl_le : (k : ℝ) * Real.log Real.goldenRatio ≤ (l : ℝ) * Real.log Real.goldenRatio :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) hlogφ_nn
    have hht_le_A₃ :
        2 * NumberField.absLogHeight₁ (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5) ≤
          A₃ := by
      dsimp [A₃]
      have h3s : 2 * Real.log (3 * Real.sqrt 5) < 3.82 := by linarith [log_three_sqrt_five_lt]
      have hsq_ge1 : 1 ≤ (1 + Real.log (3 * (m : ℝ))) ^ 2 := one_le_pow₀ h1log3m_ge1
      nlinarith
    have hlog_abs_le :
        |Real.log (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5)| ≤ A₃ := by
      have hfk_ge1 : (1 : ℝ) ≤ (Nat.fib k : ℝ) := by exact_mod_cast hfk_pos
      have hfl_ge1 : (1 : ℝ) ≤ (Nat.fib l : ℝ) := by exact_mod_cast hfl_pos
      have hgt1 : 1 < 3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5 := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [sqrt_five_lt_bound]
      rw [abs_of_pos (Real.log_pos hgt1)]
      have hfk_le := fib_cast_le_goldenRatio_zpow_sub_one hk
      have hfl_le := fib_cast_le_goldenRatio_zpow_sub_one hl
      have hle_prod :
          3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5 ≤
            (3 * Real.sqrt 5) * Real.goldenRatio ^ ((k : ℤ) - 1) *
              Real.goldenRatio ^ ((l : ℤ) - 1) := by
        have hsqrt_ge1 : 1 ≤ Real.sqrt 5 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hdiv_le : 3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5 ≤
            3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) :=
          div_le_self (by positivity) hsqrt_ge1
        have h1 : (Nat.fib k : ℝ) * (Nat.fib l : ℝ) ≤
            Real.goldenRatio ^ ((k : ℤ) - 1) * Real.goldenRatio ^ ((l : ℤ) - 1) :=
          mul_le_mul hfk_le hfl_le (Nat.cast_nonneg _) (zpow_nonneg hφ.le _)
        have h3 : (3 : ℝ) ≤ 3 * Real.sqrt 5 := by linarith
        calc
          3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5
              ≤ 3 * ((Nat.fib k : ℝ) * (Nat.fib l : ℝ)) := by linarith
          _ ≤ (3 * Real.sqrt 5) *
                (Real.goldenRatio ^ ((k : ℤ) - 1) * Real.goldenRatio ^ ((l : ℤ) - 1)) :=
              mul_le_mul h3 h1 (by positivity) (by positivity)
          _ = (3 * Real.sqrt 5) * Real.goldenRatio ^ ((k : ℤ) - 1) *
                Real.goldenRatio ^ ((l : ℤ) - 1) := by ring
      have hlog_le :
          Real.log (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5) ≤
            Real.log (3 * Real.sqrt 5) + ((k : ℝ) - 1) * Real.log Real.goldenRatio +
              ((l : ℝ) - 1) * Real.log Real.goldenRatio := by
        calc
          Real.log (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5)
              ≤ Real.log ((3 * Real.sqrt 5) * Real.goldenRatio ^ ((k : ℤ) - 1) *
                  Real.goldenRatio ^ ((l : ℤ) - 1)) :=
                Real.log_le_log (by positivity) hle_prod
          _ = Real.log (3 * Real.sqrt 5) + ((k : ℝ) - 1) * Real.log Real.goldenRatio +
                ((l : ℝ) - 1) * Real.log Real.goldenRatio := by
                rw [Real.log_mul (by positivity) (zpow_ne_zero _ hφ.ne'),
                  Real.log_mul (by positivity) (zpow_ne_zero _ hφ.ne'),
                  Real.log_zpow, Real.log_zpow]
                push_cast
                ring
      have h3s : Real.log (3 * Real.sqrt 5) < 1.91 := log_three_sqrt_five_lt
      have hsq_ge1 : 1 ≤ (1 + Real.log (3 * (m : ℝ))) ^ 2 := one_le_pow₀ h1log3m_ge1
      dsimp [A₃]
      nlinarith
    have h016 : (0.16 : ℝ) ≤ A₃ := by
      have hsq_ge1 : 1 ≤ (1 + Real.log (3 * (m : ℝ))) ^ 2 := one_le_pow₀ h1log3m_ge1
      dsimp [A₃]; nlinarith
    exact max_le hht_le_A₃ (max_le hlog_abs_le h016)
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ goldenField : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i :=
    fin3_matveev_height_bound rfl rfl le_rfl le_rfl hA₃
  have hub :
      |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| ≤
        1.125 * Real.goldenRatio ^ (-(m : ℝ)) := by
    rw [hmul_eq]
    have h1 := abs_lambdaThree_lt ⟨hk, hl, hm, hn, heq⟩ hm3
    have hrpow : Real.goldenRatio ^ (-(m : ℤ)) = Real.goldenRatio ^ (-(m : ℝ)) := by
      rw [show -(m : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact h1.le.trans_eq (congrArg (1.125 * ·) hrpow)
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev goldenField hγ_pos hΛ hB hA
    (by norm_num : (0 : ℝ) < 1.125) hφ hub
  have hprod_val : ∏ i : Fin 3, A i = 1.3863 * (0.4813 * A₃) := by
    rw [Fin.prod_univ_three]
    change (1.3863 : ℝ) * 0.4813 * A₃ = 1.3863 * (0.4813 * A₃)
    ring
  rw [finrank_goldenField, PaperLib.Real.matveevLowerBoundRHS_def, hprod_val] at hmat
  push_cast at hmat
  have hprod_A :
      (1.3863 : ℝ) * (0.4813 * (4.25 * 10 ^ 24)) = 2835711307500000000000000 := by norm_num
  have hrhs_lt :
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
          (1 + Real.log 2) * (1 + Real.log (3 * (m : ℝ))) * (1.3863 * (0.4813 * A₃)) <
        2.794 * 10 ^ 36 * (1 + Real.log (3 * (m : ℝ))) ^ 3 := by
    have hpre := matveev_prefactor_lt
    have h1 :
        1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
            (1 + Real.log 2) * (1.3863 * (0.4813 * (4.25 * 10 ^ 24))) < 2.794 * 10 ^ 36 := by
      rw [hprod_A]
      nlinarith
    have hcube_pos : 0 < (1 + Real.log (3 * (m : ℝ))) ^ 3 := by positivity
    calc
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
          (1 + Real.log 2) * (1 + Real.log (3 * (m : ℝ))) * (1.3863 * (0.4813 * A₃))
        = (1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
            (1 + Real.log 2) * (1.3863 * (0.4813 * (4.25 * 10 ^ 24)))) *
            (1 + Real.log (3 * (m : ℝ))) ^ 3 := by dsimp [A₃]; ring
      _ < 2.794 * 10 ^ 36 * (1 + Real.log (3 * (m : ℝ))) ^ 3 :=
          mul_lt_mul_of_pos_right h1 hcube_pos
  have hlog1125 : Real.log 1.125 ≤ 0.125 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.125)]
  have hcube_ge1 : 1 ≤ (1 + Real.log (3 * (m : ℝ))) ^ 3 := one_le_pow₀ h1log3m_ge1
  linarith [hmat.trans hrhs_lt]

private lemma log_three_mul_bound_lt :
    Real.log (3 * ((593 * 10 ^ 40 : ℕ) : ℝ)) < 99.6 := by
  have hcast : 3 * ((593 * 10 ^ 40 : ℕ) : ℝ) = 1779 * (10 : ℝ) ^ 40 := by
    push_cast; ring
  rw [hcast, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_ten_eq]
  have h1779 : Real.log 1779 < 7.496 := by
    have hlt : Real.log (1779 : ℝ) < Real.log 1800 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h1800 : Real.log (1800 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
      rw [show (1800 : ℝ) = 2 ^ 3 * 3 ^ 2 * 5 ^ 2 by norm_num,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith [hlt, h1800, log_two_lt, Real.log_three_lt_d9, Real.log_five_lt_d9]
  push_cast
  linarith [log_two_lt, Real.log_five_lt_d9]

/-- Ordered upper index bound: every positive-integer solution $(k, l, m, n)$ of
$F_k F_l F_m = J_n$ with $k \le l \le m$ satisfies $m < 5.93 \times 10^{42}$. -/
theorem max_index_lt_bound_of_le {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n)
    (hkl : k ≤ l) (hlm : l ≤ m) :
    m < 593 * 10 ^ 40 := by
  by_cases hm3 : m < 3
  · omega
  push Not at hm3
  have hstep := stepThree_fib_index_bound h hkl hlm hm3
  set M₀ : ℕ := 593 * 10 ^ 40
  by_contra! hM₀
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by dsimp [M₀]; positivity
  have hm_ge : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hM₀
  set L₀ : ℝ := 1 + Real.log (3 * (M₀ : ℝ))
  set Lm : ℝ := 1 + Real.log (3 * (m : ℝ))
  have hL₀_gt3 : 3 < L₀ := by
    have h3M₀ : (20 : ℝ) < 3 * (M₀ : ℝ) := by dsimp [M₀]; norm_num
    have he2 : Real.exp 2 < 20 := by
      have he1 := Real.exp_one_lt_d9
      have he1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hexp2]; nlinarith
    have hlog20 : 2 < Real.log (3 * (M₀ : ℝ)) := by
      calc
        (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ < Real.log 20 := Real.log_lt_log (Real.exp_pos 2) he2
        _ < Real.log (3 * (M₀ : ℝ)) := Real.log_lt_log (by norm_num) h3M₀
    dsimp [L₀]; linarith
  have hL₀_pos : 0 < L₀ := by linarith
  have hLm_ge : L₀ ≤ Lm := by
    dsimp [L₀, Lm]
    linarith [Real.log_le_log (by positivity) (by linarith : 3 * (M₀ : ℝ) ≤ 3 * (m : ℝ))]
  have hratio_cube : (Lm / L₀) ^ 3 ≤ (m : ℝ) / (M₀ : ℝ) := by
    set y : ℝ := Lm / L₀ - 1
    have hy_nn : 0 ≤ y := sub_nonneg.mpr ((one_le_div hL₀_pos).mpr hLm_ge)
    have h1y : 1 + y = Lm / L₀ := by dsimp [y]; ring
    have hexp_y : (1 + y) ^ 3 ≤ Real.exp (y * 3) := by
      have hle : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      calc
        (1 + y) ^ 3 ≤ Real.exp y ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
        _ = Real.exp ((3 : ℝ) * y) := (Real.exp_nat_mul y 3).symm
        _ = Real.exp (y * 3) := by ring_nf
    have hexp_mono : Real.exp (y * 3) ≤ Real.exp (y * L₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL₀_gt3.le hy_nn)
    have hexp_eq : Real.exp (y * L₀) = (m : ℝ) / (M₀ : ℝ) := by
      have hy_L₀ : y * L₀ = Real.log (3 * (m : ℝ)) - Real.log (3 * (M₀ : ℝ)) := by
        have h1 : y * L₀ = Lm - L₀ := by
          dsimp [y]
          field_simp [hL₀_pos.ne']
        rw [h1]
        dsimp [Lm, L₀]
        ring
      rw [hy_L₀, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
      field_simp [hM₀_pos.ne']
    rw [← h1y]
    exact hexp_y.trans (hexp_mono.trans_eq hexp_eq)
  have hquot_le :
      (m : ℝ) * Real.log Real.goldenRatio / Lm ^ 3 < 2.8 * 10 ^ 36 := by
    rw [div_lt_iff₀ (pow_pos (by linarith) 3)]
    exact hstep
  have hquot_ge :
      (M₀ : ℝ) * Real.log Real.goldenRatio / L₀ ^ 3 ≤
        (m : ℝ) * Real.log Real.goldenRatio / Lm ^ 3 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hL₀_pos 3) hM₀_pos] at hratio_cube
    rw [div_le_div_iff₀ (pow_pos hL₀_pos 3) (pow_pos (by linarith) 3)]
    have hlogφ_nn : 0 ≤ Real.log Real.goldenRatio := (Real.log_pos Real.one_lt_goldenRatio).le
    have hmul := mul_le_mul_of_nonneg_right hratio_cube hlogφ_nn
    linarith [show Lm ^ 3 * (M₀ : ℝ) * Real.log Real.goldenRatio =
        (M₀ : ℝ) * Real.log Real.goldenRatio * Lm ^ 3 by ring,
      show (m : ℝ) * L₀ ^ 3 * Real.log Real.goldenRatio =
        (m : ℝ) * Real.log Real.goldenRatio * L₀ ^ 3 by ring]
  have hL₀_lt : L₀ < 100.6 := by
    dsimp [L₀, M₀]
    linarith [log_three_mul_bound_lt]
  have hL₀_cube_lt : L₀ ^ 3 < 100.6 ^ 3 := pow_lt_pow_left₀ hL₀_lt hL₀_pos.le (by decide)
  have hnum_gt : 2.85358 * 10 ^ 42 < (M₀ : ℝ) * Real.log Real.goldenRatio := by
    have hM₀_eq : (M₀ : ℝ) = 5.93 * 10 ^ 42 := by dsimp [M₀]; norm_num
    rw [hM₀_eq]
    nlinarith [log_goldenRatio_gt]
  have hrhs_bound : 2.8 * 10 ^ 36 * L₀ ^ 3 < 2.85358 * 10 ^ 42 := by nlinarith
  have hcontra : 2.8 * 10 ^ 36 * L₀ ^ 3 < (M₀ : ℝ) * Real.log Real.goldenRatio :=
    hrhs_bound.trans hnum_gt
  have hcontra' : 2.8 * 10 ^ 36 < (M₀ : ℝ) * Real.log Real.goldenRatio / L₀ ^ 3 :=
    (lt_div_iff₀ (pow_pos hL₀_pos 3)).mpr hcontra
  linarith

/-- Global upper index bound: every positive-integer solution $(k, l, m, n)$ of
$F_k F_l F_m = J_n$ satisfies $m < 5.93 \times 10^{42}$. -/
theorem max_index_lt_bound {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n) :
    m < 593 * 10 ^ 40 := by
  obtain ⟨hk, hl, hm, hn, heq⟩ := h
  let a : ℕ := min k (min l m)
  let c : ℕ := max k (max l m)
  let b : ℕ := k + l + m - a - c
  have hab : a ≤ b := by dsimp [a, b, c]; omega
  have hbc : b ≤ c := by dsimp [a, b, c]; omega
  have ha_pos : 0 < a := by dsimp [a]; omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hperm :
      Nat.fib a * Nat.fib b * Nat.fib c = Nat.fib k * Nat.fib l * Nat.fib m := by
    dsimp [a, b, c]
    rcases le_or_gt k l with hkl | hlk <;> rcases le_or_gt l m with hlm | hml <;>
      rcases le_or_gt k m with hkm | hmk
    · rw [show min k (min l m) = k by omega, show max k (max l m) = m by omega,
        show k + l + m - k - m = l by omega]
    · omega
    · rw [show min k (min l m) = k by omega, show max k (max l m) = l by omega,
        show k + l + m - k - l = m by omega]; ring
    · rw [show min k (min l m) = m by omega, show max k (max l m) = l by omega,
        show k + l + m - m - l = k by omega]; ring
    · rw [show min k (min l m) = l by omega, show max k (max l m) = m by omega,
        show k + l + m - l - m = k by omega]; ring
    · rw [show min k (min l m) = l by omega, show max k (max l m) = k by omega,
        show k + l + m - l - k = m by omega]; ring
    · omega
    · rw [show min k (min l m) = m by omega, show max k (max l m) = k by omega,
        show k + l + m - m - k = l by omega]; ring
  have hc_lt : c < 593 * 10 ^ 40 :=
    max_index_lt_bound_of_le ⟨ha_pos, hb_pos, hc_pos, hn, hperm.trans heq⟩ hab hbc
  have hm_le_c : m ≤ c := by dsimp [c]; omega
  exact hm_le_c.trans_lt hc_lt

end Papers.arxiv_2607_20763
