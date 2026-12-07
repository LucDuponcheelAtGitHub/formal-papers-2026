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

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat

/-!
# Preliminaries for $F_k F_l F_m = J_n$

This module formalizes the foundational identities, height estimates, analytic elimination lemmas,
and quadratic-field nonvanishing properties used in the solution of the Diophantine equation
$F_k F_l F_m = J_n$ (`arXiv:2607.20763v1`):

- Closed-form Binet expressions for Fibonacci and Jacobsthal numbers and the solution predicate
  `IsFibProdJacobsthal` (`fib_eq_binet`, `jacobsthal_eq_closed_form`, `IsFibProdJacobsthal`).
- Two-sided exponential sandwich inequalities $\varphi^{n-2} \le F_n \le \varphi^{n-1}$ and
  $2^{n-2} \le J_n \le 2^{n-1}$ for $n \ge 1$ (`goldenRatio_zpow_sub_two_le_fib_cast`,
  `fib_cast_le_goldenRatio_zpow_sub_one`, `two_zpow_sub_two_le_jacobsthal_cast`,
  `jacobsthal_cast_le_two_zpow_sub_one`).
- Certified high-precision bounds on $\log 2$ and $\log \varphi$ (`log_two_gt`, `log_two_lt`,
  `log_goldenRatio_gt`, `log_goldenRatio_lt`), yielding the linear index relation
  $(k + l + m) \frac{\log \varphi}{\log 2} - 3.17 \le n \le
  (k + l + m) \frac{\log \varphi}{\log 2} - 0.08$ (`index_linear_bounds`) and $n < 3 m$
  (`index_lt_three_mul`).
- The Guzmán Sánchez–Luca logarithmic elimination lemma (`guzmanSanchezLuca_bound`) and the
  Dujella–Pethő continued-fraction reduction lemma (`dujellaPetho_convergent_bound`).
- Quadratic-field degree, element membership, nonvanishing of rational multiples of $\varphi^t$
  against $\mathbb{Q}$ and $\mathbb{Q}\sqrt{5}$, and logarithmic Weil height bounds over
  `goldenField` $= \mathbb{Q}(\varphi)$ (`finrank_goldenField`,
  `rat_mul_goldenRatio_pow_ne_ratCast`, `rat_mul_goldenRatio_pow_ne_ratCast_mul_sqrt_five`,
  `two_mul_absLogHeight₁_five_sqrt_five_div_three`, `two_mul_absLogHeight₁_three_fib_div_five`,
  `two_mul_absLogHeight₁_three_fib_mul_fib_div_sqrt_five`).

## Main declarations

- `IsFibProdJacobsthal`, `fib_eq_binet`, `jacobsthal_eq_closed_form`: Binet formulas and
  solution predicate for $F_k F_l F_m = J_n$.
- `goldenRatio_zpow_sub_two_le_fib_cast`, `fib_cast_le_goldenRatio_zpow_sub_one`,
  `two_zpow_sub_two_le_jacobsthal_cast`, `jacobsthal_cast_le_two_zpow_sub_one`: exponential
  growth bounds for $F_n$ and $J_n$.
- `index_linear_bounds`, `index_lt_three_mul`: linear index bounds relating $n$ and $k + l + m$.
- `guzmanSanchezLuca_bound`: Guzmán Sánchez–Luca elimination inequality.
- `dujellaPetho_convergent_bound`: Dujella–Pethő inhomogeneous continued-fraction reduction.
- `goldenField`, `finrank_goldenField`, `rat_mul_goldenRatio_pow_ne_ratCast`,
  `rat_mul_goldenRatio_pow_ne_ratCast_mul_sqrt_five`,
  `two_mul_absLogHeight₁_five_sqrt_five_div_three`, `two_mul_absLogHeight₁_three_fib_div_five`,
  `two_mul_absLogHeight₁_three_fib_mul_fib_div_sqrt_five`: $\mathbb{Q}(\varphi)$ arithmetic and
  Weil height bounds.

## Source correspondence

- `Hjms-arxiv.tex`: `fib_eq_binet`.
- `Hjms-arxiv.tex`: `jacobsthal_eq_closed_form`.
- `Hjms-arxiv.tex`: `IsFibProdJacobsthal`,
  `isFibProdJacobsthal_iff`, `instDecidableIsFibProdJacobsthal`.
- `Hjms-arxiv.tex`: used via Mathlib `NumberField.absLogHeight₁` and TauCeti
  `Rat.mulHeight₁_intCast_div_*` inside `two_mul_absLogHeight₁_*`.
- `Hjms-arxiv.tex`: `guzmanSanchezLuca_bound`.
- `Hjms-arxiv.tex`: `dujellaPetho_convergent_bound`.
- `Hjms-arxiv.tex`: `goldenRatio_zpow_sub_two_le_fib_cast`,
  `fib_cast_le_goldenRatio_zpow_sub_one`, `two_zpow_sub_two_le_jacobsthal_cast`,
  `jacobsthal_cast_le_two_zpow_sub_one`, `goldenRatio_zpow_sum_sub_six_le_two_zpow`,
  `two_zpow_sub_two_le_goldenRatio_zpow`.
- `Hjms-arxiv.tex`: `index_linear_bounds`,
  `index_lt_three_mul`.

## Formalization Notes

In `Hjms-arxiv.tex` (line 105), Eq. `(3.1)` omits absolute-value bars around the
conjugates $\alpha^{(i)}$ and the subsequent rational height display $h(p/q) = \log\max\{|p|, q\}$
omits absolute values around $q$. The formalization uses Mathlib's `NumberField.absLogHeight₁` and
TauCeti's `Rat.mulHeight₁_intCast_div_*`; both printed omissions are witnessed in
`MainTheorem.lean` (`erratum_height_missing_abs_conjugate`,
`erratum_rat_height_missing_abs_denom`). See `README.md#formalization-notes` for all
Sections 3–4 errata.
-/

public section

namespace Papers.arxiv_2607_20763

/-! ### Binet formulas and Diophantine equation predicate -/

/-- Binet's formula $F_n = \frac{\alpha^n - \beta^n}{\alpha - \beta}$ for Fibonacci numbers. -/
theorem fib_eq_binet (n : ℕ) :
    (Nat.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / (Real.goldenRatio - Real.goldenConj) := by
  rw [Real.coe_fib_eq, Real.goldenRatio_sub_goldenConj]

/-- Closed-form formula $J_n = \frac{2^n - (-1)^n}{3}$ for Jacobsthal numbers. -/
theorem jacobsthal_eq_closed_form (n : ℕ) :
    (Nat.jacobsthal n : ℝ) = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
  have h := Nat.three_mul_cast_jacobsthal_eq ℝ n
  linarith

/-- Positive-integer solution predicate for $F_k F_l F_m = J_n$. -/
@[expose] def IsFibProdJacobsthal (k l m n : ℕ) : Prop :=
  0 < k ∧ 0 < l ∧ 0 < m ∧ 0 < n ∧ Nat.fib k * Nat.fib l * Nat.fib m = Nat.jacobsthal n

/-- Unfolding characterization of `IsFibProdJacobsthal`. -/
@[simp, grind =]
theorem isFibProdJacobsthal_iff (k l m n : ℕ) :
    IsFibProdJacobsthal k l m n ↔
      0 < k ∧ 0 < l ∧ 0 < m ∧ 0 < n ∧ Nat.fib k * Nat.fib l * Nat.fib m = Nat.jacobsthal n :=
  Iff.rfl

/-- Decidability of `IsFibProdJacobsthal`. -/
scoped instance instDecidableIsFibProdJacobsthal (k l m n : ℕ) :
    Decidable (IsFibProdJacobsthal k l m n) :=
  inferInstanceAs
    (Decidable
      (0 < k ∧ 0 < l ∧ 0 < m ∧ 0 < n ∧ Nat.fib k * Nat.fib l * Nat.fib m = Nat.jacobsthal n))

/-! ### Exponential sandwich bounds for Fibonacci and Jacobsthal numbers -/

private lemma goldenRatio_pow_le_fib_add_two (k : ℕ) :
    Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hφ : Real.goldenRatio < 2 := by rw [Real.goldenRatio]; linarith
    rw [pow_one, show Nat.fib 3 = 2 by decide, Nat.cast_ofNat]
    exact hφ.le
  | more k ih0 ih1 =>
    rw [Nat.fib_add_two, Nat.cast_add]
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hpow : Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
      calc
        Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [hsq]
        _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring
    linarith

/-- Lower golden-ratio bound $\varphi^{n-2} \le F_n$ for every $n \ge 1$. -/
theorem goldenRatio_zpow_sub_two_le_fib_cast {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ ((n : ℤ) - 2) ≤ (Nat.fib n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [show ((1 : ℕ) : ℤ) - 2 = -1 by omega, zpow_neg_one, Nat.fib_one, Nat.cast_one]
    exact inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by omega, zpow_natCast]
    exact goldenRatio_pow_le_fib_add_two k

private lemma fib_add_one_le_goldenRatio_pow (k : ℕ) :
    (Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Real.one_lt_goldenRatio.le
  | more k ih0 ih1 =>
    rw [Nat.fib_add_two, Nat.cast_add]
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hpow : Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
      calc
        Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [hsq]
        _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring
    linarith

/-- Upper golden-ratio bound $F_n \le \varphi^{n-1}$ for every $n \ge 1$. -/
theorem fib_cast_le_goldenRatio_zpow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ ((n : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, zpow_natCast]
  exact fib_add_one_le_goldenRatio_pow k

private lemma neg_one_pow_le_one_real (n : ℕ) : (-1 : ℝ) ^ n ≤ 1 := by
  rcases n.even_or_odd with h | h
  · rw [h.neg_one_pow]
  · rw [h.neg_one_pow]; norm_num

private lemma neg_one_le_neg_one_pow_real (n : ℕ) : (-1 : ℝ) ≤ (-1 : ℝ) ^ n := by
  rcases n.even_or_odd with h | h
  · rw [h.neg_one_pow]; norm_num
  · rw [h.neg_one_pow]

/-- Lower power-of-two bound $2^{n-2} \le J_n$ for every $n \ge 1$. -/
theorem two_zpow_sub_two_le_jacobsthal_cast {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℤ) - 2) ≤ (Nat.jacobsthal n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, Nat.jacobsthal_one, Nat.cast_one]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    have hexp : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    rw [hexp, zpow_natCast]
    have hclosed := Nat.three_mul_cast_jacobsthal_eq ℝ (k + 2)
    have hneg1 : (-1 : ℝ) ^ (k + 2) ≤ 1 := neg_one_pow_le_one_real (k + 2)
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hpow_add : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
    linarith

/-- Upper power-of-two bound $J_n \le 2^{n-1}$ for every $n \ge 1$. -/
theorem jacobsthal_cast_le_two_zpow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.jacobsthal n : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hexp : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
  rw [hexp, zpow_natCast]
  have hclosed := Nat.three_mul_cast_jacobsthal_eq ℝ (k + 1)
  have hneg1 : (-1 : ℝ) ≤ (-1 : ℝ) ^ (k + 1) := neg_one_le_neg_one_pow_real (k + 1)
  have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
  have hpow_add : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  linarith

/-- Combined lower inequality $\varphi^{k+l+m-6} \le 2^{n-1}$ for solutions of
$F_k F_l F_m = J_n$. -/
theorem goldenRatio_zpow_sum_sub_six_le_two_zpow {k l m n : ℕ}
    (h : IsFibProdJacobsthal k l m n) :
    Real.goldenRatio ^ (((k + l + m : ℕ) : ℤ) - 6) ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by
  obtain ⟨hk, hl, hm, hn, heq⟩ := h
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hfk := goldenRatio_zpow_sub_two_le_fib_cast hk
  have hfl := goldenRatio_zpow_sub_two_le_fib_cast hl
  have hfm := goldenRatio_zpow_sub_two_le_fib_cast hm
  have hjn := jacobsthal_cast_le_two_zpow_sub_one hn
  have hprod_le :
      Real.goldenRatio ^ ((k : ℤ) - 2) * Real.goldenRatio ^ ((l : ℤ) - 2) *
          Real.goldenRatio ^ ((m : ℤ) - 2) ≤
        (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) := by
    have h1 := mul_le_mul hfk hfl (zpow_nonneg hφ.le _) (Nat.cast_nonneg _)
    exact mul_le_mul h1 hfm (zpow_nonneg hφ.le _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hcast_eq : (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) = (Nat.jacobsthal n : ℝ) := by
    exact_mod_cast heq
  have hexp :
      Real.goldenRatio ^ (((k + l + m : ℕ) : ℤ) - 6) =
        Real.goldenRatio ^ ((k : ℤ) - 2) * Real.goldenRatio ^ ((l : ℤ) - 2) *
          Real.goldenRatio ^ ((m : ℤ) - 2) := by
    rw [← zpow_add₀ hφ.ne', ← zpow_add₀ hφ.ne']
    congr 1
    push_cast
    ring
  linarith

/-- Combined upper inequality $2^{n-2} \le \varphi^{k+l+m-3}$ for solutions of
$F_k F_l F_m = J_n$. -/
theorem two_zpow_sub_two_le_goldenRatio_zpow {k l m n : ℕ}
    (h : IsFibProdJacobsthal k l m n) :
    (2 : ℝ) ^ ((n : ℤ) - 2) ≤ Real.goldenRatio ^ (((k + l + m : ℕ) : ℤ) - 3) := by
  obtain ⟨hk, hl, hm, hn, heq⟩ := h
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hfk := fib_cast_le_goldenRatio_zpow_sub_one hk
  have hfl := fib_cast_le_goldenRatio_zpow_sub_one hl
  have hfm := fib_cast_le_goldenRatio_zpow_sub_one hm
  have hjn := two_zpow_sub_two_le_jacobsthal_cast hn
  have hprod_le :
      (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) ≤
        Real.goldenRatio ^ ((k : ℤ) - 1) * Real.goldenRatio ^ ((l : ℤ) - 1) *
          Real.goldenRatio ^ ((m : ℤ) - 1) := by
    have h1 := mul_le_mul hfk hfl (Nat.cast_nonneg _) (zpow_nonneg hφ.le _)
    exact mul_le_mul h1 hfm (Nat.cast_nonneg _)
      (mul_nonneg (zpow_nonneg hφ.le _) (zpow_nonneg hφ.le _))
  have hcast_eq : (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib m : ℝ) = (Nat.jacobsthal n : ℝ) := by
    exact_mod_cast heq
  have hexp :
      Real.goldenRatio ^ (((k + l + m : ℕ) : ℤ) - 3) =
        Real.goldenRatio ^ ((k : ℤ) - 1) * Real.goldenRatio ^ ((l : ℤ) - 1) *
          Real.goldenRatio ^ ((m : ℤ) - 1) := by
    rw [← zpow_add₀ hφ.ne', ← zpow_add₀ hφ.ne']
    congr 1
    push_cast
    ring
  linarith

/-! ### Certified logarithmic bounds for $\log 2$ and $\log \varphi$ -/

/-- Certified lower bound $0.6931471803 < \log 2$. -/
theorem log_two_gt : (0.6931471803 : ℝ) < Real.log 2 :=
  Real.log_two_gt_d9

/-- Certified upper bound $\log 2 < 0.6931471808$. -/
theorem log_two_lt : Real.log 2 < (0.6931471808 : ℝ) :=
  Real.log_two_lt_d9

private lemma sqrt_five_bounds :
    (2.2360679774 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (2.2360679776 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma goldenRatio_pow_six_eq :
    Real.goldenRatio ^ 6 = 8 * Real.goldenRatio + 5 := by
  have h2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  calc
    Real.goldenRatio ^ 6 = (Real.goldenRatio ^ 2) ^ 3 := by ring
    _ = (Real.goldenRatio + 1) ^ 3 := by rw [h2]
    _ = Real.goldenRatio ^ 2 * (Real.goldenRatio + 3) + 3 * Real.goldenRatio + 1 := by ring
    _ = (Real.goldenRatio + 1) * (Real.goldenRatio + 3) + 3 * Real.goldenRatio + 1 := by rw [h2]
    _ = Real.goldenRatio ^ 2 + 7 * Real.goldenRatio + 4 := by ring
    _ = (Real.goldenRatio + 1) + 7 * Real.goldenRatio + 4 := by rw [h2]
    _ = 8 * Real.goldenRatio + 5 := by ring

private lemma log_goldenRatio_near :
    |Real.log Real.goldenRatio - 481211825 / 1000000000| < 1 / 100000000 := by
  have hsqrt := sqrt_five_bounds
  have hphi_lo : (1.6180339887 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]; linarith
  have hphi_hi : Real.goldenRatio < (1.6180339888 : ℝ) := by
    rw [Real.goldenRatio]; linarith
  have hp6_lo : (17.9442719096 : ℝ) < Real.goldenRatio ^ 6 := by
    rw [goldenRatio_pow_six_eq]; linarith
  have hp6_hi : Real.goldenRatio ^ 6 < (17.9442719104 : ℝ) := by
    rw [goldenRatio_pow_six_eq]; linarith
  set x : ℝ := 1 - Real.goldenRatio ^ 6 / 18
  have hx_lo : (0.003096004 : ℝ) < x := by
    have : 1 - 17.9442719104 / 18 < 1 - Real.goldenRatio ^ 6 / 18 := by linarith
    exact (by norm_num : (0.003096004 : ℝ) < 1 - 17.9442719104 / 18).trans this
  have hx_hi : x < (0.003096006 : ℝ) := by
    have : 1 - Real.goldenRatio ^ 6 / 18 < 1 - 17.9442719096 / 18 := by linarith
    exact this.trans (by norm_num : 1 - 17.9442719096 / 18 < (0.003096006 : ℝ))
  have hx_pos : 0 < x := by linarith
  have hx_abs : |x| = x := abs_of_pos hx_pos
  have hx_lt1 : |x| < 1 := by rw [hx_abs]; linarith
  have h1mx : 1 - x = Real.goldenRatio ^ 6 / 18 := by dsimp [x]; ring
  have hser := Real.abs_log_sub_add_sum_range_le hx_lt1 3
  rw [h1mx, hx_abs] at hser
  have hsum_eq :
      ∑ i ∈ Finset.range 3, x ^ (i + 1) / (↑i + 1) = x + x ^ 2 / 2 + x ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast
    ring
  rw [hsum_eq] at hser
  have hx2_lo : (0.003096004 : ℝ) ^ 2 < x ^ 2 := by nlinarith
  have hx2_hi : x ^ 2 < (0.003096006 : ℝ) ^ 2 := by nlinarith
  have hx3_lo : (0.003096004 : ℝ) ^ 3 < x ^ 3 := by nlinarith
  have hx3_hi : x ^ 3 < (0.003096006 : ℝ) ^ 3 := by nlinarith
  have hx4_hi : x ^ (3 + 1) < (0.0031 : ℝ) ^ 4 := by
    have : x < 0.0031 := by linarith
    nlinarith
  have herr_hi : x ^ (3 + 1) / (1 - x) < 1 / 1000000000 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hlog18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    ring
  have hlog_div : Real.log (Real.goldenRatio ^ 6 / 18) =
      6 * Real.log Real.goldenRatio - (Real.log 2 + 2 * Real.log 3) := by
    rw [Real.log_div (pow_ne_zero 6 Real.goldenRatio_ne_zero) (by norm_num),
      Real.log_pow, hlog18]
    ring
  rw [hlog_div] at hser
  have h2 := abs_sub_le_iff.mp Real.log_two_near_10
  have h3 := abs_sub_le_iff.mp Real.log_three_near_10
  have hser' := abs_le.mp hser
  rw [abs_lt]
  constructor <;> linarith

/-- Certified lower bound $0.4812118 < \log \varphi$. -/
theorem log_goldenRatio_gt : (0.4812118 : ℝ) < Real.log Real.goldenRatio := by
  have h := (abs_lt.mp log_goldenRatio_near).1
  linarith

/-- Certified upper bound $\log \varphi < 0.4812119$. -/
theorem log_goldenRatio_lt : Real.log Real.goldenRatio < (0.4812119 : ℝ) := by
  have h := (abs_lt.mp log_goldenRatio_near).2
  linarith

/-! ### Linear index relation (Lemma 4.1) -/

/-- **Linear index bounds.** Every positive-integer solution $(k, l, m, n)$ of
$F_k F_l F_m = J_n$ satisfies
$(k + l + m) \frac{\log \varphi}{\log 2} - 3.17 \le n \le
(k + l + m) \frac{\log \varphi}{\log 2} - 0.08$. -/
theorem index_linear_bounds {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n) :
    ((k + l + m : ℕ) : ℝ) * (Real.log Real.goldenRatio / Real.log 2) - 3.17 ≤ n ∧
      (n : ℝ) ≤ ((k + l + m : ℕ) : ℝ) * (Real.log Real.goldenRatio / Real.log 2) - 0.08 := by
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlow := goldenRatio_zpow_sum_sub_six_le_two_zpow h
  have hhigh := two_zpow_sub_two_le_goldenRatio_zpow h
  have hlog_low :
      (((k + l + m : ℕ) : ℝ) - 6) * Real.log Real.goldenRatio ≤ ((n : ℝ) - 1) * Real.log 2 := by
    have h1 := Real.log_le_log (zpow_pos hφ _) hlow
    rwa [Real.log_zpow, Real.log_zpow, Int.cast_sub, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h1
  have hlog_high :
      ((n : ℝ) - 2) * Real.log 2 ≤ (((k + l + m : ℕ) : ℝ) - 3) * Real.log Real.goldenRatio := by
    have h1 := Real.log_le_log (zpow_pos two_pos _) hhigh
    rwa [Real.log_zpow, Real.log_zpow, Int.cast_sub, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_ofNat] at h1
  have hdiv_low :
      (((k + l + m : ℕ) : ℝ) - 6) * (Real.log Real.goldenRatio / Real.log 2) + 1 ≤ n := by
    have h1 : (((k + l + m : ℕ) : ℝ) - 6) * Real.log Real.goldenRatio / Real.log 2 ≤ (n : ℝ) - 1 :=
      (div_le_iff₀ hlog2).mpr hlog_low
    linarith [show (((k + l + m : ℕ) : ℝ) - 6) * (Real.log Real.goldenRatio / Real.log 2) =
      (((k + l + m : ℕ) : ℝ) - 6) * Real.log Real.goldenRatio / Real.log 2 by ring]
  have hdiv_high :
      (n : ℝ) ≤ (((k + l + m : ℕ) : ℝ) - 3) * (Real.log Real.goldenRatio / Real.log 2) + 2 := by
    have h1 : (n : ℝ) - 2 ≤ (((k + l + m : ℕ) : ℝ) - 3) * Real.log Real.goldenRatio / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hlog_high
    linarith [show (((k + l + m : ℕ) : ℝ) - 3) * (Real.log Real.goldenRatio / Real.log 2) =
      (((k + l + m : ℕ) : ℝ) - 3) * Real.log Real.goldenRatio / Real.log 2 by ring]
  have hratio_lo : (0.69424 : ℝ) < Real.log Real.goldenRatio / Real.log 2 := by
    rw [lt_div_iff₀ hlog2]
    linarith [log_goldenRatio_gt, log_two_lt]
  have hratio_hi : Real.log Real.goldenRatio / Real.log 2 < (0.69425 : ℝ) := by
    rw [div_lt_iff₀ hlog2]
    linarith [log_goldenRatio_lt, log_two_gt]
  refine ⟨?_, ?_⟩
  · have h6 : (6 : ℝ) * (Real.log Real.goldenRatio / Real.log 2) ≤ 4.17 := by linarith
    have hident :
        ((k + l + m : ℕ) : ℝ) * (Real.log Real.goldenRatio / Real.log 2) - 3.17 =
          (((k + l + m : ℕ) : ℝ) - 6) * (Real.log Real.goldenRatio / Real.log 2) + 1 +
            (6 * (Real.log Real.goldenRatio / Real.log 2) - 4.17) := by ring
    linarith
  · have h3 : (2.08 : ℝ) ≤ 3 * (Real.log Real.goldenRatio / Real.log 2) := by linarith
    have hident :
        ((k + l + m : ℕ) : ℝ) * (Real.log Real.goldenRatio / Real.log 2) - 0.08 =
          (((k + l + m : ℕ) : ℝ) - 3) * (Real.log Real.goldenRatio / Real.log 2) + 2 +
            (3 * (Real.log Real.goldenRatio / Real.log 2) - 2.08) := by ring
    linarith

/-- Upper index bound $n < 3 m$ for any solution with $k \le l \le m$. -/
theorem index_lt_three_mul {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n)
    (hkl : k ≤ l) (hlm : l ≤ m) : n < 3 * m := by
  have hub := (index_linear_bounds h).2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hratio_lt1 : Real.log Real.goldenRatio / Real.log 2 < 1 := by
    rw [div_lt_iff₀ hlog2]
    linarith [log_goldenRatio_lt, log_two_gt]
  have hsum_le : ((k + l + m : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
    exact_mod_cast (by omega : k + l + m ≤ 3 * m)
  have hsum_nn : (0 : ℝ) ≤ ((k + l + m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul :
      ((k + l + m : ℕ) : ℝ) * (Real.log Real.goldenRatio / Real.log 2) ≤ 3 * (m : ℝ) := by
    calc
      ((k + l + m : ℕ) : ℝ) * (Real.log Real.goldenRatio / Real.log 2)
          ≤ ((k + l + m : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio_lt1.le hsum_nn
      _ = ((k + l + m : ℕ) : ℝ) := mul_one _
      _ ≤ 3 * (m : ℝ) := hsum_le
  have hn_lt : (n : ℝ) < ((3 * m : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_lt.mp hn_lt

/-! ### Guzmán Sánchez–Luca lemma and Dujella–Pethő reduction (Lemmas 3.2 and 3.3) -/

/-- **Guzmán Sánchez–Luca lemma.** If $l \ge 1$, $H > (4 l^2)^l$, and $H > L / (\log L)^l$, then
$L < 2^l H (\log H)^l$. -/
theorem guzmanSanchezLuca_bound {l : ℕ} (hl : 1 ≤ l) {H L : ℝ}
    (hH : (4 * (l : ℝ) ^ 2) ^ l < H) (hL : L / Real.log L ^ l < H) :
    L < 2 ^ l * H * Real.log H ^ l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  have h4l2_ge4 : (4 : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by nlinarith
  have hpow4_ge4 : (4 : ℝ) ≤ (4 * (l : ℝ) ^ 2) ^ l := by
    calc
      (4 : ℝ) ≤ (4 : ℝ) ^ l := le_self_pow₀ (by norm_num) (by omega)
      _ ≤ (4 * (l : ℝ) ^ 2) ^ l := pow_le_pow_left₀ (by norm_num) h4l2_ge4 l
  have hH_gt4 : 4 < H := hpow4_ge4.trans_lt hH
  have hH_gt1 : 1 < H := by linarith
  have hlogH_gt1 : 1 < Real.log H := by
    have h4 : (2.7182818286 : ℝ) < 4 := by norm_num
    have he1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans h4
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he1
      _ < Real.log H := Real.log_lt_log (by norm_num) hH_gt4
  have h2l_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ l := le_self_pow₀ one_le_two (by omega)
  have hlogHl_ge1 : (1 : ℝ) ≤ Real.log H ^ l := one_le_pow₀ hlogH_gt1.le
  by_cases hL1 : L ≤ 1
  · have hprod_ge8 : (8 : ℝ) ≤ 2 ^ l * H * Real.log H ^ l := by
      have h1 : (8 : ℝ) ≤ 2 ^ l * H := by nlinarith
      nlinarith [pow_nonneg (zero_le_one.trans hlogH_gt1.le) l]
    linarith
  · push Not at hL1
    by_contra! hcontra
    set x₀ : ℝ := 2 ^ l * H * Real.log H ^ l
    have hx₀_gt_H : H < x₀ := by
      have h1 : H * 1 < 2 ^ l * H * 1 := by nlinarith
      have h2 : 2 ^ l * H * 1 ≤ 2 ^ l * H * Real.log H ^ l := by
        nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 ^ l) (by positivity : (0 : ℝ) < H)]
      change H < 2 ^ l * H * Real.log H ^ l
      linarith
    have hx₀_gt1 : 1 < x₀ := hH_gt1.trans hx₀_gt_H
    have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos hx₀_gt1
    have hlogH_pos : 0 < Real.log H := zero_lt_one.trans hlogH_gt1
    have hlog4l2_lt : Real.log (4 * (l : ℝ) ^ 2) < 2 * (l : ℝ) := by
      have h2l_pos : (0 : ℝ) < 2 * (l : ℝ) := by linarith
      have hlog_l : Real.log (l : ℝ) ≤ (l : ℝ) - 1 := Real.log_le_sub_one_of_pos hl_pos
      have hlog_2l : Real.log (2 * (l : ℝ)) < (l : ℝ) := by
        rw [Real.log_mul (by norm_num) hl_pos.ne']
        linarith [log_two_lt]
      have hsq : 4 * (l : ℝ) ^ 2 = (2 * (l : ℝ)) ^ 2 := by ring
      rw [hsq, Real.log_pow]
      push_cast
      linarith
    have hlogH_gt_mul : (l : ℝ) * Real.log (4 * (l : ℝ) ^ 2) < Real.log H := by
      have h1 := Real.log_lt_log (by positivity) hH
      rw [Real.log_pow] at h1
      exact h1
    set u : ℝ := Real.log H / (l : ℝ)
    have hu_gt : Real.log (4 * (l : ℝ) ^ 2) < u := by
      dsimp [u]
      rw [lt_div_iff₀ hl_pos]
      linarith
    have hexp_u_gt : 2 * Real.log H < Real.exp u := by
      set δ : ℝ := u - Real.log (4 * (l : ℝ) ^ 2)
      have hδ_pos : 0 < δ := sub_pos.mpr hu_gt
      have hu_eq : u = Real.log (4 * (l : ℝ) ^ 2) + δ := by dsimp [δ]; ring
      have hexp_split : Real.exp u = (4 * (l : ℝ) ^ 2) * Real.exp δ := by
        rw [hu_eq, Real.exp_add, Real.exp_log (by positivity)]
      have hexp_δ : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      have h1 : (4 * (l : ℝ) ^ 2) * (1 + δ) ≤ Real.exp u := by
        rw [hexp_split]
        exact mul_le_mul_of_nonneg_left hexp_δ (by positivity)
      have h2 : 2 * (l : ℝ) * u < (4 * (l : ℝ) ^ 2) * (1 + δ) := by
        have hdiff :
            (4 * (l : ℝ) ^ 2) * (1 + δ) - 2 * (l : ℝ) * u =
              2 * (l : ℝ) * (2 * (l : ℝ) - Real.log (4 * (l : ℝ) ^ 2)) +
                (4 * (l : ℝ) ^ 2 - 2 * (l : ℝ)) * δ := by
          dsimp [δ]; ring
        have hterm1 : 0 < 2 * (l : ℝ) * (2 * (l : ℝ) - Real.log (4 * (l : ℝ) ^ 2)) :=
          mul_pos (by linarith) (sub_pos.mpr hlog4l2_lt)
        have hterm2 : 0 < (4 * (l : ℝ) ^ 2 - 2 * (l : ℝ)) * δ :=
          mul_pos (by nlinarith) hδ_pos
        linarith
      have h2lu : 2 * (l : ℝ) * u = 2 * Real.log H := by
        dsimp [u]
        field_simp [hl_pos.ne']
      linarith
    have hlogx₀_lt : Real.log x₀ < 2 * Real.log H := by
      have hx₀_eq :
          Real.log x₀ = (l : ℝ) * Real.log 2 + Real.log H + (l : ℝ) * Real.log (Real.log H) := by
        dsimp [x₀]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hlog_step : Real.log (2 * Real.log H) < u := by
        have h1 := Real.log_lt_log (by positivity) hexp_u_gt
        rwa [Real.log_exp] at h1
      have hmul_step : (l : ℝ) * Real.log (2 * Real.log H) < Real.log H := by
        dsimp [u] at hlog_step
        rw [lt_div_iff₀ hl_pos] at hlog_step
        linarith
      have hlog2H : Real.log (2 * Real.log H) = Real.log 2 + Real.log (Real.log H) :=
        Real.log_mul (by norm_num) hlogH_pos.ne'
      rw [hlog2H] at hmul_step
      linarith
    have hlogx₀_gt_l : (l : ℝ) < Real.log x₀ := by
      have h1 : (l : ℝ) < Real.log H := by
        have h4 : (2.7182818286 : ℝ) < 4 := by norm_num
        have he1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans h4
        have hlog4 : 1 < Real.log 4 := by
          calc
            (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he1
        have hlog4l2_gt1 : 1 < Real.log (4 * (l : ℝ) ^ 2) :=
          hlog4.trans_le (Real.log_le_log (by norm_num) h4l2_ge4)
        nlinarith
      exact h1.trans (Real.log_lt_log (by positivity) hx₀_gt_H)
    have hH_lt_fx₀ : H < x₀ / Real.log x₀ ^ l := by
      rw [lt_div_iff₀ (pow_pos hlogx₀_pos l)]
      have hpow_lt : Real.log x₀ ^ l < (2 * Real.log H) ^ l :=
        pow_lt_pow_left₀ hlogx₀_lt hlogx₀_pos.le (by omega)
      have h2pow : (2 * Real.log H) ^ l = 2 ^ l * Real.log H ^ l := mul_pow 2 (Real.log H) l
      calc
        H * Real.log x₀ ^ l < H * (2 * Real.log H) ^ l :=
          mul_lt_mul_of_pos_left hpow_lt (by positivity)
        _ = x₀ := by dsimp [x₀]; rw [h2pow]; ring
    set t : ℝ := Real.log L / Real.log x₀
    have hlogL_ge : Real.log x₀ ≤ Real.log L := Real.log_le_log (by positivity) hcontra
    have ht_ge1 : 1 ≤ t := (one_le_div hlogx₀_pos).mpr hlogL_ge
    have hL_div_x₀ :
        (Real.log L / Real.log x₀) ^ l ≤ L / x₀ := by
      set y : ℝ := t - 1
      have hy_nn : 0 ≤ y := sub_nonneg.mpr ht_ge1
      have h1y : 1 + y = t := by dsimp [y]; ring
      have hexp_y : (1 + y) ^ l ≤ Real.exp (y * (l : ℝ)) := by
        have hle : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
        calc
          (1 + y) ^ l ≤ Real.exp y ^ l := pow_le_pow_left₀ (by linarith) hle l
          _ = Real.exp ((l : ℝ) * y) := (Real.exp_nat_mul y l).symm
          _ = Real.exp (y * (l : ℝ)) := by ring_nf
      have hexp_mono : Real.exp (y * (l : ℝ)) ≤ Real.exp (y * Real.log x₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogx₀_gt_l.le hy_nn)
      have hexp_eq : Real.exp (y * Real.log x₀) = L / x₀ := by
        have hy_log : y * Real.log x₀ = Real.log L - Real.log x₀ := by
          dsimp [y, t]
          field_simp [hlogx₀_pos.ne']
        rw [hy_log, Real.exp_sub, Real.exp_log (zero_lt_one.trans hL1),
          Real.exp_log (zero_lt_one.trans hx₀_gt1)]
      change t ^ l ≤ L / x₀
      rw [← h1y]
      exact hexp_y.trans (hexp_mono.trans_eq hexp_eq)
    have hfx₀_le_fL : x₀ / Real.log x₀ ^ l ≤ L / Real.log L ^ l := by
      have hlogL_pos : 0 < Real.log L := Real.log_pos hL1
      rw [div_pow, div_le_div_iff₀ (pow_pos hlogx₀_pos l) (by positivity)] at hL_div_x₀
      rw [div_le_div_iff₀ (pow_pos hlogx₀_pos l) (pow_pos hlogL_pos l)]
      linarith
    linarith

/-- Distance from a real number $x$ to the nearest integer,
$\|x\| = |x - \mathrm{round}(x)|$. -/
@[expose] noncomputable def distInt (x : ℝ) : ℝ :=
  |x - round x|

/-- Definitional equality for `distInt`. -/
theorem distInt_def (x : ℝ) : distInt x = |x - round x| := rfl

/-- The nearest-integer distance satisfies $\|x\| \le |x - k|$ for every $k \in \mathbb{Z}$. -/
theorem distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - k| :=
  round_le x k

/-- The nearest-integer distance satisfies $\|x\| \le |x|$. -/
theorem distInt_le_abs (x : ℝ) : distInt x ≤ |x| := by
  simpa using distInt_le_abs_sub_int x 0

/-- There exists an integer achieving the nearest-integer distance `distInt x`. -/
theorem exists_int_distInt_eq (x : ℝ) : ∃ m : ℤ, distInt x = |x - m| :=
  ⟨round x, rfl⟩

/-- Periodicity of `distInt` under integer translation. -/
theorem distInt_add_intCast (x : ℝ) (k : ℤ) : distInt (x + k) = distInt x := by
  rw [distInt_def, distInt_def, round_add_intCast]
  push_cast
  ring_nf

/-- Evenness of `distInt`. -/
theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · refine (distInt_le_abs_sub_int (-x) (-round x)).trans_eq ?_
    rw [distInt_def, Int.cast_neg, sub_neg_eq_add, show -x + (round x : ℝ) = -(x - round x) by ring,
      abs_neg]
  · refine (distInt_le_abs_sub_int x (-round (-x))).trans_eq ?_
    rw [distInt_def, Int.cast_neg, sub_neg_eq_add,
      show x + (round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg]

/-- Subadditivity of `distInt`. -/
theorem distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  refine (distInt_le_abs_sub_int (x + y) (round x + round y)).trans ?_
  rw [distInt_def, distInt_def, Int.cast_add,
    show x + y - ((round x : ℝ) + round y) = (x - round x) + (y - round y) by ring]
  exact abs_add_le _ _

/-- The Dujella–Pethő reduction margin $\varepsilon = \|\mu q\| - M \|\tau q\|$. -/
@[expose] noncomputable def dujellaPethoEps (M : ℕ) (τ μ : ℝ) (q : ℕ) : ℝ :=
  distInt (μ * q) - M * distInt (τ * q)

/-- Definitional equality for `dujellaPethoEps`. -/
theorem dujellaPethoEps_def (M : ℕ) (τ μ : ℝ) (q : ℕ) :
    dujellaPethoEps M τ μ q = distInt (μ * q) - M * distInt (τ * q) := rfl

/-- Core Dujella–Pethő elimination step for any positive multiplier $q \ge 1$ with
$\varepsilon = \|\mu q\| - M \|\tau q\| > 0$. -/
theorem not_dujellaPetho_abs_lt_of_le {M q : ℕ} {τ μ A B : ℝ}
    (hq : 1 ≤ q) (hA : 0 < A) (hB : 1 < B) (hε : 0 < dujellaPethoEps M τ μ q)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hk : Real.log (A * (q : ℝ) / dujellaPethoEps M τ μ q) / Real.log B ≤ (k : ℝ)) :
    ¬|(m : ℝ) * τ - (n : ℝ) + μ| < A * B ^ (-k) := by
  intro hlt
  set ε : ℝ := dujellaPethoEps M τ μ q
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB
  have hAq_pos : 0 < A * (q : ℝ) := mul_pos hA hq_pos
  have hratio_le : A * (q : ℝ) / ε ≤ B ^ k := by
    have h1 : Real.log (A * (q : ℝ) / ε) ≤ Real.log (B ^ k) := by
      rw [Real.log_zpow]
      exact (div_le_iff₀ hlogB_pos).mp hk
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (div_pos hAq_pos hε), Real.exp_log (zpow_pos hB_pos k)] at h2
  have hAqBk : A * (q : ℝ) * B ^ (-k) ≤ ε := by
    rw [zpow_neg, ← div_eq_mul_inv, div_le_iff₀ (zpow_pos hB_pos k)]
    have h1 := (div_le_iff₀ hε).mp hratio_le
    linarith
  have hmul_lt : |((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ)| < ε := by
    rw [abs_mul, abs_of_pos hq_pos]
    calc
      |(m : ℝ) * τ - (n : ℝ) + μ| * (q : ℝ) < A * B ^ (-k) * (q : ℝ) :=
        mul_lt_mul_of_pos_right hlt hq_pos
      _ = A * (q : ℝ) * B ^ (-k) := by ring
      _ ≤ ε := hAqBk
  have hm_dist : distInt ((m : ℝ) * (τ * (q : ℝ))) ≤ (M : ℝ) * distInt (τ * (q : ℝ)) := by
    have h1 : distInt ((m : ℝ) * (τ * (q : ℝ))) ≤
        |(m : ℝ) * (τ * (q : ℝ)) - ((m * round (τ * (q : ℝ)) : ℤ) : ℝ)| :=
      distInt_le_abs_sub_int _ _
    have h2 : |(m : ℝ) * (τ * (q : ℝ)) - ((m * round (τ * (q : ℝ)) : ℤ) : ℝ)| =
        (m.natAbs : ℝ) * distInt (τ * (q : ℝ)) := by
      rw [distInt_def, Int.cast_mul, ← mul_sub, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
    have h3 : (m.natAbs : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)))
  have hμ_le : distInt (μ * (q : ℝ)) ≤
      |((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ)| + (M : ℝ) * distInt (τ * (q : ℝ)) := by
    have hsplit : μ * (q : ℝ) =
        (((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ) + -((m : ℝ) * (τ * (q : ℝ)))) +
          ((n * (q : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hsplit, distInt_add_intCast]
    calc
      distInt (((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ) + -((m : ℝ) * (τ * (q : ℝ))))
          ≤ distInt (((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ)) +
            distInt (-((m : ℝ) * (τ * (q : ℝ)))) := distInt_add_le _ _
      _ = distInt (((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ)) +
            distInt ((m : ℝ) * (τ * (q : ℝ))) := by rw [distInt_neg]
      _ ≤ |((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ)| + (M : ℝ) * distInt (τ * (q : ℝ)) :=
            add_le_add (distInt_le_abs _) hm_dist
  have hε_eq : ε = distInt (μ * (q : ℝ)) - (M : ℝ) * distInt (τ * (q : ℝ)) := rfl
  linarith

/-- **Dujella–Pethő convergent reduction.** For a natural bound $M$, irrational $\tau$,
continued-fraction convergent index $j$ with $6 M < q_j(\tau)$, real $\mu, A, B$ with
$A > 0$, $B > 1$, and $\varepsilon = \varepsilon_M(\tau, \mu; q_j(\tau)) > 0$, there is no
solution in natural numbers $u, v, w$ with $u \le M$ and
$w \ge \log(A q_j(\tau) / \varepsilon) / \log B$ to $0 < |u \tau - v + \mu| < A B^{-w}$. -/
theorem dujellaPetho_convergent_bound {M j : ℕ} {τ μ A B : ℝ}
    (_hτ : Irrational τ) (hq : 6 * M < (τ.convergent j).den)
    (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < dujellaPethoEps M τ μ (τ.convergent j).den)
    {u v w : ℕ} (huM : u ≤ M)
    (hw_ge :
      Real.log (A * (τ.convergent j).den / dujellaPethoEps M τ μ (τ.convergent j).den) /
        Real.log B ≤ w) :
    ¬(0 < |(u : ℝ) * τ - v + μ| ∧ |(u : ℝ) * τ - v + μ| < A * B ^ (-(w : ℤ))) := by
  rintro ⟨_, hlt⟩
  have hu_abs : (u : ℤ).natAbs ≤ M := by simpa using huM
  have hw_ge' :
      Real.log (A * (τ.convergent j).den / dujellaPethoEps M τ μ (τ.convergent j).den) /
        Real.log B ≤ ((w : ℤ) : ℝ) := by
    exact_mod_cast hw_ge
  exact not_dujellaPetho_abs_lt_of_le (M := M) (q := (τ.convergent j).den)
    (Nat.one_le_of_lt ((Nat.zero_le _).trans_lt hq)) hA hB hε
    (m := (u : ℤ)) (n := (v : ℤ)) (k := (w : ℤ)) hu_abs hw_ge' (by simpa using hlt)

/-! ### Quadratic field $\mathbb{Q}(\varphi)$, nonvanishing, and Weil heights -/

/-- The real quadratic intermediate field $\mathbb{Q}(\varphi) \subseteq \mathbb{R}$. -/
noncomputable abbrev goldenField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.goldenRatio}

/-- The degree $[\mathbb{Q}(\varphi) : \mathbb{Q}]$ equals $2$. -/
theorem finrank_goldenField : Module.finrank ℚ goldenField = 2 :=
  Pell.finrank_adjoin_goldenRatio

/-- The intermediate field $\mathbb{Q}(\varphi)$ is finite-dimensional over $\mathbb{Q}$. -/
theorem finiteDimensional_goldenField : FiniteDimensional ℚ goldenField :=
  Module.finite_of_finrank_pos (by rw [finrank_goldenField]; decide)

/-- $\sqrt{5}$ lies in $\mathbb{Q}(\varphi)$ since $\sqrt{5} = 2\varphi - 1$. -/
theorem sqrt_five_mem_goldenField : Real.sqrt 5 ∈ goldenField := by
  have hphi : Real.goldenRatio ∈ goldenField :=
    IntermediateField.mem_adjoin_simple_self ℚ Real.goldenRatio
  have h2 : (2 : ℝ) ∈ goldenField := goldenField.algebraMap_mem 2
  have h1 : (1 : ℝ) ∈ goldenField := goldenField.one_mem
  have heq : Real.sqrt 5 = 2 * Real.goldenRatio - 1 := by
    rw [Real.goldenRatio]
    ring
  rw [heq]
  exact goldenField.sub_mem (goldenField.mul_mem h2 hphi) h1

/-- Power reduction $\varphi^{t+1} = F_{t+1} \varphi + F_t$ for all $t \in \mathbb{N}$. -/
theorem goldenRatio_pow_eq_fib_mul_add (t : ℕ) :
    Real.goldenRatio ^ (t + 1) = (Nat.fib (t + 1) : ℝ) * Real.goldenRatio + (Nat.fib t : ℝ) := by
  rw [← Real.goldenRatio_mul_fib_succ_add_fib t]
  ring

/-- For any nonzero rational $c \in \mathbb{Q}$ and $t \ge 1$, $c \varphi^t$ is irrational. -/
theorem rat_mul_goldenRatio_pow_ne_ratCast {c q : ℚ} (hc : c ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    (c : ℝ) * Real.goldenRatio ^ t ≠ (q : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, by omega⟩
  intro heq
  rw [goldenRatio_pow_eq_fib_mul_add m] at heq
  have hfib_pos : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  have hcoeff_ne : ((c * (Nat.fib (m + 1) : ℚ)) : ℚ) ≠ 0 :=
    mul_ne_zero hc (Nat.cast_ne_zero.mpr hfib_pos.ne')
  have hphi_rat :
      Real.goldenRatio =
        (((q - c * (Nat.fib m : ℚ)) / (c * (Nat.fib (m + 1) : ℚ)) : ℚ) : ℝ) := by
    have hcoeffR : (c : ℝ) * (Nat.fib (m + 1) : ℝ) ≠ 0 := by exact_mod_cast hcoeff_ne
    push_cast
    rw [eq_div_iff hcoeffR]
    linarith
  exact Real.goldenRatio_irrational ⟨(q - c * (Nat.fib m : ℚ)) / (c * (Nat.fib (m + 1) : ℚ)),
    hphi_rat.symm⟩

/-- For any nonzero rational $c \in \mathbb{Q}$, rational $q \in \mathbb{Q}$, and $t \ge 1$,
$c \varphi^t \ne q \sqrt{5}$. -/
theorem rat_mul_goldenRatio_pow_ne_ratCast_mul_sqrt_five {c q : ℚ} (hc : c ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) :
    (c : ℝ) * Real.goldenRatio ^ t ≠ (q : ℝ) * Real.sqrt 5 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, by omega⟩
  intro heq
  rw [goldenRatio_pow_eq_fib_mul_add m, Real.goldenRatio] at heq
  have hfib_succ_pos : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  have hnum_pos : (0 : ℚ) < 2 * (Nat.fib m : ℚ) + (Nat.fib (m + 1) : ℚ) := by
    have h1 : (0 : ℚ) ≤ (Nat.fib m : ℚ) := Nat.cast_nonneg _
    have h2 : (0 : ℚ) < (Nat.fib (m + 1) : ℚ) := Nat.cast_pos.mpr hfib_succ_pos
    linarith
  have hA_ne : ((c * (2 * (Nat.fib m : ℚ) + (Nat.fib (m + 1) : ℚ)) / 2 : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast div_ne_zero (mul_ne_zero hc hnum_pos.ne') two_ne_zero
  have hB_ne : ((q - c * (Nat.fib (m + 1) : ℚ) / 2 : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have heq' :
        ((c * (2 * (Nat.fib m : ℚ) + (Nat.fib (m + 1) : ℚ)) / 2 : ℚ) : ℝ) =
          ((q - c * (Nat.fib (m + 1) : ℚ) / 2 : ℚ) : ℝ) * Real.sqrt 5 := by
      push_cast at heq ⊢
      linarith
    rw [h0, zero_mul] at heq'
    exact hA_ne heq'
  have hsqrt_rat :
      Real.sqrt 5 =
        (((c * (2 * (Nat.fib m : ℚ) + (Nat.fib (m + 1) : ℚ)) / 2) /
          (q - c * (Nat.fib (m + 1) : ℚ) / 2) : ℚ) : ℝ) := by
    rw [Rat.cast_div, eq_div_iff hB_ne]
    push_cast at heq ⊢
    linarith
  have hirr5 : Irrational (Real.sqrt 5) :=
    Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
  exact hirr5 ⟨_, hsqrt_rat.symm⟩

/-- Twice the absolute logarithmic Weil height of $2$ is $2 \log 2$. -/
theorem two_mul_absLogHeight₁_two :
    2 * NumberField.absLogHeight₁ (2 : ℝ) = 2 * Real.log 2 := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, NumberField.absLogHeight₁_natCast]

/-- Twice the absolute logarithmic Weil height of $\varphi$ is $\log \varphi$. -/
theorem two_mul_absLogHeight₁_goldenRatio :
    2 * NumberField.absLogHeight₁ Real.goldenRatio = Real.log Real.goldenRatio := by
  rw [Pell.absLogHeight₁_goldenRatio]
  ring

private lemma absLogHeight₁_ratCast_div_le (x y : ℕ) (hy : 0 < y) :
    NumberField.absLogHeight₁ (((x : ℚ) / (y : ℚ) : ℚ) : ℝ) ≤
      Real.log (max (x : ℝ) (y : ℝ)) := by
  rw [NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁]
  have hyZ : (y : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hy.ne'
  have hmul :
      Height.mulHeight₁ (((x : ℤ) : ℚ) / (y : ℤ)) ≤ max |((x : ℤ) : ℝ)| |((y : ℤ) : ℝ)| :=
    Rat.mulHeight₁_intCast_div_le (x : ℤ) hyZ
  have hcast : (((x : ℤ) : ℚ) / (y : ℤ)) = (x : ℚ) / (y : ℚ) := by simp
  rw [hcast] at hmul
  have habs_x : |((x : ℤ) : ℝ)| = (x : ℝ) := by simp
  have habs_y : |((y : ℤ) : ℝ)| = (y : ℝ) := by simp
  rw [habs_x, habs_y] at hmul
  have hmax_pos : (0 : ℝ) < max (x : ℝ) (y : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hy) (le_max_right _ _)
  exact Real.log_le_log (Height.mulHeight₁_pos _) hmul

/-- Twice the absolute logarithmic Weil height of $5\sqrt{5}/3$ is $\log 125$. -/
theorem two_mul_absLogHeight₁_five_sqrt_five_div_three :
    2 * NumberField.absLogHeight₁ (5 * Real.sqrt 5 / 3) = Real.log 125 := by
  have hpow : 2 * NumberField.absLogHeight₁ (5 * Real.sqrt 5 / 3) =
      NumberField.absLogHeight₁ ((5 * Real.sqrt 5 / 3) ^ 2) := by
    simpa [Nat.cast_ofNat] using (NumberField.absLogHeight₁_pow (5 * Real.sqrt 5 / 3) 2).symm
  have hsq : (5 * Real.sqrt 5 / 3) ^ 2 = ((125 / 9 : ℚ) : ℝ) := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination (25 / 9 : ℝ) * h5
  rw [hpow, hsq, NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁]
  have hcop : IsCoprime (125 : ℤ) 9 := by decide
  have hm := Rat.mulHeight₁_intCast_div_of_isCoprime hcop
  have hq : ((125 : ℤ) : ℚ) / (9 : ℤ) = (125 / 9 : ℚ) := by norm_num
  rw [hq] at hm
  rw [hm]
  norm_num

/-- Twice the absolute logarithmic Weil height of $3 F_k / 5$ is at most
$2 (\log 15 + (k - 1) \log \varphi)$ for $k \ge 1$. -/
theorem two_mul_absLogHeight₁_three_fib_div_five {k : ℕ} (hk : 1 ≤ k) :
    2 * NumberField.absLogHeight₁ (3 * (Nat.fib k : ℝ) / 5) ≤
      2 * (Real.log 15 + ((k : ℝ) - 1) * Real.log Real.goldenRatio) := by
  have hrat :
      3 * (Nat.fib k : ℝ) / 5 = ((((3 * Nat.fib k : ℕ) : ℚ) / (5 : ℚ) : ℚ) : ℝ) := by
    push_cast; ring
  rw [hrat]
  have hht := absLogHeight₁_ratCast_div_le (3 * Nat.fib k) 5 (by decide)
  have hfk_le := fib_cast_le_goldenRatio_zpow_sub_one hk
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hpow_ge1 : (1 : ℝ) ≤ Real.goldenRatio ^ ((k : ℤ) - 1) := by
    have hnonneg : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnonneg
    rw [hm, zpow_natCast]
    exact one_le_pow₀ hφ_gt1.le
  have hmax_le :
      max (((3 * Nat.fib k : ℕ) : ℝ)) ((5 : ℕ) : ℝ) ≤
        15 * Real.goldenRatio ^ ((k : ℤ) - 1) := by
    push_cast
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  have hlog :
      Real.log (max (((3 * Nat.fib k : ℕ) : ℝ)) ((5 : ℕ) : ℝ)) ≤
        Real.log 15 + ((k : ℝ) - 1) * Real.log Real.goldenRatio := by
    have hmax_pos : (0 : ℝ) < max (((3 * Nat.fib k : ℕ) : ℝ)) ((5 : ℕ) : ℝ) := by
      positivity
    calc
      Real.log (max (((3 * Nat.fib k : ℕ) : ℝ)) ((5 : ℕ) : ℝ))
          ≤ Real.log (15 * Real.goldenRatio ^ ((k : ℤ) - 1)) := Real.log_le_log hmax_pos hmax_le
      _ = Real.log 15 + Real.log (Real.goldenRatio ^ ((k : ℤ) - 1)) :=
          Real.log_mul (by norm_num) (zpow_ne_zero _ Real.goldenRatio_ne_zero)
      _ = Real.log 15 + ((k : ℝ) - 1) * Real.log Real.goldenRatio := by
          rw [Real.log_zpow, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hht' :
      NumberField.absLogHeight₁ ((((3 * Nat.fib k : ℕ) : ℚ) / (5 : ℚ) : ℚ) : ℝ) ≤
        Real.log 15 + ((k : ℝ) - 1) * Real.log Real.goldenRatio := by
    push_cast at hht hlog ⊢
    exact hht.trans hlog
  linarith

/-- Twice the absolute logarithmic Weil height of $3 F_k F_l / \sqrt{5}$ is at most
$2 (\log(3\sqrt{5}) + (k - 1)\log\varphi + (l - 1)\log\varphi)$ for $k, l \ge 1$. -/
theorem two_mul_absLogHeight₁_three_fib_mul_fib_div_sqrt_five {k l : ℕ} (hk : 1 ≤ k)
    (hl : 1 ≤ l) :
    2 * NumberField.absLogHeight₁ (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5) ≤
      2 * (Real.log (3 * Real.sqrt 5) + ((k : ℝ) - 1) * Real.log Real.goldenRatio +
        ((l : ℝ) - 1) * Real.log Real.goldenRatio) := by
  set α₃ : ℝ := 3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) / Real.sqrt 5
  have hpow : 2 * NumberField.absLogHeight₁ α₃ = NumberField.absLogHeight₁ (α₃ ^ 2) := by
    simpa [Nat.cast_ofNat] using (NumberField.absLogHeight₁_pow α₃ 2).symm
  have hsq :
      α₃ ^ 2 = ((((3 * Nat.fib k * Nat.fib l) ^ 2 : ℕ) : ℚ) / (5 : ℚ) : ℚ) := by
    dsimp [α₃]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [div_pow, h5]
    push_cast
    ring
  rw [hpow, hsq]
  have hht := absLogHeight₁_ratCast_div_le ((3 * Nat.fib k * Nat.fib l) ^ 2) 5 (by decide)
  have hfk_pos : 1 ≤ Nat.fib k := Nat.fib_pos.mpr hk
  have hfl_pos : 1 ≤ Nat.fib l := Nat.fib_pos.mpr hl
  have hge9 : 5 ≤ (3 * Nat.fib k * Nat.fib l) ^ 2 := by
    have h3 : 3 ≤ 3 * Nat.fib k * Nat.fib l := by nlinarith
    nlinarith
  have hmax_eq :
      max (((3 * Nat.fib k * Nat.fib l) ^ 2 : ℕ) : ℝ) ((5 : ℕ) : ℝ) =
        (((3 * Nat.fib k * Nat.fib l) ^ 2 : ℕ) : ℝ) :=
    max_eq_left (by exact_mod_cast hge9)
  rw [hmax_eq] at hht
  have hfk_le := fib_cast_le_goldenRatio_zpow_sub_one hk
  have hfl_le := fib_cast_le_goldenRatio_zpow_sub_one hl
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hprod_le :
      (3 : ℝ) * (Nat.fib k : ℝ) * (Nat.fib l : ℝ) ≤
        (3 * Real.sqrt 5) * Real.goldenRatio ^ ((k : ℤ) - 1) *
          Real.goldenRatio ^ ((l : ℤ) - 1) := by
    have hsqrt_gt1 : 1 ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : (Nat.fib k : ℝ) * (Nat.fib l : ℝ) ≤
        Real.goldenRatio ^ ((k : ℤ) - 1) * Real.goldenRatio ^ ((l : ℤ) - 1) :=
      mul_le_mul hfk_le hfl_le (Nat.cast_nonneg _) (zpow_nonneg hφ.le _)
    have h3 : (3 : ℝ) ≤ 3 * Real.sqrt 5 := by linarith
    have h2 := mul_le_mul h3 h1 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    linarith [show (3 * Real.sqrt 5) *
        (Real.goldenRatio ^ ((k : ℤ) - 1) * Real.goldenRatio ^ ((l : ℤ) - 1)) =
      (3 * Real.sqrt 5) * Real.goldenRatio ^ ((k : ℤ) - 1) *
        Real.goldenRatio ^ ((l : ℤ) - 1) by ring]
  have hsq_le :
      (((3 * Nat.fib k * Nat.fib l) ^ 2 : ℕ) : ℝ) ≤
        ((3 * Real.sqrt 5) * Real.goldenRatio ^ ((k : ℤ) - 1) *
          Real.goldenRatio ^ ((l : ℤ) - 1)) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) hprod_le 2
  have hlog_sq :
      Real.log (((3 * Nat.fib k * Nat.fib l) ^ 2 : ℕ) : ℝ) ≤
        2 * (Real.log (3 * Real.sqrt 5) + ((k : ℝ) - 1) * Real.log Real.goldenRatio +
          ((l : ℝ) - 1) * Real.log Real.goldenRatio) := by
    have hpos_lhs : (0 : ℝ) < (((3 * Nat.fib k * Nat.fib l) ^ 2 : ℕ) : ℝ) := by positivity
    calc
      Real.log (((3 * Nat.fib k * Nat.fib l) ^ 2 : ℕ) : ℝ)
          ≤ Real.log (((3 * Real.sqrt 5) * Real.goldenRatio ^ ((k : ℤ) - 1) *
              Real.goldenRatio ^ ((l : ℤ) - 1)) ^ 2) := Real.log_le_log hpos_lhs hsq_le
      _ = 2 * Real.log ((3 * Real.sqrt 5) * Real.goldenRatio ^ ((k : ℤ) - 1) *
            Real.goldenRatio ^ ((l : ℤ) - 1)) := Real.log_pow _ 2
      _ = 2 * (Real.log (3 * Real.sqrt 5) + ((k : ℝ) - 1) * Real.log Real.goldenRatio +
            ((l : ℝ) - 1) * Real.log Real.goldenRatio) := by
          rw [Real.log_mul (by positivity) (zpow_ne_zero _ hφ.ne'),
            Real.log_mul (by positivity) (zpow_ne_zero _ hφ.ne'),
            Real.log_zpow, Real.log_zpow, Int.cast_sub, Int.cast_sub, Int.cast_natCast,
            Int.cast_natCast]
          norm_num
  exact (hht.trans hlog_sq).trans_eq' (by push_cast; rfl)

end Papers.arxiv_2607_20763
