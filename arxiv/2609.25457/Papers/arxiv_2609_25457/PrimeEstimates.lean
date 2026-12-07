module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Quantitative Prime Estimates and Power-Tail Bounds

This module formalizes the prime-counting, prime-reciprocal, Chebyshev $\theta$, $j$-th prime,
quantitative Prime Number Theorem, and elementary prime-power tail estimates from Francesco
Cellarosi's *Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), proven under standard Lean
axioms.

## Main declarations

- `exists_primeCounting_le_const_mul_div_log`: explicit upper bound
  $\pi(x) \le c_1 x / \log x$ for $x \ge 2$.
- `exists_mertensSecondSum_le_log_log_add`: Mertens second-sum upper bound
  $\sum_{p \le x} p^{-1} \le \log\log x + c_2$ for $x \ge 2$.
- `theta_le_two_mul`, `exists_theta_le_two_mul`: unconditional and threshold bounds
  $\theta(x) \le 2x$.
- `exists_nth_prime_le_const_mul_log`, `exists_nth_prime_add_one_le_const_mul_log`:
  $O(j \log j)$ upper bounds for the $j$-th prime in 1-indexed and 0-indexed forms.
- `exists_abs_primeCounting_sub_logIntegral_le`,
  `exists_abs_primeCounting_sub_logIntegral_rpow_le`: quantitative Prime Number Theorem error
  $\pi(x) - \mathrm{Li}(x) = O_A(x / (\log x)^A)$ for `A : ℕ` and real `A > 0`.
- `summable_nat_gt_rpow_inv`, `summable_nat_prime_gt_rpow_inv`, `summable_prime_gt_rpow_inv`,
  `tsum_nat_prime_gt_rpow_inv_eq_tsum_prime`, `tsum_nat_gt_rpow_inv_le`,
  `tsum_nat_gt_rpow_inv_le_two_mul`, `tsum_prime_gt_rpow_inv_le_tsum_nat`,
  `tsum_prime_gt_rpow_inv_le`, `tsum_prime_gt_rpow_inv_le_two_mul`,
  `tsum_nat_prime_gt_rpow_inv_le`, `tsum_nat_prime_gt_rpow_inv_le_two_mul`:
  integral-comparison tail bounds for $\sum_{p > u} p^{-s}$ and $\sum_{n > u} n^{-s}$.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- Section 2:
  - `\label{eq:prime-count-constant+mertens-constant}` part 1:
    `exists_primeCounting_le_const_mul_div_log`
  - `\label{eq:prime-count-constant+mertens-constant}` part 2:
    `exists_mertensSecondSum_le_log_log_add`
  - `\label{eq:theta-threshold}`: `theta_le_two_mul`, `exists_theta_le_two_mul`
  - $p_j = O(j \log j)$: `exists_nth_prime_le_const_mul_log`,
    `exists_nth_prime_add_one_le_const_mul_log`
  - `\label{eq:prime-number-theorem}`: `exists_abs_primeCounting_sub_logIntegral_le`,
    `exists_abs_primeCounting_sub_logIntegral_rpow_le`
- Section 3 (`\label{eq:elementary-power-tail}`, lines 1309–1315):
  `summable_prime_gt_rpow_inv`, `summable_nat_prime_gt_rpow_inv`,
  `tsum_nat_gt_rpow_inv_le`, `tsum_nat_gt_rpow_inv_le_two_mul`,
  `tsum_prime_gt_rpow_inv_le`, `tsum_prime_gt_rpow_inv_le_two_mul`,
  `tsum_nat_prime_gt_rpow_inv_le`, `tsum_nat_prime_gt_rpow_inv_le_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory

/-! ### Elementary Logarithm Helpers -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_inv : (2 : ℝ)⁻¹ < Real.exp (-(1 / 2)) := by
    have h := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    linarith
  rw [Real.exp_neg, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)] at hexp_inv
  exact (Real.lt_log_iff_exp_lt two_pos).mpr hexp_inv

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp two_pos]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith [log_two_lt_one]

private lemma log_le_sqrt_of_pos {y : ℝ} (hy : 0 < y) : Real.log y ≤ √y := by
  have hsq : 0 < √y := Real.sqrt_pos.mpr hy
  have h1 : Real.log (√y / 2) ≤ √y / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hsq)
  rw [Real.log_div hsq.ne' two_ne_zero, Real.log_sqrt hy.le] at h1
  linarith [log_two_lt_one]

/-! ### Prime-Counting, Mertens, Chebyshev, and Quantitative PNT Estimates -/

/-- Upper bound for the prime-counting function: there exists `c₁ > 0` such that
`π(⌊x⌋₊) ≤ c₁ * x / Real.log x` for all `x ≥ 2`. -/
theorem exists_primeCounting_le_const_mul_div_log :
    ∃ c₁ > 0, ∀ x : ℝ, 2 ≤ x → (⌊x⌋₊.primeCounting : ℝ) ≤ c₁ * x / Real.log x := by
  refine ⟨2 * Real.log 4 + 1, by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)], ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_le_log4_mul_div (by linarith : 1 < x)
  have hsqrt_div : √x ≤ x / Real.log x := by
    rw [le_div_iff₀ hlogx]
    calc √x * Real.log x ≤ √x * √x :=
          mul_le_mul_of_nonneg_left (log_le_sqrt_of_pos hx0) (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx0.le
  have hfirst : Real.log 4 * x / Real.log √x = (2 * Real.log 4) * x / Real.log x := by
    rw [Real.log_sqrt hx0.le]
    field_simp [hlogx.ne']
  rw [hfirst] at hpi
  calc (⌊x⌋₊.primeCounting : ℝ)
      ≤ (2 * Real.log 4) * x / Real.log x + √x := hpi
    _ ≤ (2 * Real.log 4) * x / Real.log x + x / Real.log x := by gcongr
    _ = (2 * Real.log 4 + 1) * x / Real.log x := by ring

/-- Upper bound for the prime-reciprocal sum: there exists `c₂ > 0` such that
`∑_{p ≤ ⌊x⌋₊} p⁻¹ ≤ Real.log (Real.log x) + c₂` for all `x ≥ 2`. -/
theorem exists_mertensSecondSum_le_log_log_add :
    ∃ c₂ > 0, ∀ x : ℝ, 2 ≤ x →
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) ≤ Real.log (Real.log x) + c₂ := by
  set c₂ : ℝ := EulerProduct.meisselMertensConstant + 15 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbound : ∀ x : ℝ, 2 ≤ x →
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) ≤ Real.log (Real.log x) + c₂ := by
    intro x hx
    have hlog_le : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
    have hm :=
      (abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        hx)).2
    have hdiv : 15 / Real.log x ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) hlog2 hlog_le
    have hsum : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) = EulerProduct.mertensSecondSum x := by
      rw [EulerProduct.mertensSecondSum_eq]
      exact sum_congr rfl fun _ _ ↦ (one_div _).symm
    rw [hsum]
    dsimp only [c₂]
    linarith
  have hc₂_pos : 0 < c₂ := by
    have h2 := hbound 2 le_rfl
    have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊, (p : ℝ)⁻¹ :=
      sum_nonneg fun _ _ ↦ by positivity
    have hloglog2 : Real.log (Real.log 2) < 0 := Real.log_neg hlog2 log_two_lt_one
    linarith
  exact ⟨c₂, hc₂_pos, hbound⟩

/-- Unconditional Chebyshev `θ` bound: `Chebyshev.theta x ≤ 2 * x` for all `x ≥ 0`. -/
theorem theta_le_two_mul {x : ℝ} (hx : 0 ≤ x) : Chebyshev.theta x ≤ 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right log_four_lt_two.le hx)

/-- Threshold form of Chebyshev's `θ` upper bound: there exists `x₀ ≥ 2` such that
`Chebyshev.theta x ≤ 2 * x` for all `x ≥ x₀`. -/
theorem exists_theta_le_two_mul :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → Chebyshev.theta x ≤ 2 * x :=
  ⟨2, le_rfl, fun _ hx ↦ theta_le_two_mul (by linarith)⟩

private lemma primeCounting_nth_prime (k : ℕ) :
    (Nat.nth Nat.Prime k).primeCounting = k + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_succ, ite_eq_left (Nat.prime_nth_prime k)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq k)

private lemma nth_prime_sub_one_le_eight_mul_log {j : ℕ} (hj : 2 ≤ j) :
    (Nat.nth Nat.Prime (j - 1) : ℝ) ≤ 8 * (j : ℝ) * Real.log (j : ℝ) := by
  rcases eq_or_lt_of_le hj with rfl | hj3
  · rw [show (2 - 1 : ℕ) = 1 by rfl, Nat.nth_prime_one_eq_three]
    push_cast
    linarith [half_lt_log_two]
  · set p : ℕ := Nat.nth Nat.Prime (j - 1)
    have hp4 : 4 ≤ p := by
      have h1 := Nat.add_two_le_nth_prime (j - 1)
      omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hpi : p.primeCounting = j := by
      rw [primeCounting_nth_prime (j - 1)]
      omega
    have hcheb := Chebyshev.pi_ge_of_four_le hp4
    rw [hpi] at hcheb
    have hp_mul : (p : ℝ) / 2 ≤ (j : ℝ) * Real.log (p : ℝ) := by
      have hmul : (p : ℝ) * Real.log 2 ≤ (j : ℝ) * Real.log (p : ℝ) :=
        (div_le_iff₀ hlogp_pos).mp hcheb
      have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) * Real.log 2 := by
        nlinarith [half_lt_log_two]
      exact hhalf.trans hmul
    have hsqrt_le : √(p : ℝ) ≤ 2 * (j : ℝ) := by
      have hsq_pos : 0 < √(p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have hp_eq : (p : ℝ) = √(p : ℝ) * √(p : ℝ) := (Real.mul_self_sqrt hp_pos.le).symm
      have h1 : (p : ℝ) / 2 ≤ (j : ℝ) * √(p : ℝ) :=
        hp_mul.trans (mul_le_mul_of_nonneg_left (log_le_sqrt_of_pos hp_pos) (Nat.cast_nonneg j))
      nlinarith
    have hp_le_sq : (p : ℝ) ≤ 4 * (j : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [Real.sq_sqrt hp_pos.le] at hsq
      linarith
    have hj2 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      nlinarith
    have hp_le_pow4 : (p : ℝ) ≤ (j : ℝ) ^ 4 := by
      calc (p : ℝ) ≤ 4 * (j : ℝ) ^ 2 := hp_le_sq
        _ ≤ (j : ℝ) ^ 2 * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hj2 (sq_nonneg _)
        _ = (j : ℝ) ^ 4 := by ring
    have hlogp_le : Real.log (p : ℝ) ≤ 4 * Real.log (j : ℝ) := by
      calc Real.log (p : ℝ) ≤ Real.log ((j : ℝ) ^ 4) := Real.log_le_log hp_pos hp_le_pow4
        _ = 4 * Real.log (j : ℝ) := by rw [Real.log_pow]; push_cast; ring
    have hfinal : (p : ℝ) / 2 ≤ 4 * (j : ℝ) * Real.log (j : ℝ) := by
      calc (p : ℝ) / 2 ≤ (j : ℝ) * Real.log (p : ℝ) := hp_mul
        _ ≤ (j : ℝ) * (4 * Real.log (j : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg j)
        _ = 4 * (j : ℝ) * Real.log (j : ℝ) := by ring
    linarith

/-- Asymptotic upper bound for the 1-indexed `j`-th prime: there exists `C > 0` such that
`Nat.nth Nat.Prime (j - 1) ≤ C * j * Real.log j` for all `j ≥ 2`. -/
theorem exists_nth_prime_le_const_mul_log :
    ∃ C > 0, ∀ j : ℕ, 2 ≤ j → (Nat.nth Nat.Prime (j - 1) : ℝ) ≤ C * (j : ℝ) * Real.log (j : ℝ) :=
  ⟨8, by norm_num, fun _ hj ↦ nth_prime_sub_one_le_eight_mul_log hj⟩

/-- Asymptotic upper bound for the 0-indexed `j`-th prime: there exists `C > 0` such that
`Nat.nth Nat.Prime j ≤ C * (j + 1) * Real.log (j + 1)` for all `j ≥ 1`. -/
theorem exists_nth_prime_add_one_le_const_mul_log :
    ∃ C > 0, ∀ j : ℕ, 1 ≤ j →
      (Nat.nth Nat.Prime j : ℝ) ≤ C * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) :=
  ⟨8, by norm_num, fun j hj ↦ by
    simpa [Nat.add_sub_cancel] using nth_prime_sub_one_le_eight_mul_log (by omega : 2 ≤ j + 1)⟩

/-- Quantitative Prime Number Theorem for natural exponents `A : ℕ`: there exists `C > 0` such that
`|π(⌊x⌋₊) - \mathrm{Li}(x)| ≤ C * x / (Real.log x) ^ A` for all `x ≥ 2`. -/
theorem exists_abs_primeCounting_sub_logIntegral_le (A : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C, hC, hbound⟩ := Chebyshev.exists_abs_primeCounting_sub_integral_inv_log_le A
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [TauCeti.Real.logIntegral_def]
  exact hbound x hx

/-- Quantitative Prime Number Theorem for positive real exponents `A > 0`: there exists `C > 0`
such that `|π(⌊x⌋₊) - \mathrm{Li}(x)| ≤ C * x / (Real.log x) ^ A` for all `x ≥ 2`. -/
theorem exists_abs_primeCounting_sub_logIntegral_rpow_le {A : ℝ} (hA : 0 < A) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * x / (Real.log x) ^ A := by
  let n : ℕ := ⌈A⌉₊
  obtain ⟨C, hC, hbound⟩ := exists_abs_primeCounting_sub_logIntegral_le n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hAn : A ≤ (n : ℝ) := Nat.le_ceil A
  set C' : ℝ := max C (C / (Real.log 2) ^ n)
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', hC'_pos, fun x hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hrpow_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx A
  rcases le_or_gt (Real.exp 1) x with hexp | hexp
  · have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hexp
    have hpow_le : (Real.log x) ^ A ≤ (Real.log x) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 hAn
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ C * x / (Real.log x) ^ n := hbound x hx
      _ ≤ C * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_left (by positivity) hrpow_pos hpow_le
      _ ≤ C' * x / (Real.log x) ^ A := by gcongr; exact le_max_left _ _
  · have hlog1 : Real.log x ≤ 1 := by
      simpa using (Real.log_le_log (by linarith) hexp.le)
    have hrpow_le_one : (Real.log x) ^ A ≤ 1 := Real.rpow_le_one hlogx.le hlog1 hA.le
    have hlog2_le : (Real.log 2) ^ n ≤ (Real.log x) ^ n :=
      pow_le_pow_left₀ hlog2.le (Real.log_le_log two_pos hx) n
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ C * x / (Real.log x) ^ n := hbound x hx
      _ ≤ C * x / (Real.log 2) ^ n :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hlog2 n) hlog2_le
      _ = (C / (Real.log 2) ^ n) * x / 1 := by ring
      _ ≤ (C / (Real.log 2) ^ n) * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le_one
      _ ≤ C' * x / (Real.log x) ^ A := by gcongr; exact le_max_right _ _

/-! ### Elementary Power-Tail Bounds -/

/-- For every real cutoff `u` and `s > 1`, the tail series `n ↦ ((n : ℝ) ^ s)⁻¹` over `n > u`
is summable on `ℕ`. -/
theorem summable_nat_gt_rpow_inv (u : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ if u < (n : ℝ) then ((n : ℝ) ^ s)⁻¹ else 0) :=
  (Real.summable_nat_rpow_inv.mpr hs).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])

/-- For every real cutoff `u` and `s > 1`, the tail series over primes `p > u` in `ℕ`
is summable. -/
theorem summable_nat_prime_gt_rpow_inv (u : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : ℕ ↦ if p.Prime ∧ u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) :=
  (summable_nat_gt_rpow_inv u hs).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd h₁.2 h₂
      · positivity
      · exact le_rfl)

/-- For every real cutoff `u` and `s > 1`, the tail series over `p : Nat.Primes` with `p > u`
is summable. -/
theorem summable_prime_gt_rpow_inv (u : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ if u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) := by
  let f : ℕ → ℝ := fun n ↦ if u < (n : ℝ) then ((n : ℝ) ^ s)⁻¹ else 0
  have hf : Summable (fun n : ℕ ↦ if n.Prime then f n else 0) := by
    refine (summable_nat_prime_gt_rpow_inv u hs).congr fun p ↦ ?_
    by_cases hp : p.Prime <;> simp [f, hp]
  exact (Nat.Primes.summable_iff_summable_ite f).mpr hf

/-- Reindexing identity between the `ℕ`-indexed and `Nat.Primes`-indexed prime tail series. -/
theorem tsum_nat_prime_gt_rpow_inv_eq_tsum_prime (u s : ℝ) :
    (∑' p : ℕ, if p.Prime ∧ u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) =
      ∑' p : Nat.Primes, if u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0 := by
  let f : ℕ → ℝ := fun n ↦ if u < (n : ℝ) then ((n : ℝ) ^ s)⁻¹ else 0
  change (∑' p : ℕ, if p.Prime ∧ u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) =
    ∑' p : Nat.Primes, f p
  rw [Nat.Primes.tsum_eq_tsum_ite f]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p.Prime <;> simp [f, hp]

/-- Integral comparison for the integer tail sum: for `u ≥ 1` and `s > 1`,
`∑_{n > u} n ^ (-s) ≤ u ^ (-s) + u ^ (1 - s) / (s - 1)`. -/
theorem tsum_nat_gt_rpow_inv_le {u s : ℝ} (hu : 1 ≤ u) (hs : 1 < s) :
    (∑' n : ℕ, if u < (n : ℝ) then ((n : ℝ) ^ s)⁻¹ else 0) ≤
      u ^ (-s) + u ^ (1 - s) / (s - 1) := by
  set g : ℕ → ℝ := fun n ↦ if u < (n : ℝ) then ((n : ℝ) ^ s)⁻¹ else 0
  set m : ℕ := ⌊u⌋₊ + 1
  have hu0 : 0 < u := by linarith
  have hm_gt_u : u < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one u
  have hm_pos : 0 < (m : ℝ) := hu0.trans hm_gt_u
  have hg_sum : Summable g := summable_nat_gt_rpow_inv u hs
  have hsplit : ∑' n : ℕ, g n = ∑' k : ℕ, g (k + m) := by
    have h := hg_sum.sum_add_tsum_nat_add m
    have hzero : ∑ n ∈ range m, g n = 0 := by
      refine sum_eq_zero fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ u := by
        have hlt : n < ⌊u⌋₊ + 1 := mem_range.mp hn
        exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)).trans (Nat.floor_le hu0.le)
      exact ite_eq_right fun hlt ↦ absurd hlt (not_lt.mpr hn_le)
    rw [hzero, zero_add] at h
    exact h.symm
  have hshift : ∑' k : ℕ, g (k + m) = g m + ∑' k : ℕ, g (k + 1 + m) := by
    have hg_shift : Summable (fun k : ℕ ↦ g (k + m)) := (summable_nat_add_iff m).mpr hg_sum
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using hg_shift.tsum_eq_zero_add
  have hfirst : g m ≤ u ^ (-s) := by
    rw [show g m = ((m : ℝ) ^ s)⁻¹ from ite_eq_left hm_gt_u, Real.rpow_neg hu0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hu0 s) (Real.rpow_le_rpow hu0.le hm_gt_u.le (by linarith))
  let f : ℝ → ℝ := fun t ↦ t ^ (-s)
  have hf_anti : AntitoneOn f (Set.Ici (m : ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (hm_pos.trans_le ha) hab (by linarith)
  have hf_int : IntegrableOn f (Set.Ioi (m : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) hm_pos
  have hf_nn : ∀ t ∈ Set.Ioi (m : ℝ), 0 ≤ f t := fun t ht ↦
    Real.rpow_nonneg (hm_pos.trans ht).le _
  have htail_eq : (fun k : ℕ ↦ g (k + 1 + m)) = fun k : ℕ ↦ f ((k + m + 1 : ℕ) : ℝ) := by
    ext k
    have hk_gt : u < ((k + 1 + m : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ ((k + 1 + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m (k + 1)
      exact hm_gt_u.trans_le this
    dsimp only [g, f]
    rw [ite_eq_left hk_gt, show k + 1 + m = k + m + 1 by omega]
    exact (Real.rpow_neg (Nat.cast_nonneg _) s).symm
  have htail_le : ∑' k : ℕ, g (k + 1 + m) ≤ u ^ (1 - s) / (s - 1) := by
    rw [htail_eq]
    calc ∑' k : ℕ, f ((k + m + 1 : ℕ) : ℝ)
        ≤ ∫ t in Set.Ioi (m : ℝ), f t :=
          hf_anti.tsum_comp_add_le_integral m hf_int hf_nn
      _ = -(m : ℝ) ^ (-s + 1) / (-s + 1) :=
          integral_Ioi_rpow_of_lt (by linarith : -s < -1) hm_pos
      _ = (m : ℝ) ^ (1 - s) / (s - 1) := by
          rw [show -s + 1 = 1 - s by ring, ← neg_div_neg_eq, neg_neg, neg_sub]
      _ ≤ u ^ (1 - s) / (s - 1) :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hu0 hm_gt_u.le (by linarith)) (by linarith)
  rw [hsplit, hshift]
  exact add_le_add hfirst htail_le

/-- Elementary power-tail bound over `ℕ` for `s ≥ 2`: for `u ≥ 1` and `s ≥ 2`,
`∑_{n > u} n ^ (-s) ≤ 2 * u ^ (1 - s)`. -/
theorem tsum_nat_gt_rpow_inv_le_two_mul {u s : ℝ} (hu : 1 ≤ u) (hs : 2 ≤ s) :
    (∑' n : ℕ, if u < (n : ℝ) then ((n : ℝ) ^ s)⁻¹ else 0) ≤ 2 * u ^ (1 - s) := by
  have hle := tsum_nat_gt_rpow_inv_le hu (by linarith : 1 < s)
  have h1 : u ^ (-s) ≤ u ^ (1 - s) :=
    Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have h2 : u ^ (1 - s) / (s - 1) ≤ u ^ (1 - s) :=
    div_le_self (Real.rpow_nonneg (by linarith) _) (by linarith)
  linarith

/-- Comparison between the prime tail series and the full integer tail series. -/
theorem tsum_prime_gt_rpow_inv_le_tsum_nat (u : ℝ) {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, if u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) ≤
      ∑' n : ℕ, if u < (n : ℝ) then ((n : ℝ) ^ s)⁻¹ else 0 := by
  rw [← tsum_nat_prime_gt_rpow_inv_eq_tsum_prime]
  refine (summable_nat_prime_gt_rpow_inv u hs).tsum_le_tsum ?_ (summable_nat_gt_rpow_inv u hs)
  intro p
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd h₁.2 h₂
  · positivity
  · exact le_rfl

/-- Elementary power-tail bound over `Nat.Primes`: for `u ≥ 1` and `s > 1`,
`∑_{p > u} p ^ (-s) ≤ u ^ (-s) + u ^ (1 - s) / (s - 1)`. -/
theorem tsum_prime_gt_rpow_inv_le {u s : ℝ} (hu : 1 ≤ u) (hs : 1 < s) :
    (∑' p : Nat.Primes, if u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) ≤
      u ^ (-s) + u ^ (1 - s) / (s - 1) :=
  (tsum_prime_gt_rpow_inv_le_tsum_nat u hs).trans (tsum_nat_gt_rpow_inv_le hu hs)

/-- Elementary power-tail bound over `Nat.Primes` for `s ≥ 2`: for `u ≥ 1` and `s ≥ 2`,
`∑_{p > u} p ^ (-s) ≤ 2 * u ^ (1 - s)`. -/
theorem tsum_prime_gt_rpow_inv_le_two_mul {u s : ℝ} (hu : 1 ≤ u) (hs : 2 ≤ s) :
    (∑' p : Nat.Primes, if u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) ≤ 2 * u ^ (1 - s) :=
  (tsum_prime_gt_rpow_inv_le_tsum_nat u (by linarith)).trans
    (tsum_nat_gt_rpow_inv_le_two_mul hu hs)

/-- Elementary power-tail bound over `ℕ`: for `u ≥ 1` and `s > 1`,
`∑_{p prime, p > u} p ^ (-s) ≤ u ^ (-s) + u ^ (1 - s) / (s - 1)`. -/
theorem tsum_nat_prime_gt_rpow_inv_le {u s : ℝ} (hu : 1 ≤ u) (hs : 1 < s) :
    (∑' p : ℕ, if p.Prime ∧ u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) ≤
      u ^ (-s) + u ^ (1 - s) / (s - 1) := by
  rw [tsum_nat_prime_gt_rpow_inv_eq_tsum_prime]
  exact tsum_prime_gt_rpow_inv_le hu hs

/-- Elementary power-tail bound over `ℕ` for `s ≥ 2`: for `u ≥ 1` and `s ≥ 2`,
`∑_{p prime, p > u} p ^ (-s) ≤ 2 * u ^ (1 - s)`. -/
theorem tsum_nat_prime_gt_rpow_inv_le_two_mul {u s : ℝ} (hu : 1 ≤ u) (hs : 2 ≤ s) :
    (∑' p : ℕ, if p.Prime ∧ u < (p : ℝ) then ((p : ℝ) ^ s)⁻¹ else 0) ≤ 2 * u ^ (1 - s) := by
  rw [tsum_nat_prime_gt_rpow_inv_eq_tsum_prime]
  exact tsum_prime_gt_rpow_inv_le_two_mul hu hs

end Papers.arxiv_2609_25457
