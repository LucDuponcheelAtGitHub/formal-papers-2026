module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On Wagstaff primes in the
   $k$-Lucas number sequence", arXiv:2602.20387, https://arxiv.org/abs/2602.20387. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_20387.CharacteristicPoly
public import Papers.arxiv_2602_20387.KLucas
public import Papers.arxiv_2602_20387.NormAndHeight

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth Bounds, Binet Formula, Pisot Error, and $2^k$-Approximation for $k$-Lucas Numbers

This module formalizes the exponential growth enclosures, Diophantine index inequalities,
derivative and root bounds for the auxiliary rational function $f_k$, the exact Binet formula
with the uniform Pisot error bound $|L_n^{(k)} - f_k(\alpha)(2\alpha - 1)\alpha^{n-1}| < 3/2$,
and the sharp $2^k$-approximation ruling out large-$k$ small-$n$ solutions to
$3 L_n^{(k)} = 2^p + 1$ from Herbert Batte, "On Wagstaff primes in the $k$-Lucas number sequence"
(`arXiv:2602.20387v1`).

## Main declarations

- `dominantRoot_pow_sub_one_le_kLucasNat`, `kLucasNat_le_two_mul_dominantRoot_pow`: growth bounds
  $\alpha^{n-1} \le L_n^{(k)} \le 2 \alpha^n$ for all $k \ge 2$ and $n \ge 1$.
- `index_bounds_of_solution`, `prime_lt_add_three_of_solution`, `prime_lt_add_two_of_k_lt`:
  Diophantine index bounds $p - 3 < n < 2p + 3$ and $p < n + 2$ (when $k < n$).
- `hasDerivAt_auxRatFun`, `auxRatFun_strictAntiOn`, `norm_auxRatFunC_lt_one_of_root_ne`:
  derivative of $f_k$, strict antitonicity on $(2k/(k+1), \infty)$, and $|f_k(\alpha_i)| < 1$
  for every non-dominant root $\alpha_i$ of $\Psi_k$.
- `auxRatFunC_eq_pow_div_derivative`, `kLucas_binet_formula`,
  `abs_kLucas_sub_dominant_lt_three_halves`, `abs_kLucasNat_sub_dominant_lt_three_halves`:
  exact Binet formula and uniform Pisot error bound $< 3 / 2$.
- `abs_dominant_sub_three_mul_two_pow_lt_sharp`, `abs_dominant_sub_three_mul_two_pow_lt`,
  `no_solution_of_ten_le_k_and_small_n`: sharp and $2^{k/2}$ approximations of the dominant term
  by $3 \cdot 2^{n-2}$, and non-existence of solutions for $k \ge 10$ with $10n + 14 \le 2^k$.

## Source correspondence

- `Wagstaff_k-Lucas_numbers.tex` (Section 2.1, Eqs. (2.4)–(2.5),
  lines 395–399): growth bounds and Diophantine index inequalities.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.1, lines 120–129): derivative,
  monotonicity, and conjugate bounds for $f_k$.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.1, Eqs. (2.7)–(2.8)):
  Binet formula and Pisot error bound.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.1, Eq. (2.9); Section 3.2.2, Eq. (3.4)):
  $2^k$-approximation and large-$k$ elimination.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_20387

open Polynomial

/-! ### 1. Growth Bounds -/

section GrowthBounds

private lemma two_mul_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (2 + (m + 1)) = 2 * 2 ^ (2 + m) := by
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ']
    omega

private lemma dominantRoot_pow_eq_sum_range {k : ℕ} (hk : 2 ≤ k) :
    dominantRoot k ^ k = ∑ j ∈ Finset.range k, dominantRoot k ^ j := by
  have h0 := aeval_dominantRoot_eq_zero hk
  rw [charPoly_def, map_sub, map_pow, aeval_X, map_sum] at h0
  simpa using sub_eq_zero.mp h0

private lemma sum_Icc_dominantRoot_pow {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    ∑ j ∈ Finset.Icc 1 k, dominantRoot k ^ (m - j) = dominantRoot k ^ m := by
  have hshift :
      ∑ j ∈ Finset.Icc 1 k, dominantRoot k ^ (m - j) =
        dominantRoot k ^ (m - k) * ∑ j ∈ Finset.Icc 1 k, dominantRoot k ^ (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [show m - j = (m - k) + (k - j) by omega, pow_add]
  have hbij :
      ∑ j ∈ Finset.Icc 1 k, dominantRoot k ^ (k - j) =
        ∑ i ∈ Finset.range k, dominantRoot k ^ i :=
    Finset.sum_bij (fun j _ ↦ k - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun i hi ↦ ⟨k - i, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega,
        by omega⟩, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift, hbij, ← dominantRoot_pow_eq_sum_range hk, ← pow_add, Nat.sub_add_cancel hkm]

/-- Exponential growth lower bound: $\alpha(k)^{n - 1} \le L_n^{(k)}$ for all $k \ge 2$ and
$n \ge 1$. -/
theorem dominantRoot_pow_sub_one_le_kLucasNat {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    dominantRoot k ^ (n - 1) ≤ (kLucasNat k n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | h2
    · simp
    · by_cases hnk : n ≤ k
      · rw [kLucasNat_eq_three_mul_two_pow (by omega) hnk]
        push_cast
        have hpow : dominantRoot k ^ (n - 1) ≤ (2 : ℝ) ^ (n - 1) :=
          pow_le_pow_left₀ (dominantRoot_pos hk).le (dominantRoot_lt_two hk).le (n - 1)
        have h2pow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (n - 2) by positivity]
      · rw [kLucasNat_of_k_le (by omega) (by omega), Nat.cast_sum]
        have hstep :
            ∑ j ∈ Finset.Icc 1 k, dominantRoot k ^ (n - 1 - j) ≤
              ∑ j ∈ Finset.Icc 1 k, (kLucasNat k (n - j) : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [show n - 1 - j = n - j - 1 by omega]
          exact ih (n - j) (by omega) (by omega)
        rwa [sum_Icc_dominantRoot_pow hk (by omega : k ≤ n - 1)] at hstep

/-- Exponential growth upper bound: $L_n^{(k)} \le 2 \alpha(k)^n$ for all $k \ge 2$ and
$n \ge 1$. -/
theorem kLucasNat_le_two_mul_dominantRoot_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (kLucasNat k n : ℝ) ≤ 2 * dominantRoot k ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | h2
    · simp only [kLucasNat_one, Nat.cast_one, pow_one]
      linarith [one_lt_dominantRoot hk]
    · by_cases hnk : n ≤ k
      · rw [kLucasNat_eq_three_mul_two_pow (by omega) hnk]
        push_cast
        have hlow := two_mul_one_sub_inv_two_pow_lt_dominantRoot hk
        have hinv_le : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (by norm_num)
        have hpow_le : (2 * (1 - (2 : ℝ)⁻¹ ^ k)) ^ n ≤ dominantRoot k ^ n :=
          pow_le_pow_left₀ (by linarith) hlow.le n
        have hbern : 1 - (n : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ (1 - (2 : ℝ)⁻¹ ^ k) ^ n := by
          simpa [sub_eq_add_neg, mul_neg] using
            one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((2 : ℝ)⁻¹ ^ k)) n
        have h2k : 2 * (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast two_mul_le_two_pow hk
        have hn_le_k : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
        have hinv : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
        have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
        have hhalf : (1 / 2 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ k) ^ n := by nlinarith
        have h2n : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
          conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
          ring
        have hmul : 2 * (2 * (1 - (2 : ℝ)⁻¹ ^ k)) ^ n =
            8 * (2 : ℝ) ^ (n - 2) * (1 - (2 : ℝ)⁻¹ ^ k) ^ n := by
          rw [mul_pow, h2n]; ring
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
        nlinarith
      · rw [kLucasNat_of_k_le (by omega) (by omega), Nat.cast_sum]
        have hstep :
            ∑ j ∈ Finset.Icc 1 k, (kLucasNat k (n - j) : ℝ) ≤
              ∑ j ∈ Finset.Icc 1 k, 2 * dominantRoot k ^ (n - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          exact ih (n - j) (by omega) (by omega)
        rwa [← Finset.mul_sum, sum_Icc_dominantRoot_pow hk (by omega : k ≤ n)] at hstep

end GrowthBounds

/-! ### 2. Index Bounds for Wagstaff Solutions -/

section IndexBounds

/-- For any solution $3 L_n^{(k)} = 2^p + 1$ with $k \ge 2$, $n \ge 1$, and odd prime $p \ge 3$,
we have $p - 3 < n < 2p + 3$. -/
theorem index_bounds_of_solution {k n p : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    (p : ℤ) - 3 < (n : ℤ) ∧ (n : ℤ) < 2 * (p : ℤ) + 3 := by
  have hsolR : 3 * (kLucasNat k n : ℝ) = (2 : ℝ) ^ p + 1 := by exact_mod_cast hsol
  constructor
  · have hup := kLucasNat_le_two_mul_dominantRoot_pow hk hn
    have hαpow : dominantRoot k ^ n < (2 : ℝ) ^ n :=
      pow_lt_pow_left₀ (dominantRoot_lt_two hk) (dominantRoot_pos hk).le (by omega)
    have h2p : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
      conv_lhs => rw [show p = (p - 2) + 2 by omega, pow_add]
      ring
    have h2pm2_pos : (0 : ℝ) < (2 : ℝ) ^ (p - 2) := by positivity
    have hpow_lt : (2 : ℝ) ^ (p - 2) < (2 : ℝ) ^ (n + 1) := by
      have h2n1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := pow_succ' 2 n
      linarith
    have hlt : p - 2 < n + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
    omega
  · have hlow := dominantRoot_pow_sub_one_le_kLucasNat hk hn
    have h2p_ge : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
      exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) hp.two_le)
    have hlt2 : dominantRoot k ^ (n - 1) < (2 : ℝ) ^ (p + 1) := by
      have h2p1 : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := pow_succ' 2 p
      linarith
    have h2_lt_sq : (2 : ℝ) < dominantRoot k ^ 2 := by
      nlinarith [three_halves_lt_dominantRoot hk]
    have h2pow_lt : (2 : ℝ) ^ (p + 1) < dominantRoot k ^ (2 * p + 2) := by
      calc
        (2 : ℝ) ^ (p + 1) < (dominantRoot k ^ 2) ^ (p + 1) :=
          pow_lt_pow_left₀ h2_lt_sq (by norm_num) (Nat.succ_ne_zero p)
        _ = dominantRoot k ^ (2 * p + 2) := by rw [← pow_mul, mul_add, mul_one]
    have hn_lt : n - 1 < 2 * p + 2 :=
      (pow_lt_pow_iff_right₀ (one_lt_dominantRoot hk)).mp (hlt2.trans h2pow_lt)
    omega

/-- Upper bound $p < n + 3$ for any solution $3 L_n^{(k)} = 2^p + 1$ with $k \ge 2$, $n \ge 1$,
and odd prime $p \ge 3$. -/
theorem prime_lt_add_three_of_solution {k n p : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    p < n + 3 := by
  have h := (index_bounds_of_solution hk hn hp hp3 hsol).1
  omega

/-- Refined upper bound $p < n + 2$ for solutions with $k \ge 2$ and $k < n$. -/
theorem prime_lt_add_two_of_k_lt {k n p : ℕ} (hk : 2 ≤ k) (hnk : k < n)
    (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    p < n + 2 := by
  have hlt := kLucasNat_lt_three_mul_two_pow hk (by omega : k + 1 ≤ n)
  have hpow_lt : 2 ^ p < 2 ^ (n + 2) := by
    have h16 : 2 ^ (n + 2) = 16 * 2 ^ (n - 2) := by
      rw [show n + 2 = (n - 2) + 4 by omega, pow_add]; ring
    have hpos : 0 < 2 ^ (n - 2) := Nat.pos_of_ne_zero (by positivity)
    omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt

end IndexBounds

/-! ### 3. Derivative, Monotonicity, and Non-Dominant Root Bounds for `auxRatFun` -/

section AuxRatFunProperties

/-- Derivative of `auxRatFun k`:
$\frac{d}{dx} f_k(x) = -\frac{k - 1}{(2 + (k + 1)(x - 2))^2}$ whenever the denominator is
nonzero. -/
theorem hasDerivAt_auxRatFun {k : ℕ} {x : ℝ}
    (hden : 2 + ((k : ℝ) + 1) * (x - 2) ≠ 0) :
    HasDerivAt (auxRatFun k) (-((k : ℝ) - 1) / (2 + ((k : ℝ) + 1) * (x - 2)) ^ 2) x := by
  rw [show auxRatFun k = fun y ↦ (y - 1) / (2 + ((k : ℝ) + 1) * (y - 2)) from
    funext (auxRatFun_def k)]
  have hnum : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hden_d : HasDerivAt (fun y : ℝ ↦ 2 + ((k : ℝ) + 1) * (y - 2)) ((k : ℝ) + 1) x :=
    ((hasDerivAt_const x (2 : ℝ)).add
      (((hasDerivAt_id x).sub_const (2 : ℝ)).const_mul ((k : ℝ) + 1))).congr_deriv (by ring)
  exact (hnum.div hden_d hden).congr_deriv (by ring)

/-- For `2 ≤ k`, `auxRatFun k` is strictly decreasing on `(2 * k / (k + 1), ∞)`. -/
theorem auxRatFun_strictAntiOn {k : ℕ} (hk : 2 ≤ k) :
    StrictAntiOn (auxRatFun k) (Set.Ioi (2 * (k : ℝ) / ((k : ℝ) + 1))) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdx : 0 < 2 + ((k : ℝ) + 1) * (x - 2) := by linarith [(div_lt_iff₀ hk1_pos).mp hx]
  have hdy : 0 < 2 + ((k : ℝ) + 1) * (y - 2) := by linarith [(div_lt_iff₀ hk1_pos).mp hy]
  rw [auxRatFun_def, auxRatFun_def, div_lt_div_iff₀ hdy hdx]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- For `2 ≤ k` and every complex root `z ≠ dominantRoot k` of `charPoly ℂ k`,
`‖auxRatFunC k z‖ < 1`. -/
theorem norm_auxRatFunC_lt_one_of_root_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : Polynomial.aeval z (charPoly ℂ k) = 0) (hne : z ≠ (dominantRoot k : ℂ)) :
    ‖auxRatFunC k z‖ < 1 := by
  have hz1 : ‖z‖ < 1 := norm_lt_one_of_aeval_eq_zero_of_ne hk hz hne
  rw [auxRatFunC_def, norm_div]
  suffices hlt : ‖z - 1‖ < ‖2 + ((k : ℂ) + 1) * (z - 2)‖ by
    exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)).mpr hlt
  rcases eq_or_lt_of_le hk with rfl | hk3
  · set α : ℝ := dominantRoot 2
    have hα_pos : 0 < α := dominantRoot_pos (by decide)
    have hz_eq : z ^ 2 - z - 1 = 0 := by
      rw [charPoly_def, Finset.sum_range_succ, Finset.sum_range_one] at hz
      simp only [map_sub, map_add, map_pow, map_one, pow_zero, pow_one, aeval_X] at hz
      linear_combination hz
    have hα_eq : (α : ℂ) ^ 2 - (α : ℂ) - 1 = 0 := by
      have h0 := aeval_dominantRoot_eq_zero (by decide : 2 ≤ 2)
      rw [charPoly_def, Finset.sum_range_succ, Finset.sum_range_one] at h0
      simp only [map_sub, map_add, map_pow, map_one, pow_zero, pow_one, aeval_X] at h0
      have hreal : α ^ 2 - α - 1 = 0 := by linear_combination h0
      exact_mod_cast hreal
    have hsum1 : z = 1 - (α : ℂ) := by
      have hfac : (z - (α : ℂ)) * (z + (α : ℂ) - 1) = 0 := by linear_combination hz_eq - hα_eq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hne
      · linear_combination h2
    rw [hsum1]
    have hnum : ‖(1 - (α : ℂ)) - 1‖ = α := by
      rw [show (1 - (α : ℂ)) - 1 = -((α : ℂ)) by ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hα_pos.le]
    have hden : ‖2 + (((2 : ℕ) : ℂ) + 1) * (1 - (α : ℂ) - 2)‖ = 3 * α + 1 := by
      rw [show (2 : ℂ) + (((2 : ℕ) : ℂ) + 1) * (1 - (α : ℂ) - 2) = -(((3 * α + 1 : ℝ) : ℂ)) by
          push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnum, hden]
    linarith
  · have hnum : ‖z - 1‖ < 2 := by
      calc
        ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
        _ = ‖z‖ + 1 := by rw [norm_one]
        _ < 2 := by linarith
    have hden_ge : 2 * (k : ℝ) - ((k : ℝ) + 1) * ‖z‖ ≤ ‖2 + ((k : ℂ) + 1) * (z - 2)‖ := by
      rw [show (2 : ℂ) + ((k : ℂ) + 1) * (z - 2) = -((2 * (k : ℂ) - ((k : ℂ) + 1) * z)) by ring,
        norm_neg]
      have h1 := norm_sub_norm_le (2 * (k : ℂ)) (((k : ℂ) + 1) * z)
      have h2k : ‖2 * (k : ℂ)‖ = 2 * (k : ℝ) := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      have hk1 : ‖((k : ℂ) + 1) * z‖ = ((k : ℝ) + 1) * ‖z‖ := by
        rw [norm_mul, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    nlinarith

end AuxRatFunProperties

/-! ### 4. Binet Formula and Uniform Pisot Error Bound -/

section BinetAndPisotError

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (a : ℂ) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (Polynomial.evalRingHom a) f s

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma eval_charPoly_eq_zero_of_aeval {k : ℕ} {z : ℂ}
    (hz : Polynomial.aeval z (charPoly ℂ k) = 0) :
    (charPoly ℂ k).eval z = 0 := by
  simpa [Polynomial.aeval_def] using hz

private lemma root_ne_zero_of_aeval {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : Polynomial.aeval z (charPoly ℂ k) = 0) : z ≠ 0 := by
  intro hz0
  have hev := eval_charPoly_eq_zero_of_aeval hz
  rw [hz0, charPoly_eval_zero (by omega)] at hev
  exact neg_ne_zero.mpr one_ne_zero hev

private lemma root_pow_k_eq_sum_range {k : ℕ} {z : ℂ}
    (hz : Polynomial.aeval z (charPoly ℂ k) = 0) :
    z ^ k = ∑ j ∈ Finset.range k, z ^ j := by
  rw [charPoly_def, map_sub, map_pow, aeval_X, map_sum] at hz
  simpa using sub_eq_zero.mp hz

/-- Residue identity for `auxRatFunC`: for every complex root `z` of `charPoly ℂ k`,
$f_k(z) = z^{k - 1} / \Psi_k'(z)$. -/
theorem auxRatFunC_eq_pow_div_derivative {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : Polynomial.aeval z (charPoly ℂ k) = 0) :
    auxRatFunC k z = z ^ (k - 1) / (Polynomial.derivative (charPoly ℂ k)).eval z := by
  have hev : (charPoly ℂ k).eval z = 0 := eval_charPoly_eq_zero_of_aeval hz
  have hd_eq := congr_arg Polynomial.derivative (X_sub_one_mul_charPoly ℂ k)
  have hlhs : (Polynomial.derivative ((X - 1 : ℂ[X]) * charPoly ℂ k)).eval z =
      (z - 1) * (Polynomial.derivative (charPoly ℂ k)).eval z := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, sub_zero, one_mul, Polynomial.eval_add, hev, zero_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have hrhs : (Polynomial.derivative (X ^ (k + 1) - 2 * X ^ k + 1 : ℂ[X])).eval z =
      z ^ (k - 1) * (2 + ((k : ℂ) + 1) * (z - 2)) := by
    have hrhs_d : Polynomial.derivative (X ^ (k + 1) - 2 * X ^ k + 1 : ℂ[X]) =
        C ((k : ℂ) + 1) * X ^ k - 2 * (C (k : ℂ) * X ^ (k - 1)) := by
      rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one, add_zero,
        Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      push_cast; rfl
    rw [hrhs_d, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X_pow, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X_pow,
      show z ^ k = z * z ^ (k - 1) by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
    ring
  have hid : (z - 1) * (Polynomial.derivative (charPoly ℂ k)).eval z =
      z ^ (k - 1) * (2 + ((k : ℂ) + 1) * (z - 2)) := by rw [← hlhs, ← hrhs, hd_eq]
  have hden_ne : 2 + ((k : ℂ) + 1) * (z - 2) ≠ 0 := by
    by_cases hα : z = (dominantRoot k : ℂ)
    · rw [hα, show (2 : ℂ) + ((k : ℂ) + 1) * ((dominantRoot k : ℂ) - 2) =
          ((2 + ((k : ℝ) + 1) * (dominantRoot k - 2) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (two_add_succ_mul_dominantRoot_sub_two_pos hk).ne'
    · intro h0
      have hz1 := norm_lt_one_of_aeval_eq_zero_of_ne hk hz hα
      have hnorm := congr_arg norm (show ((k : ℂ) + 1) * z = 2 * (k : ℂ) by linear_combination h0)
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
        show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
  have hderiv_ne : (Polynomial.derivative (charPoly ℂ k)).eval z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    exact mul_ne_zero (pow_ne_zero _ (root_ne_zero_of_aeval hk hz)) hden_ne hid.symm
  rw [auxRatFunC_def, div_eq_div_iff hden_ne hderiv_ne]
  exact hid

private lemma prod_X_sub_C_monic (s : Finset ℂ) : (∏ w ∈ s, (X - C w)).Monic :=
  Polynomial.monic_prod_of_monic s _ fun w _ ↦ Polynomial.monic_X_sub_C w

private lemma prod_X_sub_C_natDegree (s : Finset ℂ) :
    (∏ w ∈ s, (X - C w)).natDegree = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,
      (Polynomial.monic_X_sub_C a).natDegree_mul (prod_X_sub_C_monic s),
      Polynomial.natDegree_X_sub_C, ih, Finset.card_insert_of_notMem ha]
    omega

private lemma prod_X_sub_C_coeff_sub_one {s : Finset ℂ} (hs : s.Nonempty) :
    (∏ w ∈ s, (X - C w)).coeff (s.card - 1) = -(∑ w ∈ s, w) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd rfl hs.ne_empty
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel,
      Finset.sum_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · set P : ℂ[X] := ∏ w ∈ s, (X - C w)
      have hP_lead : P.coeff s.card = 1 := by
        rw [← prod_X_sub_C_natDegree s]
        exact (prod_X_sub_C_monic s).leadingCoeff
      have hX_coeff : (X * P).coeff s.card = P.coeff (s.card - 1) := by
        have hpos := hne.card_pos
        conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
        exact Polynomial.coeff_X_mul P (s.card - 1)
      rw [show (X - C a) * P = X * P - C a * P by ring, Polynomial.coeff_sub, hX_coeff,
        Polynomial.coeff_C_mul, hP_lead, mul_one, ih hne]
      ring

private lemma derivative_prod_X_sub_C_eval {R : Finset ℂ} {z : ℂ} (hz : z ∈ R) :
    (Polynomial.derivative (∏ w ∈ R, (X - C w))).eval z = ∏ w ∈ R.erase z, (z - w) := by
  classical
  rw [← Finset.mul_prod_erase R (fun w ↦ X - C w) hz, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun w _ ↦ by simp

private lemma sum_eval_div_derivative_eq_coeff {P Q : ℂ[X]} {R : Finset ℂ}
    (hP : P = ∏ w ∈ R, (X - C w)) (hQ : Q.natDegree < R.card) (hR : R.Nonempty) :
    ∑ z ∈ R, Q.eval z / P.derivative.eval z = Q.coeff (R.card - 1) := by
  classical
  have hd_eval : ∀ z ∈ R, P.derivative.eval z = ∏ w ∈ R.erase z, (z - w) := fun z hz ↦ by
    rw [hP]; exact derivative_prod_X_sub_C_eval hz
  have hd_ne : ∀ z ∈ R, P.derivative.eval z ≠ 0 := fun z hz ↦ by
    rw [hd_eval z hz]
    exact Finset.prod_ne_zero_iff.mpr fun w hw ↦
      sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm
  let L : ℂ[X] := ∑ z ∈ R, C (Q.eval z / P.derivative.eval z) * ∏ w ∈ R.erase z, (X - C w)
  have hL_eval : ∀ a ∈ R, L.eval a = Q.eval a := by
    intro a ha
    rw [eval_finset_sum, ← Finset.add_sum_erase _ _ ha]
    have hrest :
        ∑ z ∈ R.erase a,
          (C (Q.eval z / P.derivative.eval z) * ∏ w ∈ R.erase z, (X - C w)).eval a = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1.symm, ha⟩) (by simp),
        mul_zero]
    have hprod_eq : ∏ w ∈ R.erase a, (X - C w).eval a = P.derivative.eval a := by
      rw [hd_eval a ha]; exact Finset.prod_congr rfl fun w _ ↦ by simp
    rw [hrest, add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, hprod_eq,
      div_mul_cancel₀ _ (hd_ne a ha)]
  have hL_deg : L.natDegree < R.card := by
    have hle : L.natDegree ≤ R.card - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le R _ fun z hz ↦
        (Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [prod_X_sub_C_natDegree, Finset.card_erase_of_mem hz])
    exact hle.trans_lt (Nat.sub_lt hR.card_pos Nat.one_pos)
  have hLQ : L = Q := by
    by_contra hne
    have hsub_ne : L - Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (L - Q).natDegree < R.card :=
      (Polynomial.natDegree_sub_le L Q).trans_lt (max_lt hL_deg hQ)
    have hsub_roots : R ⊆ (L - Q).roots.toFinset := fun a ha ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hL_eval a ha, sub_self]
    have hcard_le : R.card ≤ (L - Q).natDegree :=
      (Finset.card_le_card hsub_roots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (L - Q)))
    omega
  have hcoeff_eq : Q.coeff (R.card - 1) = L.coeff (R.card - 1) :=
    congr_arg (fun f ↦ f.coeff (R.card - 1)) hLQ.symm
  rw [hcoeff_eq, coeff_finset_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Polynomial.coeff_C_mul]
  have hlead : (∏ w ∈ R.erase z, (X - C w)).coeff (R.card - 1) = 1 := by
    have hdeg : (∏ w ∈ R.erase z, (X - C w)).natDegree = R.card - 1 := by
      rw [prod_X_sub_C_natDegree, Finset.card_erase_of_mem hz]
    rw [← hdeg]
    exact (prod_X_sub_C_monic _).leadingCoeff
  rw [hlead, mul_one]

private lemma charPoly_roots_nodup {k : ℕ} (hk : 2 ≤ k) : (charPoly ℂ k).roots.Nodup := by
  have hsep : (charPoly ℂ k).Separable := by
    rw [← map_charPoly (algebraMap ℚ ℂ)]
    exact (irreducible_charPoly_rat hk).separable.map
  exact Polynomial.nodup_roots hsep

private lemma charPoly_eq_prod_roots_toFinset {k : ℕ} (hk : 2 ≤ k) :
    charPoly ℂ k = ∏ w ∈ (charPoly ℂ k).roots.toFinset, (X - C w) := by
  have hsplits : (charPoly ℂ k).Splits := IsAlgClosed.splits _
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (charPoly_roots_nodup hk)]
  exact hsplits.eq_prod_roots_of_monic (charPoly_monic ℂ k)

private lemma charPoly_roots_toFinset_card {k : ℕ} (hk : 2 ≤ k) :
    (charPoly ℂ k).roots.toFinset.card = k := by
  have hsplits : (charPoly ℂ k).Splits := IsAlgClosed.splits _
  rw [Multiset.toFinset_card_of_nodup (charPoly_roots_nodup hk),
    ← hsplits.natDegree_eq_card_roots, charPoly_natDegree (by omega)]

private lemma aeval_of_mem_charPoly_roots {k : ℕ} {z : ℂ}
    (hz : z ∈ (charPoly ℂ k).roots.toFinset) :
    Polynomial.aeval z (charPoly ℂ k) = 0 := by
  rw [Multiset.mem_toFinset] at hz
  simpa [Polynomial.aeval_def] using Polynomial.isRoot_of_mem_roots hz

private lemma dominantRoot_mem_charPoly_roots {k : ℕ} (hk : 2 ≤ k) :
    (dominantRoot k : ℂ) ∈ (charPoly ℂ k).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (charPoly_ne_zero ℂ k), Polynomial.IsRoot.def]
  have hreal : (charPoly ℝ k).eval (dominantRoot k) = 0 := by
    simpa [Polynomial.aeval_def] using aeval_dominantRoot_eq_zero hk
  have hmap : algebraMap ℝ ℂ ((charPoly ℝ k).eval (dominantRoot k)) =
      (charPoly ℂ k).eval (dominantRoot k : ℂ) := by
    rw [← map_charPoly (algebraMap ℝ ℂ) k, Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (algebraMap ℝ ℂ) (dominantRoot k)).symm
  rw [← hmap, hreal, map_zero]

private lemma binetSum_recurrence {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (∑ z ∈ (charPoly ℂ k).roots.toFinset, (2 * z - 1) * auxRatFunC k z * z ^ (n - 1)) =
      ∑ j ∈ Finset.Icc 1 k,
        ∑ z ∈ (charPoly ℂ k).roots.toFinset,
          (2 * z - 1) * auxRatFunC k z * z ^ (n - (j : ℤ) - 1) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hz_root := aeval_of_mem_charPoly_roots hz
  have hz_ne := root_ne_zero_of_aeval hk hz_root
  have hshift :
      ∑ j ∈ Finset.Icc 1 k, z ^ (n - (j : ℤ) - 1) =
        z ^ (n - 1 - (k : ℤ)) * ∑ j ∈ Finset.Icc 1 k, z ^ (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [show n - (j : ℤ) - 1 = (n - 1 - (k : ℤ)) + ((k - j : ℕ) : ℤ) by omega,
      zpow_add₀ hz_ne, zpow_natCast]
  have hbij : ∑ j ∈ Finset.Icc 1 k, z ^ (k - j) = ∑ i ∈ Finset.range k, z ^ i :=
    Finset.sum_bij (fun j _ ↦ k - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun i hi ↦ ⟨k - i, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega,
        by omega⟩, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift, hbij, ← root_pow_k_eq_sum_range hz_root, ← zpow_natCast, ← zpow_add₀ hz_ne]
  congr 1
  omega

/-- Binet formula for the $k$-generalized Lucas sequence: for all $k \ge 2$ and $n \ge 2 - k$,
$$L_n^{(k)} = \sum_{z \in \mathrm{roots}(\Psi_k)} (2z - 1) f_k(z) z^{n - 1}.$$ -/
theorem kLucas_binet_formula {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 2 - (k : ℤ) ≤ n) :
    (kLucas k n : ℂ) =
      ∑ z ∈ (charPoly ℂ k).roots.toFinset, (2 * z - 1) * auxRatFunC k z * z ^ (n - 1) := by
  set R := (charPoly ℂ k).roots.toFinset
  have hP : charPoly ℂ k = ∏ w ∈ R, (X - C w) := charPoly_eq_prod_roots_toFinset hk
  have hcard : R.card = k := charPoly_roots_toFinset_card hk
  have hR : R.Nonempty := Finset.card_pos.mp (by omega)
  have hstep : ∀ (m : ℕ) (n : ℤ), 2 - (k : ℤ) ≤ n → (n - (2 - (k : ℤ))).toNat = m →
      (kLucas k n : ℂ) = ∑ z ∈ R, (2 * z - 1) * auxRatFunC k z * z ^ (n - 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n hn hm
      by_cases hn2 : 2 ≤ n
      · rw [kLucas_of_two_le k hn2, Int.cast_sum, binetSum_recurrence hk n]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        exact ih ((n - (j : ℤ) - (2 - (k : ℤ))).toNat) (by omega) (n - (j : ℤ)) (by omega) rfl
      · have hbase_rew :
            ∑ z ∈ R, (2 * z - 1) * auxRatFunC k z * z ^ (n - 1) =
              ∑ z ∈ R, ((2 * z - 1) * z ^ m) / (Polynomial.derivative (charPoly ℂ k)).eval z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hz_root := aeval_of_mem_charPoly_roots hz
          have hz_ne := root_ne_zero_of_aeval hk hz_root
          rw [auxRatFunC_eq_pow_div_derivative hk hz_root]
          have hexp : z ^ (k - 1) * z ^ (n - 1) = z ^ m := by
            rw [← zpow_natCast, ← zpow_add₀ hz_ne, ← zpow_natCast]
            congr 1; omega
          calc
            (2 * z - 1) * (z ^ (k - 1) / (Polynomial.derivative (charPoly ℂ k)).eval z) *
                z ^ (n - 1)
                = ((2 * z - 1) * (z ^ (k - 1) * z ^ (n - 1))) /
                    (Polynomial.derivative (charPoly ℂ k)).eval z := by ring
            _ = ((2 * z - 1) * z ^ m) / (Polynomial.derivative (charPoly ℂ k)).eval z := by
                  rw [hexp]
        rw [hbase_rew]
        by_cases hn1 : n = 1
        · subst hn1
          have hm_eq : m = k - 1 := by omega
          subst hm_eq
          let Q : ℂ[X] := 2 * (∑ j ∈ Finset.range k, X ^ j) - X ^ (k - 1)
          have hQ_eval : ∀ z ∈ R, (2 * z - 1) * z ^ (k - 1) = Q.eval z := by
            intro z hz
            have hzk := root_pow_k_eq_sum_range (aeval_of_mem_charPoly_roots hz)
            have hpow : z * z ^ (k - 1) = z ^ k := by
              conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            have hsum_eval : (∑ j ∈ Finset.range k, (X ^ j : ℂ[X])).eval z =
                ∑ j ∈ Finset.range k, z ^ j := by
              rw [eval_finset_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by simp
            simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
              hsum_eval, Polynomial.eval_X_pow]
            rw [← hzk, ← hpow]; ring
          have hQ_deg : Q.natDegree < R.card := by
            rw [hcard]
            have hsum_deg : (∑ j ∈ Finset.range k, (X ^ j : ℂ[X])).natDegree ≤ k - 1 :=
              Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
                (Polynomial.natDegree_X_pow_le j).trans
                  (by have := Finset.mem_range.mp hj; omega)
            have hmul_deg : (2 * ∑ j ∈ Finset.range k, (X ^ j : ℂ[X])).natDegree ≤ k - 1 :=
              (Polynomial.natDegree_mul_le).trans (by
                rw [show (2 : ℂ[X]) = C 2 from rfl, Polynomial.natDegree_C, zero_add]
                exact hsum_deg)
            exact (Polynomial.natDegree_sub_le _ _).trans_lt
              (max_lt (by omega) ((Polynomial.natDegree_X_pow_le _).trans_lt (by omega)))
          have hsum_eq :
              ∑ z ∈ R, ((2 * z - 1) * z ^ (k - 1)) /
                  (Polynomial.derivative (charPoly ℂ k)).eval z =
                Q.coeff (R.card - 1) := by
            rw [← sum_eval_div_derivative_eq_coeff hP hQ_deg hR]
            exact Finset.sum_congr rfl fun z hz ↦ by rw [hQ_eval z hz]
          rw [hsum_eq, hcard, kLucas_one, Int.cast_one]
          simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
            coeff_finset_sum, Polynomial.coeff_X_pow]
          rw [Finset.sum_ite_eq (Finset.range k) (k - 1)]
          simp [show k - 1 < k by omega]
          norm_num
        · let Q : ℂ[X] := 2 * X ^ (m + 1) - X ^ m
          have hQ_eval : ∀ z ∈ R, (2 * z - 1) * z ^ m = Q.eval z := fun z _ ↦ by
            simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X_pow, Polynomial.eval_X, pow_succ']
            ring
          have hQ_deg : Q.natDegree < R.card := by
            rw [hcard]
            have h1 : (2 * X ^ (m + 1) : ℂ[X]).natDegree ≤ m + 1 :=
              (Polynomial.natDegree_mul_le).trans (by
                rw [show (2 : ℂ[X]) = C 2 from rfl, Polynomial.natDegree_C, zero_add]
                exact Polynomial.natDegree_X_pow_le _)
            exact (Polynomial.natDegree_sub_le _ _).trans_lt
              (max_lt (by omega) ((Polynomial.natDegree_X_pow_le m).trans_lt (by omega)))
          have hsum_eq :
              ∑ z ∈ R, ((2 * z - 1) * z ^ m) /
                  (Polynomial.derivative (charPoly ℂ k)).eval z =
                Q.coeff (R.card - 1) := by
            rw [← sum_eval_div_derivative_eq_coeff hP hQ_deg hR]
            exact Finset.sum_congr rfl fun z hz ↦ by rw [hQ_eval z hz]
          rw [hsum_eq, hcard]
          simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
          by_cases hn0 : n = 0
          · subst hn0
            rw [kLucas_zero, Int.cast_ofNat]
            simp only [show k - 1 = m + 1 by omega, show m + 1 ≠ m by omega, ↓reduceIte]
            ring
          · rw [kLucas_of_neg k (by omega), Int.cast_zero]
            simp only [show k - 1 ≠ m + 1 by omega, show k - 1 ≠ m by omega, ↓reduceIte]
            ring
  exact hstep (n - (2 - (k : ℤ))).toNat n hn rfl

private lemma norm_sq_two_mul_sub_one_mul_auxRatFunC_le {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖(2 * z - 1) * auxRatFunC k z‖ ^ 2 ≤ (9 / 4 - 2 * z.re) / (k : ℝ) ^ 2 := by
  set x : ℝ := z.re
  set y : ℝ := z.im
  set s : ℝ := x ^ 2 + y ^ 2
  have hs_eq : ‖z‖ ^ 2 = s := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [s, x, y]; ring
  have hs_le : s ≤ 1 := by rw [← hs_eq]; nlinarith [norm_nonneg z]
  have h1 : ‖2 * z - 1‖ ^ 2 = 4 * s - 4 * x + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.one_re, Complex.sub_im, Complex.mul_im, add_zero, Complex.one_im]
    dsimp [s, x, y]; ring
  have h2 : ‖z - 1‖ ^ 2 = s - 2 * x + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    dsimp [s, x, y]; ring
  have h3 : ‖2 + ((k : ℂ) + 1) * (z - 2)‖ ^ 2 =
      ((k : ℝ) + 1) ^ 2 * s - 4 * (k : ℝ) * ((k : ℝ) + 1) * x + 4 * (k : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.natCast_re,
      Complex.one_re, Complex.sub_re, Complex.natCast_im, Complex.one_im, add_zero, zero_mul,
      sub_zero, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.sub_im]
    dsimp [s, x, y]; ring
  have hden_pos : 0 < ‖2 + ((k : ℂ) + 1) * (z - 2)‖ ^ 2 := by
    have hnorm_pos : 0 < ‖2 + ((k : ℂ) + 1) * (z - 2)‖ := by
      rw [show (2 : ℂ) + ((k : ℂ) + 1) * (z - 2) = -((2 * (k : ℂ) - ((k : ℂ) + 1) * z)) by ring,
        norm_neg]
      have htri := norm_sub_norm_le (2 * (k : ℂ)) (((k : ℂ) + 1) * z)
      have h2k : ‖2 * (k : ℂ)‖ = 2 * (k : ℝ) := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      have hk1 : ‖((k : ℂ) + 1) * z‖ = ((k : ℝ) + 1) * ‖z‖ := by
        rw [norm_mul, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    positivity
  rw [auxRatFunC_def, norm_mul, norm_div, mul_pow, div_pow, ← mul_div_assoc, h1, h2, h3]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (h3 ▸ hden_pos) (by positivity)]
  set u : ℝ := 1 - s
  set t : ℝ := (1 + s) / 2 - x
  set m : ℝ := (k : ℝ) - 2
  have hu : 0 ≤ u := by linarith
  have ht : 0 ≤ t := by dsimp [t, s]; nlinarith [sq_nonneg y, sq_nonneg (1 - x)]
  have hm : 0 ≤ m := by linarith
  have hident :
      (9 - 8 * x) * (((k : ℝ) + 1) ^ 2 * s - 4 * (k : ℝ) * ((k : ℝ) + 1) * x + 4 * (k : ℝ) ^ 2) -
          4 * (k : ℝ) ^ 2 * (4 * s - 4 * x + 1) * (s - 2 * x + 1) =
        m ^ 2 * (4 * (1 + 10 * u) * t + (1 + u) * (1 + 4 * u)) +
          m * (32 * t ^ 2 + 4 * (1 + 44 * u) * t + 2 * (1 + 2 * u) * (1 + 4 * u)) +
          (64 * t ^ 2 + 184 * u * t + (1 + 3 * u) * (1 + 4 * u)) := by
    dsimp [u, t, m]; ring
  have hrhs_nonneg :
      0 ≤ m ^ 2 * (4 * (1 + 10 * u) * t + (1 + u) * (1 + 4 * u)) +
        m * (32 * t ^ 2 + 4 * (1 + 44 * u) * t + 2 * (1 + 2 * u) * (1 + 4 * u)) +
        (64 * t ^ 2 + 184 * u * t + (1 + 3 * u) * (1 + 4 * u)) := by positivity
  linarith

private lemma sum_charPoly_roots_eq_one {k : ℕ} (hk : 2 ≤ k) :
    ∑ z ∈ (charPoly ℂ k).roots.toFinset, z = 1 := by
  set R := (charPoly ℂ k).roots.toFinset
  have hP : charPoly ℂ k = ∏ w ∈ R, (X - C w) := charPoly_eq_prod_roots_toFinset hk
  have hcard : R.card = k := charPoly_roots_toFinset_card hk
  have hR : R.Nonempty := Finset.card_pos.mp (by omega)
  have hvieta : (charPoly ℂ k).coeff (k - 1) = -(∑ z ∈ R, z) := by
    have h := prod_X_sub_C_coeff_sub_one hR
    rwa [← hP, hcard] at h
  have hcoeff : (charPoly ℂ k).coeff (k - 1) = -1 := by
    rw [charPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_finset_sum]
    have hsum : ∑ j ∈ Finset.range k, (X ^ j : ℂ[X]).coeff (k - 1) = 1 := by
      simp only [Polynomial.coeff_X_pow]
      rw [Finset.sum_ite_eq (Finset.range k) (k - 1)]
      simp [show k - 1 < k by omega]
    simp only [show k - 1 ≠ k by omega, ↓reduceIte, hsum, zero_sub]
  linear_combination hvieta - hcoeff

/-- Uniform Pisot approximation error bound: for all $k \ge 2$ and $n \ge 2 - k$,
$|L_n^{(k)} - f_k(\alpha(k))(2\alpha(k) - 1)\alpha(k)^{n - 1}| < 3 / 2$. -/
theorem abs_kLucas_sub_dominant_lt_three_halves {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hn : 2 - (k : ℤ) ≤ n) :
    |(kLucas k n : ℝ) -
      auxRatFun k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1)| <
      3 / 2 := by
  set α : ℝ := dominantRoot k
  have hα_pos : 0 < α := dominantRoot_pos hk
  have hα_gt : (3 / 2 : ℝ) < α := three_halves_lt_dominantRoot hk
  have hα_lt2 : α < 2 := dominantRoot_lt_two hk
  have hf_lo : 1 / 2 < auxRatFun k α := half_lt_auxRatFun_dominantRoot hk
  have hf_hi : auxRatFun k α ≤ 3 / 4 := auxRatFun_dominantRoot_le_three_fourths hk
  by_cases hn_neg : n < 0
  · rw [kLucas_of_neg k hn_neg, Int.cast_zero, zero_sub, abs_neg]
    have hpow_le : α ^ (n - 1) ≤ α ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (one_lt_dominantRoot hk).le (by omega)
    have hinv_lt : α ^ (-2 : ℤ) < 4 / 9 := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        inv_lt_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hpow_pos : 0 < α ^ (n - 1) := zpow_pos hα_pos _
    have hterm_pos : 0 < auxRatFun k α * (2 * α - 1) * α ^ (n - 1) := by
      have h1 : 0 < 2 * α - 1 := by linarith
      positivity
    rw [abs_of_pos hterm_pos]
    have hprod_lt : auxRatFun k α * (2 * α - 1) < 9 / 4 := by nlinarith
    have hpow_lt : α ^ (n - 1) < 4 / 9 := hpow_le.trans_lt hinv_lt
    nlinarith
  · by_cases hn0 : n = 0
    · subst hn0
      rw [kLucas_zero, Int.cast_ofNat, show α ^ ((0 : ℤ) - 1) = α⁻¹ by simp]
      have hratio_lo : (4 / 3 : ℝ) < (2 * α - 1) * α⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hα_pos]; linarith
      have hratio_hi : (2 * α - 1) * α⁻¹ < 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hα_pos]; linarith
      have hT_lo : 2 / 3 < auxRatFun k α * (2 * α - 1) * α⁻¹ := by rw [mul_assoc]; nlinarith
      have hT_hi : auxRatFun k α * (2 * α - 1) * α⁻¹ < 3 / 2 := by rw [mul_assoc]; nlinarith
      rw [abs_lt]; constructor <;> linarith
    · have hn1 : 1 ≤ n := by omega
      set m : ℕ := (n - 1).toNat
      have hm_cast : (m : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
      set R := (charPoly ℂ k).roots.toFinset
      have hα_mem : (α : ℂ) ∈ R := dominantRoot_mem_charPoly_roots hk
      have hbinet := kLucas_binet_formula hk hn
      rw [← Finset.add_sum_erase _ _ hα_mem] at hbinet
      have hdom_cast :
          (2 * (α : ℂ) - 1) * auxRatFunC k (α : ℂ) * (α : ℂ) ^ (n - 1) =
            ((auxRatFun k α * (2 * α - 1) * α ^ (n - 1) : ℝ) : ℂ) := by
        rw [← ofReal_auxRatFun, ← Complex.ofReal_zpow]; push_cast; ring
      have hdiff :
          (((kLucas k n : ℝ) - auxRatFun k α * (2 * α - 1) * α ^ (n - 1) : ℝ) : ℂ) =
            ∑ z ∈ R.erase (α : ℂ), (2 * z - 1) * auxRatFunC k z * z ^ (n - 1) := by
        rw [Complex.ofReal_sub, Complex.ofReal_intCast, hbinet, hdom_cast]; ring
      have habs_le :
          |(kLucas k n : ℝ) - auxRatFun k α * (2 * α - 1) * α ^ (n - 1)| ≤
            ∑ z ∈ R.erase (α : ℂ), ‖(2 * z - 1) * auxRatFunC k z‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
        have hz1 : ‖z‖ < 1 := norm_lt_one_of_aeval_eq_zero_of_ne hk
          (aeval_of_mem_charPoly_roots (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1
        rw [norm_mul, ← hm_cast, zpow_natCast, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1.le)
      set S : ℝ := ∑ z ∈ R.erase (α : ℂ), ‖(2 * z - 1) * auxRatFunC k z‖
      suffices hS : S < 3 / 2 from habs_le.trans_lt hS
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R.erase (α : ℂ))
        (fun _ ↦ (1 : ℝ)) (fun z ↦ ‖(2 * z - 1) * auxRatFunC k z‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hcard' : ((R.erase (α : ℂ)).card : ℝ) = (k : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hα_mem, charPoly_roots_toFinset_card hk,
          Nat.cast_sub (by omega), Nat.cast_one]
      have hsq_le :
          ∑ z ∈ R.erase (α : ℂ), ‖(2 * z - 1) * auxRatFunC k z‖ ^ 2 ≤
            ∑ z ∈ R.erase (α : ℂ), (9 / 4 - 2 * z.re) / (k : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun z hz ↦ norm_sq_two_mul_sub_one_mul_auxRatFunC_le hk
          (norm_lt_one_of_aeval_eq_zero_of_ne hk
            (aeval_of_mem_charPoly_roots (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1).le
      have hre_sum : ∑ z ∈ R.erase (α : ℂ), z.re = 1 - α := by
        have h1 : (∑ z ∈ R, z).re = 1 := by rw [sum_charPoly_roots_eq_one hk, Complex.one_re]
        rw [Complex.re_sum, ← Finset.add_sum_erase _ _ hα_mem, Complex.ofReal_re] at h1
        linarith
      have hsum_eval :
          ∑ z ∈ R.erase (α : ℂ), (9 / 4 - 2 * z.re) / (k : ℝ) ^ 2 =
            ((9 / 4) * (k : ℝ) - 17 / 4 + 2 * α) / (k : ℝ) ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, hcard', hre_sum]; ring
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hS_sq_lt : S ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        have h1 : S ^ 2 ≤ ((k : ℝ) - 1) * (((9 / 4) * (k : ℝ) - 17 / 4 + 2 * α) / (k : ℝ) ^ 2) := by
          rw [hcard'] at hcs
          exact hcs.trans (mul_le_mul_of_nonneg_left (hsq_le.trans_eq hsum_eval) (by linarith))
        have h2 : ((9 / 4) * (k : ℝ) - 17 / 4 + 2 * α) / (k : ℝ) ^ 2 <
            ((9 / 4) * (k : ℝ)) / (k : ℝ) ^ 2 :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        have h3 : ((k : ℝ) - 1) * (((9 / 4) * (k : ℝ)) / (k : ℝ) ^ 2) < (3 / 2 : ℝ) ^ 2 := by
          rw [show ((k : ℝ) - 1) * (((9 / 4) * (k : ℝ)) / (k : ℝ) ^ 2) =
              (9 / 4 : ℝ) - (9 / 4 : ℝ) / (k : ℝ) by field_simp]
          have : (0 : ℝ) < (9 / 4 : ℝ) / (k : ℝ) := by positivity
          linarith
        have h4 := mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < (k : ℝ) - 1)
        linarith
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith

/-- Natural-number form of `abs_kLucas_sub_dominant_lt_three_halves` for `k ≥ 2` and `n ≥ 1`. -/
theorem abs_kLucasNat_sub_dominant_lt_three_halves {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    |(kLucasNat k n : ℝ) -
      auxRatFun k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1)| <
      3 / 2 := by
  have h := abs_kLucas_sub_dominant_lt_three_halves hk (by omega : 2 - (k : ℤ) ≤ (n : ℤ))
  have hcast : (kLucas k (n : ℤ) : ℝ) = (kLucasNat k n : ℝ) := by
    rw [← coe_kLucasNat, Int.cast_natCast]
  have hpow : dominantRoot k ^ ((n : ℤ) - 1) = dominantRoot k ^ (n - 1) := by
    rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rwa [hcast, hpow] at h

end BinetAndPisotError

/-! ### 5. Sharp $2^k$-Approximation and Large-$k$ Elimination -/

section TwoPowApproximation

private lemma four_mul_succ_le_three_mul_two_pow {k : ℕ} (hk : 2 ≤ k) :
    4 * (k + 1) ≤ 3 * 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (2 + (m + 1)) = 2 * 2 ^ (2 + m) := by
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ']
    omega

private lemma pred_sq_le_two_pow {k : ℕ} (hk : 2 ≤ k) : (k - 1) ^ 2 ≤ 2 ^ k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · decide
  rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk4
  · decide
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (4 + (m + 1)) = 2 * 2 ^ (4 + m) := by
      rw [show 4 + (m + 1) = (4 + m) + 1 by omega, pow_succ']
    have hstep : (4 + (m + 1) - 1) ^ 2 ≤ 2 * (4 + m - 1) ^ 2 := by
      rw [show 4 + (m + 1) - 1 = m + 4 by omega, show 4 + m - 1 = m + 3 by omega]
      nlinarith
    omega

private lemma forty_mul_pred_lt_two_pow {k : ℕ} (hk : 10 ≤ k) : 40 * (k - 1) < 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (10 + (m + 1)) = 2 * 2 ^ (10 + m) := by
      rw [show 10 + (m + 1) = (10 + m) + 1 by omega, pow_succ']
    have h10 : 1024 ≤ 2 ^ (10 + m) :=
      le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by omega))
    omega

/-- Sharp $2^k$-approximation of the dominant Binet term by $3 \cdot 2^{n - 2}$ for all
$k \ge 2$ and $n \ge 1$. -/
theorem abs_dominant_sub_three_mul_two_pow_lt_sharp {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    |auxRatFun k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1) -
      3 * (2 : ℝ) ^ ((n : ℤ) - 2)| <
      3 * (2 : ℝ) ^ ((n : ℤ) - 2) *
        max (4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) ((4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k) := by
  set α : ℝ := dominantRoot k
  set ε : ℝ := 1 - α / 2
  set B : ℝ := 3 * (2 : ℝ) ^ ((n : ℤ) - 2)
  set R : ℝ := (2 * auxRatFun k α) * ((2 * α - 1) / 3) * (1 - ε) ^ (n - 1)
  have hα_eq : α = 2 * (1 - ε) := by dsimp [ε]; ring
  have hε_pos : 0 < ε := by dsimp [ε]; linarith [dominantRoot_lt_two hk]
  have hε_lt : ε < (2 : ℝ)⁻¹ ^ k := by
    dsimp [ε]; linarith [two_mul_one_sub_inv_two_pow_lt_dominantRoot hk]
  have hB_pos : 0 < B := by positivity
  have h2pow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ ((n : ℤ) - 2) := by
    rw [← zpow_natCast, show ((n - 1 : ℕ) : ℤ) = 1 + ((n : ℤ) - 2) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hBR : auxRatFun k α * (2 * α - 1) * α ^ (n - 1) = B * R := by
    rw [show α ^ (n - 1) = 2 * (2 : ℝ) ^ ((n : ℤ) - 2) * (1 - ε) ^ (n - 1) by
      rw [hα_eq, mul_pow, h2pow]]
    dsimp [B, R]; ring
  rw [hBR, show B * R - B = B * (R - 1) by ring, abs_mul, abs_of_pos hB_pos]
  refine mul_lt_mul_of_pos_left ?_ hB_pos
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv_le : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (by norm_num)
  have hinv_id : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hk1_prod : ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ 3 / 4 := by
    have hnat : 4 * ((k : ℝ) + 1) ≤ 3 * (2 : ℝ) ^ k := by
      exact_mod_cast four_mul_succ_le_three_mul_two_pow hk
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k]
  have hk1_ε : ((k : ℝ) + 1) * ε < 3 / 4 :=
    (mul_lt_mul_of_pos_left hε_lt (by positivity)).trans_le hk1_prod
  have hden_gt : (1 / 4 : ℝ) < 1 - ((k : ℝ) + 1) * ε := by linarith
  have hf_rew : 2 * auxRatFun k α - 1 = (((k : ℝ) - 1) * ε) / (1 - ((k : ℝ) + 1) * ε) := by
    rw [auxRatFun_def, hα_eq]
    have hne1 : 1 - ((k : ℝ) + 1) * ε ≠ 0 := by linarith
    have hcancel : 2 * ((2 * (1 - ε) - 1) / (2 + ((k : ℝ) + 1) * (2 * (1 - ε) - 2))) =
        (1 - 2 * ε) / (1 - ((k : ℝ) + 1) * ε) := by
      rw [show 2 + ((k : ℝ) + 1) * (2 * (1 - ε) - 2) = 2 * (1 - ((k : ℝ) + 1) * ε) by ring,
        show 2 * (1 - ε) - 1 = 1 - 2 * ε by ring, ← mul_div_assoc,
        mul_div_mul_left _ _ two_ne_zero]
    rw [hcancel, div_sub_one hne1]
    congr 1; ring
  have hf_gt_one : 1 < 2 * auxRatFun k α := by
    have hpos : 0 < (((k : ℝ) - 1) * ε) / (1 - ((k : ℝ) + 1) * ε) :=
      div_pos (mul_pos (by linarith) hε_pos) (by linarith)
    linarith
  have hf_lt : 2 * auxRatFun k α < 1 + 4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k := by
    have hnum_pos : 0 < ((k : ℝ) - 1) * ε := mul_pos (by linarith) hε_pos
    have h1 : (((k : ℝ) - 1) * ε) / (1 - ((k : ℝ) + 1) * ε) < 4 * ((k : ℝ) - 1) * ε := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have h2 : 4 * ((k : ℝ) - 1) * ε < 4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k := by nlinarith
    linarith
  have hlin_eq : (2 * α - 1) / 3 = 1 - (4 / 3) * ε := by rw [hα_eq]; ring
  have hlin_pos : 0 < (2 * α - 1) / 3 := by rw [hlin_eq]; linarith
  have hlin_lt1 : (2 * α - 1) / 3 < 1 := by rw [hlin_eq]; linarith
  have hlin_gt : 1 - (4 / 3) * (2 : ℝ)⁻¹ ^ k < (2 * α - 1) / 3 := by rw [hlin_eq]; linarith
  have hpow_pos : 0 < (1 - ε) ^ (n - 1) := pow_pos (by linarith) _
  have hpow_le1 : (1 - ε) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_ge : 1 - ((n : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k ≤ (1 - ε) ^ (n - 1) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hbern : 1 - ((n : ℝ) - 1) * ε ≤ (1 - ε) ^ (n - 1) := by
      simpa [hcast, sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) (n - 1)
    nlinarith
  rw [abs_lt]
  constructor
  · suffices hlow : 1 - (4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k < R by
      linarith [le_max_right (4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k)
        ((4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k)]
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    by_cases hsign : 0 ≤ 1 - ((n : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k
    · have hstep1 : 1 - (4 / 3) * (2 : ℝ)⁻¹ ^ k < (2 * auxRatFun k α) * ((2 * α - 1) / 3) := by
        nlinarith
      have h1 : (1 - (4 / 3) * (2 : ℝ)⁻¹ ^ k) * (1 - ((n : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) < R := by
        have hpos_left : 0 < (2 * auxRatFun k α) * ((2 * α - 1) / 3) := by positivity
        rcases eq_or_lt_of_le hsign with hzero | hpos_right
        · rw [← hzero, mul_zero]; exact hR_pos
        · calc
            (1 - (4 / 3) * (2 : ℝ)⁻¹ ^ k) * (1 - ((n : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k)
                < ((2 * auxRatFun k α) * ((2 * α - 1) / 3)) *
                    (1 - ((n : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) :=
                  mul_lt_mul_of_pos_right hstep1 hpos_right
            _ ≤ ((2 * auxRatFun k α) * ((2 * α - 1) / 3)) * (1 - ε) ^ (n - 1) :=
                  mul_le_mul_of_nonneg_left hpow_ge hpos_left.le
      have hquad : 0 ≤ (4 / 3 : ℝ) * ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ k) ^ 2 := by positivity
      nlinarith
    · linarith
  · suffices hhi : R < 1 + 4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k by
      linarith [le_max_left (4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k)
        ((4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k)]
    have hprod_le1 : ((2 * α - 1) / 3) * (1 - ε) ^ (n - 1) < 1 := by nlinarith
    dsimp [R]
    rw [mul_assoc]
    nlinarith

/-- Approximation of the dominant Binet term by $3 \cdot 2^{n - 2}$: for all $k \ge 2$ and
$1 \le n < 2^{k / 2}$,
$|f_k(\alpha(k))(2\alpha(k) - 1)\alpha(k)^{n - 1} - 3 \cdot 2^{n - 2}| <
3 \cdot 2^{n - 2} \cdot \frac{36}{2^{k / 2}}$. -/
theorem abs_dominant_sub_three_mul_two_pow_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hnk : (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2)) :
    |auxRatFun k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1) -
      3 * (2 : ℝ) ^ ((n : ℤ) - 2)| <
      3 * (2 : ℝ) ^ ((n : ℤ) - 2) * (36 / (2 : ℝ) ^ ((k : ℝ) / 2)) := by
  have hsharp := abs_dominant_sub_three_mul_two_pow_lt_sharp hk hn
  have hB_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ ((n : ℤ) - 2) := by positivity
  set r : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_sq : r * r = (2 : ℝ) ^ k := by
    dsimp [r]; rw [← Real.rpow_add two_pos, add_halves, Real.rpow_natCast]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_ge2 : (2 : ℝ) ≤ r := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hmax_le :
      max (4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) ((4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k) ≤ 36 / r := by
    rw [show (2 : ℝ)⁻¹ ^ k = (r * r)⁻¹ by rw [hr_sq, inv_pow], max_le_iff]
    constructor
    · have hsq_le : ((k : ℝ) - 1) ^ 2 ≤ r ^ 2 := by
        have hnat : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
          exact_mod_cast pred_sq_le_two_pow hk
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hnat
        rw [sq r, hr_sq]
        exact hnat
      have hkm1_le : (k : ℝ) - 1 ≤ r := by nlinarith
      rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hr_pos hr_pos) hr_pos]
      nlinarith
    · rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hr_pos hr_pos) hr_pos]
      nlinarith
  exact hsharp.trans_le (mul_le_mul_of_nonneg_left hmax_le hB_pos.le)

/-- Non-existence of small-$n$ solutions for $k \ge 10$: there is no solution to
$3 L_n^{(k)} = 2^p + 1$ with $k \ge 10$, $k < n$, and $10 n + 14 \le 2^k$. -/
theorem no_solution_of_ten_le_k_and_small_n {k n p : ℕ} (hk : 10 ≤ k) (hnk : k < n)
    (hsol : 3 * kLucasNat k n = 2 ^ p + 1) (hsmall : 10 * n + 14 ≤ 2 ^ k) : False := by
  have hk2 : 2 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  set D : ℝ :=
    auxRatFun k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1)
  have h1 := abs_kLucasNat_sub_dominant_lt_three_halves hk2 hn1
  have h2 := abs_dominant_sub_three_mul_two_pow_lt_sharp hk2 hn1
  have hsolR : (kLucasNat k n : ℝ) = ((2 : ℝ) ^ p + 1) / 3 := by
    have hcast : 3 * (kLucasNat k n : ℝ) = (2 : ℝ) ^ p + 1 := by exact_mod_cast hsol
    linarith
  have htri :
      |(2 : ℝ) ^ p / 3 - 3 * (2 : ℝ) ^ ((n : ℤ) - 2)| <
        11 / 6 + 3 * (2 : ℝ) ^ ((n : ℤ) - 2) *
          max (4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) ((4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k) := by
    rw [show (2 : ℝ) ^ p / 3 - 3 * (2 : ℝ) ^ ((n : ℤ) - 2) =
        ((kLucasNat k n : ℝ) - D) + (D - 3 * (2 : ℝ) ^ ((n : ℤ) - 2)) - 1 / 3 by
      rw [hsolR]; ring]
    have hle1 := abs_sub (((kLucasNat k n : ℝ) - D) + (D - 3 * (2 : ℝ) ^ ((n : ℤ) - 2))) (1 / 3)
    have hle2 := abs_add_le ((kLucasNat k n : ℝ) - D) (D - 3 * (2 : ℝ) ^ ((n : ℤ) - 2))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at hle1
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 2) := by positivity
  have hmul := mul_lt_mul_of_pos_left htri (div_pos (by norm_num : (0 : ℝ) < 3) hpow_pos)
  have hlhs_eq :
      (3 / (2 : ℝ) ^ ((n : ℤ) - 2)) * |(2 : ℝ) ^ p / 3 - 3 * (2 : ℝ) ^ ((n : ℤ) - 2)| =
        |(2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2) - 9| := by
    rw [← abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hpow_pos), ← abs_mul]
    congr 1
    have hdiv : (2 : ℝ) ^ p / (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2) := by
      rw [← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [← hdiv]; field_simp; ring
  have hrhs_eq :
      (3 / (2 : ℝ) ^ ((n : ℤ) - 2)) *
          (11 / 6 + 3 * (2 : ℝ) ^ ((n : ℤ) - 2) *
            max (4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) ((4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k)) =
        (11 / 2) / (2 : ℝ) ^ ((n : ℤ) - 2) +
          9 * max (4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) ((4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k) := by
    field_simp; ring
  rw [hlhs_eq, hrhs_eq] at hmul
  have hterm1 : (11 / 2 : ℝ) / (2 : ℝ) ^ ((n : ℤ) - 2) < 1 / 10 := by
    have h512 : (512 : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) - 2) := by
      rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]
      exact_mod_cast (le_trans (by decide : 512 ≤ 2 ^ 9)
        (Nat.pow_le_pow_right (by decide) (by omega : 9 ≤ n - 2)))
    rw [div_lt_iff₀ hpow_pos]; linarith
  have hinv_id : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hterm2 :
      9 * max (4 * ((k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) ((4 / 3 + (n : ℝ)) * (2 : ℝ)⁻¹ ^ k) < 9 / 10 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9), max_lt_iff]
    constructor
    · have h40 : 40 * ((k : ℝ) - 1) < (2 : ℝ) ^ k := by
        have hnat : 40 * ((k - 1 : ℕ) : ℝ) < (2 : ℝ) ^ k := by
          exact_mod_cast forty_mul_pred_lt_two_pow hk
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
      nlinarith
    · have hsmR : 10 * (n : ℝ) + 14 ≤ (2 : ℝ) ^ k := by exact_mod_cast hsmall
      nlinarith
  have habs_lt1 : |(2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2) - 9| < 1 := by linarith
  have hp_lt : p < n + 2 := prime_lt_add_two_of_k_lt hk2 hnk hsol
  have hpow_le8 : (2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2) ≤ 8 := by
    have hle : (2 : ℝ) ^ ((p : ℤ) - (n : ℤ) + 2) ≤ (2 : ℝ) ^ (3 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact hle.trans_eq (by norm_num)
  rw [abs_lt] at habs_lt1
  linarith

end TwoPowApproximation

end Papers.arxiv_2602_20387
