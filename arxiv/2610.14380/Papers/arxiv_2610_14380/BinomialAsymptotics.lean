module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Binomial Coefficient Asymptotics and Prime-Gap Padding Corollaries

This module formalizes the Stirling-based binomial coefficient asymptotics,
an explicit global lower bound used in the Craig lattice construction, and
the prime-gap consequence of the Prime Number Theorem used in dimension padding.

## Main declarations

* `choose_isTheta_of_isLittleO`: Stirling asymptotic for $\binom{n}{k}$ when
  $1 \le k \le n$ and $k = o(n)$ (Fact 2.3, part 1).
* `choose_isTheta_of_sqrt_sub_isBounded`: specialization to $k = \sqrt{n} \pm O(1)$
  yielding $\binom{n}{k} = \Theta(n^{k/2 - 1/4} e^k)$ (Fact 2.3, part 2).
* `exists_const_mul_exp_sqrt_le_choose_div_pow`: explicit global lower bound on
  $\binom{q}{2 \lfloor \sqrt{q}/2 \rfloor} / q^{\lfloor \sqrt{q}/2 \rfloor - 1}$ for all $q \ge 5$.
* `exists_prime_between_of_lt_one`: eventual existence of a prime $q \ge 5$ with
  $(1 - \varepsilon) n < q \le n$ from the Prime Number Theorem.
* `largestPrimeLE`: the largest prime $\le n$ (or $0$ if $n < 2$), together with
  `largestPrimeLE_prime`, `largestPrimeLE_le`, `five_le_largestPrimeLE`,
  `sub_largestPrimeLE_isLittleO`, and `sqrt_sub_sqrt_largestPrimeLE_isLittleO`.

## Source correspondence

* Fact 2.3: `choose_isTheta_of_isLittleO`, `choose_isTheta_of_sqrt_sub_isBounded`.
* Theorem 4.1 (binomial lower bound): `exists_const_mul_exp_sqrt_le_choose_div_pow`.
* Remark 4.3: `exists_prime_between_of_lt_one`, `largestPrimeLE`,
  `largestPrimeLE_prime`, `largestPrimeLE_le`, `five_le_largestPrimeLE`,
  `sub_largestPrimeLE_isLittleO`, `sqrt_sub_sqrt_largestPrimeLE_isLittleO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open Filter Asymptotics Real
open scoped Topology

/-! ### Stirling and Logarithm Helpers for Binomial Coefficients -/

private lemma stirlingSeq_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < Stirling.stirlingSeq n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Stirling.stirlingSeq'_pos m

private lemma stirlingSeq_le_stirlingSeq_one {n : ℕ} (hn : 1 ≤ n) :
    Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)

private lemma factorial_eq_stirling_mul (n : ℕ) (hn : 0 < n) :
    (Nat.factorial n : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ n := by
  have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  rw [Stirling.stirlingSeq]
  field_simp [hden]

private lemma choose_eq_stirling_ratio {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (Nat.choose n k : ℝ) =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
        Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) *
        ((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) := by
  have hn0 : 0 < n := by omega
  have hnk0 : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hst_k : Stirling.stirlingSeq k ≠ 0 := (stirlingSeq_pos_of_pos hk1).ne'
  have hst_nk : Stirling.stirlingSeq (n - k) ≠ 0 := (stirlingSeq_pos_of_pos hnk0).ne'
  have hchoose : (Nat.choose n k : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
    have hm := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hkn.le)
    push_cast at hm
    have hk_fac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_fac : (Nat.factorial (n - k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [eq_div_iff (mul_ne_zero hk_fac hnk_fac)]
    nlinarith
  rw [hchoose, factorial_eq_stirling_mul n hn0, factorial_eq_stirling_mul k hk1,
    factorial_eq_stirling_mul (n - k) hnk0]
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_r : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk0
  have hsqrt : Real.sqrt (2 * (n : ℝ)) /
      (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ))) =
        Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have hpow_ne : ((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) ≠ 0 := by
    positivity
  calc (Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
          (Stirling.stirlingSeq (n - k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) *
            (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))
      = (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
          (Real.sqrt (2 * (n : ℝ)) /
            (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)))) *
          ((n : ℝ) / Real.exp 1) ^ n /
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) := by
          ring
    _ = _ := by rw [hsqrt]

private lemma pow_factor_eq_exp_sub {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
      ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k *
        Real.exp (-((n : ℝ) - (k : ℝ)) * Real.log (1 - (k : ℝ) / (n : ℝ)) - (k : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hnk0 : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_r : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk0
  have hnk_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hkn.le]
  have h1kn : (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [hnk_eq, one_sub_div hn_r.ne']
  have hpos_nk : (0 : ℝ) < (1 : ℝ) - (k : ℝ) / (n : ℝ) := by
    rw [h1kn]
    exact div_pos hnk_r hn_r
  have hexp_log :
      Real.exp (-((n : ℝ) - (k : ℝ)) * Real.log (1 - (k : ℝ) / (n : ℝ)) - (k : ℝ)) =
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k) / Real.exp k := by
    rw [Real.exp_sub, h1kn, ← hnk_eq]
    have hlog_neg : -((n - k : ℕ) : ℝ) * Real.log (((n - k : ℕ) : ℝ) / (n : ℝ)) =
        ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n - k : ℕ) : ℝ)) := by
      rw [Real.log_div hnk_r.ne' hn_r.ne', Real.log_div hn_r.ne' hnk_r.ne']
      ring
    rw [hlog_neg, ← Real.log_pow, Real.exp_log (pow_pos (div_pos hn_r hnk_r) (n - k))]
  rw [hexp_log]
  have hexp_n : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_one_pow]
  have hexp_k : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_one_pow]
  have hexp_nk : Real.exp 1 ^ n = Real.exp 1 ^ k * Real.exp 1 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn.le]
  have hn_pow : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn.le]
  rw [hexp_k]
  simp only [div_pow, mul_pow]
  rw [hn_pow, hexp_nk]
  have hk_ne : (k : ℝ) ≠ 0 := hk_r.ne'
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := hnk_r.ne'
  have hexp1_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp [hk_ne, hnk_ne, hexp1_ne]

private lemma choose_isTheta_of_isLittleO_aux (k : ℕ → ℕ)
    (hk_bounds : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n)
    (hk_o : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n) ∧
      Tendsto (fun n ↦ (n - k n : ℕ)) atTop atTop := by
  have hlt1 : ∀ᶠ n in atTop, (k n : ℝ) / n < 1 / 2 :=
    hk_o.eventually (Iio_mem_nhds (by norm_num))
  have hpos : ∀ᶠ n in atTop, 1 ≤ n := eventually_ge_atTop 1
  have h1 : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n := by
    filter_upwards [hk_bounds, hlt1, hpos] with n ⟨hk1, _⟩ hlt hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hkn_real : (k n : ℝ) < (n : ℝ) / 2 := by
      have h' := (div_lt_iff₀ hn_pos).mp hlt
      linarith
    have hkn : k n < n := by
      exact_mod_cast hkn_real.trans_le (half_le_self hn_pos.le)
    exact ⟨hk1, hkn⟩
  have h2 : Tendsto (fun n ↦ (n - k n : ℕ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlt1.and (eventually_ge_atTop (2 * b)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlt, h2b⟩ := hN n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · omega
    · have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hk_half : (k n : ℝ) < (n : ℝ) / 2 := by
        have h' := (div_lt_iff₀ hn_r).mp hlt
        linarith
      have hk_nat : 2 * k n ≤ n := by
        have h : (2 * k n : ℝ) < n := by linarith
        exact Nat.le_of_lt (by exact_mod_cast h)
      omega
  exact ⟨h1, h2⟩

private lemma abs_log_one_sub_add_self_add_half_sq_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ x ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (-t ^ 2 / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hx1]
    have hlog : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log ht1
    have hsq : HasDerivAt (fun s ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have hfull := (hlog.add (hasDerivAt_id t)).add hsq
    have hval : -1 / (1 - t) + 1 + t = -t ^ 2 / (1 - t) := by
      field_simp [ht1]
      ring
    rwa [hval] at hfull
  have hanti : AntitoneOn f (Set.Icc 0 x) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        have ht1 : 0 < 1 - t := by linarith [ht'.2, hx1]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) ht1.le)
  have hf0 : f 0 = 0 := by simp [f]
  have hfx_le : f x ≤ 0 := by
    simpa [hf0] using hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  let g : ℝ → ℝ := fun t ↦ f t + t ^ 3
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (t ^ 2 * (2 - 3 * t) / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hx1]
    have hcub : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hfull := (hf_deriv t ht).add hcub
    have hval : -t ^ 2 / (1 - t) + 3 * t ^ 2 = t ^ 2 * (2 - 3 * t) / (1 - t) := by
      field_simp [ht1]
      ring
    rwa [hval] at hfull
  have hmono : MonotoneOn g (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        have ht1 : 0 < 1 - t := by linarith [ht'.2, hx1]
        have h23 : 0 ≤ 2 - 3 * t := by linarith [ht'.2, hx1]
        exact div_nonneg (mul_nonneg (sq_nonneg t) h23) ht1.le)
  have hg0 : g 0 = 0 := by simp [g, f]
  have hgx_ge : 0 ≤ g x := by
    simpa [hg0] using hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp only [g, f] at hfx_le hgx_ge
  rw [abs_of_nonpos hfx_le]
  linarith

/-- **Binomial coefficient asymptotic (Fact 2.3, part 1)**:
if $k(n)$ satisfies $1 \le k(n) \le n$ eventually and $k(n) / n \to 0$, then there exists
$\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\varepsilon(n) \to 0$ such that
$\binom{n}{k(n)} = \Theta\!\left(\frac{1}{\sqrt{k(n)}} \left(\frac{n e}{k(n)}\right)^{k(n)}
\exp\!\left(-\frac{k(n)^2}{2 n} (1 + \varepsilon(n))\right)\right)$ as $n \to \infty$. -/
theorem choose_isTheta_of_isLittleO {k : ℕ → ℕ}
    (hk_bounds : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n)
    (hk_o : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      (fun n ↦ (Nat.choose n (k n) : ℝ)) =Θ[atTop]
        (fun n ↦ (1 / Real.sqrt (k n)) * ((n : ℝ) * Real.exp 1 / k n) ^ (k n) *
          Real.exp (-((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n))) := by
  obtain ⟨hkn_lt, hnk_top⟩ := choose_isTheta_of_isLittleO_aux k hk_bounds hk_o
  let ε : ℕ → ℝ := fun n ↦
    if k n = 0 ∨ n ≤ k n then 0
    else
      (-((n : ℝ) - (k n : ℝ)) * Real.log (1 - (k n : ℝ) / n) - (k n : ℝ)) /
        (-((k n : ℝ) ^ 2 / (2 * n))) - 1
  refine ⟨ε, ?_, ?_⟩
  · have hlim : Tendsto ε atTop (𝓝 0) := by
      have hlt_half : ∀ᶠ n in atTop, (k n : ℝ) / n ≤ 1 / 2 :=
        hk_o.eventually (Iic_mem_nhds (by norm_num))
      have h_le : ∀ᶠ n in atTop, ‖ε n‖ ≤ 4 * ((k n : ℝ) / n) := by
        filter_upwards [hkn_lt, hlt_half] with n ⟨hk1, hkn⟩ hhalf
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
        set x : ℝ := (k n : ℝ) / n
        have hx0 : 0 ≤ x := by positivity
        have hx_pos : 0 < x := div_pos hk_pos hn_pos
        have hε_eq : ε n =
            ((-(1 - x) * Real.log (1 - x) - x) / (-(x ^ 2 / 2))) - 1 := by
          have hk_ne : k n ≠ 0 := by omega
          have hnk_not : ¬ n ≤ k n := by omega
          simp only [ε, hk_ne, hnk_not, or_self, ↓reduceIte]
          have hkx : (k n : ℝ) = x * n := (div_mul_cancel₀ _ hn_pos.ne').symm
          rw [hkx]
          field_simp [hn_pos.ne', hx_pos.ne']
        have hrem := abs_log_one_sub_add_self_add_half_sq_le hx0 hhalf
        have hnum : -(1 - x) * Real.log (1 - x) - x + x ^ 2 / 2 =
            -(Real.log (1 - x) + x + x ^ 2 / 2) + x * (Real.log (1 - x) + x) := by
          ring
        have hlogx : |Real.log (1 - x) + x| ≤ x ^ 2 := by
          have h1 : |Real.log (1 - x) + x| ≤
              |Real.log (1 - x) + x + x ^ 2 / 2| + x ^ 2 / 2 := by
            calc |Real.log (1 - x) + x|
                = |(Real.log (1 - x) + x + x ^ 2 / 2) + (-(x ^ 2 / 2))| := by ring_nf
              _ ≤ |Real.log (1 - x) + x + x ^ 2 / 2| + |-(x ^ 2 / 2)| := abs_add_le _ _
              _ = |Real.log (1 - x) + x + x ^ 2 / 2| + x ^ 2 / 2 := by
                  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
          have h2 : x ^ 3 ≤ x ^ 2 / 2 := by
            have : x ≤ 1 / 2 := hhalf
            nlinarith [sq_nonneg x]
          linarith
        have htri : |-(1 - x) * Real.log (1 - x) - x + x ^ 2 / 2| ≤
            x ^ 3 + x * x ^ 2 := by
          rw [hnum]
          calc |-(Real.log (1 - x) + x + x ^ 2 / 2) + x * (Real.log (1 - x) + x)|
              ≤ |-(Real.log (1 - x) + x + x ^ 2 / 2)| + |x * (Real.log (1 - x) + x)| :=
                  abs_add_le _ _
            _ = |Real.log (1 - x) + x + x ^ 2 / 2| + x * |Real.log (1 - x) + x| := by
                  rw [abs_neg, abs_mul, abs_of_nonneg hx0]
            _ ≤ x ^ 3 + x * x ^ 2 := add_le_add hrem (mul_le_mul_of_nonneg_left hlogx hx0)
        rw [hε_eq]
        have hdiv_eq : (-(1 - x) * Real.log (1 - x) - x) / (-(x ^ 2 / 2)) - 1 =
            -((-(1 - x) * Real.log (1 - x) - x + x ^ 2 / 2) / (x ^ 2 / 2)) := by
          field_simp [hx_pos.ne']
          ring
        rw [Real.norm_eq_abs, hdiv_eq, abs_neg, abs_div,
          abs_of_pos (by positivity : 0 < x ^ 2 / 2)]
        calc |-(1 - x) * Real.log (1 - x) - x + x ^ 2 / 2| / (x ^ 2 / 2)
            ≤ (x ^ 3 + x * x ^ 2) / (x ^ 2 / 2) := div_le_div_of_nonneg_right htri (by positivity)
          _ = 4 * x := by field_simp [hx_pos.ne']; ring
      have h4 : Tendsto (fun n ↦ 4 * ((k n : ℝ) / n)) atTop (𝓝 0) := by
        simpa using hk_o.const_mul (4 : ℝ)
      exact squeeze_zero_norm' h_le h4
    exact hlim
  · have hlt_half : ∀ᶠ n in atTop, (k n : ℝ) / n ≤ 1 / 2 :=
      hk_o.eventually (Iic_mem_nhds (by norm_num))
    let s₁ : ℝ := Real.sqrt Real.pi
    let s₂ : ℝ := Stirling.stirlingSeq 1
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr Real.pi_pos
    have hs₂_pos : 0 < s₂ := stirlingSeq_pos_of_pos Nat.one_pos
    let c_lo : ℝ := (s₁ / (s₂ * s₂)) * Real.sqrt (1 / 2)
    let c_hi : ℝ := s₂ / (s₁ * s₁)
    have hc_lo_pos : 0 < c_lo := by positivity
    have hc_hi_pos : 0 < c_hi := by positivity
    let g : ℕ → ℝ := fun n ↦
      (1 / Real.sqrt (k n)) * ((n : ℝ) * Real.exp 1 / k n) ^ (k n) *
        Real.exp (-((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n))
    have hbounds : ∀ᶠ n in atTop, 0 < g n ∧
        c_lo * g n ≤ (Nat.choose n (k n) : ℝ) ∧ (Nat.choose n (k n) : ℝ) ≤ c_hi * g n := by
      filter_upwards [hkn_lt, hlt_half] with n ⟨hk1, hkn⟩ hhalf
      have hn0 : 0 < n := by omega
      have hnk0 : 0 < n - k n := Nat.sub_pos_of_lt hkn
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hk_r : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
      have hnk_r : (0 : ℝ) < ((n - k n : ℕ) : ℝ) := Nat.cast_pos.mpr hnk0
      have hg_pos : 0 < g n := by positivity
      have hε_mul : -((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n) =
          -((n : ℝ) - (k n : ℝ)) * Real.log (1 - (k n : ℝ) / n) - (k n : ℝ) := by
        have hk_ne : k n ≠ 0 := by omega
        have hnk_not : ¬ n ≤ k n := by omega
        have hden : -((k n : ℝ) ^ 2 / (2 * n)) ≠ 0 := neg_ne_zero.mpr (by positivity)
        simp only [ε, hk_ne, hnk_not, or_self, ↓reduceIte]
        field_simp [hden]
        ring
      have hsqrt_split : Real.sqrt ((n : ℝ) / (2 * (k n : ℝ) * ((n - k n : ℕ) : ℝ))) =
          Real.sqrt ((n : ℝ) / (2 * ((n - k n : ℕ) : ℝ))) * (1 / Real.sqrt (k n)) := by
        rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
      let M : ℝ :=
        (Stirling.stirlingSeq n / (Stirling.stirlingSeq (k n) * Stirling.stirlingSeq (n - k n))) *
          Real.sqrt ((n : ℝ) / (2 * ((n - k n : ℕ) : ℝ)))
      have hchoose_eq : (Nat.choose n (k n) : ℝ) = M * g n := by
        rw [choose_eq_stirling_ratio hk1 hkn]
        have hdiv_assoc :
            (Stirling.stirlingSeq n /
                (Stirling.stirlingSeq (k n) * Stirling.stirlingSeq (n - k n))) *
              Real.sqrt ((n : ℝ) / (2 * (k n : ℝ) * ((n - k n : ℕ) : ℝ))) *
              ((n : ℝ) / Real.exp 1) ^ n /
              (((k n : ℝ) / Real.exp 1) ^ (k n) *
                (((n - k n : ℕ) : ℝ) / Real.exp 1) ^ (n - k n)) =
            (Stirling.stirlingSeq n /
                (Stirling.stirlingSeq (k n) * Stirling.stirlingSeq (n - k n))) *
              Real.sqrt ((n : ℝ) / (2 * (k n : ℝ) * ((n - k n : ℕ) : ℝ))) *
              (((n : ℝ) / Real.exp 1) ^ n /
                (((k n : ℝ) / Real.exp 1) ^ (k n) *
                  (((n - k n : ℕ) : ℝ) / Real.exp 1) ^ (n - k n))) := by
          ring
        rw [hdiv_assoc, pow_factor_eq_exp_sub hk1 hkn, hsqrt_split, ← hε_mul]
        dsimp only [M, g]
        ring
      have hst_n_lo : s₁ ≤ Stirling.stirlingSeq n := Stirling.sqrt_pi_le_stirlingSeq hn0.ne'
      have hst_n_hi : Stirling.stirlingSeq n ≤ s₂ := stirlingSeq_le_stirlingSeq_one hn0
      have hst_k_lo : s₁ ≤ Stirling.stirlingSeq (k n) :=
        Stirling.sqrt_pi_le_stirlingSeq (by omega)
      have hst_k_hi : Stirling.stirlingSeq (k n) ≤ s₂ := stirlingSeq_le_stirlingSeq_one hk1
      have hst_nk_lo : s₁ ≤ Stirling.stirlingSeq (n - k n) :=
        Stirling.sqrt_pi_le_stirlingSeq hnk0.ne'
      have hst_nk_hi : Stirling.stirlingSeq (n - k n) ≤ s₂ := stirlingSeq_le_stirlingSeq_one hnk0
      have hst_k_pos : 0 < Stirling.stirlingSeq (k n) := stirlingSeq_pos_of_pos hk1
      have hst_nk_pos : 0 < Stirling.stirlingSeq (n - k n) := stirlingSeq_pos_of_pos hnk0
      have hst_lo : s₁ / (s₂ * s₂) ≤
          Stirling.stirlingSeq n / (Stirling.stirlingSeq (k n) * Stirling.stirlingSeq (n - k n)) :=
        div_le_div₀ (stirlingSeq_pos_of_pos hn0).le hst_n_lo (mul_pos hst_k_pos hst_nk_pos)
          (mul_le_mul hst_k_hi hst_nk_hi hst_nk_pos.le hs₂_pos.le)
      have hst_hi :
          Stirling.stirlingSeq n / (Stirling.stirlingSeq (k n) * Stirling.stirlingSeq (n - k n)) ≤
            s₂ / (s₁ * s₁) :=
        div_le_div₀ hs₂_pos.le hst_n_hi (mul_pos hs₁_pos hs₁_pos)
          (mul_le_mul hst_k_lo hst_nk_lo hs₁_pos.le hst_k_pos.le)
      have hnk_eq : ((n - k n : ℕ) : ℝ) = (n : ℝ) - (k n : ℝ) := Nat.cast_sub hkn.le
      have hkn_half : (k n : ℝ) ≤ (n : ℝ) / 2 := by
        have h' := (div_le_iff₀ hn_r).mp hhalf
        linarith
      have hnk_lo : (n : ℝ) / 2 ≤ ((n - k n : ℕ) : ℝ) := by linarith
      have hnk_hi : ((n - k n : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
      have hrad_lo : 1 / 2 ≤ (n : ℝ) / (2 * ((n - k n : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hrad_hi : (n : ℝ) / (2 * ((n - k n : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hsqrt_lo : Real.sqrt (1 / 2) ≤ Real.sqrt ((n : ℝ) / (2 * ((n - k n : ℕ) : ℝ))) :=
        Real.sqrt_le_sqrt hrad_lo
      have hsqrt_hi : Real.sqrt ((n : ℝ) / (2 * ((n - k n : ℕ) : ℝ))) ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrad_hi
      have hM_lo : c_lo ≤ M := by
        dsimp only [c_lo, M]
        refine mul_le_mul hst_lo hsqrt_lo (Real.sqrt_nonneg _) ?_
        exact (by positivity : 0 ≤ s₁ / (s₂ * s₂)).trans hst_lo
      have hM_hi : M ≤ c_hi := by
        dsimp only [c_hi, M]
        calc (Stirling.stirlingSeq n /
              (Stirling.stirlingSeq (k n) * Stirling.stirlingSeq (n - k n))) *
              Real.sqrt ((n : ℝ) / (2 * ((n - k n : ℕ) : ℝ)))
            ≤ (s₂ / (s₁ * s₁)) * 1 :=
                mul_le_mul hst_hi hsqrt_hi (Real.sqrt_nonneg _) (by positivity)
          _ = s₂ / (s₁ * s₁) := mul_one _
      refine ⟨hg_pos, ?_, ?_⟩
      · rw [hchoose_eq]
        exact mul_le_mul_of_nonneg_right hM_lo hg_pos.le
      · rw [hchoose_eq]
        exact mul_le_mul_of_nonneg_right hM_hi hg_pos.le
    refine ⟨?_, ?_⟩
    · rw [Asymptotics.isBigO_iff]
      refine ⟨c_hi, ?_⟩
      filter_upwards [hbounds] with n ⟨hg_pos, _, h_hi⟩
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_pos.le]
      exact h_hi
    · rw [Asymptotics.isBigO_iff]
      refine ⟨c_lo⁻¹, ?_⟩
      filter_upwards [hbounds] with n ⟨hg_pos, h_lo, _⟩
      rw [Real.norm_of_nonneg hg_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      calc g n = c_lo⁻¹ * (c_lo * g n) := by field_simp [hc_lo_pos.ne']
        _ ≤ c_lo⁻¹ * (Nat.choose n (k n) : ℝ) := mul_le_mul_of_nonneg_left h_lo (by positivity)

/-- **Binomial coefficient asymptotic (Fact 2.3, part 2)**:
if $k(n) = \sqrt{n} \pm O(1)$, then
$\binom{n}{k(n)} = \Theta\!\left(n^{k(n)/2 - 1/4} e^{k(n)}\right)$ as $n \to \infty$. -/
theorem choose_isTheta_of_sqrt_sub_isBounded {k : ℕ → ℕ}
    (hk : ∃ C : ℝ, ∀ᶠ n in atTop, |(k n : ℝ) - Real.sqrt n| ≤ C) :
    (fun n ↦ (Nat.choose n (k n) : ℝ)) =Θ[atTop]
      (fun n ↦ (n : ℝ) ^ ((k n : ℝ) / 2 - 1 / 4) * Real.exp (k n)) := by
  obtain ⟨C, hkC⟩ := hk
  have hC_nn : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hkC.exists
    exact (abs_nonneg _).trans hn
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    refine ⟨Nat.ceil (max b 0) ^ 2, fun n hn ↦ ?_⟩
    have hb : max b 0 ≤ Real.sqrt n := by
      refine Real.le_sqrt_of_sq_le ?_
      have hceil : max b 0 ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
      have hsq : (Nat.ceil (max b 0) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [le_max_right b 0]
    exact (le_max_left b 0).trans hb
  have hsqrt_large : ∀ᶠ n : ℕ in atTop, max (2 * C + 2) 4 ≤ Real.sqrt n :=
    hsqrt_top.eventually_ge_atTop (max (2 * C + 2) 4)
  have hk_range : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 ≤ k n ∧ k n ≤ n ∧
        (1 / 2 : ℝ) * Real.sqrt n ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt n := by
    filter_upwards [hkC, hsqrt_large] with n hdiff hsq
    have hsq4 : 4 ≤ Real.sqrt n := (le_max_right _ _).trans hsq
    have hsqC : 2 * C + 2 ≤ Real.sqrt n := (le_max_left _ _).trans hsq
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by
      have hsq_sq : (4 : ℝ) ^ 2 ≤ Real.sqrt n ^ 2 := by nlinarith
      rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq_sq
      linarith
    have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
    have hdiff_b := abs_sub_le_iff.mp hdiff
    have hk_lo_r : (1 / 2 : ℝ) * Real.sqrt n ≤ (k n : ℝ) := by linarith
    have hk_hi_r : (k n : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt n := by linarith
    have hk1 : 1 ≤ k n := by
      have h1_r : (1 : ℝ) ≤ (k n : ℝ) := by linarith
      exact_mod_cast h1_r
    have hkn : k n ≤ n := by
      have hk_le_n : (k n : ℝ) ≤ (n : ℝ) := by
        calc (k n : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt n := hk_hi_r
          _ ≤ Real.sqrt n * Real.sqrt n := by nlinarith
          _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      exact_mod_cast hk_le_n
    exact ⟨hn1, hk1, hkn, hk_lo_r, hk_hi_r⟩
  have hk_bounds : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n :=
    hk_range.mono fun _ h ↦ ⟨h.2.1, h.2.2.1⟩
  have hk_o : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) := by
    have h_le : ∀ᶠ n in atTop, (k n : ℝ) / n ≤ (3 / 2 : ℝ) / Real.sqrt n := by
      filter_upwards [hk_range] with n ⟨hn1, _, _, _, hk_hi_r⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      calc (k n : ℝ) / n
          ≤ ((3 / 2 : ℝ) * Real.sqrt n) / n := div_le_div_of_nonneg_right hk_hi_r hn_pos.le
        _ = (3 / 2 : ℝ) / Real.sqrt n := by
            rw [div_eq_div_iff hn_pos.ne' hsq_pos.ne', mul_assoc, Real.mul_self_sqrt hn_pos.le]
    have h_tend : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    exact squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) h_le h_tend
  obtain ⟨ε, hε_lim, hchoose⟩ := choose_isTheta_of_isLittleO hk_bounds hk_o
  let f : ℕ → ℝ := fun n ↦
    (1 / Real.sqrt (k n)) * ((n : ℝ) * Real.exp 1 / k n) ^ (k n) *
      Real.exp (-((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n))
  let g : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ ((k n : ℝ) / 2 - 1 / 4) * Real.exp (k n)
  refine hchoose.trans ?_
  have hε_bound : ∀ᶠ n in atTop, |ε n| ≤ 1 := by
    filter_upwards [hε_lim.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  let c_lo : ℝ := Real.sqrt (2 / 3) * Real.exp (-(3 / 2 * C)) * Real.exp (-(9 / 4))
  let c_hi : ℝ := Real.sqrt 2 * Real.exp C
  have hc_lo_pos : 0 < c_lo := by positivity
  have hc_hi_pos : 0 < c_hi := by positivity
  have hbounds : ∀ᶠ n in atTop, 0 < g n ∧ c_lo * g n ≤ f n ∧ f n ≤ c_hi * g n := by
    filter_upwards [hkC, hk_range, hε_bound] with n hdiff ⟨hn1, hk1, _, hk_lo_r, hk_hi_r⟩ hε1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hg_pos : 0 < g n := by positivity
    let F₁ : ℝ := Real.sqrt (Real.sqrt n) / Real.sqrt (k n)
    let F₂ : ℝ := (Real.sqrt (n : ℝ) / (k n : ℝ)) ^ (k n)
    let F₃ : ℝ := Real.exp (-((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n))
    have hf_eq : f n = F₁ * F₂ * F₃ * g n := by
      have hrpow_sub : (n : ℝ) ^ ((k n : ℝ) / 2 - 1 / 4) =
          (n : ℝ) ^ ((k n : ℝ) / 2) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos]
      have hrpow_quarter : (n : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt (Real.sqrt n) := by
        rw [Real.rpow_neg hn_pos.le, ← one_div, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hn_pos.le]
        norm_num
      have hrpow_half : (n : ℝ) ^ ((k n : ℝ) / 2) = (Real.sqrt n) ^ (k n) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) (k n),
          ← Real.rpow_mul hn_pos.le]
        congr 1
        ring
      have hexp_k : Real.exp (k n : ℝ) = Real.exp 1 ^ (k n) := (Real.exp_one_pow (k n)).symm
      have hsq_mul : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      dsimp only [f, F₁, F₂, F₃, g]
      rw [hrpow_sub, hrpow_quarter, hrpow_half, hexp_k]
      have hpow_combine : (Real.sqrt n / (k n : ℝ)) ^ (k n) *
          (Real.sqrt n ^ (k n) * Real.exp 1 ^ (k n)) =
          ((n : ℝ) * Real.exp 1 / k n) ^ (k n) := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        calc Real.sqrt n / (k n : ℝ) * (Real.sqrt n * Real.exp 1)
            = (Real.sqrt n * Real.sqrt n) * Real.exp 1 / k n := by ring
          _ = (n : ℝ) * Real.exp 1 / k n := by rw [hsq_mul]
      have hsqrt_ne : Real.sqrt (Real.sqrt n) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
      calc (1 / Real.sqrt (k n)) * ((n : ℝ) * Real.exp 1 / k n) ^ (k n) *
            Real.exp (-((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n))
          = (Real.sqrt (Real.sqrt n) / Real.sqrt (k n)) * (1 / Real.sqrt (Real.sqrt n)) *
              ((Real.sqrt n / (k n : ℝ)) ^ (k n) * (Real.sqrt n ^ (k n) * Real.exp 1 ^ (k n))) *
              Real.exp (-((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n)) := by
              rw [hpow_combine]
              field_simp [hsqrt_ne]
        _ = (Real.sqrt (Real.sqrt n) / Real.sqrt (k n)) * (Real.sqrt n / (k n : ℝ)) ^ (k n) *
              Real.exp (-((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n)) *
              (Real.sqrt n ^ (k n) * (1 / Real.sqrt (Real.sqrt n)) * Real.exp 1 ^ (k n)) := by
              ring
    have hratio_lo : (2 / 3 : ℝ) ≤ Real.sqrt n / (k n : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      linarith
    have hratio_hi : Real.sqrt n / (k n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hk_pos]
      linarith
    have hF₁_lo : Real.sqrt (2 / 3) ≤ F₁ := by
      dsimp only [F₁]
      rw [← Real.sqrt_div (by positivity)]
      exact Real.sqrt_le_sqrt hratio_lo
    have hF₁_hi : F₁ ≤ Real.sqrt 2 := by
      dsimp only [F₁]
      rw [← Real.sqrt_div (by positivity)]
      exact Real.sqrt_le_sqrt hratio_hi
    have hF₂_eq : F₂ = Real.exp ((k n : ℝ) * Real.log (Real.sqrt n / (k n : ℝ))) := by
      dsimp only [F₂]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hsq_pos hk_pos), mul_comm]
    have hdiff_b := abs_le.mp hdiff
    have hlog_hi : (k n : ℝ) * Real.log (Real.sqrt n / (k n : ℝ)) ≤ C := by
      have h1 : Real.log (Real.sqrt n / (k n : ℝ)) ≤ Real.sqrt n / (k n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hsq_pos hk_pos)
      calc (k n : ℝ) * Real.log (Real.sqrt n / (k n : ℝ))
          ≤ (k n : ℝ) * (Real.sqrt n / (k n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left h1 hk_pos.le
        _ = Real.sqrt n - (k n : ℝ) := by field_simp [hk_pos.ne']
        _ ≤ C := by linarith [hdiff_b.1]
    have hlog_lo : -(3 / 2 * C) ≤ (k n : ℝ) * Real.log (Real.sqrt n / (k n : ℝ)) := by
      have h1 : Real.log ((k n : ℝ) / Real.sqrt n) ≤ (k n : ℝ) / Real.sqrt n - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hsq_pos)
      have hneg : Real.log ((k n : ℝ) / Real.sqrt n) = -Real.log (Real.sqrt n / (k n : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at h1
      have h2 : -((k n : ℝ) * Real.log (Real.sqrt n / (k n : ℝ))) ≤
          ((k n : ℝ) / Real.sqrt n) * ((k n : ℝ) - Real.sqrt n) := by
        calc -((k n : ℝ) * Real.log (Real.sqrt n / (k n : ℝ)))
            = (k n : ℝ) * (-Real.log (Real.sqrt n / (k n : ℝ))) := by ring
          _ ≤ (k n : ℝ) * ((k n : ℝ) / Real.sqrt n - 1) :=
              mul_le_mul_of_nonneg_left h1 hk_pos.le
          _ = ((k n : ℝ) / Real.sqrt n) * ((k n : ℝ) - Real.sqrt n) := by
              field_simp [hsq_pos.ne']
      have hk_div_le : (k n : ℝ) / Real.sqrt n ≤ 3 / 2 := (div_le_iff₀ hsq_pos).mpr hk_hi_r
      have h3 : ((k n : ℝ) / Real.sqrt n) * ((k n : ℝ) - Real.sqrt n) ≤ 3 / 2 * C := by
        calc ((k n : ℝ) / Real.sqrt n) * ((k n : ℝ) - Real.sqrt n)
            ≤ ((k n : ℝ) / Real.sqrt n) * C :=
              mul_le_mul_of_nonneg_left hdiff_b.2 (by positivity)
          _ ≤ 3 / 2 * C := mul_le_mul_of_nonneg_right hk_div_le hC_nn
      linarith
    have hF₂_lo : Real.exp (-(3 / 2 * C)) ≤ F₂ := by
      rw [hF₂_eq]
      exact Real.exp_le_exp.mpr hlog_lo
    have hF₂_hi : F₂ ≤ Real.exp C := by
      rw [hF₂_eq]
      exact Real.exp_le_exp.mpr hlog_hi
    have hk_sq : (k n : ℝ) ^ 2 ≤ 9 / 4 * (n : ℝ) := by
      calc (k n : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt n) ^ 2 :=
            sq_le_sq' (by linarith [hk_pos]) hk_hi_r
        _ = 9 / 4 * (Real.sqrt n ^ 2) := by ring
        _ = 9 / 4 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
    have hfrac_le : (k n : ℝ) ^ 2 / (2 * n) ≤ 9 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hε_b := abs_le.mp hε1
    have h_exp_arg_lo : -(9 / 4 : ℝ) ≤ -((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n) := by
      have hmul : ((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n) ≤ 9 / 8 * 2 :=
        mul_le_mul hfrac_le (by linarith [hε_b.2]) (by linarith [hε_b.1]) (by positivity)
      linarith
    have h_exp_arg_hi : -((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n) ≤ 0 := by
      have hmul : 0 ≤ ((k n : ℝ) ^ 2 / (2 * n)) * (1 + ε n) :=
        mul_nonneg (by positivity) (by linarith [hε_b.1])
      linarith
    have hF₃_lo : Real.exp (-(9 / 4)) ≤ F₃ := Real.exp_le_exp.mpr h_exp_arg_lo
    have hF₃_hi : F₃ ≤ 1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr h_exp_arg_hi
    have hM_lo : c_lo ≤ F₁ * F₂ * F₃ := by
      dsimp only [c_lo]
      refine mul_le_mul ?_ hF₃_lo (Real.exp_pos _).le (by positivity)
      exact mul_le_mul hF₁_lo hF₂_lo (Real.exp_pos _).le (by dsimp [F₁]; positivity)
    have hM_hi : F₁ * F₂ * F₃ ≤ c_hi := by
      dsimp only [c_hi]
      calc F₁ * F₂ * F₃ ≤ F₁ * F₂ * 1 :=
            mul_le_mul_of_nonneg_left hF₃_hi (mul_nonneg (by dsimp [F₁]; positivity)
              (by dsimp [F₂]; positivity))
        _ = F₁ * F₂ := mul_one _
        _ ≤ Real.sqrt 2 * Real.exp C :=
            mul_le_mul hF₁_hi hF₂_hi (by dsimp [F₂]; positivity) (Real.sqrt_nonneg _)
    refine ⟨hg_pos, ?_, ?_⟩
    · rw [hf_eq]
      exact mul_le_mul_of_nonneg_right hM_lo hg_pos.le
    · rw [hf_eq]
      exact mul_le_mul_of_nonneg_right hM_hi hg_pos.le
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c_hi, ?_⟩
    filter_upwards [hbounds] with n ⟨hg_pos, h_lo, h_hi⟩
    have hf_nn : 0 ≤ f n := (mul_pos hc_lo_pos hg_pos).le.trans h_lo
    rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg hg_pos.le]
    exact h_hi
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c_lo⁻¹, ?_⟩
    filter_upwards [hbounds] with n ⟨hg_pos, h_lo, _⟩
    have hf_nn : 0 ≤ f n := (mul_pos hc_lo_pos hg_pos).le.trans h_lo
    rw [Real.norm_of_nonneg hg_pos.le, Real.norm_of_nonneg hf_nn]
    calc g n = c_lo⁻¹ * (c_lo * g n) := by field_simp [hc_lo_pos.ne']
      _ ≤ c_lo⁻¹ * f n := mul_le_mul_of_nonneg_left h_lo (by positivity)

/-! ### Explicit Craig Binomial Lower Bound -/

private lemma one_le_floor_half_sqrt_of_five_le {q : ℕ} (hq : 5 ≤ q) :
    1 ≤ Nat.floor (Real.sqrt q / 2) := by
  rw [Nat.one_le_floor_iff]
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
  have h2 : (2 : ℝ) ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by linarith)
  linarith

private lemma two_mul_floor_half_sqrt_le {q : ℕ} (hq : 5 ≤ q) :
    2 * Nat.floor (Real.sqrt q / 2) ≤ q := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hfl : (Nat.floor (Real.sqrt q / 2) : ℝ) ≤ Real.sqrt q / 2 :=
    Nat.floor_le (by positivity)
  have hsq : Real.sqrt q ≤ (q : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hreal : ((2 * Nat.floor (Real.sqrt q / 2) : ℕ) : ℝ) ≤ (q : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- **Explicit Craig binomial lower bound**:
there exists a global constant $c > 0$ such that for every integer $q \ge 5$,
$$c \cdot e^{\sqrt{q}} q^{3/4} \le
\frac{\binom{q}{2 \lfloor \sqrt{q}/2 \rfloor}}{q^{\lfloor \sqrt{q}/2 \rfloor - 1}}.$$ -/
theorem exists_const_mul_exp_sqrt_le_choose_div_pow :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 5 ≤ q →
      c * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) ≤
        (Nat.choose q (2 * Nat.floor (Real.sqrt q / 2)) : ℝ) /
          (q : ℝ) ^ (Nat.floor (Real.sqrt q / 2) - 1) := by
  let k : ℕ → ℕ := fun q ↦ 2 * Nat.floor (Real.sqrt q / 2)
  have hk_bound : ∃ C : ℝ, ∀ᶠ q in atTop, |(k q : ℝ) - Real.sqrt q| ≤ C := by
    refine ⟨2, Eventually.of_forall fun q ↦ ?_⟩
    have hfl_hi : (Nat.floor (Real.sqrt q / 2) : ℝ) ≤ Real.sqrt q / 2 :=
      Nat.floor_le (by positivity)
    have hfl_lo : Real.sqrt q / 2 - 1 < (Nat.floor (Real.sqrt q / 2) : ℝ) :=
      Nat.sub_one_lt_floor (Real.sqrt q / 2)
    have hk_cast : (k q : ℝ) = 2 * (Nat.floor (Real.sqrt q / 2) : ℝ) := by
      simp [k]
    rw [hk_cast, abs_le]
    exact ⟨by linarith, by linarith⟩
  have htheta := choose_isTheta_of_sqrt_sub_isBounded hk_bound
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp htheta.symm.isBigO
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hC₀_ev
  have hC₀_pos : 0 < C₀ := by
    let q := max 5 Q₀
    have hq5 : 5 ≤ q := le_max_left 5 Q₀
    have hqQ : Q₀ ≤ q := le_max_right 5 Q₀
    have hbd := hQ₀ q hqQ
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnorm_pos : 0 < ‖(q : ℝ) ^ ((k q : ℝ) / 2 - 1 / 4) * Real.exp (k q)‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      positivity
    by_contra! hle
    have hzero : C₀ * ‖(Nat.choose q (k q) : ℝ)‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg _)
    linarith
  let c₁ : ℝ := C₀⁻¹ * Real.exp (-2)
  have hc₁_pos : 0 < c₁ := by positivity
  let rhs : ℕ → ℝ := fun q ↦
    (Nat.choose q (k q) : ℝ) / (q : ℝ) ^ (Nat.floor (Real.sqrt q / 2) - 1)
  have hrhs_pos : ∀ q : ℕ, 5 ≤ q → 0 < rhs q := by
    intro q hq
    have hchoose_pos : 0 < Nat.choose q (k q) :=
      Nat.choose_pos (two_mul_floor_half_sqrt_le hq)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [rhs]
    positivity
  have h_asymp : ∀ q : ℕ, max 5 Q₀ ≤ q →
      c₁ * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) ≤ rhs q := by
    intro q hq
    have hq5 : 5 ≤ q := (le_max_left 5 Q₀).trans hq
    have hqQ : Q₀ ≤ q := (le_max_right 5 Q₀).trans hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : 1 ≤ Nat.floor (Real.sqrt q / 2) := one_le_floor_half_sqrt_of_five_le hq5
    have hfl_lo : Real.sqrt q / 2 - 1 < (Nat.floor (Real.sqrt q / 2) : ℝ) :=
      Nat.sub_one_lt_floor (Real.sqrt q / 2)
    have hk_ge : Real.sqrt q - 2 ≤ (k q : ℝ) := by
      have hk_cast : (k q : ℝ) = 2 * (Nat.floor (Real.sqrt q / 2) : ℝ) := by simp [k]
      linarith
    have hexp_ge : Real.exp (-2) * Real.exp (Real.sqrt q) ≤ Real.exp (k q) := by
      calc Real.exp (-2) * Real.exp (Real.sqrt q)
          = Real.exp (Real.sqrt q - 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (k q) := Real.exp_le_exp.mpr hk_ge
    have hrpow_eq : (q : ℝ) ^ ((k q : ℝ) / 2 - 1 / 4) =
        (q : ℝ) ^ (Nat.floor (Real.sqrt q / 2) - 1) * (q : ℝ) ^ (3 / 4 : ℝ) := by
      have hm_sub : ((Nat.floor (Real.sqrt q / 2) - 1 : ℕ) : ℝ) =
          (Nat.floor (Real.sqrt q / 2) : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
      have hexp_eq : (k q : ℝ) / 2 - 1 / 4 =
          ((Nat.floor (Real.sqrt q / 2) - 1 : ℕ) : ℝ) + (3 / 4 : ℝ) := by
        have hk_cast : (k q : ℝ) = 2 * (Nat.floor (Real.sqrt q / 2) : ℝ) := by simp [k]
        rw [hk_cast, hm_sub]
        ring
      rw [hexp_eq, Real.rpow_add hq_pos, Real.rpow_natCast]
    have hbd := hQ₀ q hqQ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbd
    have hchoose_ge : C₀⁻¹ * ((q : ℝ) ^ ((k q : ℝ) / 2 - 1 / 4) * Real.exp (k q)) ≤
        (Nat.choose q (k q) : ℝ) := by
      calc C₀⁻¹ * ((q : ℝ) ^ ((k q : ℝ) / 2 - 1 / 4) * Real.exp (k q))
          ≤ C₀⁻¹ * (C₀ * (Nat.choose q (k q) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (Nat.choose q (k q) : ℝ) := by field_simp [hC₀_pos.ne']
    have hpow_pos : 0 < (q : ℝ) ^ (Nat.floor (Real.sqrt q / 2) - 1) := by positivity
    rw [hrpow_eq] at hchoose_ge
    have hprod_ge : c₁ * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) *
        (q : ℝ) ^ (Nat.floor (Real.sqrt q / 2) - 1) ≤ (Nat.choose q (k q) : ℝ) := by
      calc c₁ * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) *
            (q : ℝ) ^ (Nat.floor (Real.sqrt q / 2) - 1)
          = C₀⁻¹ * ((q : ℝ) ^ (Nat.floor (Real.sqrt q / 2) - 1) * (q : ℝ) ^ (3 / 4 : ℝ) *
              (Real.exp (-2) * Real.exp (Real.sqrt q))) := by
              dsimp only [c₁]
              ring
        _ ≤ C₀⁻¹ * ((q : ℝ) ^ (Nat.floor (Real.sqrt q / 2) - 1) * (q : ℝ) ^ (3 / 4 : ℝ) *
              Real.exp (k q)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        _ ≤ (Nat.choose q (k q) : ℝ) := hchoose_ge
    exact (le_div_iff₀ hpow_pos).mpr hprod_ge
  let f : ℕ → ℝ := fun q ↦ rhs q / (Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ))
  let S : Finset ℕ := Finset.Ico 5 (max 5 Q₀)
  let T : Finset ℝ := insert c₁ (S.image f)
  have hT_ne : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' hT_ne, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_im
    · exact hc₁_pos
    · obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx_im
      have hq5 : 5 ≤ q := (Finset.mem_Ico.mp hqS).1
      have hden_pos : 0 < Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      exact div_pos (hrhs_pos q hq5) hden_pos
  · intro q hq5
    by_cases hq_big : max 5 Q₀ ≤ q
    · have hmin_le : T.min' hT_ne ≤ c₁ := Finset.min'_le T c₁ (Finset.mem_insert_self _ _)
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      calc T.min' hT_ne * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ)
          ≤ c₁ * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hmin_le (Real.exp_pos _).le
        _ ≤ rhs q := h_asymp q hq_big
    · have hqS : q ∈ S := Finset.mem_Ico.mpr ⟨hq5, not_le.mp hq_big⟩
      have hfqT : f q ∈ T := Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hqS)
      have hmin_le : T.min' hT_ne ≤ f q := Finset.min'_le T (f q) hfqT
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) := by positivity
      calc T.min' hT_ne * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ)
          = T.min' hT_ne * (Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ ≤ f q * (Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hmin_le hden_pos.le
        _ = rhs q := by
            dsimp only [f]
            exact div_mul_cancel₀ _ hden_pos.ne'

/-! ### Prime-Gap Padding Corollaries from the Prime Number Theorem -/

/-- **Short-interval prime existence**:
for every $\varepsilon > 0$, eventually for $n \in \mathbb{N}$ there exists a prime $q \ge 5$
satisfying $(1 - \varepsilon) n < q \le n$. -/
theorem exists_prime_between_of_lt_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ (1 - ε) * (n : ℝ) < q ∧ q ≤ n := by
  rcases lt_or_ge ε 1 with hε1 | hε1
  · let a : ℝ := 1 - ε
    have ha_pos : 0 < a := sub_pos.mpr hε1
    have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
    have h1 : Tendsto (fun n : ℕ ↦ (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n))
        atTop (𝓝 1) := by
      have hcomp := hPNT.comp tendsto_natCast_atTop_atTop
      refine hcomp.congr fun n ↦ ?_
      simp [Nat.floor_natCast]
    have h2 : Tendsto
        (fun n : ℕ ↦ (Nat.primeCounting ⌊a * (n : ℝ)⌋₊ : ℝ) /
          ((a * (n : ℝ)) / Real.log (a * (n : ℝ))))
        atTop (𝓝 1) :=
      hPNT.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha_pos)
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_ratio :
        Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (a * (n : ℝ))) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ Real.log a / Real.log (n : ℝ) + 1)
          atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop hlog_top).add tendsto_const_nhds
      rw [zero_add] at hinv
      have hinv' := hinv.inv₀ one_ne_zero
      rw [inv_one] at hinv'
      refine hinv'.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [Real.log_mul ha_pos.ne' hn_pos.ne']
      field_simp [hlogn_pos.ne']
    have h2_scaled :
        Tendsto (fun n : ℕ ↦ (Nat.primeCounting ⌊a * (n : ℝ)⌋₊ : ℝ) / ((n : ℝ) / Real.log n))
          atTop (𝓝 a) := by
      have hprod := (h2.const_mul a).mul hlog_ratio
      rw [mul_one, mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 2 (2 * a⁻¹))] with
        n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn
      have hna : 2 * a⁻¹ ≤ (n : ℝ) := (le_max_right _ _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have han2 : (2 : ℝ) ≤ a * (n : ℝ) := by
        calc (2 : ℝ) = a * (2 * a⁻¹) := by field_simp [ha_pos.ne']
          _ ≤ a * (n : ℝ) := mul_le_mul_of_nonneg_left hna ha_pos.le
      have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hlogan : Real.log (a * (n : ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hn_pos.ne', ha_pos.ne', hlogn, hlogan]
    have hdiff : Tendsto
        (fun n : ℕ ↦ ((Nat.primeCounting n : ℝ) - (Nat.primeCounting ⌊a * (n : ℝ)⌋₊ : ℝ)) /
          ((n : ℝ) / Real.log n))
        atTop (𝓝 ε) := by
      have hsub := h1.sub h2_scaled
      have h1a : 1 - a = ε := by dsimp only [a]; ring
      rw [h1a] at hsub
      exact hsub.congr fun n ↦ (sub_div _ _ _).symm
    have hdiff_pos : ∀ᶠ n : ℕ in atTop,
        0 < ((Nat.primeCounting n : ℝ) - (Nat.primeCounting ⌊a * (n : ℝ)⌋₊ : ℝ)) /
          ((n : ℝ) / Real.log n) :=
      hdiff.eventually (Ioi_mem_nhds hε)
    filter_upwards [hdiff_pos, tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 2 (5 * a⁻¹))]
      with n hpos hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn
    have hna : 5 * a⁻¹ ≤ (n : ℝ) := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hquot_pos : 0 < (n : ℝ) / Real.log n := div_pos hn_pos (Real.log_pos (by linarith))
    have hcnt_lt_real : (Nat.primeCounting ⌊a * (n : ℝ)⌋₊ : ℝ) < (Nat.primeCounting n : ℝ) := by
      have := (div_pos_iff_of_pos_right hquot_pos).mp hpos
      linarith
    have hcnt_lt : Nat.primeCounting ⌊a * (n : ℝ)⌋₊ < Nat.primeCounting n := by
      exact_mod_cast hcnt_lt_real
    have hfloor_le : ⌊a * (n : ℝ)⌋₊ ≤ n := by
      exact_mod_cast (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_left hn_pos.le (by linarith : a ≤ 1))
    have hcard_pos : 0 < ((Finset.Ioc ⌊a * (n : ℝ)⌋₊ n).filter Nat.Prime).card := by
      rw [Nat.card_primes_Ioc_eq_primeCounting_sub hfloor_le]
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨hq_ioc, hq_prime⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_gt, hq_le⟩ := Finset.mem_Ioc.mp hq_ioc
    have hq_gt_real : a * (n : ℝ) < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hq_gt
    have ha5 : (5 : ℝ) ≤ a * (n : ℝ) := by
      calc (5 : ℝ) = a * (5 * a⁻¹) := by field_simp [ha_pos.ne']
        _ ≤ a * (n : ℝ) := mul_le_mul_of_nonneg_left hna ha_pos.le
    have hq5 : 5 ≤ q := by
      exact_mod_cast (ha5.trans_lt hq_gt_real).le
    exact ⟨q, hq_prime, hq5, hq_gt_real, hq_le⟩
  · filter_upwards [eventually_ge_atTop 5] with n hn5
    refine ⟨5, Nat.prime_five, le_rfl, ?_, hn5⟩
    have hnonpos : (1 - ε) * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)
    norm_num
    linarith

/-- The largest prime $\le n$, or $0$ when $n < 2$. -/
def largestPrimeLE (n : ℕ) : ℕ :=
  (Nat.primesLE n).sup id

/-- Definitional equation for `largestPrimeLE`. -/
lemma largestPrimeLE_def (n : ℕ) : largestPrimeLE n = (Nat.primesLE n).sup id := by
  unfold largestPrimeLE; rfl

/-- `largestPrimeLE` at $0$ is $0$. -/
@[simp]
lemma largestPrimeLE_zero : largestPrimeLE 0 = 0 := by
  simp [largestPrimeLE]

/-- `largestPrimeLE` at $1$ is $0$. -/
@[simp]
lemma largestPrimeLE_one : largestPrimeLE 1 = 0 := by
  simp [largestPrimeLE]

/-- For every $n \ge 2$, `largestPrimeLE n` is prime. -/
theorem largestPrimeLE_prime {n : ℕ} (hn : 2 ≤ n) : (largestPrimeLE n).Prime := by
  have hne : (Nat.primesLE n).Nonempty := ⟨2, Nat.mem_primesLE.mpr ⟨hn, Nat.prime_two⟩⟩
  obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup (Nat.primesLE n) hne id
  rw [largestPrimeLE_def, hsup]
  exact Nat.prime_of_mem_primesLE hp

/-- For every $n \in \mathbb{N}$, `largestPrimeLE n ≤ n`. -/
theorem largestPrimeLE_le (n : ℕ) : largestPrimeLE n ≤ n := by
  rw [largestPrimeLE_def]
  exact Finset.sup_le fun p hp ↦ Nat.le_of_mem_primesLE hp

/-- Any prime $q \le n$ satisfies $q \le \text{largestPrimeLE}(n)$. -/
theorem le_largestPrimeLE_of_prime_le {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) :
    q ≤ largestPrimeLE n := by
  rw [largestPrimeLE_def]
  exact Finset.le_sup (f := id) (Nat.mem_primesLE.mpr ⟨hqn, hq⟩)

/-- For every prime $p$, `largestPrimeLE p = p`. -/
@[simp]
lemma largestPrimeLE_eq_self_of_prime {p : ℕ} (hp : p.Prime) : largestPrimeLE p = p :=
  le_antisymm (largestPrimeLE_le p) (le_largestPrimeLE_of_prime_le hp le_rfl)

/-- For every $n \ge 5$, $5 \le \text{largestPrimeLE}(n)$. -/
theorem five_le_largestPrimeLE {n : ℕ} (hn : 5 ≤ n) : 5 ≤ largestPrimeLE n :=
  le_largestPrimeLE_of_prime_le Nat.prime_five hn

/-- **Prime gap asymptotic**:
$n - \text{largestPrimeLE}(n) = o(n)$ as $n \to \infty$. -/
theorem sub_largestPrimeLE_isLittleO :
    (fun n : ℕ ↦ (n : ℝ) - (largestPrimeLE n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [exists_prime_between_of_lt_one hc] with n ⟨q, hq_prime, _, hqn_gt, hqn_le⟩
  have hq_le : q ≤ largestPrimeLE n := le_largestPrimeLE_of_prime_le hq_prime hqn_le
  have h_le_n : largestPrimeLE n ≤ n := largestPrimeLE_le n
  have hq_le_r : (q : ℝ) ≤ (largestPrimeLE n : ℝ) := by exact_mod_cast hq_le
  have h_le_n_r : (largestPrimeLE n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h_le_n
  have hdiff_nn : 0 ≤ (n : ℝ) - (largestPrimeLE n : ℝ) := by linarith
  rw [Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  linarith

/-- **Square-root prime gap asymptotic**:
$\sqrt{n} - \sqrt{\text{largestPrimeLE}(n)} = o(\sqrt{n})$ as $n \to \infty$. -/
theorem sqrt_sub_sqrt_largestPrimeLE_isLittleO :
    (fun n : ℕ ↦ Real.sqrt n - Real.sqrt (largestPrimeLE n)) =o[atTop]
      (fun n : ℕ ↦ Real.sqrt n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hsub := (Asymptotics.isLittleO_iff.mp sub_largestPrimeLE_isLittleO) hc
  filter_upwards [eventually_ge_atTop 1, hsub] with n hn1 hbd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h_le_n : largestPrimeLE n ≤ n := largestPrimeLE_le n
  have h_le_n_r : (largestPrimeLE n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h_le_n
  have hdiff_nn : 0 ≤ (n : ℝ) - (largestPrimeLE n : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq_le : Real.sqrt (largestPrimeLE n) ≤ Real.sqrt n := Real.sqrt_le_sqrt h_le_n_r
  have hsq_diff_nn : 0 ≤ Real.sqrt n - Real.sqrt (largestPrimeLE n) := by linarith
  rw [Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hbd
  rw [Real.norm_of_nonneg hsq_diff_nn, Real.norm_of_nonneg hsq_pos.le]
  have hprod :
      (Real.sqrt n - Real.sqrt (largestPrimeLE n)) * (Real.sqrt n + Real.sqrt (largestPrimeLE n)) =
        (n : ℝ) - (largestPrimeLE n : ℝ) := by
    calc (Real.sqrt n - Real.sqrt (largestPrimeLE n)) *
          (Real.sqrt n + Real.sqrt (largestPrimeLE n))
        = Real.sqrt n ^ 2 - Real.sqrt (largestPrimeLE n) ^ 2 := by ring
      _ = (n : ℝ) - (largestPrimeLE n : ℝ) := by
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hmul_le : (Real.sqrt n - Real.sqrt (largestPrimeLE n)) * Real.sqrt n ≤
      (c * Real.sqrt n) * Real.sqrt n := by
    calc (Real.sqrt n - Real.sqrt (largestPrimeLE n)) * Real.sqrt n
        ≤ (Real.sqrt n - Real.sqrt (largestPrimeLE n)) *
            (Real.sqrt n + Real.sqrt (largestPrimeLE n)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (largestPrimeLE n : ℝ)])
            hsq_diff_nn
      _ = (n : ℝ) - (largestPrimeLE n : ℝ) := hprod
      _ ≤ c * (n : ℝ) := hbd
      _ = (c * Real.sqrt n) * Real.sqrt n := by
          rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
  exact le_of_mul_le_mul_right hmul_le hsq_pos

end Papers.arxiv_2610_14380
