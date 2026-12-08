module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Dumitru, Laurentiu Leustean,
   "Quantitative asymptotic regularity and $T$-asymptotic regularity for the inexact generalized
   Halpern iteration", arXiv:2603.17105v2, https://arxiv.org/abs/2603.17105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantitative Series Moduli, Inverse-Square Bounds, and Divergence Shifts

This module extends `PaperLib.Analysis.QuantitativeRates.Basic` with reusable quantitative
bounds on convergent and divergent real series and convergence rates:

- Monotonicity (`QuantitativeRates.isCauchyModulus_mono`,
  `QuantitativeRates.isRateOfConvergence_mono`, `QuantitativeRates.isSeriesCauchyModulus_mono`,
  `QuantitativeRates.isRateOfDivergence_mono`) and three-term additive series Cauchy moduli
  (`QuantitativeRates.isSeriesCauchyModulus_add_three`).
- Upper bounds on partial sums and infinite series
  (`QuantitativeRates.sum_range_le_of_isSeriesCauchyModulus`,
  `QuantitativeRates.tsum_le_of_isSeriesCauchyModulus`) and individual term convergence rates from a
  series Cauchy modulus (`QuantitativeRates.isRateOfConvergence_zero_of_isSeriesCauchyModulus`).
- Telescoping series Cauchy moduli for bounded monotone and antitone real sequences
  (`QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_antitone`,
  `QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_monotone_le_one`).
- Explicit series Cauchy moduli, infinite-sum upper bounds ($2\lceil t\rceil$), and convergence
  rates for the rational schedules $t / (n + L)$ and $t / (n + L)^2$ with $t \ge 0$ and $L \ge 1$.
- Shifted-and-scaled divergence rate for $\sum (c \cdot a_{n+1})$
  (`QuantitativeRates.isRateOfDivergence_const_mul_shift_one`), strict-bound divergence lower bound
  $n \le \theta(n)$ (`QuantitativeRates.le_isRateOfDivergence_of_lt_one`), and boundary
  counterexample at $a_0 = 1$ (`QuantitativeRates.exists_isRateOfDivergence_lt_self_at_one`).
- Qualitative-to-quantitative bridges (`QuantitativeRates.exists_isSeriesCauchyModulus_of_summable`,
  `QuantitativeRates.exists_isRateOfDivergence_of_not_summable`,
  `QuantitativeRates.exists_isRateOfConvergence_of_tendsto`) and concrete witnesses.

## Main declarations

- `QuantitativeRates.isCauchyModulus_mono`, `QuantitativeRates.isRateOfConvergence_mono`,
  `QuantitativeRates.isSeriesCauchyModulus_mono`, `QuantitativeRates.isRateOfDivergence_mono`
- `QuantitativeRates.isSeriesCauchyModulus_zero`,
  `QuantitativeRates.isSeriesCauchyModulus_add_three`
- `QuantitativeRates.sum_range_le_of_isSeriesCauchyModulus`,
  `QuantitativeRates.tsum_le_of_isSeriesCauchyModulus`,
  `QuantitativeRates.isRateOfConvergence_zero_of_isSeriesCauchyModulus`
- `QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_antitone`,
  `QuantitativeRates.isSeriesCauchyModulus_abs_sub_of_monotone_le_one`
- `QuantitativeRates.isSeriesCauchyModulus_div_add_sq_sub`,
  `QuantitativeRates.isSeriesCauchyModulus_div_add_sq`, `QuantitativeRates.summable_div_add_sq`,
  `QuantitativeRates.tsum_div_add_sq_le`, `QuantitativeRates.isRateOfConvergence_div_add_sub`,
  `QuantitativeRates.isRateOfConvergence_div_add`,
  `QuantitativeRates.isRateOfConvergence_div_add_sq_sub`,
  `QuantitativeRates.isRateOfConvergence_div_add_sq`
- `QuantitativeRates.isRateOfDivergence_const_mul_shift_one`,
  `QuantitativeRates.le_isRateOfDivergence_of_lt_one`,
  `QuantitativeRates.exists_isRateOfDivergence_lt_self_at_one`
- `QuantitativeRates.exists_isSeriesCauchyModulus_of_summable`,
  `QuantitativeRates.exists_isRateOfDivergence_of_not_summable`,
  `QuantitativeRates.exists_isRateOfConvergence_of_tendsto`
- `QuantitativeRates.tsum_inv_succ_sq_le_two_witness`,
  `QuantitativeRates.not_isSeriesCauchyModulus_harmonic`
-/

public section

namespace QuantitativeRates

open Filter Finset Set Topology

section MonotonicityAndZero

/-- Monotonicity of Cauchy moduli under pointwise upper bounds. -/
theorem isCauchyModulus_mono {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {φ ψ : ℕ → ℕ}
    (hφ : IsCauchyModulus x φ) (hφψ : ∀ k, φ k ≤ ψ k) : IsCauchyModulus x ψ :=
  fun k n p hn ↦ hφ k n p ((hφψ k).trans hn)

/-- Monotonicity of convergence rates under pointwise upper bounds. -/
theorem isRateOfConvergence_mono {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {l : X}
    {φ ψ : ℕ → ℕ} (hφ : IsRateOfConvergence x l φ) (hφψ : ∀ k, φ k ≤ ψ k) :
    IsRateOfConvergence x l ψ :=
  fun k n hn ↦ hφ k n ((hφψ k).trans hn)

/-- Monotonicity of series Cauchy moduli under pointwise upper bounds. -/
theorem isSeriesCauchyModulus_mono {a : ℕ → ℝ} {φ ψ : ℕ → ℕ}
    (hφ : IsSeriesCauchyModulus a φ) (hφψ : ∀ k, φ k ≤ ψ k) : IsSeriesCauchyModulus a ψ :=
  isCauchyModulus_mono hφ hφψ

/-- Monotonicity of series divergence rates under pointwise upper bounds when terms are
nonnegative. -/
theorem isRateOfDivergence_mono {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {θ γ : ℕ → ℕ}
    (hθ : IsRateOfDivergence a θ) (hθγ : ∀ n, θ n ≤ γ n) : IsRateOfDivergence a γ :=
  fun n ↦ (hθ n).trans <| Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (hθγ n) 1)) fun i _ _ ↦ ha i

/-- The identically zero series admits the identically zero series Cauchy modulus. -/
theorem isSeriesCauchyModulus_zero : IsSeriesCauchyModulus (fun _ : ℕ ↦ 0) (fun _ ↦ 0) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p _
  simp only [Finset.sum_const_zero, sub_self, abs_zero]
  positivity

/-- A three-term sum $a_n + b_n + c_n$ admits the series Cauchy modulus
$k \mapsto \max(\varphi_1(3k + 2), \max(\varphi_2(3k + 2), \varphi_3(3k + 2)))$. -/
theorem isSeriesCauchyModulus_add_three {a b c : ℕ → ℝ} {φ₁ φ₂ φ₃ : ℕ → ℕ}
    (h₁ : IsSeriesCauchyModulus a φ₁) (h₂ : IsSeriesCauchyModulus b φ₂)
    (h₃ : IsSeriesCauchyModulus c φ₃) :
    IsSeriesCauchyModulus (fun n ↦ a n + b n + c n)
      (fun k ↦ max (φ₁ (3 * k + 2)) (max (φ₂ (3 * k + 2)) (φ₃ (3 * k + 2)))) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p hn
  have hn₁ : φ₁ (3 * k + 2) ≤ n := (le_max_left _ _).trans hn
  have hn₂ : φ₂ (3 * k + 2) ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₃ : φ₃ (3 * k + 2) ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  rw [isSeriesCauchyModulus_iff] at h₁ h₂ h₃
  have h1 := h₁ (3 * k + 2) n p hn₁
  have h2 := h₂ (3 * k + 2) n p hn₂
  have h3 := h₃ (3 * k + 2) n p hn₃
  have hsplit :
      (∑ i ∈ Finset.range (n + p + 1), (a i + b i + c i) -
          ∑ i ∈ Finset.range (n + 1), (a i + b i + c i)) =
        (∑ i ∈ Finset.range (n + p + 1), a i - ∑ i ∈ Finset.range (n + 1), a i) +
        (∑ i ∈ Finset.range (n + p + 1), b i - ∑ i ∈ Finset.range (n + 1), b i) +
        (∑ i ∈ Finset.range (n + p + 1), c i - ∑ i ∈ Finset.range (n + 1), c i) := by
    simp only [Finset.sum_add_distrib]
    ring
  rw [hsplit]
  have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z ↦ by
    linarith [abs_add_le (x + y) z, abs_add_le x y]
  have hcast : ((3 * k + 2 : ℕ) : ℝ) + 1 = 3 * ((k : ℝ) + 1) := by push_cast; ring
  have hsum_frac : 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) +
      1 / (3 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [hcast] at h1 h2 h3
  exact (htri _ _ _).trans (by linarith)

end MonotonicityAndZero

section UpperBoundsAndTermRates

/-- If $(a_n) \subseteq [0, \infty)$ has series Cauchy modulus $\varphi$ and
$M \ge \sum_{i=0}^{\varphi(0)} a_i + 1$, then every partial sum $\sum_{i=0}^{N-1} a_i$ is at most
$M$. -/
theorem sum_range_le_of_isSeriesCauchyModulus {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {φ : ℕ → ℕ}
    (hφ : IsSeriesCauchyModulus a φ) {M : ℝ}
    (hM : ∑ i ∈ Finset.range (φ 0 + 1), a i + 1 ≤ M) (N : ℕ) :
    ∑ i ∈ Finset.range N, a i ≤ M := by
  rcases le_or_gt N (φ 0 + 1) with hle | hgt
  · have hsub : ∑ i ∈ Finset.range N, a i ≤ ∑ i ∈ Finset.range (φ 0 + 1), a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun i _ _ ↦ ha i
    linarith
  · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (by omega : φ 0 + 1 ≤ N)
    have hN_eq : N = φ 0 + p + 1 := by omega
    rw [hN_eq]
    have hsplit : ∑ i ∈ Finset.range (φ 0 + p + 1), a i =
        ∑ i ∈ Finset.range (φ 0 + 1), a i + ∑ i ∈ Finset.Icc (φ 0 + 1) (φ 0 + p), a i := by
      have hs := (Finset.sum_range_add_sum_Ico a (by omega : φ 0 + 1 ≤ φ 0 + p + 1)).symm
      have hico : Finset.Ico (φ 0 + 1) (φ 0 + p + 1) = Finset.Icc (φ 0 + 1) (φ 0 + p) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rwa [hico] at hs
    have htail := sum_Icc_le_of_isSeriesCauchyModulus ha hφ (k := 0) (n := φ 0) le_rfl p
    norm_num at htail
    linarith

/-- If $(a_n) \subseteq [0, \infty)$ has series Cauchy modulus $\varphi$ and
$M \ge \sum_{i=0}^{\varphi(0)} a_i + 1$, then $\sum_{n=0}^{\infty} a_n \le M$. -/
theorem tsum_le_of_isSeriesCauchyModulus {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {φ : ℕ → ℕ}
    (hφ : IsSeriesCauchyModulus a φ) {M : ℝ}
    (hM : ∑ i ∈ Finset.range (φ 0 + 1), a i + 1 ≤ M) :
    ∑' n : ℕ, a n ≤ M :=
  (summable_of_isSeriesCauchyModulus ha hφ).tsum_le_of_sum_range_le
    (sum_range_le_of_isSeriesCauchyModulus ha hφ hM)

/-- If $(a_n) \subseteq [0, \infty)$ has series Cauchy modulus $\varphi$, then
$\lim_{n \to \infty} a_n = 0$ with rate $\psi(k) = \varphi(k) + 1$. -/
theorem isRateOfConvergence_zero_of_isSeriesCauchyModulus {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {φ : ℕ → ℕ} (hφ : IsSeriesCauchyModulus a φ) :
    IsRateOfConvergence a 0 (fun k ↦ φ k + 1) := by
  intro k n hn
  dsimp only at hn
  have htail := sum_Icc_le_of_isSeriesCauchyModulus ha hφ (k := k) (n := n - 1) (by omega) 1
  have hsingle : Finset.Icc (n - 1 + 1) (n - 1 + 1) = {n} := by
    have : n - 1 + 1 = n := by omega
    rw [this, Finset.Icc_self]
  rw [hsingle, Finset.sum_singleton] at htail
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)]
  exact htail

end UpperBoundsAndTermRates

section TelescopingModuli

/-- If $(a_n)_{n \ge 0}$ is antitone with $a_n \ge 0$ and $(a_{n+1})$ converges to $0$ with rate
$\varphi$ (equivalently $a_{n+1} \le (k+1)^{-1}$ for $n \ge \varphi(k)$), then
$\sum_{n=0}^{\infty} |a_n - a_{n+1}|$ admits Cauchy modulus $\varphi$. -/
theorem isSeriesCauchyModulus_abs_sub_of_antitone {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nonneg : ∀ n, 0 ≤ a n) {φ : ℕ → ℕ}
    (hφ : ∀ k n : ℕ, φ k ≤ n → a (n + 1) ≤ 1 / ((k : ℝ) + 1)) :
    IsSeriesCauchyModulus (fun n ↦ |a n - a (n + 1)|) φ := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p hn
  have hsub : ∑ i ∈ Finset.range (n + p + 1), |a i - a (i + 1)| -
      ∑ i ∈ Finset.range (n + 1), |a i - a (i + 1)| =
      ∑ i ∈ Finset.Ico (n + 1) (n + p + 1), |a i - a (i + 1)| := by
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ |a i - a (i + 1)|) (by omega : n + 1 ≤ n + p + 1)]
    ring
  rw [hsub, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Finset.sum_Ico_eq_sum_range, show n + p + 1 - (n + 1) = p by omega]
  have hterm : ∀ i : ℕ, |a (n + 1 + i) - a (n + 1 + i + 1)| =
      a (n + 1 + i) - a (n + 1 + (i + 1)) := fun i ↦
    abs_of_nonneg (sub_nonneg.mpr (ha_anti (by omega)))
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun i ↦ a (n + 1 + i)) p, Nat.add_zero]
  have hle : a (n + 1) - a (n + 1 + p) ≤ a (n + 1) := by linarith [ha_nonneg (n + 1 + p)]
  exact hle.trans (hφ k n hn)

/-- If $(b_n)_{n \ge 0}$ is monotone with $b_n \le 1$ and $1 - b_{n+1} \le (k+1)^{-1}$ for
$n \ge \varphi(k)$, then $\sum_{n=0}^{\infty} |b_n - b_{n+1}|$ admits Cauchy modulus $\varphi$. -/
theorem isSeriesCauchyModulus_abs_sub_of_monotone_le_one {b : ℕ → ℝ} (hb_mono : Monotone b)
    (hb_le : ∀ n, b n ≤ 1) {φ : ℕ → ℕ}
    (hφ : ∀ k n : ℕ, φ k ≤ n → 1 - b (n + 1) ≤ 1 / ((k : ℝ) + 1)) :
    IsSeriesCauchyModulus (fun n ↦ |b n - b (n + 1)|) φ := by
  have ha_anti : Antitone (fun n ↦ 1 - b n) := fun i j hij ↦ sub_le_sub_left (hb_mono hij) 1
  have ha_nonneg : ∀ n, 0 ≤ 1 - b n := fun n ↦ sub_nonneg.mpr (hb_le n)
  have heq : (fun n ↦ |b n - b (n + 1)|) = fun n ↦ |(1 - b n) - (1 - b (n + 1))| := by
    ext n
    rw [show (1 - b n) - (1 - b (n + 1)) = -(b n - b (n + 1)) by ring, abs_neg]
  rw [heq]
  exact isSeriesCauchyModulus_abs_sub_of_antitone ha_anti ha_nonneg hφ

end TelescopingModuli

section RationalScheduleModuli

private lemma sum_Icc_inv_add_sq_le {L n p : ℕ} (hL : 1 ≤ L) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p), (1 : ℝ) / (((i : ℝ) + (L : ℝ)) ^ 2) ≤
      1 / ((n : ℝ) + (L : ℝ)) := by
  have hset : Finset.Icc (n + 1) (n + p) = Finset.Ico (n + 1) (n + 1 + p) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range, show n + 1 + p - (n + 1) = p by omega]
  have hterm : ∀ i : ℕ,
      (1 : ℝ) / ((((n + 1 + i : ℕ) : ℝ) + (L : ℝ)) ^ 2) ≤
        1 / ((n : ℝ) + (L : ℝ) + (i : ℝ)) - 1 / ((n : ℝ) + (L : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
    intro i
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h1 : (0 : ℝ) < (n : ℝ) + (L : ℝ) + (i : ℝ) := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + (L : ℝ) + ((i + 1 : ℕ) : ℝ) := by positivity
    have hdiff :
        1 / ((n : ℝ) + (L : ℝ) + (i : ℝ)) - 1 / ((n : ℝ) + (L : ℝ) + ((i + 1 : ℕ) : ℝ)) =
          1 / (((n : ℝ) + (L : ℝ) + (i : ℝ)) * ((n : ℝ) + (L : ℝ) + ((i + 1 : ℕ) : ℝ))) := by
      push_cast; field_simp; ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have heq : ((n + 1 + i : ℕ) : ℝ) + (L : ℝ) = (n : ℝ) + (L : ℝ) + ((i + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq, sq]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) h2.le
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_range_sub' (fun i ↦ 1 / ((n : ℝ) + (L : ℝ) + (i : ℝ))) p]
  simp only [Nat.cast_zero, add_zero]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have htail : 0 ≤ 1 / ((n : ℝ) + (L : ℝ) + (p : ℝ)) := by positivity
  linarith

/-- Explicit series Cauchy modulus $\varphi^*(k) = \lceil t(k + 1) \rceil \mathbin{\dot{-}} L$ for
$\sum_{n=0}^{\infty} \frac{t}{(n + L)^2}$ when $t \ge 0$ and $L \ge 1$. -/
theorem isSeriesCauchyModulus_div_add_sq_sub {t : ℝ} {L : ℕ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    IsSeriesCauchyModulus (fun n : ℕ ↦ t / (((n : ℝ) + (L : ℝ)) ^ 2))
      (fun k ↦ Nat.ceil (t * ((k : ℝ) + 1)) - L) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p hn
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsub : ∑ i ∈ Finset.range (n + p + 1), t / (((i : ℝ) + (L : ℝ)) ^ 2) -
      ∑ i ∈ Finset.range (n + 1), t / (((i : ℝ) + (L : ℝ)) ^ 2) =
      ∑ i ∈ Finset.Icc (n + 1) (n + p), t / (((i : ℝ) + (L : ℝ)) ^ 2) := by
    have hs := (Finset.sum_range_add_sum_Ico (fun i : ℕ ↦ t / (((i : ℝ) + (L : ℝ)) ^ 2))
      (by omega : n + 1 ≤ n + p + 1)).symm
    have hico : Finset.Ico (n + 1) (n + p + 1) = Finset.Icc (n + 1) (n + p) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hico] at hs
    linarith
  rw [hsub, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hdiv : ∑ i ∈ Finset.Icc (n + 1) (n + p), t / (((i : ℝ) + (L : ℝ)) ^ 2) =
      t * ∑ i ∈ Finset.Icc (n + 1) (n + p), (1 : ℝ) / (((i : ℝ) + (L : ℝ)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdiv]
  have htel := mul_le_mul_of_nonneg_left (sum_Icc_inv_add_sq_le (L := L) (n := n) (p := p) hL) ht
  refine htel.trans ?_
  have hceil_le : t * ((k : ℝ) + 1) ≤ (n : ℝ) + (L : ℝ) := by
    have hnat : Nat.ceil (t * ((k : ℝ) + 1)) ≤ n + L := by omega
    have hcast : (Nat.ceil (t * ((k : ℝ) + 1)) : ℝ) ≤ (n : ℝ) + (L : ℝ) := by
      exact_mod_cast hnat
    exact (Nat.le_ceil _).trans hcast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Explicit series Cauchy modulus $\varphi(k) = \lceil t(k + 1) \rceil$ for
$\sum_{n=0}^{\infty} \frac{t}{(n + L)^2}$ when $t \ge 0$ and $L \ge 1$. -/
theorem isSeriesCauchyModulus_div_add_sq {t : ℝ} {L : ℕ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    IsSeriesCauchyModulus (fun n : ℕ ↦ t / (((n : ℝ) + (L : ℝ)) ^ 2))
      (fun k ↦ Nat.ceil (t * ((k : ℝ) + 1))) :=
  isSeriesCauchyModulus_mono (isSeriesCauchyModulus_div_add_sq_sub ht hL) fun _ ↦ Nat.sub_le _ _

/-- Summability of $\sum_{n=0}^{\infty} \frac{t}{(n + L)^2}$ for $t \ge 0$ and $L \ge 1$. -/
theorem summable_div_add_sq {t : ℝ} {L : ℕ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    Summable (fun n : ℕ ↦ t / (((n : ℝ) + (L : ℝ)) ^ 2)) :=
  summable_of_isSeriesCauchyModulus (fun _ ↦ by positivity) (isSeriesCauchyModulus_div_add_sq ht hL)

/-- Infinite series upper bound $\sum_{n=0}^{\infty} \frac{t}{(n + L)^2} \le 2 \lceil t \rceil$ for
$t \ge 0$ and $L \ge 1$. -/
theorem tsum_div_add_sq_le {t : ℝ} {L : ℕ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    ∑' n : ℕ, t / (((n : ℝ) + (L : ℝ)) ^ 2) ≤ 2 * (Nat.ceil t : ℝ) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  refine (summable_div_add_sq ht hL).tsum_le_of_sum_range_le fun N ↦ ?_
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [Finset.sum_range_succ']
    have hsplit : ∑ i ∈ Finset.range m, t / ((((i + 1 : ℕ) : ℝ) + (L : ℝ)) ^ 2) =
        t * ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (((i : ℝ) + (L : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      have hIcc : Finset.Icc 1 m = Finset.Ico 1 (1 + m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((i + 1 : ℕ) : ℝ) = ((1 + i : ℕ) : ℝ) := by rw [Nat.add_comm]
      rw [hi]
      ring
    have htel := sum_Icc_inv_add_sq_le (L := L) (n := 0) (p := m) hL
    simp only [Nat.cast_zero, zero_add] at htel
    have h1L : (1 : ℝ) / (L : ℝ) ≤ 1 := div_le_one_of_le₀ hL1 (by positivity)
    have h0L : t / (((0 : ℝ) + (L : ℝ)) ^ 2) ≤ t := by
      rw [zero_add]
      exact div_le_self ht (one_le_pow₀ hL1)
    have ht_ceil : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    have htail_le : t * ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (((i : ℝ) + (L : ℝ)) ^ 2) ≤ t := by
      have h1 := mul_le_mul_of_nonneg_left (htel.trans h1L) ht
      linarith
    rw [hsplit]
    linarith

/-- Explicit convergence rate $\varphi^*(k) = \lceil t(k + 1) \rceil \mathbin{\dot{-}} L$ for
$\left(\frac{t}{n + L}\right)_{n \in \mathbb{N}}$ to $0$ when $t \ge 0$ and $L \ge 1$. -/
theorem isRateOfConvergence_div_add_sub {t : ℝ} {L : ℕ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    IsRateOfConvergence (fun n : ℕ ↦ t / ((n : ℝ) + (L : ℝ))) 0
      (fun k ↦ Nat.ceil (t * ((k : ℝ) + 1)) - L) := by
  intro k n hn
  dsimp only at hn
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hceil : t * ((k : ℝ) + 1) ≤ (n : ℝ) + (L : ℝ) := by
    have hnat : Nat.ceil (t * ((k : ℝ) + 1)) ≤ n + L := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Explicit convergence rate $\varphi(k) = \lceil t(k + 1) \rceil$ for
$\left(\frac{t}{n + L}\right)_{n \in \mathbb{N}}$ to $0$ when $t \ge 0$ and $L \ge 1$. -/
theorem isRateOfConvergence_div_add {t : ℝ} {L : ℕ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    IsRateOfConvergence (fun n : ℕ ↦ t / ((n : ℝ) + (L : ℝ))) 0
      (fun k ↦ Nat.ceil (t * ((k : ℝ) + 1))) :=
  isRateOfConvergence_mono (isRateOfConvergence_div_add_sub ht hL) fun _ ↦ Nat.sub_le _ _

/-- Explicit convergence rate $\psi^*(k) = \lceil \sqrt{t(k + 1)} \rceil \mathbin{\dot{-}} L$ for
$\left(\frac{t}{(n + L)^2}\right)_{n \in \mathbb{N}}$ to $0$ when $t \ge 0$ and $L \ge 1$. -/
theorem isRateOfConvergence_div_add_sq_sub {t : ℝ} {L : ℕ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    IsRateOfConvergence (fun n : ℕ ↦ t / (((n : ℝ) + (L : ℝ)) ^ 2)) 0
      (fun k ↦ Nat.ceil (Real.sqrt (t * ((k : ℝ) + 1))) - L) := by
  intro k n hn
  dsimp only at hn
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hsqrt_le : Real.sqrt (t * ((k : ℝ) + 1)) ≤ (n : ℝ) + (L : ℝ) := by
    have hnat : Nat.ceil (Real.sqrt (t * ((k : ℝ) + 1))) ≤ n + L := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hsq : t * ((k : ℝ) + 1) ≤ ((n : ℝ) + (L : ℝ)) ^ 2 := by
    have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt (by positivity)] at hsq'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Explicit convergence rate $\psi(k) = \lceil \sqrt{t(k + 1)} \rceil$ for
$\left(\frac{t}{(n + L)^2}\right)_{n \in \mathbb{N}}$ to $0$ when $t \ge 0$ and $L \ge 1$. -/
theorem isRateOfConvergence_div_add_sq {t : ℝ} {L : ℕ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    IsRateOfConvergence (fun n : ℕ ↦ t / (((n : ℝ) + (L : ℝ)) ^ 2)) 0
      (fun k ↦ Nat.ceil (Real.sqrt (t * ((k : ℝ) + 1)))) :=
  isRateOfConvergence_mono (isRateOfConvergence_div_add_sq_sub ht hL) fun _ ↦ Nat.sub_le _ _

end RationalScheduleModuli

section DivergenceShifts

/-- If $(a_n) \subseteq [0, 1]$, $c > 0$, and $\theta$ is a rate of divergence of $\sum a_n$, then
$n \mapsto \theta^+(\lceil n / c \rceil + 1) - 1$ is a rate of divergence of $\sum c a_{n+1}$. -/
theorem isRateOfDivergence_const_mul_shift_one {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : IsRateOfDivergence a θ) {c : ℝ} (hc : 0 < c) :
    IsRateOfDivergence (fun n ↦ c * a (n + 1))
      (fun n ↦ maxPrefix θ (Nat.ceil ((n : ℝ) / c) + 1) - 1) := by
  simpa only [Nat.add_comm 1] using (hθ.shift_of_mem_Icc ha 1).const_mul hc

/-- Under the strict upper bound $a_i < 1$ for all $i \in \mathbb{N}$, every rate of divergence
$\theta$ of $\sum a_n$ satisfies $n \le \theta(n)$ for all $n \in \mathbb{N}$. -/
theorem le_isRateOfDivergence_of_lt_one {a : ℕ → ℝ} (ha₁ : ∀ i, a i < 1)
    {θ : ℕ → ℕ} (hθ : IsRateOfDivergence a θ) (n : ℕ) : n ≤ θ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Nat.zero_le _
  · by_contra! hlt
    have hsum_lt : ∑ i ∈ Finset.range (θ n + 1), a i < ((θ n + 1 : ℕ) : ℝ) := by
      have hnonempty : (Finset.range (θ n + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      calc ∑ i ∈ Finset.range (θ n + 1), a i
          < ∑ _i ∈ Finset.range (θ n + 1), (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hnonempty
            fun i _ ↦ ha₁ i
        _ = ((θ n + 1 : ℕ) : ℝ) := by simp
    have hle : ((θ n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith [hθ n]

/-- Sharpness counterexample showing that for $(a_n) \subseteq [0, 1]$ with $a_0 = 1$, a divergence
rate $\theta$ can satisfy $\theta(1) = 0 < 1$ (refuting $n \le \theta(n)$ without $a_i < 1$). -/
theorem exists_isRateOfDivergence_lt_self_at_one :
    ∃ (a : ℕ → ℝ) (θ : ℕ → ℕ),
      (∀ n, a n ∈ Set.Icc (0 : ℝ) 1) ∧ a 0 = 1 ∧
        (∀ n, a (n + 1) = 1 / ((n : ℝ) + 2)) ∧
        IsRateOfDivergence a θ ∧ θ 1 = 0 ∧ ¬ ∀ n : ℕ, n ≤ θ n := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let θ : ℕ → ℕ := fun n ↦ if n ≤ 1 then 0 else Nat.ceil (Real.exp (n : ℝ)) - 1
  have ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by dsimp [a]; positivity,
      by dsimp [a]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hlog_inv : ∀ m : ℕ, Real.log ((m : ℝ) + 2) ≤ ∑ i ∈ Finset.range (m + 1), a i := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton, a]
      have hlog2 : Real.log (2 : ℝ) ≤ 2 - 1 := Real.log_le_sub_one_of_pos zero_lt_two
      norm_num at hlog2 ⊢
      exact hlog2
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv : ((m : ℝ) + 3) / ((m : ℝ) + 2) = 1 + 1 / ((m : ℝ) + 2) := by field_simp; ring
      have hstep : Real.log ((m : ℝ) + 3) - Real.log ((m : ℝ) + 2) ≤
          1 / ((m : ℝ) + 2) := by
        rw [← Real.log_div (by positivity) hpos.ne', hdiv]
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((m : ℝ) + 2))]
      have ha_m1 : a (m + 1) = 1 / ((m : ℝ) + 2) := by
        dsimp [a]; push_cast; ring
      have hcast : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      rw [hcast, ha_m1]
      linarith
  have hθ : IsRateOfDivergence a θ := by
    intro n
    rcases le_or_gt n 1 with hn1 | hn2
    · have hif : θ n = 0 := by simp [θ, hn1]
      rw [hif, zero_add, Finset.range_one, Finset.sum_singleton]
      have ha0 : a 0 = 1 := by simp [a]
      have hn_r : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
      linarith
    · have hif : θ n = Nat.ceil (Real.exp (n : ℝ)) - 1 := by
        simp [θ, show ¬ (n ≤ 1) by omega]
      rw [hif]
      have hexp1 : 1 ≤ Nat.ceil (Real.exp (n : ℝ)) :=
        Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
      have hsub1 : (Nat.ceil (Real.exp (n : ℝ)) - 1) + 1 = Nat.ceil (Real.exp (n : ℝ)) :=
        Nat.sub_add_cancel hexp1
      have hlog : (n : ℝ) ≤ Real.log ((Nat.ceil (Real.exp (n : ℝ)) - 1 : ℕ) + 2) := by
        have hlt : Real.exp (n : ℝ) ≤ ((Nat.ceil (Real.exp (n : ℝ)) - 1 : ℕ) + 2 : ℝ) := by
          have h1 : (Nat.ceil (Real.exp (n : ℝ)) : ℝ) =
              ((Nat.ceil (Real.exp (n : ℝ)) - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast hsub1.symm
          linarith [Nat.le_ceil (Real.exp (n : ℝ))]
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlt
      exact hlog.trans (hlog_inv (Nat.ceil (Real.exp (n : ℝ)) - 1))
  refine ⟨a, θ, ha, by simp [a], fun n ↦ by dsimp [a]; push_cast; ring, hθ,
    by simp [θ], fun h ↦ by have := h 1; simp [θ] at this⟩

end DivergenceShifts

section QualitativeBridges

/-- Any summable real sequence admits a series Cauchy modulus. -/
theorem exists_isSeriesCauchyModulus_of_summable {a : ℕ → ℝ} (hsum : Summable a) :
    ∃ φ : ℕ → ℕ, IsSeriesCauchyModulus a φ := by
  classical
  have hcauchy := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n p : ℕ, N ≤ n →
      |∑ i ∈ Finset.range (n + p + 1), a i - ∑ i ∈ Finset.range (n + 1), a i| ≤
        1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨N, hN⟩ := hcauchy (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨N, fun n p hn ↦ ?_⟩
    have hdist := hN (n + p + 1) (by omega) (n + 1) (by omega)
    rw [Real.dist_eq] at hdist
    exact hdist.le
  exact ⟨fun k ↦ (hex k).choose, isSeriesCauchyModulus_iff.mpr fun k n p hn ↦
    (hex k).choose_spec n p hn⟩

/-- Any nonnegative real sequence whose series is not summable admits a rate of divergence. -/
theorem exists_isRateOfDivergence_of_not_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hns : ¬ Summable a) :
    ∃ θ : ℕ → ℕ, IsRateOfDivergence a θ := by
  classical
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).mp hns
  have hex : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), a i := by
    intro n
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (n : ℝ))
    refine ⟨max N 1 - 1, ?_⟩
    have hmax : max N 1 - 1 + 1 = max N 1 := by omega
    rw [hmax]
    exact hN (max N 1) (le_max_left N 1)
  exact ⟨fun n ↦ (hex n).choose, fun n ↦ (hex n).choose_spec⟩

/-- Any sequence in a pseudometric space converging to $l$ admits a rate of convergence to $l$. -/
theorem exists_isRateOfConvergence_of_tendsto {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    {l : X} (htend : Filter.Tendsto x Filter.atTop (𝓝 l)) :
    ∃ φ : ℕ → ℕ, IsRateOfConvergence x l φ := by
  classical
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → dist (x n) l ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨N, fun n hn ↦ (hN n hn).le⟩
  exact ⟨fun k ↦ (hex k).choose, fun k n hn ↦ (hex k).choose_spec n hn⟩

end QualitativeBridges

section Witnesses

/-- Positive witness for `QuantitativeRates.tsum_div_add_sq_le` and
`QuantitativeRates.isRateOfConvergence_div_add_sq_sub`: the Basel-type shifted series
$\sum_{n=0}^{\infty} \frac{1}{(n + 1)^2}$ is summable, has total sum at most $2$, and its terms
converge to $0$ with rate `id`. -/
theorem tsum_inv_succ_sq_le_two_witness :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) ∧
      (∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) ≤ 2 ∧
      IsRateOfConvergence (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) 0 id := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) := by
    simpa only [Nat.cast_one] using summable_div_add_sq (t := 1) (L := 1) zero_le_one le_rfl
  have hle : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2) ≤ 2 := by
    simpa only [Nat.cast_one, Nat.ceil_one, mul_one] using
      tsum_div_add_sq_le (t := 1) (L := 1) zero_le_one le_rfl
  have hrate : IsRateOfConvergence (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) 0 id := by
    have hr := isRateOfConvergence_div_add_sq_sub (t := 1) (L := 1) zero_le_one le_rfl
    have hr' : IsRateOfConvergence (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) 0
        (fun k ↦ Nat.ceil (Real.sqrt (1 * ((k : ℝ) + 1))) - 1) := by
      simpa only [Nat.cast_one] using hr
    refine isRateOfConvergence_mono hr' fun k ↦ ?_
    have hsq : Real.sqrt (1 * ((k : ℝ) + 1)) ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [one_mul, Real.sqrt_le_left (by positivity)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hceil : Nat.ceil (Real.sqrt (1 * ((k : ℝ) + 1))) ≤ k + 1 := Nat.ceil_le.mpr hsq
    dsimp only [id_eq]
    omega
  exact ⟨hsum, hle, hrate⟩

/-- Negative sharpness witness: the harmonic series $\sum_{n=0}^{\infty} \frac{1}{n + 1}$ admits
no series Cauchy modulus. -/
theorem not_isSeriesCauchyModulus_harmonic :
    ¬ ∃ φ : ℕ → ℕ, IsSeriesCauchyModulus (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) φ := by
  rintro ⟨φ, hφ⟩
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) :=
    summable_of_isSeriesCauchyModulus (fun _ ↦ by positivity) hφ
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    ext n; simp [one_div]
  rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1] at hsum
  exact Real.not_summable_natCast_inv hsum

end Witnesses

end QuantitativeRates
