module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Removal of Prime Powers and Smoothing (§7 and Theorem 1.2)

This module formalizes Section 7 (`\label{sec:unsmoothing}`) and `Theorem \ref{thm:smoothed}`
(`(1.4)`--`(1.7)`) of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs of fixed even
difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`):

1. **Proper prime-power removal (`abs_smoothed_vonMangoldt_sub_primePair_le`)**: bounds the
   contribution of proper prime powers `p^k` (`k ≥ 2`) to the smoothed correlation sum by
   `O_{h, W}(x^{-1/2} (log x)^3)`, deducing `Theorem \ref{thm:smoothed}` (`(1.4)`--`(1.7)`)
   from localized correlation estimates (`Proposition \ref{prop:localized}` and
   `Proposition \ref{prop:localized-RH}`).
2. **Integral unsmoothing (`Lemma \ref{lem:unsmooth}`)**: unconditionally deduces
   `∑_{n ≤ y} c_n = S y + o(y)` for nonnegative sequences `(c_n)_{n ≥ 2}` from the smoothed
   asymptotic `∑_{n ≥ 2} (c_n / n) W(n / x)^2 = S ∫_0^∞ W(u)^2 du / u + o_{h, W}(1)` for all
   real `W ∈ C_c^∞((1, κ_h))`.

## Main declarations

- `Papers.«arxiv-2610.32672».smoothedVonMangoldtSum`,
  `Papers.«arxiv-2610.32672».smoothedPrimePairSum`: smoothed correlation sums `(1.4)` and `(1.7)`.
- `Papers.«arxiv-2610.32672».abs_smoothed_vonMangoldt_sub_primePair_le`: proper prime-power
  bound `O_{h, W}(x^{-1/2} (log x)^3)`.
- `Papers.arxiv_2610_32672.smoothed_primePair_asymptotic_of_localized`:
  `Theorem \ref{thm:smoothed}` (`(1.7)`).
- `Papers.«arxiv-2610.32672».tendsto_sum_div_self_of_smoothed_asymptotic`:
  `Lemma \ref{lem:unsmooth}` (`(7.2)`).

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 7
  (`\label{sec:unsmoothing}`, `Lemma \ref{lem:unsmooth}`) and Section 1 (`\label{sec:main}`,
  `Theorem \ref{thm:smoothed}`).

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

namespace Papers.arxiv_2610_32672


/-! ### Smoothed Correlation Sums and Proper Prime-Power Removal -/

/-- The smoothed von Mangoldt correlation sum `∑_{n ≥ 1} (Λ(n) Λ(n + h) / n) W(n / x)^2`. -/
noncomputable def smoothedVonMangoldtSum (h : ℕ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor (kappa h * x)),
    (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2

/-- Definitional unfolding of `smoothedVonMangoldtSum`. -/
theorem smoothedVonMangoldtSum_def (h : ℕ) (W : ℝ → ℝ) (x : ℝ) :
    smoothedVonMangoldtSum h W x =
      ∑ n ∈ Finset.Icc 1 (Nat.floor (kappa h * x)),
        (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 := rfl

/-- The smoothed prime-pair sum `∑_{p, p + h prime} (log p log(p + h) / p) W(p / x)^2`
in `(1.7)`. -/
noncomputable def smoothedPrimePairSum (h : ℕ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 (Nat.floor (kappa h * x))).filter
      (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h)),
    (Real.log n * Real.log (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2

/-- Definitional unfolding of `smoothedPrimePairSum`. -/
theorem smoothedPrimePairSum_def (h : ℕ) (W : ℝ → ℝ) (x : ℝ) :
    smoothedPrimePairSum h W x =
      ∑ n ∈ (Finset.Icc 1 (Nat.floor (kappa h * x))).filter
          (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h)),
        (Real.log n * Real.log (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 := rfl

private lemma exists_sup_norm_of_isSmoothCompactWeight {h : ℕ} {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |W u| ≤ M := by
  obtain ⟨hcont, hcomp, _⟩ := hW
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuous hcont.continuous
  refine ⟨max 1 M₀, by positivity, fun u ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (hM₀ u).trans (le_max_right 1 M₀)

/-- Proper prime-power bound (`§7`, proof of `Theorem \ref{thm:smoothed}`): for any `h ≥ 1` and
`W ∈ C_c^∞((1, κ_h))`, the difference between `smoothedVonMangoldtSum h W x` and
`smoothedPrimePairSum h W x` is `O_{h, W}(x^{-1/2} (log x)^3)` for `x ≥ 2`. -/
theorem abs_smoothed_vonMangoldt_sub_primePair_le {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |smoothedVonMangoldtSum h W x - smoothedPrimePairSum h W x| ≤
        C * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 3 := by
  obtain ⟨MW, hMW_pos, hMW⟩ := exists_sup_norm_of_isSmoothCompactWeight hW
  obtain ⟨_, _, hsupp⟩ := hW
  have hkh : kappa h ≤ 2 := by
    rw [kappa_def]
    have hh_pos : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
    have hdiv : 1 / (25 * (h : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  set C : ℝ := 2 * MW ^ 2 * 4 * ((h : ℝ) + 4) * (12 * ((h : ℝ) + 4)) ^ 3
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  set N : ℕ := Nat.floor (kappa h * x)
  set P : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h))
  have hP_sub : P ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hP_eq : smoothedPrimePairSum h W x =
      ∑ n ∈ P, (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 := by
    rw [smoothedPrimePairSum_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hn
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp1,
      ArithmeticFunction.vonMangoldt_apply_prime hp2]
    push_cast; rfl
  rw [smoothedVonMangoldtSum_def, hP_eq, ← Finset.sum_sdiff hP_sub, add_sub_cancel_right]
  have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N \ P,
      (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg
      (div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg n))
      (sq_nonneg _)
  rw [abs_of_nonneg hnonneg]
  -- Only terms with `n / x ∈ (1, κ_h)` and `n` or `n + h` a proper prime power survive
  set K : ℕ := Nat.floor (Real.log (2 * x + (h : ℝ)) / Real.log 2) + 2
  set B : ℕ := Nat.floor (Real.sqrt (2 * x + (h : ℝ)))
  set S_pow : Finset ℕ :=
    ((Finset.Icc 2 K) ×ˢ (Finset.Icc 2 B)).image (fun p : ℕ × ℕ ↦ p.2 ^ p.1)
  set S_bad : Finset ℕ := S_pow ∪ S_pow.image (fun m ↦ m - h)
  have hsub_bad : ∀ n ∈ Finset.Icc 1 N \ P,
      (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 ≠ 0 → n ∈ S_bad := by
    intro n hn hnz
    obtain ⟨hn_icc, hn_notP⟩ := Finset.mem_sdiff.mp hn
    have hW_ne : W ((n : ℝ) / x) ≠ 0 := by
      intro h0; apply hnz; simp [h0]
    have hmem_supp : (n : ℝ) / x ∈ tsupport W := subset_tsupport W (Function.mem_support.mpr hW_ne)
    have hmem_ioo := hsupp hmem_supp
    have hn_le_2x : (n : ℝ) ≤ 2 * x := by
      have : (n : ℝ) / x < kappa h := hmem_ioo.2
      have : (n : ℝ) < kappa h * x := (div_lt_iff₀ hx_pos).mp this
      nlinarith
    have hdiv_ne : Λ n * Λ (n + h) / (n : ℝ) ≠ 0 := left_ne_zero_of_mul hnz
    have hnum_ne : Λ n * Λ (n + h) ≠ 0 := by
      intro h0; apply hdiv_ne; simp [h0]
    have hΛ1 : Λ n ≠ 0 := left_ne_zero_of_mul hnum_ne
    have hΛ2 : Λ (n + h) ≠ 0 := right_ne_zero_of_mul hnum_ne
    obtain ⟨p₁, k₁, hp₁, hk₁, hpk₁⟩ :=
      (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ1)
    obtain ⟨p₂, k₂, hp₂, hk₂, hpk₂⟩ :=
      (isPrimePow_nat_iff (n + h)).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ2)
    have hmem_Spow : ∀ {p k m : ℕ}, Nat.Prime p → 2 ≤ k → p ^ k = m →
        (m : ℝ) ≤ 2 * x + (h : ℝ) → m ∈ S_pow := by
      intro p k m hp hk hpk hm_le
      rw [Finset.mem_image]
      refine ⟨(k, p), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk, ?_⟩,
        Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩⟩, hpk⟩
      · have h2k : (2 : ℝ) ^ k ≤ 2 * x + (h : ℝ) := by
          have h1 : ((2 ^ k : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.pow_le_pow_left hp.two_le k)
          have h2 : ((p ^ k : ℕ) : ℝ) ≤ 2 * x + (h : ℝ) := by rw [hpk]; exact hm_le
          push_cast at h1 h2; exact h1.trans h2
        have hk_le : (k : ℝ) ≤ Real.log (2 * x + (h : ℝ)) / Real.log 2 := by
          rw [le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
          exact Real.log_le_log (by positivity) h2k
        have hfl := Nat.le_floor hk_le; omega
      · have hp2 : (p : ℝ) ^ 2 ≤ 2 * x + (h : ℝ) := by
          have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.pow_le_pow_right hp.pos hk)
          have h2 : ((p ^ k : ℕ) : ℝ) ≤ 2 * x + (h : ℝ) := by rw [hpk]; exact hm_le
          push_cast at h1 h2; exact h1.trans h2
        exact Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg p) (by positivity)).mpr (by linarith))
    by_cases hk₁_ge2 : 2 ≤ k₁
    · exact Finset.mem_union_left _
        (hmem_Spow hp₁ hk₁_ge2 hpk₁ (by linarith [Nat.cast_nonneg (α := ℝ) h]))
    · have hk₁_eq1 : k₁ = 1 := by omega
      have hnp₁ : Nat.Prime n := by rw [← hpk₁, hk₁_eq1, pow_one]; exact hp₁
      have hk₂_ge2 : 2 ≤ k₂ := by
        by_contra hlt2
        have hk₂_eq1 : k₂ = 1 := by omega
        exact hn_notP (Finset.mem_filter.mpr
          ⟨hn_icc, hnp₁, by rw [← hpk₂, hk₂_eq1, pow_one]; exact hp₂⟩)
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr
          ⟨n + h, hmem_Spow hp₂ hk₂_ge2 hpk₂ (by push_cast; linarith), by omega⟩)
  have hterm_le : ∀ n ∈ Finset.Icc 1 N \ P,
      (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 ≤
        MW ^ 2 * ((Real.log (2 * x + (h : ℝ))) ^ 2 / x) := by
    intro n hn
    by_cases hW0 : W ((n : ℝ) / x) = 0
    · simp only [hW0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · have hmem_ioo := hsupp (subset_tsupport W (Function.mem_support.mpr hW0))
      have hx_lt_n : x < (n : ℝ) := (one_lt_div hx_pos).mp hmem_ioo.1
      have hn_lt_2x : (n : ℝ) < 2 * x := by
        have := (div_lt_iff₀ hx_pos).mp hmem_ioo.2; nlinarith
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
      have h1 : Λ n ≤ Real.log (2 * x + (h : ℝ)) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr hn1) (by linarith [Nat.cast_nonneg (α := ℝ) h]))
      have h2 : Λ (n + h) ≤ Real.log (2 * x + (h : ℝ)) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by push_cast; linarith))
      have hnum : Λ n * Λ (n + h) ≤ (Real.log (2 * x + (h : ℝ))) ^ 2 := by
        have := mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h]))
        linarith [sq (Real.log (2 * x + (h : ℝ)))]
      have hdiv : Λ n * Λ (n + h) / (n : ℝ) ≤ (Real.log (2 * x + (h : ℝ))) ^ 2 / x :=
        div_le_div₀ (sq_nonneg _) hnum hx_pos hx_lt_n.le
      have hW_sq : W ((n : ℝ) / x) ^ 2 ≤ MW ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hMW ((n : ℝ) / x)) 2
      calc (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2
          ≤ ((Real.log (2 * x + (h : ℝ))) ^ 2 / x) * MW ^ 2 :=
            mul_le_mul hdiv hW_sq (sq_nonneg _) (div_nonneg (sq_nonneg _) hx_pos.le)
        _ = MW ^ 2 * ((Real.log (2 * x + (h : ℝ))) ^ 2 / x) := by ring
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le zero_lt_two).mpr this.le
  have hlog_xh : Real.log (2 * x + (h : ℝ)) ≤ ((h : ℝ) + 4) * Real.log x := by
    have h1 : 2 * x + (h : ℝ) ≤ x ^ (h + 4) := by
      have h2_ge : 2 + (h : ℝ) ≤ (2 : ℝ) ^ (h + 3) := by
        exact_mod_cast (by have := Nat.lt_two_pow_self (n := h + 3); omega : 2 + h ≤ 2 ^ (h + 3))
      have hx3 : (2 : ℝ) ^ (h + 3) ≤ x ^ (h + 3) := pow_le_pow_left₀ (by norm_num) hx (h + 3)
      have hh_le_hx : (h : ℝ) ≤ (h : ℝ) * x := by
        have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h; nlinarith
      calc 2 * x + (h : ℝ) ≤ (2 + (h : ℝ)) * x := by linarith
        _ ≤ (2 : ℝ) ^ (h + 3) * x := mul_le_mul_of_nonneg_right h2_ge hx_pos.le
        _ ≤ x ^ (h + 3) * x := mul_le_mul_of_nonneg_right hx3 hx_pos.le
        _ = x ^ (h + 4) := by rw [← pow_succ]
    calc Real.log (2 * x + (h : ℝ)) ≤ Real.log (x ^ (h + 4)) := Real.log_le_log (by positivity) h1
      _ = ((h + 4 : ℕ) : ℝ) * Real.log x := Real.log_pow x (h + 4)
      _ = ((h : ℝ) + 4) * Real.log x := by push_cast; ring
  have hlogx_ge_half : (1 / 2 : ℝ) ≤ Real.log x := hlog2_ge.trans (Real.log_le_log zero_lt_two hx)
  have hlogxh_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 * x + (h : ℝ)) :=
    hlog2_ge.trans (Real.log_le_log zero_lt_two
      (by linarith [Nat.cast_nonneg (α := ℝ) h] : (2 : ℝ) ≤ 2 * x + (h : ℝ)))
  have hK_le : (K : ℝ) ≤ 6 * Real.log (2 * x + (h : ℝ)) := by
    dsimp only [K]; push_cast
    have hfl : (Nat.floor (Real.log (2 * x + (h : ℝ)) / Real.log 2) : ℝ) ≤
        Real.log (2 * x + (h : ℝ)) / Real.log 2 := Nat.floor_le (by positivity)
    have hdiv : Real.log (2 * x + (h : ℝ)) / Real.log 2 ≤ 2 * Real.log (2 * x + (h : ℝ)) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hB_le : (B : ℝ) ≤ ((h : ℝ) + 4) * Real.sqrt x := by
    dsimp only [B]
    have hfl : (Nat.floor (Real.sqrt (2 * x + (h : ℝ))) : ℝ) ≤ Real.sqrt (2 * x + (h : ℝ)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hth : 2 * x + (h : ℝ) ≤ ((h : ℝ) + 4) ^ 2 * x := by
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      have h4 : (4 : ℝ) ≤ ((h : ℝ) + 4) ^ 2 := by nlinarith
      have hh_sq : (h : ℝ) ≤ ((h : ℝ) + 4) ^ 2 := by nlinarith
      nlinarith
    have hsq : Real.sqrt (2 * x + (h : ℝ)) ≤ ((h : ℝ) + 4) * Real.sqrt x := by
      calc Real.sqrt (2 * x + (h : ℝ)) ≤ Real.sqrt (((h : ℝ) + 4) ^ 2 * x) :=
            Real.sqrt_le_sqrt hth
        _ = ((h : ℝ) + 4) * Real.sqrt x := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    linarith
  have hcard_bad : (S_bad.card : ℝ) ≤ 2 * ((K : ℝ) * (B : ℝ)) := by
    have h1 : S_bad.card ≤ S_pow.card + (S_pow.image (fun m ↦ m - h)).card :=
      Finset.card_union_le _ _
    have h2 : (S_pow.image (fun m ↦ m - h)).card ≤ S_pow.card := Finset.card_image_le
    have h3 : S_pow.card ≤ ((Finset.Icc 2 K) ×ˢ (Finset.Icc 2 B)).card := Finset.card_image_le
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at h3
    have h4 : (K + 1 - 2) * (B + 1 - 2) ≤ K * B := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast (by omega : S_bad.card ≤ 2 * (K * B))
  have hsqrt_div : Real.sqrt x / x = x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_sub hx_pos]; congr 1; ring
  calc ∑ n ∈ Finset.Icc 1 N \ P, (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2
      ≤ ∑ _n ∈ (Finset.Icc 1 N \ P).filter
          (fun n ↦ (Λ n * Λ (n + h) / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 ≠ 0),
          MW ^ 2 * ((Real.log (2 * x + (h : ℝ))) ^ 2 / x) := by
          rw [Finset.sum_filter]; refine Finset.sum_le_sum fun n hn ↦ ?_
          split_ifs with hnz
          · exact hterm_le n hn
          · push Not at hnz; rw [hnz]
    _ ≤ (S_bad.card : ℝ) * (MW ^ 2 * ((Real.log (2 * x + (h : ℝ))) ^ 2 / x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr
          exact fun n hn ↦ hsub_bad n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
    _ ≤ (2 * (6 * Real.log (2 * x + (h : ℝ)) * (((h : ℝ) + 4) * Real.sqrt x))) *
          (MW ^ 2 * ((Real.log (2 * x + (h : ℝ))) ^ 2 / x)) := by
          gcongr
          exact hcard_bad.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul hK_le hB_le (Nat.cast_nonneg _) (by positivity)) (by norm_num))
    _ = 2 * MW ^ 2 * 6 * ((h : ℝ) + 4) *
          (Real.log (2 * x + (h : ℝ))) ^ 3 * (Real.sqrt x / x) := by ring
    _ ≤ 2 * MW ^ 2 * 6 * ((h : ℝ) + 4) *
          (((h : ℝ) + 4) * Real.log x) ^ 3 * x ^ (-(1 / 2 : ℝ)) := by rw [hsqrt_div]; gcongr
    _ ≤ C * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 3 := by
          have hcub2 : 3 / 2 * (((h : ℝ) + 4) * Real.log x) ^ 3 ≤
              (12 * ((h : ℝ) + 4)) ^ 3 * (Real.log x) ^ 3 := by
            have h32 : (3 / 2 : ℝ) ≤ 12 ^ 3 := by norm_num
            calc 3 / 2 * (((h : ℝ) + 4) * Real.log x) ^ 3
                = 3 / 2 * ((h : ℝ) + 4) ^ 3 * (Real.log x) ^ 3 := by ring
              _ ≤ 12 ^ 3 * ((h : ℝ) + 4) ^ 3 * (Real.log x) ^ 3 := by gcongr
              _ = (12 * ((h : ℝ) + 4)) ^ 3 * (Real.log x) ^ 3 := by ring
          calc 2 * MW ^ 2 * 6 * ((h : ℝ) + 4) *
                (((h : ℝ) + 4) * Real.log x) ^ 3 * x ^ (-(1 / 2 : ℝ))
              = (2 * MW ^ 2 * 4 * ((h : ℝ) + 4) * x ^ (-(1 / 2 : ℝ))) *
                  (3 / 2 * (((h : ℝ) + 4) * Real.log x) ^ 3) := by ring
            _ ≤ (2 * MW ^ 2 * 4 * ((h : ℝ) + 4) * x ^ (-(1 / 2 : ℝ))) *
                  ((12 * ((h : ℝ) + 4)) ^ 3 * (Real.log x) ^ 3) :=
                mul_le_mul_of_nonneg_left hcub2 (by positivity)
            _ = C * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 3 := by dsimp only [C]; ring

/-! ### `Theorem \ref{thm:smoothed}` (`(1.7)`) -/

/-- **Theorem 1.2 (prime-pair case, `(1.7)`)**: whenever `0 < γ < 1/2` (which holds for
`γ = Δ(ϑ) - ε` since `Δ(ϑ) < 7/8 - ϑ ≤ 3/8 < 1/2`, and for `γ = 7/8 - ϑ - ε` since `ϑ ≥ 1/2`),
removing proper prime powers preserves the error `O_{h, W, γ}(x^{-γ})` for
`smoothedPrimePairSum h W x`. -/
theorem smoothed_primePair_asymptotic_of_localized {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) {γ : ℝ} (hγ : γ < 1 / 2)
    (hloc : ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h W x -
        singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤ C * x ^ (-γ)) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedPrimePairSum h W x -
        singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤ C * x ^ (-γ) := by
  obtain ⟨C₁, x₁, hC₁, hx₁, hbound₁⟩ := hloc
  obtain ⟨C₂, hC₂, hbound₂⟩ := abs_smoothed_vonMangoldt_sub_primePair_le hh hW
  set δ : ℝ := 1 / 2 - γ
  have hδ : 0 < δ := sub_pos.mpr hγ
  -- Absorb `(log x)^3` into `C_log * x^δ` for `x ≥ 2`
  set C_log : ℝ := (3 / δ) ^ 3
  refine ⟨C₁ + C₂ * C_log, x₁, by positivity, hx₁, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hx₁.trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_le : (Real.log x) ^ 3 ≤ C_log * x ^ δ := by
    have h1 : Real.log (x ^ (δ / 3)) ≤ x ^ (δ / 3) :=
      by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (δ / 3))]
    rw [Real.log_rpow hx_pos] at h1
    have h2 : Real.log x ≤ (3 / δ) * x ^ (δ / 3) := by
      have h3 : 0 < δ / 3 := by linarith
      calc Real.log x = (3 / δ) * ((δ / 3) * Real.log x) := by field_simp [hδ.ne']
        _ ≤ (3 / δ) * x ^ (δ / 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (Real.log x) ^ 3 ≤ ((3 / δ) * x ^ (δ / 3)) ^ 3 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h2 3
      _ = C_log * (x ^ (δ / 3)) ^ (3 : ℕ) := by dsimp only [C_log]; ring
      _ = C_log * x ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num
  have hpow_comb : x ^ (-(1 / 2 : ℝ)) * x ^ δ = x ^ (-γ) := by
    rw [← Real.rpow_add hx_pos]
    congr 1; dsimp only [δ]; ring
  have htri : |smoothedPrimePairSum h W x -
      singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
      |smoothedVonMangoldtSum h W x -
        singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| +
      |smoothedVonMangoldtSum h W x - smoothedPrimePairSum h W x| := by
    have := abs_sub_le (smoothedPrimePairSum h W x) (smoothedVonMangoldtSum h W x)
      (singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u)
    rw [abs_sub_comm (smoothedPrimePairSum h W x) (smoothedVonMangoldtSum h W x)] at this
    linarith
  have h2_bound : |smoothedVonMangoldtSum h W x - smoothedPrimePairSum h W x| ≤
      C₂ * C_log * x ^ (-γ) := by
    calc |smoothedVonMangoldtSum h W x - smoothedPrimePairSum h W x|
        ≤ C₂ * x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ 3 := hbound₂ x hx2
      _ ≤ C₂ * x ^ (-(1 / 2 : ℝ)) * (C_log * x ^ δ) := by gcongr
      _ = C₂ * C_log * (x ^ (-(1 / 2 : ℝ)) * x ^ δ) := by ring
      _ = C₂ * C_log * x ^ (-γ) := by rw [hpow_comb]
  calc |smoothedPrimePairSum h W x -
        singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u|
      ≤ |smoothedVonMangoldtSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| +
        |smoothedVonMangoldtSum h W x - smoothedPrimePairSum h W x| := htri
    _ ≤ C₁ * x ^ (-γ) + C₂ * C_log * x ^ (-γ) := add_le_add (hbound₁ x hx) h2_bound
    _ = (C₁ + C₂ * C_log) * x ^ (-γ) := by ring

/-! ### `Lemma \ref{lem:unsmooth}` (Integral Unsmoothing) -/

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k t))
        (intervalIntegrable_sum_finset t f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma setIntegral_Ioc_pos_of_lower_bound {lam a b η : ℝ} (h1a : 1 ≤ a) (hab : a < b)
    (hblam : b ≤ lam) (hη : 0 < η) {F : ℝ → ℝ} (hcont : ContinuousOn F (Set.Icc 1 lam))
    (hnonneg : ∀ u ∈ Set.Ioc 1 lam, 0 ≤ F u) (hlow : ∀ u ∈ Set.Ioc a b, η ≤ F u) :
    0 < ∫ u in Set.Ioc 1 lam, F u := by
  have hsub_ab : Set.Ioc a b ⊆ Set.Ioc 1 lam := fun u hu ↦
    ⟨h1a.trans_lt hu.1, hu.2.trans hblam⟩
  have hF_int : IntegrableOn F (Set.Ioc 1 lam) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hind_int : IntegrableOn (Set.indicator (Set.Ioc a b) (fun _ ↦ η)) (Set.Ioc 1 lam) :=
    ((integrableOn_const (C := η) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hmono : (∫ u in Set.Ioc 1 lam, Set.indicator (Set.Ioc a b) (fun _ ↦ η) u) ≤
      ∫ u in Set.Ioc 1 lam, F u := by
    refine MeasureTheory.setIntegral_mono_on hind_int hF_int measurableSet_Ioc fun u hu ↦ ?_
    by_cases hu_ab : u ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hu_ab]; exact hlow u hu_ab
    · rw [Set.indicator_of_notMem hu_ab]; exact hnonneg u hu
  have hind_val : (∫ u in Set.Ioc 1 lam, Set.indicator (Set.Ioc a b) (fun _ ↦ η) u) =
      (b - a) * η := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub_ab, MeasureTheory.setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  have hpos_prod : 0 < (b - a) * η := mul_pos (by linarith) hη
  linarith

private lemma exists_nonneg_weight_in_Ioo {h : ℕ} {lam : ℝ}
    (hlam1 : 1 < lam) (hlam_hi : lam < kappa h) :
    ∃ W : ℝ → ℝ, IsSmoothCompactWeight h W ∧ (∀ u : ℝ, 0 ≤ W u) ∧
      tsupport W ⊆ Set.Ioo 1 lam ∧
      0 < (∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) ∧
      0 < (∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u ^ 2) ∧
      1 < (∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) / (∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u ^ 2) ∧
      (∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) / (∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u ^ 2) < lam := by
  set c : ℝ := (1 + lam) / 2
  set R : ℝ := (lam - 1) / 3
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  let φ : ContDiffBump c :=
    { rIn := R / 2, rOut := R, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  set W₀ : ℝ → ℝ := φ.toFun
  have htsupp_sub : tsupport W₀ ⊆ Set.Ioo 1 lam := by
    have hts : tsupport W₀ = Metric.closedBall c φ.rOut := φ.tsupport_eq
    rw [hts]
    intro u hu
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
    dsimp only [φ, c, R] at hu
    exact ⟨by linarith, by linarith⟩
  have hphi_zero_outside : ∀ u : ℝ, u ∉ Set.Ioc 1 lam → W₀ u = 0 := by
    intro u hu
    by_contra hne
    have hmem := htsupp_sub (subset_tsupport W₀ (Function.mem_support.mpr hne))
    exact hu ⟨hmem.1, hmem.2.le⟩
  have hIoi_eq : ∀ g : ℝ → ℝ,
      (∫ u in Set.Ioi (0 : ℝ), (W₀ u) ^ 2 * g u) = ∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 * g u := by
    intro g
    have hsub_ioi : Set.Ioc 1 lam ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦
      Set.mem_Ioi.mpr (by linarith [hu.1])
    have hind : Set.indicator (Set.Ioc 1 lam) (fun u ↦ (W₀ u) ^ 2 * g u) =
        fun u ↦ (W₀ u) ^ 2 * g u := by
      ext u
      by_cases hu : u ∈ Set.Ioc 1 lam
      · simp [hu]
      · simp [hu, hphi_zero_outside u hu]
    calc ∫ u in Set.Ioi (0 : ℝ), (W₀ u) ^ 2 * g u
        = ∫ u in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Ioc 1 lam) (fun v ↦ (W₀ v) ^ 2 * g v) u := by rw [hind]
      _ = ∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 * g u := by
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr hsub_ioi]
  have hIoi1 : (∫ u in Set.Ioi (0 : ℝ), (W₀ u) ^ 2 / u) =
      ∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 / u := by
    simpa only [div_eq_mul_inv] using hIoi_eq (fun u ↦ u⁻¹)
  have hIoi2 : (∫ u in Set.Ioi (0 : ℝ), (W₀ u) ^ 2 / u ^ 2) =
      ∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 / u ^ 2 := by
    simpa only [div_eq_mul_inv] using hIoi_eq (fun u ↦ (u ^ 2)⁻¹)
  set a : ℝ := c - R / 2
  set b : ℝ := c + R / 2
  have h1a : 1 < a := by dsimp only [a, c, R]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hblam : b < lam := by dsimp only [b, c, R]; linarith
  have hphi_one_ab : ∀ u ∈ Set.Ioc a b, W₀ u = 1 := by
    intro u hu
    refine φ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [φ, a, b] at hu ⊢
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont1 : ContinuousOn (fun u : ℝ ↦ (W₀ u) ^ 2 / u) (Set.Icc 1 lam) :=
    ContinuousOn.div (φ.continuous.continuousOn.pow 2) continuousOn_id fun u hu ↦ by
      have : (1 : ℝ) ≤ u := hu.1; linarith
  have hcont2 : ContinuousOn (fun u : ℝ ↦ (W₀ u) ^ 2 / u ^ 2) (Set.Icc 1 lam) :=
    ContinuousOn.div (φ.continuous.continuousOn.pow 2) (by fun_prop) fun u hu ↦ by
      have : (1 : ℝ) ≤ u := hu.1; positivity
  have hint1 : IntegrableOn (fun u : ℝ ↦ (W₀ u) ^ 2 / u) (Set.Ioc 1 lam) :=
    hcont1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun u : ℝ ↦ (W₀ u) ^ 2 / u ^ 2) (Set.Ioc 1 lam) :=
    hcont2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hK_pos : 0 < ∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 / u := by
    refine setIntegral_Ioc_pos_of_lower_bound h1a.le hab hblam.le (by positivity : 0 < 1 / lam)
      hcont1 (fun u hu ↦ div_nonneg (sq_nonneg _) (by linarith [hu.1])) fun u hu ↦ ?_
    rw [hphi_one_ab u hu, one_pow]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith [hu.1]) (hu.2.trans hblam.le)
  have hM_pos : 0 < ∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 / u ^ 2 := by
    refine setIntegral_Ioc_pos_of_lower_bound h1a.le hab hblam.le
      (by positivity : 0 < 1 / lam ^ 2) hcont2
      (fun u hu ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun u hu ↦ ?_
    rw [hphi_one_ab u hu, one_pow]
    have hu_pos : 0 < u := by linarith [hu.1]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hu_pos)
      (pow_le_pow_left₀ hu_pos.le (hu.2.trans hblam.le) 2)
  have hK_gt_M : (∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 / u ^ 2) <
      ∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 / u := by
    have hdiff_pos : 0 < ∫ u in Set.Ioc 1 lam, ((W₀ u) ^ 2 / u - (W₀ u) ^ 2 / u ^ 2) := by
      refine setIntegral_Ioc_pos_of_lower_bound h1a.le hab hblam.le
        (div_pos (sub_pos.mpr h1a) (sq_pos_of_pos (by linarith : 0 < lam)))
        (hcont1.sub hcont2) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · have hu1 : 1 ≤ u := hu.1.le
        have hu_pos : 0 < u := by linarith
        have h1 : (W₀ u) ^ 2 / u ^ 2 ≤ (W₀ u) ^ 2 / u :=
          div_le_div_of_nonneg_left (sq_nonneg _) hu_pos (by nlinarith)
        linarith
      · rw [hphi_one_ab u hu, one_pow]
        have hu_pos : 0 < u := by linarith [hu.1]
        rw [show 1 / u - 1 / u ^ 2 = (u - 1) / u ^ 2 by field_simp [hu_pos.ne'] ]
        exact div_le_div₀ (by linarith [hu.1]) (by linarith [hu.1])
          (sq_pos_of_pos hu_pos) (pow_le_pow_left₀ hu_pos.le (hu.2.trans hblam.le) 2)
    rw [MeasureTheory.integral_sub hint1 hint2] at hdiff_pos; linarith
  have hK_lt_lamM : (∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 / u) <
      lam * ∫ u in Set.Ioc 1 lam, (W₀ u) ^ 2 / u ^ 2 := by
    have hdiff_pos : 0 < ∫ u in Set.Ioc 1 lam, (lam * ((W₀ u) ^ 2 / u ^ 2) - (W₀ u) ^ 2 / u) := by
      refine setIntegral_Ioc_pos_of_lower_bound h1a.le hab hblam.le
        (div_pos (sub_pos.mpr hblam) (sq_pos_of_pos (by linarith : 0 < lam)))
        ((continuousOn_const.mul hcont2).sub hcont1) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · have hu_pos : 0 < u := by linarith [hu.1]
        rw [show lam * ((W₀ u) ^ 2 / u ^ 2) - (W₀ u) ^ 2 / u =
          (W₀ u) ^ 2 * (lam - u) / u ^ 2 by field_simp [hu_pos.ne'] ]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2)) (sq_nonneg _)
      · rw [hphi_one_ab u hu, one_pow]
        have hu_pos : 0 < u := by linarith [hu.1]
        rw [show lam * (1 / u ^ 2) - 1 / u = (lam - u) / u ^ 2 by field_simp [hu_pos.ne'] ]
        exact div_le_div₀ (by linarith [hu.2]) (by linarith [hu.2])
          (sq_pos_of_pos hu_pos) (pow_le_pow_left₀ hu_pos.le (hu.2.trans hblam.le) 2)
    rw [MeasureTheory.integral_sub (hint2.const_mul lam) hint1,
      MeasureTheory.integral_const_mul] at hdiff_pos; linarith
  refine ⟨W₀, ⟨φ.contDiff, φ.hasCompactSupport, fun u hu ↦
    ⟨(htsupp_sub hu).1, (htsupp_sub hu).2.trans hlam_hi⟩⟩,
    fun _ ↦ φ.nonneg, htsupp_sub, ?_, ?_, ?_, ?_⟩
  · rw [hIoi1]; exact hK_pos
  · rw [hIoi2]; exact hM_pos
  · rw [hIoi1, hIoi2]; exact (one_lt_div hM_pos).mpr hK_gt_M
  · rw [hIoi1, hIoi2]; exact (div_lt_iff₀ hM_pos).mpr hK_lt_lamM

/-- **Lemma 7.1 (`\label{lem:unsmooth}`)**: let `c_n ≥ 0` for `n ≥ 2` and `S ≥ 0`. Suppose that
for every real `W ∈ C_c^∞((1, κ_h))`,
`∑_{n ≥ 2} (c_n / n) W(n / x)^2 = S ∫_0^∞ W(u)^2 du / u + o_{h, W}(1)` as `x → ∞`.
Then `∑_{2 ≤ n ≤ y} c_n = S y + o(y)` as `y → ∞`. -/
theorem tendsto_sum_div_self_of_smoothed_asymptotic {h : ℕ} (hh : 1 ≤ h)
    {c : ℕ → ℝ} (hc : ∀ n : ℕ, 2 ≤ n → 0 ≤ c n) {S : ℝ} (hS : 0 ≤ S)
    (hsmooth : ∀ W : ℝ → ℝ, IsSmoothCompactWeight h W →
      Tendsto (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 2 (Nat.floor (kappa h * x)),
          (c n / (n : ℝ)) * W ((n : ℝ) / x) ^ 2) -
        S * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ ↦
      ((∑ n ∈ Finset.Icc 2 (Nat.floor y), c n) - S * y) / y) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hkh_gt1 : 1 < kappa h := one_lt_kappa hh
  have hkh_lt2 : kappa h < 2 := by
    rw [kappa_def]
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
    have hdiv : 1 / (25 * (h : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  set lam : ℝ := min ((1 + kappa h) / 2) (1 + ε / (8 * (S + 1)))
  have hlam1 : 1 < lam := by
    refine lt_min (by linarith) ?_
    have : 0 < ε / (8 * (S + 1)) := by positivity
    linarith
  have hlam_hi : lam < kappa h := (min_le_left _ _).trans_lt (by linarith)
  have hlam_eps : (lam - 1) * (S + 1) ≤ ε / 8 := by
    have h1 : lam - 1 ≤ ε / (8 * (S + 1)) := by
      have := min_le_right ((1 + kappa h) / 2) (1 + ε / (8 * (S + 1))); linarith
    calc (lam - 1) * (S + 1) ≤ (ε / (8 * (S + 1))) * (S + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε / 8 := by field_simp [(by positivity : S + 1 ≠ 0)]
  obtain ⟨W, hW, hW_nn, hW_supp, hK_pos, hM_pos, hKM_gt1, hKM_lt_lam⟩ :=
    exists_nonneg_weight_in_Ioo hlam1 hlam_hi
  obtain ⟨MW, hMW_pos, hMW⟩ := exists_sup_norm_of_isSmoothCompactWeight hW
  set K_W : ℝ := ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u
  set M_W : ℝ := ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u ^ 2
  set C_W : ℝ → ℝ := fun x ↦
    ∑ n ∈ Finset.Icc 2 (Nat.floor (kappa h * x)), (c n / (n : ℝ)) * W ((n : ℝ) / x) ^ 2
  set J_W : ℝ → ℝ := fun y ↦ ∫ x in (1 : ℝ)..y, C_W x
  set A : ℝ → ℝ := fun y ↦ ∑ n ∈ Finset.Icc 2 (Nat.floor y), c n
  have hW_zero_out : ∀ u : ℝ, u ∉ Set.Ioo 1 lam → W u = 0 := fun u hu ↦
    by_contra fun hne ↦ hu (hW_supp (subset_tsupport W (Function.mem_support.mpr hne)))
  have hM_Ioc : M_W = ∫ u in Set.Ioc 1 lam, W u ^ 2 / u ^ 2 := by
    have hsub : Set.Ioc 1 lam ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ Set.mem_Ioi.mpr (by linarith [hu.1])
    have hind : Set.indicator (Set.Ioc 1 lam) (fun u ↦ W u ^ 2 / u ^ 2) =
        fun u ↦ W u ^ 2 / u ^ 2 := by
      ext u; by_cases hu : u ∈ Set.Ioc 1 lam
      · simp [hu]
      · simp [hu, hW_zero_out u (fun h ↦ hu ⟨h.1, h.2.le⟩)]
    calc M_W = ∫ u in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ioc 1 lam) (fun v ↦ W v ^ 2 / v ^ 2) u := by
            dsimp only [M_W]; rw [hind]
      _ = ∫ u in Set.Ioc 1 lam, W u ^ 2 / u ^ 2 := by
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  -- Finite-sum representation of `J_W y` for `1 ≤ y`
  have hJW_eq : ∀ y : ℝ, 1 ≤ y →
      J_W y = ∑ n ∈ Finset.Icc 2 (Nat.floor (lam * y)),
        c n * ∫ u in ((n : ℝ) / y)..(n : ℝ), W u ^ 2 / u ^ 2 := by
    intro y hy1
    have hCW_rew : ∀ x ∈ Set.uIcc (1 : ℝ) y,
        C_W x = ∑ n ∈ Finset.Icc 2 (Nat.floor (lam * y)),
          c n * (W ((n : ℝ) / x) ^ 2 / (n : ℝ)) := by
      intro x hx
      rw [Set.uIcc_of_le hy1] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      dsimp only [C_W]
      set S₁ := Finset.Icc 2 (Nat.floor (kappa h * x))
      set S₂ := Finset.Icc 2 (Nat.floor (lam * y))
      have hagree : ∀ n : ℕ, 2 ≤ n →
          (if n ∈ S₁ then (c n / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 else 0) =
            if n ∈ S₂ then c n * (W ((n : ℝ) / x) ^ 2 / (n : ℝ)) else 0 := by
        intro n hn2
        by_cases hW0 : W ((n : ℝ) / x) = 0
        · simp [hW0]
        · have hioo : (n : ℝ) / x ∈ Set.Ioo 1 lam :=
            hW_supp (subset_tsupport W (Function.mem_support.mpr hW0))
          have hn_lt_lamx : (n : ℝ) < lam * x := (div_lt_iff₀ hx_pos).mp hioo.2
          have hmem1 : n ∈ S₁ := Finset.mem_Icc.mpr ⟨hn2, Nat.le_floor (by nlinarith)⟩
          have hmem2 : n ∈ S₂ := Finset.mem_Icc.mpr ⟨hn2, Nat.le_floor (by nlinarith [hx.2])⟩
          simp only [hmem1, hmem2, ↓reduceIte]; ring
      calc ∑ n ∈ S₁, (c n / (n : ℝ)) * W ((n : ℝ) / x) ^ 2
          = ∑ n ∈ S₁ ∪ S₂, if n ∈ S₁ then (c n / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 else 0 := by
              rw [← Finset.sum_subset Finset.subset_union_left]
              · refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
              · intro n _ hnot; simp [hnot]
        _ = ∑ n ∈ S₁ ∪ S₂, if n ∈ S₂ then c n * (W ((n : ℝ) / x) ^ 2 / (n : ℝ)) else 0 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hn2 : 2 ≤ n := by
                rcases Finset.mem_union.mp hn with h1 | h2
                · exact (Finset.mem_Icc.mp h1).1
                · exact (Finset.mem_Icc.mp h2).1
              exact hagree n hn2
        _ = ∑ n ∈ S₂, c n * (W ((n : ℝ) / x) ^ 2 / (n : ℝ)) := by
              rw [← Finset.sum_subset Finset.subset_union_right]
              · refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
              · intro n _ hnot; simp [hnot]
    dsimp only [J_W]
    rw [intervalIntegral.integral_congr hCW_rew]
    have hint_term : ∀ n ∈ Finset.Icc 2 (Nat.floor (lam * y)),
        IntervalIntegrable (fun x : ℝ ↦ c n * (W ((n : ℝ) / x) ^ 2 / (n : ℝ))) volume 1 y := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hcont : ContinuousOn (fun x : ℝ ↦ c n * (W ((n : ℝ) / x) ^ 2 / (n : ℝ)))
          (Set.Icc 1 y) :=
        continuousOn_const.mul (ContinuousOn.div ((hW.1.continuous.continuousOn.comp
          (continuousOn_const.div continuousOn_id fun x hx ↦ by
            dsimp; have : (1 : ℝ) ≤ x := hx.1; linarith)
          (fun _ _ ↦ Set.mem_univ _)).pow 2) continuousOn_const
          (fun _ _ ↦ by exact_mod_cast (by omega : n ≠ 0)))
      exact hcont.intervalIntegrable_of_Icc hy1
    rw [intervalIntegral_sum_finset _ _ 1 y hint_term]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    -- Change of variable `u = n / x` via FTC on `G x = ∫ u in (n / x)..n, W u ^ 2 / u ^ 2`
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcont_g : ContinuousOn (fun u : ℝ ↦ W u ^ 2 / u ^ 2) (Set.Ioi (0 : ℝ)) :=
      ContinuousOn.div (hW.1.continuous.continuousOn.pow 2) (by fun_prop)
        fun u hu ↦ pow_ne_zero 2 (ne_of_gt hu)
    have hftc : ∀ x ∈ Set.uIcc (1 : ℝ) y,
        HasDerivAt (fun s : ℝ ↦ ∫ u in ((n : ℝ) / s)..(n : ℝ), W u ^ 2 / u ^ 2)
          (W ((n : ℝ) / x) ^ 2 / (n : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le hy1] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      set v : ℝ := (n : ℝ) / x
      have hv_pos : 0 < v := div_pos hn_pos hx_pos
      have hsub_ioi : Set.uIcc (n : ℝ) v ⊆ Set.Ioi (0 : ℝ) := by
        intro u hu
        rcases le_total (n : ℝ) v with hnv | hvn
        · rw [Set.uIcc_of_le hnv] at hu; exact Set.mem_Ioi.mpr (hn_pos.trans_le hu.1)
        · rw [Set.uIcc_of_ge hvn] at hu; exact Set.mem_Ioi.mpr (hv_pos.trans_le hu.1)
      have hderiv_v : HasDerivAt (fun w : ℝ ↦ ∫ u in (n : ℝ)..w, W u ^ 2 / u ^ 2)
          (W v ^ 2 / v ^ 2) v :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont_g.mono hsub_ioi).intervalIntegrable
          (hcont_g.stronglyMeasurableAtFilter isOpen_Ioi v (Set.mem_Ioi.mpr hv_pos))
          (hcont_g.continuousAt (Ioi_mem_nhds hv_pos))
      have hderiv_div : HasDerivAt (fun s : ℝ ↦ (n : ℝ) / s) (-(n : ℝ) / x ^ 2) x := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s⁻¹) ((n : ℝ) * -(x ^ 2)⁻¹) x :=
          (hasDerivAt_inv hx_pos.ne').const_mul (n : ℝ)
        have hfun : (fun s : ℝ ↦ (n : ℝ) / s) = (fun s : ℝ ↦ (n : ℝ) * s⁻¹) := by
          ext s; exact div_eq_mul_inv _ s
        rw [hfun]; convert h1 using 1; field_simp [hx_pos.ne']
      have hcomp := (hderiv_v.comp x hderiv_div).neg
      change HasDerivAt (fun s : ℝ ↦ -(∫ u in (n : ℝ)..((n : ℝ) / s), W u ^ 2 / u ^ 2))
        (-(W v ^ 2 / v ^ 2 * (-(n : ℝ) / x ^ 2))) x at hcomp
      have hfun_G : (fun s : ℝ ↦ -(∫ u in (n : ℝ)..((n : ℝ) / s), W u ^ 2 / u ^ 2)) =
          (fun s : ℝ ↦ ∫ u in ((n : ℝ) / s)..(n : ℝ), W u ^ 2 / u ^ 2) := by
        ext s; exact (intervalIntegral.integral_symm _ _).symm
      rw [hfun_G] at hcomp; convert hcomp using 1; dsimp only [v]
      field_simp [hx_pos.ne', hn_pos.ne']
    have hint_lhs : IntervalIntegrable (fun x : ℝ ↦ W ((n : ℝ) / x) ^ 2 / (n : ℝ)) volume 1 y :=
      (ContinuousOn.div ((hW.1.continuous.continuousOn.comp
        (continuousOn_const.div continuousOn_id fun x hx ↦ by
          dsimp; have : (1 : ℝ) ≤ x := hx.1; linarith)
        (fun _ _ ↦ Set.mem_univ _)).pow 2) continuousOn_const
        (fun _ _ ↦ hn_pos.ne')).intervalIntegrable_of_Icc hy1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_lhs]; simp
  -- Evaluation and bounds for `∫ u in (n / y)..n, W u ^ 2 / u ^ 2`
  have hinner_bounds : ∀ y : ℝ, lam < y → ∀ n : ℕ, 2 ≤ n →
      0 ≤ (∫ u in ((n : ℝ) / y)..(n : ℝ), W u ^ 2 / u ^ 2) ∧
      (∫ u in ((n : ℝ) / y)..(n : ℝ), W u ^ 2 / u ^ 2) ≤ M_W ∧
      (n ≤ Nat.floor y → (∫ u in ((n : ℝ) / y)..(n : ℝ), W u ^ 2 / u ^ 2) = M_W) := by
    intro y hy_lam n hn2
    have hy_pos : 0 < y := by linarith
    have hn_le_ny : (n : ℝ) / y ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) (by linarith)
    have hn_gt_lam : lam < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hint_ioc : IntegrableOn (fun u : ℝ ↦ W u ^ 2 / u ^ 2) (Set.Ioc ((n : ℝ) / y) (n : ℝ)) :=
      (ContinuousOn.div (hW.1.continuous.continuousOn.pow 2) (by fun_prop) fun u hu ↦ by
        have : 0 < (n : ℝ) / y := div_pos (Nat.cast_pos.mpr (by omega)) hy_pos
        have : 0 < u := this.trans_le hu.1; positivity).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_M : IntegrableOn (fun u : ℝ ↦ W u ^ 2 / u ^ 2) (Set.Ioc 1 lam) :=
      (ContinuousOn.div (hW.1.continuous.continuousOn.pow 2) (by fun_prop) fun u hu ↦ by
        have : (1 : ℝ) ≤ u := hu.1; positivity).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hn_le_ny, hM_Ioc]
    refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u _ ↦
        div_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
    · calc ∫ u in Set.Ioc ((n : ℝ) / y) (n : ℝ), W u ^ 2 / u ^ 2
          ≤ ∫ u in Set.Ioc ((n : ℝ) / y) (n : ℝ),
              Set.indicator (Set.Ioc 1 lam) (fun v ↦ W v ^ 2 / v ^ 2) u := by
            refine MeasureTheory.setIntegral_mono_on hint_ioc
              (hint_M.integrable_indicator measurableSet_Ioc).integrableOn measurableSet_Ioc
              fun u _ ↦ ?_
            by_cases hu_M : u ∈ Set.Ioc 1 lam
            · rw [Set.indicator_of_mem hu_M]
            · rw [Set.indicator_of_notMem hu_M]
              simp [hW_zero_out u (fun h ↦ hu_M ⟨h.1, h.2.le⟩)]
        _ = ∫ u in Set.Ioc ((n : ℝ) / y) (n : ℝ) ∩ Set.Ioc 1 lam, W u ^ 2 / u ^ 2 :=
            MeasureTheory.setIntegral_indicator measurableSet_Ioc
        _ ≤ ∫ u in Set.Ioc 1 lam, W u ^ 2 / u ^ 2 :=
            MeasureTheory.setIntegral_mono_set hint_M
              (MeasureTheory.ae_of_all _ fun u ↦ div_nonneg (sq_nonneg (W u)) (sq_nonneg u))
              Set.inter_subset_right.eventuallySubset
    · intro hn_fl
      have hny_le1 : (n : ℝ) / y ≤ 1 :=
        (div_le_one hy_pos).mpr ((Nat.cast_le.mpr hn_fl).trans (Nat.floor_le hy_pos.le))
      have hsub_M : Set.Ioc 1 lam ⊆ Set.Ioc ((n : ℝ) / y) (n : ℝ) := fun u hu ↦
        ⟨hny_le1.trans_lt hu.1, hu.2.trans hn_gt_lam.le⟩
      calc ∫ u in Set.Ioc ((n : ℝ) / y) (n : ℝ), W u ^ 2 / u ^ 2
          = ∫ u in Set.Ioc ((n : ℝ) / y) (n : ℝ),
              Set.indicator (Set.Ioc 1 lam) (fun v ↦ W v ^ 2 / v ^ 2) u := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
            by_cases hu_M : u ∈ Set.Ioc 1 lam
            · rw [Set.indicator_of_mem hu_M]
            · rw [Set.indicator_of_notMem hu_M]
              simp [hW_zero_out u (fun h ↦ hu_M ⟨h.1, h.2.le⟩)]
        _ = ∫ u in Set.Ioc ((n : ℝ) / y) (n : ℝ) ∩ Set.Ioc 1 lam, W u ^ 2 / u ^ 2 :=
            MeasureTheory.setIntegral_indicator measurableSet_Ioc
        _ = ∫ u in Set.Ioc 1 lam, W u ^ 2 / u ^ 2 := by
            rw [Set.inter_eq_right.mpr hsub_M]
  -- Sandwich inequality `J_W (y / lam) ≤ M_W * A y ≤ J_W y` for `lam ^ 2 < y`
  have hsandwich : ∀ y : ℝ, lam ^ 2 < y →
      J_W (y / lam) ≤ M_W * A y ∧ M_W * A y ≤ J_W y := by
    intro y hy_lam2
    have hy_lam : lam < y := by nlinarith
    have hy1 : 1 ≤ y := by linarith
    have hylam_gt_lam : lam < y / lam := by rw [lt_div_iff₀ (by linarith)]; nlinarith
    have hylam_ge1 : 1 ≤ y / lam := by linarith
    have hlam_y : lam * (y / lam) = y := by field_simp [(by linarith : lam ≠ 0)]
    refine ⟨?_, ?_⟩
    · rw [hJW_eq (y / lam) hylam_ge1, hlam_y]; dsimp only [A]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      calc c n * ∫ u in ((n : ℝ) / (y / lam))..(n : ℝ), W u ^ 2 / u ^ 2
          ≤ c n * M_W :=
            mul_le_mul_of_nonneg_left (hinner_bounds (y / lam) hylam_gt_lam n hn2).2.1 (hc n hn2)
        _ = M_W * c n := mul_comm _ _
    · rw [hJW_eq y hy1]; dsimp only [A]; rw [Finset.mul_sum]
      have hsub : Finset.Icc 2 (Nat.floor y) ⊆ Finset.Icc 2 (Nat.floor (lam * y)) :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono (by nlinarith))
      have heq_sub : ∑ n ∈ Finset.Icc 2 (Nat.floor y), M_W * c n =
          ∑ n ∈ Finset.Icc 2 (Nat.floor y),
            c n * ∫ u in ((n : ℝ) / y)..(n : ℝ), W u ^ 2 / u ^ 2 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [mul_comm M_W (c n),
          (hinner_bounds y hy_lam n (Finset.mem_Icc.mp hn).1).2.2 (Finset.mem_Icc.mp hn).2]
      rw [heq_sub]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      exact mul_nonneg (hc n hn2) (hinner_bounds y hy_lam n hn2).1
  -- Asymptotic `J_W y / y → S * K_W` as `y → ∞`
  have hJW_asymp : Tendsto (fun y : ℝ ↦ J_W y / y) atTop (𝓝 (S * K_W)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp (hsmooth W hW)) (δ / 2) (by linarith))
    set X₁ : ℝ := max 1 X₀
    have hX₁_ge1 : 1 ≤ X₁ := le_max_left 1 X₀
    have hCW_int : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable C_W volume a b := by
      intro a b ha1 hab
      have hCW_eq : ∀ x ∈ Set.uIcc a b,
          C_W x = ∑ n ∈ Finset.Icc 2 (Nat.floor (kappa h * b)),
            (c n / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx; dsimp only [C_W]
        have hsub : Finset.Icc 2 (Nat.floor (kappa h * x)) ⊆
            Finset.Icc 2 (Nat.floor (kappa h * b)) :=
          Finset.Icc_subset_Icc_right (Nat.floor_mono (by nlinarith [hx.2]))
        refine Finset.sum_subset hsub fun n hn hnot ↦ ?_
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hgt : kappa h * x < (n : ℝ) := by
          by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hn2, Nat.le_floor (not_lt.mp hle)⟩)
        have hx_pos : 0 < x := by linarith [hx.1]
        have hdiv_gt : kappa h < (n : ℝ) / x := (lt_div_iff₀ hx_pos).mpr hgt
        simp [hW_zero_out _ (fun h ↦ by linarith [h.2])]
      have hcont_term : ∀ n : ℕ, ContinuousOn (fun x : ℝ ↦
          (c n / (n : ℝ)) * W ((n : ℝ) / x) ^ 2) (Set.Icc a b) := fun n ↦
        continuousOn_const.mul ((hW.1.continuous.continuousOn.comp
          (continuousOn_const.div continuousOn_id fun x hx ↦ by
            dsimp; have : (1 : ℝ) ≤ x := ha1.trans hx.1; linarith)
          (fun _ _ ↦ Set.mem_univ _)).pow 2)
      have hcont : ContinuousOn (fun x : ℝ ↦
          ∑ n ∈ Finset.Icc 2 (Nat.floor (kappa h * b)),
            (c n / (n : ℝ)) * W ((n : ℝ) / x) ^ 2) (Set.Icc a b) := by
        induction Finset.Icc 2 (Nat.floor (kappa h * b)) using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert k t hk ih => simp only [Finset.sum_insert hk]; exact (hcont_term k).add ih
      exact (hcont.intervalIntegrable_of_Icc hab).congr fun x hx ↦
        (hCW_eq x (Set.uIoc_subset_uIcc hx)).symm
    set C_init : ℝ := |∫ x in (1 : ℝ)..X₁, (C_W x - S * K_W)|
    have hY₀_pos : 0 < 2 * (C_init + |S * K_W| * X₁ + 1) / δ := by positivity
    rw [Filter.eventually_atTop]
    refine ⟨max X₁ (2 * (C_init + |S * K_W| * X₁ + 1) / δ), fun y hy ↦ ?_⟩
    have hy_X₁ : X₁ ≤ y := (le_max_left _ _).trans hy
    have hy_pos : 0 < y := by linarith
    have hsplit : J_W y - S * K_W * (y - 1) =
        (∫ x in (1 : ℝ)..X₁, (C_W x - S * K_W)) + ∫ x in X₁..y, (C_W x - S * K_W) := by
      have h1 : (∫ x in (1 : ℝ)..y, C_W x) =
          (∫ x in (1 : ℝ)..X₁, C_W x) + ∫ x in X₁..y, C_W x :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hCW_int 1 X₁ le_rfl hX₁_ge1) (hCW_int X₁ y hX₁_ge1 hy_X₁)).symm
      have h2 : (∫ x in (1 : ℝ)..X₁, (C_W x - S * K_W)) =
          (∫ x in (1 : ℝ)..X₁, C_W x) - S * K_W * (X₁ - 1) := by
        rw [intervalIntegral.integral_sub (hCW_int 1 X₁ le_rfl hX₁_ge1) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]; ring
      have h3 : (∫ x in X₁..y, (C_W x - S * K_W)) =
          (∫ x in X₁..y, C_W x) - S * K_W * (y - X₁) := by
        rw [intervalIntegral.integral_sub (hCW_int X₁ y hX₁_ge1 hy_X₁) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [show J_W y = ∫ x in (1 : ℝ)..y, C_W x from rfl, h1, h2, h3]; ring
    have htail_le : |∫ x in X₁..y, (C_W x - S * K_W)| ≤ (δ / 2) * (y - X₁) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ ↦ C_W x - S * K_W) (C := δ / 2) (a := X₁) (b := y) fun x hx ↦ ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy_X₁)] at hnorm; exact hnorm
      · rw [Set.uIoc_of_le hy_X₁] at hx
        have h := hX₀ x ((le_max_right 1 X₀).trans hx.1.le)
        rw [Real.dist_eq, sub_zero] at h; exact h.le
    have hnum_le : |J_W y - S * K_W * y| ≤ C_init + |S * K_W| * X₁ + (δ / 2) * y := by
      rw [show J_W y - S * K_W * y = (J_W y - S * K_W * (y - 1)) - S * K_W by ring]
      have hsk_le : |S * K_W| ≤ |S * K_W| * X₁ := by nlinarith [abs_nonneg (S * K_W)]
      calc |(J_W y - S * K_W * (y - 1)) - S * K_W|
          ≤ |J_W y - S * K_W * (y - 1)| + |S * K_W| := abs_sub _ _
        _ ≤ C_init + (δ / 2) * (y - X₁) + |S * K_W| := by
            rw [hsplit]
            linarith [abs_add_le (∫ x in (1 : ℝ)..X₁, (C_W x - S * K_W))
              (∫ x in X₁..y, (C_W x - S * K_W))]
        _ ≤ C_init + |S * K_W| * X₁ + (δ / 2) * y := by nlinarith
    rw [Real.dist_eq,
      show J_W y / y - S * K_W = (J_W y - S * K_W * y) / y by field_simp [hy_pos.ne'],
      abs_div, abs_of_pos hy_pos, div_lt_iff₀ hy_pos]
    have hy_big : 2 * (C_init + |S * K_W| * X₁ + 1) / δ ≤ y := (le_max_right _ _).trans hy
    have h1 : C_init + |S * K_W| * X₁ + 1 ≤ (δ / 2) * y := by
      rw [div_le_iff₀ hδ] at hy_big; linarith
    linarith
  -- Combine sandwich with `J_W y / y → S * K_W` and `1 < K_W / M_W < lam`
  have hJW_lam_asymp : Tendsto (fun y : ℝ ↦ J_W (y / lam) / (M_W * y)) atTop
      (𝓝 (S * (K_W / M_W) / lam)) := by
    have hcomp : Tendsto (fun y : ℝ ↦ J_W (y / lam) / (y / lam)) atTop (𝓝 (S * K_W)) :=
      hJW_asymp.comp (tendsto_id.atTop_mul_const (inv_pos.mpr (by linarith : 0 < lam)))
    have hlim : Tendsto (fun y : ℝ ↦ (J_W (y / lam) / (y / lam)) / (lam * M_W)) atTop
        (𝓝 (S * (K_W / M_W) / lam)) := by
      convert hcomp.div_const (lam * M_W) using 2; ring
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    field_simp [hy.ne', (by linarith : lam ≠ 0), hM_pos.ne']
  have hJW_top_asymp : Tendsto (fun y : ℝ ↦ J_W y / (M_W * y)) atTop (𝓝 (S * (K_W / M_W))) := by
    have hlim : Tendsto (fun y : ℝ ↦ (J_W y / y) / M_W) atTop (𝓝 (S * (K_W / M_W))) := by
      convert hJW_asymp.div_const M_W using 2; ring
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    field_simp [hy.ne', hM_pos.ne']
  have hev_lo := (Metric.tendsto_nhds.mp hJW_lam_asymp) (ε / 4) (by linarith)
  have hev_hi := (Metric.tendsto_nhds.mp hJW_top_asymp) (ε / 4) (by linarith)
  filter_upwards [hev_lo, hev_hi, eventually_gt_atTop (lam ^ 2)] with y hlo hhi hy_lam2
  have hy_pos : 0 < y := by nlinarith
  have hMy_pos : 0 < M_W * y := mul_pos hM_pos hy_pos
  obtain ⟨hJW_lo, hJW_hi⟩ := hsandwich y hy_lam2
  rw [Real.dist_eq, abs_lt] at hlo hhi
  have hAy_lo : J_W (y / lam) / (M_W * y) ≤ A y / y := by
    have h1 := div_le_div_of_nonneg_right hJW_lo hMy_pos.le
    have h2 : M_W * A y / (M_W * y) = A y / y := by field_simp [hM_pos.ne', hy_pos.ne']
    linarith
  have hAy_hi : A y / y ≤ J_W y / (M_W * y) := by
    have h1 := div_le_div_of_nonneg_right hJW_hi hMy_pos.le
    have h2 : M_W * A y / (M_W * y) = A y / y := by field_simp [hM_pos.ne', hy_pos.ne']
    linarith
  have hS_lo : S - ε / 4 ≤ S * (K_W / M_W) / lam := by
    have hKM_ge1 : 1 ≤ K_W / M_W := hKM_gt1.le
    have h1 : S ≤ S * (K_W / M_W) := by nlinarith
    have h2 : S / lam ≤ S * (K_W / M_W) / lam := div_le_div_of_nonneg_right h1 (by linarith)
    have h3 : S - S / lam = S * (lam - 1) / lam := by field_simp [(by linarith : lam ≠ 0)]
    have h4 : S * (lam - 1) / lam ≤ (lam - 1) * (S + 1) := by
      have hnn : 0 ≤ (lam - 1) * (S + 1) := by positivity
      rw [div_le_iff₀ (by linarith : 0 < lam)]; nlinarith
    linarith
  have hS_hi : S * (K_W / M_W) ≤ S + ε / 4 := by
    have h1 : S * (K_W / M_W) ≤ S * lam := mul_le_mul_of_nonneg_left hKM_lt_lam.le hS
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_lt,
    show (A y - S * y) / y = A y / y - S by field_simp [hy_pos.ne'] ]
  exact ⟨by linarith, by linarith⟩


end Papers.arxiv_2610_32672
