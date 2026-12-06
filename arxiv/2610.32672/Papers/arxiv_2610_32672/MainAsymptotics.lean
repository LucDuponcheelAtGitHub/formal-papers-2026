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

public import Papers.arxiv_2610_32672.Unsmoothing

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deduction of Prime-Pair Asymptotics from Localized Correlation Estimates (§1 and §7)

This module formalizes the deduction of `Theorem \ref{thm:main}` (`(1.1)`--`(1.2)`) and
`Corollary \ref{cor:series}` (`(1.9)`) of SeungJu Lee, *The Hardy--Littlewood asymptotic for
prime pairs of fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`)
from the localized correlation asymptotic of `Theorem \ref{thm:smoothed}` and
`Lemma \ref{lem:unsmooth}`.

## Main declarations

- `Papers.«arxiv-2610.32672».primePairVonMangoldtSum_asymptotic_of_localized`,
  `Papers.«arxiv-2610.32672».primePairLogSum_asymptotic_of_localized`,
  `Papers.«arxiv-2610.32672».primePairCount_asymptotic_of_localized`: `Theorem \ref{thm:main}`
  (`(1.1)`--`(1.2)`).
- `Papers.«arxiv-2610.32672».primePairWeightedSeries_asymptotic_of_localized`,
  `Papers.«arxiv-2610.32672».primePairWeightedSeries_eventually_ge_of_localized`:
  `Corollary \ref{cor:series}` (`(1.9)`).

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 1
  (`\label{sec:main}`, `Theorem \ref{thm:main}`, `Corollary \ref{cor:series}`) and
  Section 7 (`\label{sec:unsmoothing}`, proofs of `Theorem \ref{thm:main}` and
  `Corollary \ref{cor:series}`).

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

namespace Papers.arxiv_2610_32672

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

/-! ### `Theorem \ref{thm:main}` (`(1.1)`--`(1.2)`) and `Corollary \ref{cor:series}` (`(1.9)`) -/

private lemma singularSeries_nonneg (k : ℕ) : 0 ≤ singularSeries k := by
  rw [singularSeries_def]
  split_ifs with hk
  · refine mul_nonneg (mul_nonneg (by norm_num) ?_) ?_
    · rw [twinPrimeConst_def]
      refine tprod_nonneg fun p ↦ ?_
      rw [twinPrimeEulerFactor_def]
      split_ifs with hp
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hsq
        linarith
      · exact zero_le_one
    · refine Finset.prod_nonneg fun p hp ↦ ?_
      have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

private lemma sum_Icc_one_eq_Icc_two {N : ℕ} (hN : 1 ≤ N) (g : ℕ → ℝ) (hg1 : g 1 = 0) :
    ∑ n ∈ Finset.Icc 1 N, g n = ∑ n ∈ Finset.Icc 2 N, g n := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩), hg1, zero_add]
  congr 1; ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

/-- **Theorem 1.1 (`(1.1)`)**: if `∑_{n ≥ 1} (Λ(n) Λ(n + h) / n) W(n / x)^2` converges to
`𝔖(h) ∫ W^2 du / u` for every real `W ∈ C_c^∞((1, κ_h))`, then
`∑_{n ≤ x} Λ(n) Λ(n + h) = 𝔖(h) x + o(x)`. -/
theorem primePairVonMangoldtSum_asymptotic_of_localized {h : ℕ} (hh : 1 ≤ h)
    (hsmooth : ∀ W : ℝ → ℝ, IsSmoothCompactWeight h W →
      Tendsto (fun x : ℝ ↦
        smoothedVonMangoldtSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦
      (primePairVonMangoldtSum h x - singularSeries h * x) / x) atTop (𝓝 0) := by
  have hunsmooth := tendsto_sum_div_self_of_smoothed_asymptotic hh
    (c := fun n ↦ Λ n * Λ (n + h))
    (fun _ _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
    (singularSeries_nonneg h)
    (fun W hW ↦ (hsmooth W hW).congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [smoothedVonMangoldtSum_def]; congr 1
      have h1 : 1 ≤ Nat.floor (kappa h * x) :=
        Nat.le_floor (by have := one_lt_kappa hh; push_cast; nlinarith)
      exact sum_Icc_one_eq_Icc_two h1 _ (by simp)))
  refine hunsmooth.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [primePairVonMangoldtSum_def,
    sum_Icc_one_eq_Icc_two (Nat.le_floor (by exact_mod_cast hx.le)) _ (by simp)]

/-- **Theorem 1.1 (`(1.2)`, `A_h(x)`)**: under the localized asymptotic of
`Theorem \ref{thm:smoothed}`, `A_h(x) = ∑_{p ≤ x, p + h prime} log p log(p + h) = 𝔖(h) x + o(x)`. -/
theorem primePairLogSum_asymptotic_of_localized {h : ℕ} (hh : 1 ≤ h)
    (hsmooth : ∀ W : ℝ → ℝ, IsSmoothCompactWeight h W →
      Tendsto (fun x : ℝ ↦
        smoothedPrimePairSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦
      (primePairLogSum h x - singularSeries h * x) / x) atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun n ↦ if Nat.Prime n ∧ Nat.Prime (n + h) then
    Real.log n * Real.log (n + h) else 0
  have hc_nn : ∀ n : ℕ, 2 ≤ n → 0 ≤ c n := fun n _ ↦ by
    dsimp only [c]; split_ifs with hp
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le))
        (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le))
    · exact le_rfl
  have hunsmooth := tendsto_sum_div_self_of_smoothed_asymptotic hh hc_nn (singularSeries_nonneg h)
    (fun W hW ↦ (hsmooth W hW).congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [smoothedPrimePairSum_def, Finset.sum_filter]
      have h1 : 1 ≤ Nat.floor (kappa h * x) :=
        Nat.le_floor (by have := one_lt_kappa hh; push_cast; nlinarith)
      rw [sum_Icc_one_eq_Icc_two h1 _ (by simp [Nat.not_prime_one])]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [c]; split_ifs <;> ring))
  refine hunsmooth.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [primePairLogSum_def, Finset.sum_filter,
    sum_Icc_one_eq_Icc_two (Nat.le_floor (by exact_mod_cast hx.le)) _ (by simp [Nat.not_prime_one])]

private lemma primePairCount_eventually_lower {h : ℕ} {S ε : ℝ} (hε : 0 < ε)
    (hAh : ∀ᶠ x : ℝ in atTop, |(primePairLogSum h x - S * x) / x| < min (ε / 6) 1) :
    ∀ᶠ x : ℝ in atTop, S - ε / 2 ≤ primePairCount h x * (Real.log x) ^ 2 / x := by
  rw [Filter.eventually_atTop] at hAh ⊢
  obtain ⟨X₀, hX₀⟩ := hAh
  refine ⟨max X₀ (max 4 (12 * (h : ℝ) * (S + 2) / ε + 4)), fun x hx ↦ ?_⟩
  have hx_X₀ : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx4 : 4 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_big : 12 * (h : ℝ) * (S + 2) / ε + 4 ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt hx_pos).mpr (by linarith)
  have hAh_bd : |primePairLogSum h x - S * x| ≤ min (ε / 6) 1 * x := by
    have h := hX₀ x hx_X₀; rw [abs_div, abs_of_pos hx_pos, div_lt_iff₀ hx_pos] at h; exact h.le
  have hAh_lb : (S - ε / 6) * x ≤ primePairLogSum h x := by
    have := (abs_le.mp hAh_bd).1; have : min (ε / 6) 1 ≤ ε / 6 := min_le_left _ _; nlinarith
  set P_all := (Finset.Icc 1 (Nat.floor x)).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h))
  have hAh_le_pi : primePairLogSum h x ≤
      primePairCount h x * (Real.log x * Real.log (x + (h : ℝ))) := by
    rw [primePairLogSum_def, primePairCount_def]
    calc ∑ n ∈ P_all, Real.log n * Real.log (n + h)
        ≤ ∑ _n ∈ P_all, Real.log x * Real.log (x + (h : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨hn_icc, hp1, hp2⟩ := Finset.mem_filter.mp hn
          have hn_le_x : (n : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_icc).2).trans (Nat.floor_le hx_pos.le)
          exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hp1.pos) hn_le_x)
            (Real.log_le_log (by exact_mod_cast hp2.pos) (by linarith))
            (Real.log_nonneg (by exact_mod_cast hp2.pos)) (by linarith)
      _ = (P_all.card : ℝ) * (Real.log x * Real.log (x + (h : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlog_xh : Real.log (x + (h : ℝ)) ≤ Real.log x + (h : ℝ) / x := by
    have h1 : Real.log ((x + (h : ℝ)) / x) ≤ (x + (h : ℝ)) / x - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hx_pos.ne'] at h1
    have h2 : (x + (h : ℝ)) / x - 1 = (h : ℝ) / x := by field_simp [hx_pos.ne']; ring
    linarith
  have hpi_nn : 0 ≤ primePairCount h x := by
    rw [primePairCount_def]; exact Nat.cast_nonneg _
  have h1 : (S - ε / 6) * x ≤
      primePairCount h x * (Real.log x * (Real.log x + (h : ℝ) / x)) := by
    calc (S - ε / 6) * x ≤ primePairLogSum h x := hAh_lb
      _ ≤ primePairCount h x * (Real.log x * Real.log (x + (h : ℝ))) := hAh_le_pi
      _ ≤ primePairCount h x * (Real.log x * (Real.log x + (h : ℝ) / x)) := by gcongr
  have h2 : (S - ε / 6) * (Real.log x / (Real.log x + (h : ℝ) / x)) ≤
      primePairCount h x * (Real.log x) ^ 2 / x := by
    have hden_pos : 0 < Real.log x + (h : ℝ) / x := by positivity
    have hlogx_nn : 0 ≤ Real.log x := by linarith
    rw [le_div_iff₀ hx_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg hlogx_nn hden_pos.le)
    have hrew_r : primePairCount h x * (Real.log x * (Real.log x + (h : ℝ) / x)) *
        (Real.log x / (Real.log x + (h : ℝ) / x)) = primePairCount h x * (Real.log x) ^ 2 := by
      field_simp [hden_pos.ne']
    have hrew_l : (S - ε / 6) * x * (Real.log x / (Real.log x + (h : ℝ) / x)) =
        (S - ε / 6) * (Real.log x / (Real.log x + (h : ℝ) / x)) * x := by ring
    linarith
  have hratio : S - ε / 2 ≤ (S - ε / 6) * (Real.log x / (Real.log x + (h : ℝ) / x)) := by
    rcases le_or_gt (S - ε / 6) 0 with hneg | hpos
    · have hr1 : Real.log x / (Real.log x + (h : ℝ) / x) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) h) hx_pos.le]
      nlinarith
    · have hden_pos : 0 < Real.log x + (h : ℝ) / x := by positivity
      rw [← mul_div_assoc, le_div_iff₀ hden_pos]
      have hh_le : (S - ε / 6) * ((h : ℝ) / x) ≤ (ε / 3) * Real.log x := by
        have h1 : 12 * (h : ℝ) * (S + 2) ≤ ε * x := by
          have := (div_le_iff₀ hε).mp (by linarith : 12 * (h : ℝ) * (S + 2) / ε ≤ x); linarith
        have h2 : (S - ε / 6) * (h : ℝ) ≤ (S + 2) * (h : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg h)
        rw [mul_div_assoc', div_le_iff₀ hx_pos]
        calc (S - ε / 6) * (h : ℝ) ≤ (S + 2) * (h : ℝ) := h2
          _ ≤ (1 / 12 : ℝ) * (ε * x) := by linarith
          _ = (ε / 12) * x := by ring
          _ ≤ ((ε / 3) * Real.log x) * x :=
              mul_le_mul_of_nonneg_right (by nlinarith) hx_pos.le
      have hsub_le : (S - ε / 2) * ((h : ℝ) / x) ≤ (S - ε / 6) * ((h : ℝ) / x) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg h) hx_pos.le)
      calc (S - ε / 2) * (Real.log x + (h : ℝ) / x)
          = (S - ε / 6) * Real.log x - (ε / 3) * Real.log x + (S - ε / 2) * ((h : ℝ) / x) := by ring
        _ ≤ (S - ε / 6) * Real.log x - (S - ε / 6) * ((h : ℝ) / x) +
              (S - ε / 6) * ((h : ℝ) / x) := by
            linarith [neg_mul (S - ε / 6) ((h : ℝ) / x), neg_mul (ε / 3) (Real.log x)]
        _ = (S - ε / 6) * Real.log x := by ring
  linarith

private lemma primePairCount_eventually_upper {h : ℕ} {S ε : ℝ} (hS_nn : 0 ≤ S) (hε : 0 < ε)
    (hAh : ∀ᶠ x : ℝ in atTop, |(primePairLogSum h x - S * x) / x| < min (ε / 6) 1) :
    ∀ᶠ x : ℝ in atTop, primePairCount h x * (Real.log x) ^ 2 / x < S + ε := by
  set η : ℝ := min (1 / 4 : ℝ) (ε / (12 * (S + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : η * (S + 1) ≤ ε / 12 := by
    calc η * (S + 1) ≤ (ε / (12 * (S + 1))) * (S + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 12 := by field_simp [(by positivity : S + 1 ≠ 0)]
  have hS_upper : S / (1 - η) ^ 2 ≤ S + ε / 3 := by
    have h1m_sq : (1 / 2 : ℝ) ≤ (1 - η) ^ 2 := by nlinarith
    have hden0 : (1 - η) ^ 2 ≠ 0 := by positivity
    have hrew : S / (1 - η) ^ 2 - S = S * (1 - (1 - η) ^ 2) / (1 - η) ^ 2 := by
      calc S / (1 - η) ^ 2 - S = (S - S * (1 - η) ^ 2) / (1 - η) ^ 2 := by
            rw [sub_div, mul_div_cancel_right₀ _ hden0]
        _ = S * (1 - (1 - η) ^ 2) / (1 - η) ^ 2 := by ring
    have hnum : S * (1 - (1 - η) ^ 2) ≤ 2 * η * S := by nlinarith [sq_nonneg η]
    have hdiv : S * (1 - (1 - η) ^ 2) / (1 - η) ^ 2 ≤ 4 * η * S := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hpow_log : Tendsto (fun x : ℝ ↦ x ^ (-η) * (Real.log x) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ ((4 / η) * x ^ (-(η / 4))) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (4 / η) * x ^ (-(η / 4))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < η / 4)).const_mul (4 / η)
      simpa using h0.pow 2
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (sq_nonneg _))]
    have hlog_le : Real.log x ≤ (4 / η) * x ^ (η / 4) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (η / 4))
      rw [Real.log_rpow hx_pos] at h
      calc Real.log x = (4 / η) * ((η / 4) * Real.log x) := by field_simp [hη_pos.ne']
        _ ≤ (4 / η) * x ^ (η / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc x ^ (-η) * (Real.log x) ^ 2
        ≤ x ^ (-η) * ((4 / η) * x ^ (η / 4)) ^ 2 := by
          gcongr; exact Real.log_nonneg (by linarith)
      _ = ((4 / η) * x ^ (-(η / 4))) ^ 2 := by
          have hp : x ^ (-η) * (x ^ (η / 4)) ^ 2 = (x ^ (-(η / 4))) ^ 2 := by
            rw [← Real.rpow_natCast (x ^ (η / 4)) 2, ← Real.rpow_natCast (x ^ (-(η / 4))) 2,
              ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
            congr 1; ring
          calc x ^ (-η) * ((4 / η) * x ^ (η / 4)) ^ 2
              = (4 / η) ^ 2 * (x ^ (-η) * (x ^ (η / 4)) ^ 2) := by ring
            _ = (4 / η) ^ 2 * (x ^ (-(η / 4))) ^ 2 := by rw [hp]
            _ = ((4 / η) * x ^ (-(η / 4))) ^ 2 := by ring
  have hev_pl := (Metric.tendsto_nhds.mp hpow_log) (ε / 3) (by linarith)
  filter_upwards [hAh, hev_pl, eventually_ge_atTop (4 : ℝ)] with x hAh_x hpl hx4
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hAh_bd : |primePairLogSum h x - S * x| ≤ min (ε / 6) 1 * x := by
    rw [abs_div, abs_of_pos hx_pos, div_lt_iff₀ hx_pos] at hAh_x; exact hAh_x.le
  have hAh_ub : primePairLogSum h x ≤ (S + ε / 6) * x := by
    have := (abs_le.mp hAh_bd).2; have : min (ε / 6) 1 ≤ ε / 6 := min_le_left _ _; nlinarith
  set P_all := (Finset.Icc 1 (Nat.floor x)).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h))
  set M_cut : ℕ := Nat.floor (x ^ (1 - η))
  set P_lo := P_all.filter (fun n ↦ n ≤ M_cut)
  set P_hi := P_all.filter (fun n ↦ ¬ n ≤ M_cut)
  have hcard_split : P_all.card = P_lo.card + P_hi.card := by
    have hsum :=
      (Finset.sum_filter_add_sum_filter_not P_all (fun n ↦ n ≤ M_cut) (fun _ ↦ (1 : ℕ))).symm
    simpa [P_lo, P_hi] using hsum
  have hPlo_le : (P_lo.card : ℝ) ≤ x ^ (1 - η) := by
    have hsub : P_lo ⊆ Finset.Icc 1 M_cut := fun n hn ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hn).1).1).1, (Finset.mem_filter.mp hn).2⟩
    have hcard_icc : (Finset.Icc 1 M_cut).card = M_cut := by
      have heq_range : Finset.Icc 1 M_cut = (Finset.range M_cut).image (fun k ↦ k + 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [heq_range, Finset.card_image_of_injective _ (add_left_injective 1), Finset.card_range]
    exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq hcard_icc)).trans
      (Nat.floor_le (Real.rpow_nonneg hx_pos.le _))
  have hPhi_le : (P_hi.card : ℝ) * ((1 - η) * Real.log x) ^ 2 ≤ primePairLogSum h x := by
    rw [primePairLogSum_def]
    calc (P_hi.card : ℝ) * ((1 - η) * Real.log x) ^ 2
        = ∑ _n ∈ P_hi, ((1 - η) * Real.log x) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ P_hi, Real.log n * Real.log (n + h) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨hn_all, hn_gt_cut⟩ := Finset.mem_filter.mp hn
          obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hn_all
          have hn_gt_rpow : x ^ (1 - η) < (n : ℝ) := by
            by_contra hle; push Not at hle; exact hn_gt_cut (Nat.le_floor hle)
          have hlog_n : (1 - η) * Real.log x ≤ Real.log n := by
            rw [← Real.log_rpow hx_pos]
            exact Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hn_gt_rpow.le
          have hlog_nh : (1 - η) * Real.log x ≤ Real.log (n + h) :=
            hlog_n.trans (Real.log_le_log (Nat.cast_pos.mpr hp1.pos)
              (by linarith [Nat.cast_nonneg (α := ℝ) h]))
          calc ((1 - η) * Real.log x) ^ 2
              = ((1 - η) * Real.log x) * ((1 - η) * Real.log x) := by ring
            _ ≤ Real.log n * Real.log (n + h) :=
              mul_le_mul hlog_n hlog_nh (mul_nonneg (by linarith) hlogx_nn)
                (Real.log_nonneg (by exact_mod_cast hp1.pos))
      _ ≤ ∑ n ∈ P_all, Real.log n * Real.log (n + h) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦ by
            obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hn
            exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp1.pos))
              (Real.log_nonneg (by exact_mod_cast hp2.pos))
  rw [primePairCount_def, hcard_split, Nat.cast_add, add_mul, add_div]
  have h1_part : (P_lo.card : ℝ) * (Real.log x) ^ 2 / x < ε / 3 := by
    have hpow_eq : x ^ (1 - η) / x = x ^ (-η) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx_pos]; congr 1; ring
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (sq_nonneg _))] at hpl
    calc (P_lo.card : ℝ) * (Real.log x) ^ 2 / x
        ≤ x ^ (1 - η) * (Real.log x) ^ 2 / x := by gcongr
      _ = (x ^ (1 - η) / x) * (Real.log x) ^ 2 := by ring
      _ = x ^ (-η) * (Real.log x) ^ 2 := by rw [hpow_eq]
      _ < ε / 3 := hpl
  have h2_part : (P_hi.card : ℝ) * (Real.log x) ^ 2 / x ≤ S + 2 * ε / 3 := by
    have h1m_pos : 0 < (1 - η) ^ 2 := by nlinarith
    have h2m : (1 / 2 : ℝ) ≤ (1 - η) ^ 2 := by nlinarith
    have hrew : ((1 - η) * Real.log x) ^ 2 = (1 - η) ^ 2 * (Real.log x) ^ 2 := by ring
    rw [hrew] at hPhi_le
    generalize (P_hi.card : ℝ) = c_hi at hPhi_le ⊢
    have hmul : c_hi * (Real.log x) ^ 2 ≤ (S + ε / 6) * x / (1 - η) ^ 2 := by
      rw [le_div_iff₀ h1m_pos]; linarith [show c_hi * (Real.log x) ^ 2 * (1 - η) ^ 2 =
        c_hi * ((1 - η) ^ 2 * (Real.log x) ^ 2) by ring]
    have hdiv : c_hi * (Real.log x) ^ 2 / x ≤ (S + ε / 6) / (1 - η) ^ 2 := by
      rw [div_le_iff₀ hx_pos]; linarith [show (S + ε / 6) / (1 - η) ^ 2 * x =
        (S + ε / 6) * x / (1 - η) ^ 2 by ring]
    have heps_div : (ε / 6) / (1 - η) ^ 2 ≤ ε / 3 := by
      rw [div_le_iff₀ h1m_pos]
      have : (ε / 3) * (1 / 2) ≤ (ε / 3) * (1 - η) ^ 2 :=
        mul_le_mul_of_nonneg_left h2m (by linarith)
      linarith
    have hsum_div : (S + ε / 6) / (1 - η) ^ 2 = S / (1 - η) ^ 2 + (ε / 6) / (1 - η) ^ 2 :=
      add_div _ _ _
    linarith
  linarith

/-- **Theorem 1.1 (`(1.2)`, `π_h(x)`)**: `π_h(x) ~ 𝔖(h) x / (log x)^2`, formalized as
`π_h(x) (log x)^2 / x → 𝔖(h)` as `x → ∞`. -/
theorem primePairCount_asymptotic_of_localized {h : ℕ} (hh : 1 ≤ h)
    (hsmooth : ∀ W : ℝ → ℝ, IsSmoothCompactWeight h W →
      Tendsto (fun x : ℝ ↦
        smoothedPrimePairSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦
      primePairCount h x * (Real.log x) ^ 2 / x) atTop (𝓝 (singularSeries h)) := by
  have hAh := Metric.tendsto_nhds.mp (primePairLogSum_asymptotic_of_localized hh hsmooth)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_Ah : ∀ᶠ x : ℝ in atTop,
      |(primePairLogSum h x - singularSeries h * x) / x| < min (ε / 6) 1 := by
    filter_upwards [hAh (min (ε / 6) 1) (lt_min (by linarith) zero_lt_one)] with x hx
    simpa only [Real.dist_eq, sub_zero] using hx
  filter_upwards [primePairCount_eventually_lower hε hev_Ah,
    primePairCount_eventually_upper (singularSeries_nonneg h) hε hev_Ah] with x hlo hhi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### `Corollary \ref{cor:series}` (`(1.9)`) -/

private lemma primePairWeightedSeries_eq_integral_shifted {h : ℕ} {x : ℝ} (hx : 2 ≤ x) :
    primePairWeightedSeries h x =
      ∫ t in (2 : ℝ)..x, primePairLogSum h (t - (h : ℝ)) / t ^ 2 := by
  set S_x : Finset ℕ := (Finset.Icc 1 (Nat.floor x)).filter
    (fun n ↦ n + h ≤ Nat.floor x ∧ Nat.Prime n ∧ Nat.Prime (n + h))
  have hsum_eq : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      primePairLogSum h (t - (h : ℝ)) / t ^ 2 =
        ∑ n ∈ S_x, if (n : ℝ) + (h : ℝ) ≤ t then
          Real.log n * Real.log (n + h) / t ^ 2 else 0 := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    rw [primePairLogSum_def, Finset.sum_div]
    have hfilt_eq :
        (Finset.Icc 1 (Nat.floor (t - (h : ℝ)))).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h)) =
          S_x.filter (fun n : ℕ ↦ (n : ℝ) + (h : ℝ) ≤ t) := by
      ext n
      simp only [S_x, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hn1, hn_fl⟩, hp1, hp2⟩ ↦ ?_, fun ⟨⟨⟨hn1, _⟩, _, hp1, hp2⟩, hle⟩ ↦
        ⟨⟨hn1, Nat.le_floor (by linarith)⟩, hp1, hp2⟩⟩
      have hth_nn : 0 ≤ t - (h : ℝ) := by
        by_contra hlt; have := Nat.floor_of_nonpos (by linarith : t - (h : ℝ) ≤ 0); omega
      have hnh_le : (n : ℝ) + (h : ℝ) ≤ t := by
        have := (Nat.cast_le.mpr hn_fl).trans (Nat.floor_le hth_nn); linarith
      have hnx : n ≤ Nat.floor x := Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) h, ht.2])
      exact ⟨⟨⟨hn1, hnx⟩, Nat.le_floor (by push_cast; exact hnh_le.trans ht.2), hp1, hp2⟩,
        hnh_le⟩
    rw [hfilt_eq, Finset.sum_filter]
  rw [intervalIntegral.integral_congr hsum_eq]
  have hint_term : ∀ n ∈ S_x,
      IntervalIntegrable (fun t : ℝ ↦ if (n : ℝ) + (h : ℝ) ≤ t then
        Real.log n * Real.log (n + h) / t ^ 2 else 0) volume 2 x := by
    intro n _
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.log n * Real.log (n + h) / t ^ 2)
        (Set.Icc 2 x) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by
        have : (2 : ℝ) ≤ t := ht.1; positivity
    have hind_eq : (fun t : ℝ ↦ if (n : ℝ) + (h : ℝ) ≤ t then
        Real.log n * Real.log (n + h) / t ^ 2 else 0) =
        Set.indicator (Set.Ici ((n : ℝ) + (h : ℝ)))
          (fun t : ℝ ↦ Real.log n * Real.log (n + h) / t ^ 2) := by
      ext t; simp [Set.indicator_apply]
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr ?_
    rw [hind_eq]
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ici
  rw [intervalIntegral_sum_finset S_x _ 2 x hint_term, primePairWeightedSeries_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨_, hnh_x, hp1, _⟩ := Finset.mem_filter.mp hn
  have hnh_ge2 : (2 : ℝ) ≤ (n : ℝ) + (h : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hp1.two_le
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hnh_le_x : (n : ℝ) + (h : ℝ) ≤ x := by
    have : ((n + h : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := Nat.cast_le.mpr hnh_x
    push_cast at this; exact this.trans (Nat.floor_le (by linarith))
  have hcont_t2 : ContinuousOn (fun t : ℝ ↦ Real.log n * Real.log (n + h) / t ^ 2)
      (Set.Icc ((n : ℝ) + (h : ℝ)) x) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by
      have : (2 : ℝ) ≤ t := hnh_ge2.trans ht.1; positivity
  have hmem_uicc : (n : ℝ) + (h : ℝ) ∈ Set.uIcc (2 : ℝ) x := by
    rw [Set.uIcc_of_le hx]; exact ⟨hnh_ge2, hnh_le_x⟩
  have hsplit_int : (∫ t in (2 : ℝ)..x, if (n : ℝ) + (h : ℝ) ≤ t then
      Real.log n * Real.log (n + h) / t ^ 2 else 0) =
      ∫ t in ((n : ℝ) + (h : ℝ))..x, Real.log n * Real.log (n + h) / t ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (n : ℝ) + (h : ℝ))
      ((hint_term n hn).mono_set (Set.uIcc_subset_uIcc_left hmem_uicc))
      ((hint_term n hn).mono_set (Set.uIcc_subset_uIcc_right hmem_uicc))]
    have hleft : (∫ t in (2 : ℝ)..((n : ℝ) + (h : ℝ)), if (n : ℝ) + (h : ℝ) ≤ t then
        Real.log n * Real.log (n + h) / t ^ 2 else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hnh_ge2, MeasureTheory.integral_eq_zero_of_ae]
      have hne : {((n : ℝ) + (h : ℝ))}ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht ht_ne
      simp [not_le.mpr (lt_of_le_of_ne ht.2 ht_ne)]
    have hright : (∫ t in ((n : ℝ) + (h : ℝ))..x, if (n : ℝ) + (h : ℝ) ≤ t then
        Real.log n * Real.log (n + h) / t ^ 2 else 0) =
        ∫ t in ((n : ℝ) + (h : ℝ))..x, Real.log n * Real.log (n + h) / t ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hnh_le_x] at ht; simp [ht.1]
    rw [hleft, zero_add, hright]
  rw [hsplit_int]
  have hftc : ∀ t ∈ Set.uIcc ((n : ℝ) + (h : ℝ)) x,
      HasDerivAt (fun s : ℝ ↦ -(Real.log n * Real.log (n + h)) / s)
        (Real.log n * Real.log (n + h) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hnh_le_x] at ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    have hinv_t : HasDerivAt (fun s : ℝ ↦ -(Real.log n * Real.log (n + h)) * s⁻¹)
        (-(Real.log n * Real.log (n + h)) * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht0).const_mul (-(Real.log n * Real.log (n + h)))
    have hfun_eq : (fun s : ℝ ↦ -(Real.log n * Real.log (n + h)) / s) =
        (fun s : ℝ ↦ -(Real.log n * Real.log (n + h)) * s⁻¹) := by
      ext s; exact div_eq_mul_inv _ s
    rw [hfun_eq]; convert hinv_t using 1; field_simp [ht0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    (hcont_t2.intervalIntegrable_of_Icc hnh_le_x)]
  ring

/-- **Corollary 1.3 (`(1.9)`)**: `B_h(x) = 𝔖(h) log x + o(log x)` as `x → ∞`. -/
theorem primePairWeightedSeries_asymptotic_of_localized {h : ℕ} (hh : 1 ≤ h)
    (hsmooth : ∀ W : ℝ → ℝ, IsSmoothCompactWeight h W →
      Tendsto (fun x : ℝ ↦
        smoothedPrimePairSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦
      (primePairWeightedSeries h x - singularSeries h * Real.log x) / Real.log x)
      atTop (𝓝 0) := by
  have hAh := primePairLogSum_asymptotic_of_localized hh hsmooth
  set S : ℝ := singularSeries h
  have hAh_shift : Tendsto (fun t : ℝ ↦ (primePairLogSum h (t - (h : ℝ)) - S * t) / t)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦
        (primePairLogSum h (t - (h : ℝ)) - S * (t - (h : ℝ))) / (t - (h : ℝ))) atTop (𝓝 0) :=
      hAh.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun t : ℝ ↦ (t - (h : ℝ)) / t) atTop (𝓝 1) := by
      have heq : ∀ᶠ t : ℝ in atTop, (t - (h : ℝ)) / t = 1 - (h : ℝ) / t := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']
      rw [tendsto_congr' heq]
      have hdiv0 : Tendsto (fun t : ℝ ↦ (h : ℝ) / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
    have h3 : Tendsto (fun t : ℝ ↦ (-S * (h : ℝ)) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hprod : Tendsto (fun t : ℝ ↦
        (primePairLogSum h (t - (h : ℝ)) - S * (t - (h : ℝ))) / (t - (h : ℝ)) *
          ((t - (h : ℝ)) / t) + (-S * (h : ℝ)) / t) atTop (𝓝 0) := by
      simpa using (h1.mul h2).add h3
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop ((h : ℝ) + 1)] with t ht
    have ht0 : t ≠ 0 := by linarith
    have hth0 : t - (h : ℝ) ≠ 0 := by linarith
    field_simp [ht0, hth0]; ring
  rw [Metric.tendsto_nhds] at hAh_shift ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hAh_shift (ε / 3) (by linarith))
  set T₁ : ℝ := max 2 T₀
  have hT₁_ge2 : 2 ≤ T₁ := le_max_left 2 T₀
  have hAh_nn : ∀ u : ℝ, 0 ≤ primePairLogSum h u := fun u ↦ by
    rw [primePairLogSum_def]
    exact Finset.sum_nonneg fun n hn ↦ mul_nonneg
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hn).2.1.pos))
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hn).2.2.pos))
  have hAh_mono : Monotone (primePairLogSum h) := fun u v huv ↦ by
    rw [primePairLogSum_def, primePairLogSum_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun n hn _ ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_mono huv)⟩, hn.2⟩
    · obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hn
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp1.pos))
        (Real.log_nonneg (by exact_mod_cast hp2.pos))
  have hint_t2 : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ primePairLogSum h (t - (h : ℝ)) / t ^ 2) volume a b := by
    intro a b ha2 hab
    have hm : Measurable fun t : ℝ ↦ primePairLogSum h (t - (h : ℝ)) :=
      hAh_mono.measurable.comp (measurable_id.sub measurable_const)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
    refine (integrableOn_const (C := primePairLogSum h (b - (h : ℝ)) / 4)
      (hs := measure_Ioc_lt_top.ne)).mono' ((hm.div (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htb : t - (h : ℝ) ≤ b - (h : ℝ) := by linarith [ht.2]
    rw [Real.norm_of_nonneg (div_nonneg (hAh_nn _) (sq_nonneg t))]
    exact div_le_div₀ ((hAh_nn _).trans (hAh_mono htb))
      (hAh_mono htb) (by norm_num) (by nlinarith [ha2.trans ht.1.le])
  have hint_S_inv : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ S * t / t ^ 2) volume a b := fun a b ha2 hab ↦
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
      have : (2 : ℝ) ≤ t := ha2.trans ht.1; positivity).intervalIntegrable_of_Icc hab
  have hS_int_val : ∀ x : ℝ, T₁ ≤ x →
      (∫ t in T₁..x, S * t / t ^ 2) = S * (Real.log x - Real.log T₁) := by
    intro x hx
    have h0_not : (0 : ℝ) ∉ Set.uIcc T₁ x := by
      rw [Set.uIcc_of_le hx]; rintro ⟨h1, _⟩; linarith
    have heq : ∀ t ∈ Set.uIcc T₁ x, S * t / t ^ 2 = S * t⁻¹ := fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      field_simp [ht0]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      integral_inv h0_not, Real.log_div (by linarith : x ≠ 0) (by linarith : T₁ ≠ 0)]
  set C_init : ℝ := |(∫ t in (2 : ℝ)..T₁, primePairLogSum h (t - (h : ℝ)) / t ^ 2) -
    S * Real.log T₁|
  rw [Filter.eventually_atTop]
  refine ⟨max T₁ (Real.exp (2 * (C_init + 1) / ε)), fun x hx ↦ ?_⟩
  have hx_T₁ : T₁ ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsplit : primePairWeightedSeries h x - S * Real.log x =
      ((∫ t in (2 : ℝ)..T₁, primePairLogSum h (t - (h : ℝ)) / t ^ 2) - S * Real.log T₁) +
        ∫ t in T₁..x, (primePairLogSum h (t - (h : ℝ)) - S * t) / t ^ 2 := by
    rw [primePairWeightedSeries_eq_integral_shifted (hT₁_ge2.trans hx_T₁),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_t2 2 T₁ le_rfl hT₁_ge2) (hint_t2 T₁ x hT₁_ge2 hx_T₁)]
    have hsub : (∫ t in T₁..x, (primePairLogSum h (t - (h : ℝ)) - S * t) / t ^ 2) =
        (∫ t in T₁..x, primePairLogSum h (t - (h : ℝ)) / t ^ 2) -
          ∫ t in T₁..x, S * t / t ^ 2 := by
      simp_rw [sub_div]
      exact intervalIntegral.integral_sub (hint_t2 T₁ x hT₁_ge2 hx_T₁)
        (hint_S_inv T₁ x hT₁_ge2 hx_T₁)
    rw [hsub, hS_int_val x hx_T₁]; ring
  have htail_le : |∫ t in T₁..x, (primePairLogSum h (t - (h : ℝ)) - S * t) / t ^ 2| ≤
      (ε / 3) * Real.log x := by
    have hdom : ∀ t ∈ Set.uIoc T₁ x,
        ‖(primePairLogSum h (t - (h : ℝ)) - S * t) / t ^ 2‖ ≤ (ε / 3) * t⁻¹ := by
      intro t ht; rw [Set.uIoc_of_le hx_T₁] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h := hT₀ t ((le_max_right 2 T₀).trans ht.1.le)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos] at h
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos),
        div_le_iff₀ (sq_pos_of_pos ht_pos)]
      have hrew : (ε / 3) * t⁻¹ * t ^ 2 = (ε / 3) * t := by field_simp [ht_pos.ne']
      linarith
    have hint_dom : IntervalIntegrable (fun t : ℝ ↦ (ε / 3) * t⁻¹) volume T₁ x :=
      (continuousOn_const.mul (continuousOn_id.inv₀ fun t ht ↦ by
        dsimp; linarith [ht.1])).intervalIntegrable_of_Icc hx_T₁
    have hmono := intervalIntegral.norm_integral_le_of_norm_le hx_T₁
      (MeasureTheory.ae_of_all _ fun t ht ↦ hdom t (Set.uIoc_of_le hx_T₁ ▸ ht)) hint_dom
    have h0_not : (0 : ℝ) ∉ Set.uIcc T₁ x := by
      rw [Set.uIcc_of_le hx_T₁]; rintro ⟨h1, _⟩; linarith
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv h0_not, Real.log_div hx_pos.ne' (by linarith : T₁ ≠ 0)] at hmono
    have hlog_T₁_nn : 0 ≤ Real.log T₁ := Real.log_nonneg (by linarith)
    nlinarith
  have hlog_big : 2 * (C_init + 1) / ε ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr ((le_max_right _ _).trans hx)
  have hC_le : C_init ≤ (ε / 2) * Real.log x := by
    rw [div_le_iff₀ hε] at hlog_big; linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlogx_pos, div_lt_iff₀ hlogx_pos, hsplit]
  have htri := abs_add_le
    ((∫ t in (2 : ℝ)..T₁, primePairLogSum h (t - (h : ℝ)) / t ^ 2) - S * Real.log T₁)
    (∫ t in T₁..x, (primePairLogSum h (t - (h : ℝ)) - S * t) / t ^ 2)
  have heps_log : 0 < ε * Real.log x := mul_pos hε hlogx_pos
  linarith

/-- **Corollary 1.3 (lower bound)**: for every `c < 𝔖(h)` (in particular `0 < c < 𝔖(h)`),
`B_h(x) ≥ c log x` for all sufficiently large real `x`. -/
theorem primePairWeightedSeries_eventually_ge_of_localized {h : ℕ} (hh : 1 ≤ h)
    (hsmooth : ∀ W : ℝ → ℝ, IsSmoothCompactWeight h W →
      Tendsto (fun x : ℝ ↦
        smoothedPrimePairSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u) atTop (𝓝 0))
    {c : ℝ} (hc : c < singularSeries h) :
    ∀ᶠ x : ℝ in atTop, c * Real.log x ≤ primePairWeightedSeries h x := by
  have hasymp := primePairWeightedSeries_asymptotic_of_localized hh hsmooth
  have hev := (Metric.tendsto_nhds.mp hasymp) (singularSeries h - c) (sub_pos.mpr hc)
  filter_upwards [hev, eventually_gt_atTop (2 : ℝ)] with x hx hx2
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.dist_eq, sub_zero, abs_lt] at hx
  have h1 := (lt_div_iff₀ hlog_pos).mp hx.1
  linarith


end Papers.arxiv_2610_32672
