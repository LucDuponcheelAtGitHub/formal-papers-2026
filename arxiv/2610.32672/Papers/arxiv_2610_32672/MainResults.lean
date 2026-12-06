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

public import Papers.arxiv_2610_32672.CorrelationError
public import Papers.arxiv_2610_32672.MainAsymptotics
public import Papers.arxiv_2610_32672.NymanBeurling
public import Papers.arxiv_2610_32672.NymanBeurlingMellin

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Main Prime-Pair Asymptotics, RH Improvement, and Nyman--Beurling Consequences

This module assembles the headline results of SeungJu Lee, *The Hardy--Littlewood asymptotic for
prime pairs of fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`):

- Positivity of the twin-prime constant `C_2 > 0` and singular series `𝔖(h) > 0` (`§1`), plus
  non-vacuity witnesses for the standing parameter range and smooth compact weights.
- `Theorem \ref{thm:smoothed}` (`(1.5)`--`(1.7)`): quantitative smoothed correlation asymptotics
  for both `Λ(n) Λ(n + h)` and `log p log(p + h)`, with error `O_{h, W, ε}(x^{-Δ(ϑ) + ε})` under
  `Hypothesis \ref{hyp:ratios}` and `O_{h, W, ε}(x^{ϑ - 7/8 + ε})` when RH is also assumed (given
  both in zero-axiom `*_of_RH` form taking `(hRH : RiemannHypothesis)` explicitly and in headline
  form instantiating the registered RH megatheorem `PaperLib.RiemannZeta.riemannHypothesis`).
- `Theorem \ref{thm:main}` (`(1.3)`--`(1.4)`): Hardy--Littlewood asymptotics for
  `∑_{n ≤ x} Λ(n) Λ(n + h)`, `A_h(x)`, and `π_h(x)`.
- `Corollary \ref{cor:series}` (`(1.9)`): logarithmic asymptotic and eventual linear-in-log lower
  bound for `B_h(x)`.
- `Proposition \ref{prop:energy}` (`(8.9)`): conditional asymptotic and eventual linear lower bound
  for the second difference `F_x(h + 1) - 2 F_x(h) + F_x(h - 1)` of the Chebyshev increment energy.

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 1
  (`\label{thm:main}`, `\label{thm:smoothed}`, `\label{cor:series}`), Section 6.3
  (`\label{prop:localized-RH}`), Section 7 (`\label{sec:unsmoothing}`), and Section 8
  (`\label{prop:energy}`).

## Formalization notes

None.
-/

public section

open Complex Real Filter Set MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace Papers.arxiv_2610_32672

/-! ### Positivity of `C_2` and `𝔖(h)` (§1) -/

/-- Every local Euler factor of the twin-prime constant is strictly positive. -/
private lemma twinPrimeEulerFactor_pos (p : Nat.Primes) : 0 < twinPrimeEulerFactor p := by
  rw [twinPrimeEulerFactor_def]
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · exact zero_lt_one

/-- The Euler product for `C_2 = ∏_{p > 2} (1 - 1 / (p - 1)^2)` is multipliable with positive
value (`§1`, lines 85--86). -/
theorem twinPrimeConst_pos : 0 < twinPrimeConst := by
  rw [twinPrimeConst_def]
  have hsum_abs : Summable (fun p : Nat.Primes ↦ |twinPrimeEulerFactor p - 1|) := by
    have hinv_sq : Summable (fun p : Nat.Primes ↦ (4 : ℝ) / ((p : ℕ) : ℝ) ^ 2) := by
      have hnat : Summable (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ) ^ 2) := by
        simpa [div_eq_mul_inv] using
          (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (4 : ℝ)
      exact hnat.comp_injective Subtype.val_injective
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) hinv_sq
    rw [twinPrimeEulerFactor_def]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hle : ((p : ℝ) / 2) ≤ (p : ℝ) - 1 := by linarith
      have hsq : ((p : ℝ) / 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [show 1 - 1 / ((p : ℝ) - 1) ^ 2 - 1 = -(1 / ((p : ℝ) - 1) ^ 2) by ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hdiv
    · simp only [sub_self, abs_zero]
      positivity
  have hsum_log : Summable (fun p : Nat.Primes ↦ Real.log (twinPrimeEulerFactor p)) := by
    have hsum_norm : Summable (fun p : Nat.Primes ↦ ‖twinPrimeEulerFactor p - 1‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    exact Real.summable_log_one_add_of_summable
      (by simpa [sub_eq_add_neg] using hsum_norm.of_norm)
      |> fun h ↦ by simpa [add_sub_cancel] using h
  have hhasProd : HasProd twinPrimeEulerFactor
      (Real.exp (∑' p : Nat.Primes, Real.log (twinPrimeEulerFactor p))) := by
    have h1 := hsum_log.hasSum.rexp
    refine h1.congr_fun fun p ↦ ?_
    exact (Real.exp_log (twinPrimeEulerFactor_pos p)).symm
  rw [hhasProd.tprod_eq]
  exact Real.exp_pos _

/-- For every positive even integer `h`, the Hardy--Littlewood singular series `𝔖(h)` is strictly
positive (`§1`, `(1.1)`). -/
theorem singularSeries_pos {h : ℕ} (hh : 1 ≤ h) (heven : Even h) :
    0 < singularSeries h := by
  rw [singularSeries_def]
  split_ifs with hcond
  · refine mul_pos (mul_pos (by norm_num) twinPrimeConst_pos) ?_
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    exact div_pos (by linarith) (by linarith)
  · exact absurd ⟨hh, heven⟩ hcond

/-! ### Non-Vacuity Witnesses and Numerical Examples (§1) -/

/-- Non-vacuity of `IsSmoothCompactWeight h`: for every `h ≥ 1`, there exists a real smooth
compactly supported test function `W ∈ C_c^∞((1, κ_h))` with strictly positive weighted `L²`
integral `∫_0^∞ W(u)^2 du / u > 0`. -/
theorem exists_smoothCompactWeight_nondegenerate {h : ℕ} (hh : 1 ≤ h) :
    ∃ W : ℝ → ℝ, IsSmoothCompactWeight h W ∧ 0 < ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u := by
  have hkh : 1 < kappa h := one_lt_kappa hh
  set c : ℝ := (1 + kappa h) / 2
  set R : ℝ := (kappa h - 1) / 3
  set r : ℝ := (kappa h - 1) / 6
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hrR : r < R := by dsimp only [r, R]; linarith
  let φ : ContDiffBump c := ⟨r, R, hr_pos, hrR⟩
  have htsupp : tsupport φ ⊆ Set.Ioo 1 (kappa h) := by
    intro u hu
    have hmem : u ∈ Metric.closedBall c R := φ.tsupport_eq ▸ hu
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
    dsimp only [c, R] at hmem
    exact ⟨by linarith, by linarith⟩
  have hW : IsSmoothCompactWeight h φ := ⟨φ.contDiff, φ.hasCompactSupport, htsupp⟩
  refine ⟨φ, hW, ?_⟩
  have hcont : ContinuousOn (fun u : ℝ ↦ (φ u) ^ 2 / u) (Set.Icc 1 (kappa h)) :=
    ContinuousOn.div (φ.continuous.continuousOn.pow 2) continuousOn_id fun u hu ↦ by
      have : (1 : ℝ) ≤ u := hu.1; linarith
  have hint_Ioc : IntegrableOn (fun u : ℝ ↦ (φ u) ^ 2 / u) (Set.Ioc 1 (kappa h)) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hIoi_eq : (∫ u in Set.Ioi (0 : ℝ), (φ u) ^ 2 / u) =
      ∫ u in Set.Ioc 1 (kappa h), (φ u) ^ 2 / u := by
    have hsub_oi : Set.Ioc 1 (kappa h) ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ zero_lt_one.trans hu.1
    rw [← Set.inter_eq_right.mpr hsub_oi, ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    by_cases hu : u ∈ Set.Ioc 1 (kappa h)
    · simp [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      have hnot : u ∉ tsupport φ := fun hmem ↦ hu ⟨(htsupp hmem).1, (htsupp hmem).2.le⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hIoi_eq]
  have hsub : Set.Ioc (c - r) (c + r) ⊆ Set.Ioc 1 (kappa h) := fun u hu ↦ by
    dsimp only [c, r] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hnonneg : ∀ u ∈ Set.Ioc 1 (kappa h), 0 ≤ (φ u) ^ 2 / u := fun u hu ↦
    div_nonneg (sq_nonneg _) (by linarith [hu.1])
  have hmono : (∫ u in Set.Ioc (c - r) (c + r), (φ u) ^ 2 / u) ≤
      ∫ u in Set.Ioc 1 (kappa h), (φ u) ^ 2 / u :=
    MeasureTheory.setIntegral_mono_set hint_Ioc
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)
      (Filter.Eventually.of_forall hsub)
  have hlower : (∫ u in Set.Ioc (c - r) (c + r), (1 / kappa h : ℝ)) ≤
      ∫ u in Set.Ioc (c - r) (c + r), (φ u) ^ 2 / u := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_Ioc.mono_set hsub) measurableSet_Ioc fun u hu ↦ ?_
    have hcb : u ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [φ.one_of_mem_closedBall hcb, one_pow]
    have hu_pos : 0 < u := by have := hsub hu; linarith [this.1]
    exact one_div_le_one_div_of_le hu_pos (hsub hu).2
  have hconst_pos : 0 < ∫ u in Set.Ioc (c - r) (c + r), (1 / kappa h : ℝ) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
    have hkh_pos : 0 < kappa h := by linarith
    exact mul_pos (by linarith) (div_pos one_pos hkh_pos)
  linarith

/-- Numerical example from `§1` (`ϑ = 1/2`): `Δ(1/2) = 11/80` and `7/8 - 1/2 = 3/8`. -/
theorem delta_one_half :
    delta (1 / 2) = 11 / 80 ∧ (1 / 2 : ℝ) < thetaStar ∧ (7 / 8 - 1 / 2 : ℝ) = 3 / 8 :=
  ⟨by rw [delta_def]; norm_num, half_lt_thetaStar, by norm_num⟩

/-- Numerical example from `§1` (`ϑ = 3/4`): `Δ(3/4) = 1/48` and `7/8 - 3/4 = 1/8`. -/
theorem delta_three_fourths :
    delta (3 / 4) = 1 / 48 ∧ (3 / 4 : ℝ) < thetaStar ∧ (7 / 8 - 3 / 4 : ℝ) = 1 / 8 := by
  refine ⟨by rw [delta_def]; norm_num, ?_, by norm_num⟩
  rw [thetaStar_def]
  have hsq : Real.sqrt 177 < 15 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Numerical example from `§1` (`ϑ = 4/5`): `Δ(4/5) = 1/880` and `7/8 - 4/5 = 3/40`. -/
theorem delta_four_fifths :
    delta (4 / 5) = 1 / 880 ∧ (4 / 5 : ℝ) < thetaStar ∧ (7 / 8 - 4 / 5 : ℝ) = 3 / 40 := by
  refine ⟨by rw [delta_def]; norm_num, ?_, by norm_num⟩
  rw [thetaStar_def]
  have hsq : Real.sqrt 177 < 67 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Joint non-vacuity witness for the standing parameters (`h = 2`, `ϑ = 1/2`, `ν = 1/4`,
`ε = 1/16`), nondegenerate test weight `W ∈ C_c^∞((1, κ_2))`, and positive singular series
`𝔖(2) > 0`. -/
theorem standing_parameters_nonvacuous :
    ∃ (h : ℕ) (ϑ ν ε : ℝ) (W : ℝ → ℝ),
      1 ≤ h ∧ Even h ∧ 0 < singularSeries h ∧
      (1 / 2 : ℝ) ≤ ϑ ∧ ϑ < thetaStar ∧ 0 < ν ∧ ν ≤ 1 / 4 ∧
      0 < ε ∧ ε < delta ϑ ∧ ε < 7 / 8 - ϑ ∧
      IsSmoothCompactWeight h W ∧ 0 < ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u := by
  obtain ⟨W, hW, hW_pos⟩ := exists_smoothCompactWeight_nondegenerate (h := 2) (by omega)
  refine ⟨2, 1 / 2, 1 / 4, 1 / 16, W, by omega, ⟨1, rfl⟩,
    singularSeries_pos (by omega) ⟨1, rfl⟩, le_rfl, half_lt_thetaStar,
    by norm_num, le_rfl, by norm_num, ?_, by norm_num, hW, hW_pos⟩
  rw [delta_one_half.1]; norm_num

/-! ### `Theorem \ref{thm:smoothed}` (`(1.5)`--`(1.7)`) and `Proposition \ref{prop:localized-RH}` -/

/-- **`Theorem \ref{thm:smoothed}` (`(1.5)`, von Mangoldt sum)**: under
`Hypothesis \ref{hyp:ratios}`, for every `h ≥ 1`, real `W ∈ C_c^∞((1, κ_h))`, and
`0 < ε < Δ(ϑ)`,
`∑_{n ≥ 1} (Λ(n) Λ(n + h) / n) W(n / x)^2 = 𝔖(h) ∫_0^∞ W(u)^2 du / u + O_{h, W, ε}(x^{-Δ(ϑ)+ε})`. -/
theorem theorem_smoothed_vonMangoldt {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < delta ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
        C * x ^ (-delta ϑ + ε) :=
  localized_vonMangoldt_correlation_asymptotic hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW hε_lo hε_hi

/-- **`Theorem \ref{thm:smoothed}` (`(1.5)` + `(1.7)`, prime-pair sum)**: under
`Hypothesis \ref{hyp:ratios}`, removing proper prime powers preserves the error
`O_{h, W, ε}(x^{-Δ(ϑ) + ε})` for `∑_{p, p + h prime} (log p log(p + h) / p) W(p / x)^2`. -/
theorem theorem_smoothed_primePair {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < delta ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedPrimePairSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
        C * x ^ (-delta ϑ + ε) := by
  have hloc := localized_vonMangoldt_correlation_asymptotic hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW
    hε_lo hε_hi
  have hγ : delta ϑ - ε < 1 / 2 := by
    have hlt := delta_lt_seven_eighths_sub hϑ_hi
    linarith
  have hloc' : ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
        C * x ^ (-(delta ϑ - ε)) := by
    simpa [neg_sub, sub_eq_add_neg, add_comm] using hloc
  simpa [neg_sub, sub_eq_add_neg, add_comm] using
    smoothed_primePair_asymptotic_of_localized hh hW hγ hloc'

/-- **`Theorem \ref{thm:smoothed}` (`(1.6)`, von Mangoldt sum, explicit-RH zero-axiom form)**:
assuming `Hypothesis \ref{hyp:ratios}` and `(hRH : RiemannHypothesis)`, for every
`0 < ε < 7/8 - ϑ`, the error improves to `O_{h, W, ε}(x^{ϑ - 7/8 + ε})`. -/
theorem theorem_smoothed_vonMangoldt_of_RH {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) (hRH : RiemannHypothesis)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
        C * x ^ (ϑ - 7 / 8 + ε) :=
  localized_vonMangoldt_correlation_asymptotic_of_RH hϑ_lo hϑ_hi hν_lo hν_hi hrat hRH hh hW
    hε_lo hε_hi

/-- **`Theorem \ref{thm:smoothed}` (`(1.6)` + `(1.7)`, prime-pair sum, explicit-RH zero-axiom
form)**: assuming `Hypothesis \ref{hyp:ratios}` and `(hRH : RiemannHypothesis)`, removing proper
prime powers preserves the improved error `O_{h, W, ε}(x^{ϑ - 7/8 + ε})`. -/
theorem theorem_smoothed_primePair_of_RH {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) (hRH : RiemannHypothesis)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedPrimePairSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
        C * x ^ (ϑ - 7 / 8 + ε) := by
  have hloc := localized_vonMangoldt_correlation_asymptotic_of_RH hϑ_lo hϑ_hi hν_lo hν_hi hrat hRH
    hh hW hε_lo hε_hi
  have hγ : 7 / 8 - ϑ - ε < 1 / 2 := by linarith
  have hloc' : ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
        C * x ^ (-(7 / 8 - ϑ - ε)) := by
    have hexp : -(7 / 8 - ϑ - ε) = ϑ - 7 / 8 + ε := by ring
    simpa only [hexp] using hloc
  have hres := smoothed_primePair_asymptotic_of_localized hh hW hγ hloc'
  have hexp : -(7 / 8 - ϑ - ε) = ϑ - 7 / 8 + ε := by ring
  simpa only [hexp] using hres

/-- **`Proposition \ref{prop:localized-RH}` (`(6.7)`, headline RH-megatheorem form)**: instantiating
the registered Riemann Hypothesis megatheorem `PaperLib.RiemannZeta.riemannHypothesis` in
`localized_vonMangoldt_correlation_asymptotic_of_RH`. -/
theorem proposition_localized_RH {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {V : ℝ → ℝ} (hV : IsSmoothCompactWeight h V)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h V x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), V u ^ 2 / u| ≤
        C * x ^ (ϑ - 7 / 8 + ε) :=
  localized_vonMangoldt_correlation_asymptotic_of_RH hϑ_lo hϑ_hi hν_lo hν_hi hrat
    PaperLib.RiemannZeta.riemannHypothesis hh hV hε_lo hε_hi

/-- **`Theorem \ref{thm:smoothed}` (`(1.6)`, von Mangoldt sum, headline RH-megatheorem form)**:
instantiating the registered Riemann Hypothesis megatheorem
`PaperLib.RiemannZeta.riemannHypothesis` in `theorem_smoothed_vonMangoldt_of_RH`. -/
theorem theorem_smoothed_vonMangoldt_RH {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedVonMangoldtSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
        C * x ^ (ϑ - 7 / 8 + ε) :=
  theorem_smoothed_vonMangoldt_of_RH hϑ_lo hϑ_hi hν_lo hν_hi hrat
    PaperLib.RiemannZeta.riemannHypothesis hh hW hε_lo hε_hi

/-- **`Theorem \ref{thm:smoothed}` (`(1.6)` + `(1.7)`, prime-pair sum, headline RH-megatheorem
form)**: instantiating the registered Riemann Hypothesis megatheorem
`PaperLib.RiemannZeta.riemannHypothesis` in `theorem_smoothed_primePair_of_RH`. -/
theorem theorem_smoothed_primePair_RH {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |smoothedPrimePairSum h W x -
          singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u| ≤
        C * x ^ (ϑ - 7 / 8 + ε) :=
  theorem_smoothed_primePair_of_RH hϑ_lo hϑ_hi hν_lo hν_hi hrat
    PaperLib.RiemannZeta.riemannHypothesis hh hW hε_lo hε_hi

/-! ### `Theorem \ref{thm:main}` (`(1.3)`--`(1.4)`) and `Corollary \ref{cor:series}` (`(1.9)`) -/

private lemma tendsto_zero_of_neg_rpow_bound {f : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → |f x| ≤ C * x ^ (-γ)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, x₀, _, _, hb⟩ := hbound
  have hrpow : Tendsto (fun x : ℝ ↦ C * x ^ (-γ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (-γ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hγ
    simpa using h0.const_mul C
  refine squeeze_zero_norm' ?_ hrpow
  filter_upwards [eventually_ge_atTop x₀] with x hx
  simpa only [Real.norm_eq_abs] using hb x hx

/-- **`Theorem \ref{thm:main}` (`(1.3)`, von Mangoldt correlation sum)**: under
`Hypothesis \ref{hyp:ratios}`, `∑_{n ≤ x} Λ(n) Λ(n + h) = 𝔖(h) x + o(x)` as `x → ∞`. -/
theorem theorem_main_vonMangoldt {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun x : ℝ ↦
      (primePairVonMangoldtSum h x - singularSeries h * x) / x) atTop (𝓝 0) := by
  refine primePairVonMangoldtSum_asymptotic_of_localized hh fun W hW ↦ ?_
  have hδ : 0 < delta ϑ := delta_pos hϑ_hi
  have hbound := theorem_smoothed_vonMangoldt hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW
    (ε := delta ϑ / 2) (by linarith) (by linarith)
  refine tendsto_zero_of_neg_rpow_bound (γ := delta ϑ / 2) (by linarith) ?_
  have hexp : -(delta ϑ / 2) = -delta ϑ + delta ϑ / 2 := by ring
  simpa only [hexp] using hbound

private lemma smoothed_primePair_tendsto_zero {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) :
    Tendsto (fun x : ℝ ↦ smoothedPrimePairSum h W x -
        singularSeries h * ∫ u in Set.Ioi (0 : ℝ), W u ^ 2 / u)
      atTop (𝓝 0) := by
  have hδ : 0 < delta ϑ := delta_pos hϑ_hi
  have hbound := theorem_smoothed_primePair hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW
    (ε := delta ϑ / 2) (by linarith) (by linarith)
  refine tendsto_zero_of_neg_rpow_bound (γ := delta ϑ / 2) (by linarith) ?_
  have hexp : -(delta ϑ / 2) = -delta ϑ + delta ϑ / 2 := by ring
  simpa only [hexp] using hbound

/-- **`Theorem \ref{thm:main}` (`(1.4)`, `A_h(x)`)**: under `Hypothesis \ref{hyp:ratios}`,
`A_h(x) = ∑_{p ≤ x, p + h prime} log p log(p + h) = 𝔖(h) x + o(x)` as `x → ∞`. -/
theorem theorem_main_logSum {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun x : ℝ ↦
      (primePairLogSum h x - singularSeries h * x) / x) atTop (𝓝 0) :=
  primePairLogSum_asymptotic_of_localized hh fun _ hW ↦
    smoothed_primePair_tendsto_zero hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW

/-- **`Theorem \ref{thm:main}` (`(1.4)`, `π_h(x)`)**: under `Hypothesis \ref{hyp:ratios}`,
`π_h(x) (log x)^2 / x → 𝔖(h)` as `x → ∞`. -/
theorem theorem_main_primePairCount {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun x : ℝ ↦
      (primePairCount h x : ℝ) * (Real.log x) ^ 2 / x) atTop (𝓝 (singularSeries h)) :=
  primePairCount_asymptotic_of_localized hh fun _ hW ↦
    smoothed_primePair_tendsto_zero hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW

/-- **`Theorem \ref{thm:main}` (`(1.4)`, asymptotic equivalence `π_h(x) ~ 𝔖(h) x / (log x)^2`)**:
for every positive even integer `h`, under `Hypothesis \ref{hyp:ratios}`,
`(π_h(x) : ℝ) ~[atTop] (𝔖(h) x / (log x)^2)`. -/
theorem theorem_main_primePairCount_isEquivalent {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h) (heven : Even h) :
    Asymptotics.IsEquivalent atTop
      (fun x : ℝ ↦ (primePairCount h x : ℝ))
      (fun x : ℝ ↦ singularSeries h * x / (Real.log x) ^ 2) := by
  have hpos : 0 < singularSeries h := singularSeries_pos hh heven
  have hlim := theorem_main_primePairCount hϑ_lo hϑ_hi hν_lo hν_hi hrat hh
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Tendsto (fun x : ℝ ↦
        ((primePairCount h x : ℝ) * (Real.log x) ^ 2 / x) / singularSeries h)
        atTop (𝓝 (singularSeries h / singularSeries h)) := hlim.div_const (singularSeries h)
    rw [div_self hpos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp only [Pi.div_apply]
    field_simp [hx0, hlog0, hpos.ne']
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx hzero
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hval_pos : 0 < singularSeries h * x / (Real.log x) ^ 2 := by positivity
    exact hval_pos.ne' hzero

/-- **`Corollary \ref{cor:series}` (`(1.9)`)**: under `Hypothesis \ref{hyp:ratios}`,
`B_h(x) = 𝔖(h) log x + o(log x)` as `x → ∞`. -/
theorem corollary_series_asymptotic {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun x : ℝ ↦
      (primePairWeightedSeries h x - singularSeries h * Real.log x) / Real.log x)
      atTop (𝓝 0) :=
  primePairWeightedSeries_asymptotic_of_localized hh fun _ hW ↦
    smoothed_primePair_tendsto_zero hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW

/-- **`Corollary \ref{cor:series}` (eventual lower bound)**: under `Hypothesis \ref{hyp:ratios}`,
for every `c < 𝔖(h)` (in particular `0 < c < 𝔖(h)`), there exists `x_c` such that
`B_h(x) ≥ c log x` for every real `x ≥ x_c`. -/
theorem corollary_series_eventually_ge {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {c : ℝ} (hc : c < singularSeries h) :
    ∃ x_c : ℝ, ∀ x : ℝ, x_c ≤ x → c * Real.log x ≤ primePairWeightedSeries h x :=
  Filter.eventually_atTop.mp <|
    primePairWeightedSeries_eventually_ge_of_localized hh
      (fun _ hW ↦ smoothed_primePair_tendsto_zero hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW) hc

/-! ### `Proposition \ref{prop:energy}` (`(8.9)`) under `Hypothesis \ref{hyp:ratios}` -/

/-- **`Proposition \ref{prop:energy}` (`(8.9)`)**: under `Hypothesis \ref{hyp:ratios}`,
`F_x(h + 1) - 2 F_x(h) + F_x(h - 1) = 2 𝔖(h) x + o(x)` as `x → ∞`. -/
theorem proposition_energy_asymptotic {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun x : ℝ ↦
      ((chebyshevIncrementEnergy x ((h : ℝ) + 1) -
        2 * chebyshevIncrementEnergy x (h : ℝ) +
        chebyshevIncrementEnergy x ((h : ℝ) - 1)) -
        2 * singularSeries h * x) / x) atTop (𝓝 0) :=
  chebyshevIncrementEnergy_second_diff_asymptotic hh
    (theorem_main_vonMangoldt hϑ_lo hϑ_hi hν_lo hν_hi hrat hh)

/-- **`Proposition \ref{prop:energy}` (eventual linear lower bound)**: under
`Hypothesis \ref{hyp:ratios}`, for every `c < 2 𝔖(h)` (in particular `0 < c < 2 𝔖(h)`), there
exists `x_c` such that `F_x(h + 1) - 2 F_x(h) + F_x(h - 1) ≥ c x` for every real `x ≥ x_c`. -/
theorem proposition_energy_eventually_ge {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {c : ℝ} (hc : c < 2 * singularSeries h) :
    ∃ x_c : ℝ, ∀ x : ℝ, x_c ≤ x →
      c * x ≤ chebyshevIncrementEnergy x ((h : ℝ) + 1) -
        2 * chebyshevIncrementEnergy x (h : ℝ) +
        chebyshevIncrementEnergy x ((h : ℝ) - 1) :=
  Filter.eventually_atTop.mp <|
    chebyshevIncrementEnergy_second_diff_eventually_ge hh
      (theorem_main_vonMangoldt hϑ_lo hϑ_hi hν_lo hν_hi hrat hh) hc

end Papers.arxiv_2610_32672
