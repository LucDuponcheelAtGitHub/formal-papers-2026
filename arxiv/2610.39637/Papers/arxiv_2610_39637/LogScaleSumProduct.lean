module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.UnrestrictedSumsetDensity
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Sums and Shifted Products at Logarithmic Scale (`arXiv:2610.39637v1`, §14.2)

This module formalizes Subsection 14.2 (`sections/sumsproducts.tex`, lines 203–384) of Shisheng Li
and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), answering Question 5.4 negatively and resolving Question 5.2 negatively
under positive lower, upper, logarithmic, or upper Banach density readings, under standard Lean
axioms:

* **Logarithmic-scale set (`logScaleInterval`, `logScaleSet`, `mem_logScaleSet_iff_pow_twenty`)**:
  `logScaleSet = {n ∈ posNatSet | Int.fract (Real.logb 2 n) ∈ [7/20, 13/20)}` together with its
  exact integer membership characterization `2^{20k + 7} ≤ n^{20} < 2^{20k + 13}` where
  `k = Nat.log 2 n`.
* **Asymptotic and Fourier properties (`prop_Aprops`)**:
  * **(i)** Harmonic logarithmic density exists and equals `3 / 10`
    (`tendsto_harmonicPrefixSum_logScaleSet`, `upperHarmonicLogDensity logScaleSet = 3 / 10`,
    `lowerHarmonicLogDensity logScaleSet = 3 / 10`).
  * **(ii)** Aperiodicity (`IsAperiodicSet logScaleSet`): for every `α ∈ ℚ \ ℤ`, the exponential
    averages `(1 / N) ∑_{n=1}^N 1_A(n) e(α n)` tend to `0` as `N → ∞`.
  * **(iii)** Exact upper and lower natural densities
    `Dynamics.upperNaturalDensity logScaleSet = 2 - 2 ^ (7 / 10)` and
    `Dynamics.lowerNaturalDensity logScaleSet = 2 ^ (3 / 10) - 1`, so the natural density of
    `logScaleSet` does not exist (`not_exists_naturalDensity_logScaleSet`), while
    `Dynamics.upperBanachDensityNat logScaleSet = 1`.
* **Archimedean phase-shift obstruction (`lem_shiftphase`, `thm_q54_a`, `thm_q54_b`, `thm_q54`,
  `not_question_54`, `rem_q52`)**: quantitative four-point obstruction at ratio `58`, absence of
  shifted infinite configurations `b + c + t₁ ∈ A` and `b c + t₂ ∈ A`, negative resolution of
  Question 5.4, and negative resolution of Question 5.2 under positive lower/upper/logarithmic/
  upper Banach density.

## Main declarations

* `Papers.arxiv_2610_39637.logScaleInterval`, `Papers.arxiv_2610_39637.logScaleSet`,
  `Papers.arxiv_2610_39637.mem_logScaleSet_iff_pow_twenty`: logarithmic-scale counterexample set
  and exact integer test.
* `Papers.arxiv_2610_39637.IsAperiodicSet`: rational non-integer exponential-sum aperiodicity.
* `Papers.arxiv_2610_39637.prop_Aprops`,
  `Papers.arxiv_2610_39637.tendsto_harmonicPrefixSum_logScaleSet`,
  `Papers.arxiv_2610_39637.isAperiodicSet_logScaleSet`,
  `Papers.arxiv_2610_39637.upperNaturalDensity_logScaleSet`,
  `Papers.arxiv_2610_39637.lowerNaturalDensity_logScaleSet`,
  `Papers.arxiv_2610_39637.not_exists_naturalDensity_logScaleSet`,
  `Papers.arxiv_2610_39637.upperBanachDensityNat_logScaleSet`: all three parts of the density and
  aperiodicity proposition.
* `Papers.arxiv_2610_39637.lem_shiftphase_general`, `Papers.arxiv_2610_39637.lem_shiftphase`:
  phase stability under small additive perturbations.
* `Papers.arxiv_2610_39637.thm_q54_a`, `Papers.arxiv_2610_39637.thm_q54_b`,
  `Papers.arxiv_2610_39637.thm_q54`, `Papers.arxiv_2610_39637.Question54`,
  `Papers.arxiv_2610_39637.not_question_54`: quantitative and asymptotic shifted sum-product
  obstructions and negative resolution of Question 5.4.
* `Papers.arxiv_2610_39637.rem_q52`: negative resolution of Question 5.2 under positive lower,
  upper, logarithmic, or upper Banach density.

## Source correspondence

* `sections/sumsproducts.tex` (`\label{SP:sec:q54}`, lines 25–29,
  203–384):
  * `\eqref{SP:eq:aperiodic}` (lines 25–29): `IsAperiodicSet`.
  * `\label{SP:q:54}` (lines 213–216): `Question54`, `not_question_54`.
  * Exact arithmetic test (lines 230–236): `logScaleInterval`, `logScaleSet`,
    `mem_logScaleSet_iff_pow_twenty`.
  * `\label{SP:prop:Aprops}` (lines 238–273): `tendsto_harmonicPrefixSum_logScaleSet`,
    `isAperiodicSet_logScaleSet`, `upperNaturalDensity_logScaleSet`,
    `lowerNaturalDensity_logScaleSet`, `not_exists_naturalDensity_logScaleSet`, `prop_Aprops`.
  * `\label{SP:lem:shiftphase}` (lines 279–289): `lem_shiftphase_general`, `lem_shiftphase`.
  * `\label{SP:thm:q54}` (lines 291–335): `thm_q54_a`, `thm_q54_b`, `thm_q54`, `not_question_54`.
  * `\label{SP:q:52}` and `\label{SP:rem:q52}` (lines 368–383): `rem_q52`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_39637

/-! ### 1. Definition of `logScaleSet` and Exact Integer Membership Test -/

/-- The middle fractional-part interval `I = [7 / 20, 13 / 20)`. -/
noncomputable def logScaleInterval : Set ℝ :=
  Set.Ico (7 / 20) (13 / 20)

lemma logScaleInterval_def : logScaleInterval = Set.Ico (7 / 20) (13 / 20) := by
  unfold logScaleInterval
  rfl

@[simp, grind =]
lemma mem_logScaleInterval_iff {x : ℝ} :
    x ∈ logScaleInterval ↔ (7 : ℝ) / 20 ≤ x ∧ x < 13 / 20 := by
  unfold logScaleInterval
  rfl

/-- The logarithmic-scale set `A = {n ∈ posNatSet | {log₂ n} ∈ [7 / 20, 13 / 20)}`. -/
noncomputable def logScaleSet : Set ℕ :=
  {n ∈ posNatSet | Int.fract (Real.logb 2 (n : ℝ)) ∈ logScaleInterval}

lemma logScaleSet_def :
    logScaleSet = {n ∈ posNatSet | Int.fract (Real.logb 2 (n : ℝ)) ∈ logScaleInterval} := by
  unfold logScaleSet
  rfl

@[simp, grind =]
lemma mem_logScaleSet_iff {n : ℕ} :
    n ∈ logScaleSet ↔ 1 ≤ n ∧ Int.fract (Real.logb 2 (n : ℝ)) ∈ logScaleInterval := by
  unfold logScaleSet
  simp

lemma logScaleSet_subset_posNatSet : logScaleSet ⊆ posNatSet :=
  fun _ hn ↦ (mem_logScaleSet_iff.1 hn).1

lemma zero_not_mem_logScaleSet : (0 : ℕ) ∉ logScaleSet := by
  simp

/-- Since `Int.fract (Real.logb 2 0) = 0 ∉ [7 / 20, 13 / 20)`, `logScaleSet` agrees with the
unrestricted comprehension `{n : ℕ | Int.fract (Real.logb 2 n) ∈ logScaleInterval}`. -/
theorem logScaleSet_eq_setOf :
    logScaleSet = {n : ℕ | Int.fract (Real.logb 2 (n : ℝ)) ∈ logScaleInterval} := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [mem_logScaleInterval_iff]
  · simp [Nat.one_le_iff_ne_zero.2 hn0]

/-- On the dyadic interval `[2^k, 2^{k+1})`, membership in `logScaleSet` is equivalent to
`2^{k + 7/20} ≤ n < 2^{k + 13/20}`. -/
theorem mem_logScaleSet_iff_rpow_of_dyadic {k n : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    n ∈ logScaleSet ↔
      (2 : ℝ) ^ ((k : ℝ) + 7 / 20) ≤ (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) + 13 / 20) := by
  have hn_pos : 1 ≤ n := le_trans Nat.one_le_two_pow h1
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hk1 : (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn, Real.rpow_natCast]
    exact_mod_cast h1
  have hk2 : Real.logb 2 (n : ℝ) < (k : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hn]
    have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast]
    exact_mod_cast h2
  have hfl : ⌊Real.logb 2 (n : ℝ)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hk1, hk2⟩
  have hfr : Int.fract (Real.logb 2 (n : ℝ)) = Real.logb 2 (n : ℝ) - (k : ℝ) := by
    rw [← Int.self_sub_floor, hfl]
    push_cast
    ring
  rw [mem_logScaleSet_iff, and_iff_right hn_pos, mem_logScaleInterval_iff, hfr,
    ← Real.le_logb_iff_rpow_le one_lt_two hn, ← Real.logb_lt_iff_lt_rpow one_lt_two hn]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- Exact integer arithmetic characterization of `logScaleSet`: for every `n : ℕ`, `n ∈ logScaleSet`
holds if and only if `2 ^ (20 * k + 7) ≤ n ^ 20 ∧ n ^ 20 < 2 ^ (20 * k + 13)` where
`k = Nat.log 2 n`. -/
theorem mem_logScaleSet_iff_pow_twenty {n : ℕ} :
    n ∈ logScaleSet ↔
      2 ^ (20 * Nat.log 2 n + 7) ≤ n ^ 20 ∧ n ^ 20 < 2 ^ (20 * Nat.log 2 n + 13) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · set k := Nat.log 2 n
    rw [mem_logScaleSet_iff_rpow_of_dyadic (Nat.pow_log_le_self 2 hn0)
      (Nat.lt_pow_succ_log_self one_lt_two n)]
    have hpow20 : ∀ (m : ℕ) (c : ℝ), ((k : ℝ) + c) * 20 = (m : ℝ) →
        ((2 : ℝ) ^ ((k : ℝ) + c)) ^ (20 : ℕ) = ((2 ^ m : ℕ) : ℝ) := by
      intro m c hm
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), show ((20 : ℕ) : ℝ) = 20 by norm_num,
        hm, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hl := hpow20 (20 * k + 7) (7 / 20) (by push_cast; ring)
    have hu := hpow20 (20 * k + 13) (13 / 20) (by push_cast; ring)
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 20 ≠ 0),
      ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 20 ≠ 0),
      hl, hu, ← Nat.cast_pow, Nat.cast_le, Nat.cast_lt]

/-! ### 2. Dyadic Block Partition of `logScaleSet` -/

/-- Left endpoint `U_k = ⌈2^{k + 7/20}⌉` of `logScaleSet ∩ [2^k, 2^{k+1})`. -/
noncomputable def dyadicBlockStart (k : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((k : ℝ) + 7 / 20)⌉₊

/-- Right endpoint `V_k = ⌈2^{k + 13/20}⌉` of `logScaleSet ∩ [2^k, 2^{k+1})`. -/
noncomputable def dyadicBlockEnd (k : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((k : ℝ) + 13 / 20)⌉₊

private lemma two_pow_le_rpow_add (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((k : ℝ) + c) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

private lemma rpow_add_le_two_pow_succ (k : ℕ) {c : ℝ} (hc : c ≤ 1) :
    (2 : ℝ) ^ ((k : ℝ) + c) ≤ (2 : ℝ) ^ (k + 1) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

private lemma two_pow_le_ceil_rpow (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    2 ^ k ≤ ⌈(2 : ℝ) ^ ((k : ℝ) + c)⌉₊ := by
  exact_mod_cast (two_pow_le_rpow_add k hc).trans (Nat.le_ceil _)

private lemma ceil_rpow_le_two_pow_succ (k : ℕ) {c : ℝ} (hc : c ≤ 1) :
    ⌈(2 : ℝ) ^ ((k : ℝ) + c)⌉₊ ≤ 2 ^ (k + 1) := by
  rw [Nat.ceil_le]
  exact_mod_cast rpow_add_le_two_pow_succ k hc

private lemma two_pow_le_dyadicBlockStart (k : ℕ) : 2 ^ k ≤ dyadicBlockStart k :=
  two_pow_le_ceil_rpow k (by norm_num)

private lemma dyadicBlockStart_le_dyadicBlockEnd (k : ℕ) :
    dyadicBlockStart k ≤ dyadicBlockEnd k :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))

private lemma dyadicBlockEnd_le_two_pow_succ (k : ℕ) : dyadicBlockEnd k ≤ 2 ^ (k + 1) :=
  ceil_rpow_le_two_pow_succ k (by norm_num)

private lemma filter_Icc_logScaleSet_eq_biUnion [DecidablePred (· ∈ logScaleSet)] (N : ℕ) :
    (Finset.Icc 1 N).filter (· ∈ logScaleSet) =
      (Finset.range (Nat.log 2 N + 1)).biUnion
        (fun k ↦ Finset.Ico (dyadicBlockStart k) (min (dyadicBlockEnd k) (N + 1))) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_Ico, lt_min_iff]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hnA⟩
    refine ⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hnN), ?_⟩
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    obtain ⟨ha, hb⟩ := (mem_logScaleSet_iff_rpow_of_dyadic h1 h2).1 hnA
    exact ⟨Nat.ceil_le.2 ha, Nat.lt_ceil.2 hb, by omega⟩
  · rintro ⟨k, _, hkU, hkV, hnN1⟩
    have h1 : 2 ^ k ≤ n := (two_pow_le_dyadicBlockStart k).trans hkU
    have h2 : n < 2 ^ (k + 1) := lt_of_lt_of_le hkV (dyadicBlockEnd_le_two_pow_succ k)
    refine ⟨⟨le_trans Nat.one_le_two_pow h1, by omega⟩,
      (mem_logScaleSet_iff_rpow_of_dyadic h1 h2).2 ⟨Nat.ceil_le.1 hkU, Nat.lt_ceil.1 hkV⟩⟩

private lemma pairwiseDisjoint_dyadicBlocks (M N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
      (fun k ↦ Finset.Ico (dyadicBlockStart k) (min (dyadicBlockEnd k) (N + 1))) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro n hni hnj
  rw [Finset.mem_Ico, lt_min_iff] at hni hnj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
    have hi_up : n < 2 ^ (i + 1) := lt_of_lt_of_le hni.2.1 (dyadicBlockEnd_le_two_pow_succ i)
    have hj_lo : 2 ^ j ≤ n := (two_pow_le_dyadicBlockStart j).trans hnj.1
    omega
  · have hstep : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
    have hj_up : n < 2 ^ (j + 1) := lt_of_lt_of_le hnj.2.1 (dyadicBlockEnd_le_two_pow_succ j)
    have hi_lo : 2 ^ i ≤ n := (two_pow_le_dyadicBlockStart i).trans hni.1
    omega

private lemma nat_add_one_le_two_mul_pow_half : ∀ k : ℕ, k + 1 ≤ 2 * 2 ^ (k / 2)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have ih := nat_add_one_le_two_mul_pow_half k
    rw [Nat.add_div_right k (by norm_num), pow_succ]
    omega

private lemma tendsto_nat_log_add_div_atTop (c : ℝ) :
    Tendsto (fun N : ℕ ↦ ((Nat.log 2 N : ℝ) + c) / (N : ℝ)) atTop (𝓝 0) := by
  have hc_div : Tendsto (fun N : ℕ ↦ (c - 1) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (c - 1)
  have hmain : Tendsto (fun N : ℕ ↦ ((Nat.log 2 N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun N ↦ lt_of_lt_of_le ha (by positivity),
      fun ε hε ↦ ?_⟩
    have h4 : Tendsto (fun N : ℕ ↦ (4 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 4
    filter_upwards [eventually_ge_atTop 1, h4.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
      with N hN hNε
    set K := Nat.log 2 N
    have hK1 : K + 1 ≤ 2 * 2 ^ (K / 2) := nat_add_one_le_two_mul_pow_half K
    have hpow_sq : (2 ^ (K / 2)) ^ 2 ≤ N := by
      calc (2 ^ (K / 2)) ^ 2 = 2 ^ (K / 2 * 2) := (pow_mul 2 (K / 2) 2).symm
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self K 2)
        _ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hsq_real : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
      exact_mod_cast (show (K + 1) ^ 2 ≤ 4 * N by nlinarith)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hdiv_sq : (((K + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 < ε ^ 2 := by
      rw [div_pow]
      calc ((K + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2
          ≤ (4 * (N : ℝ)) / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq_real (by positivity)
        _ = 4 / (N : ℝ) := by field_simp
        _ < ε ^ 2 := hNε
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hdiv_sq
  have hsum := hmain.add hc_div
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  push_cast
  ring

/-! ### 3. Part (i): Harmonic Logarithmic Density Equals `3 / 10` -/

private lemma block_harmonic_sum_eq (k : ℕ) :
    ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      logScaleSet.indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n =
        ∑ n ∈ Finset.Ico (dyadicBlockStart k) (dyadicBlockEnd k), (1 : ℝ) / (n : ℝ) := by
  classical
  have hcongr : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      logScaleSet.indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n =
        ∑ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ logScaleSet), (1 : ℝ) / (n : ℝ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Set.indicator_apply]
  rw [hcongr]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hA⟩
    obtain ⟨ha, hb⟩ := (mem_logScaleSet_iff_rpow_of_dyadic h1 h2).1 hA
    exact ⟨Nat.ceil_le.2 ha, Nat.lt_ceil.2 hb⟩
  · rintro ⟨h1, h2⟩
    have h1' : 2 ^ k ≤ n := (two_pow_le_dyadicBlockStart k).trans h1
    have h2' : n < 2 ^ (k + 1) := lt_of_lt_of_le h2 (dyadicBlockEnd_le_two_pow_succ k)
    exact ⟨⟨h1', h2'⟩,
      (mem_logScaleSet_iff_rpow_of_dyadic h1' h2').2 ⟨Nat.ceil_le.1 h1, Nat.lt_ceil.1 h2⟩⟩

private noncomputable def harmonicIcoOne (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 m, (1 : ℝ) / (n : ℝ)

private lemma harmonicIcoOne_succ (m : ℕ) : harmonicIcoOne (m + 1) = (harmonic m : ℝ) := by
  rw [harmonicIcoOne, Finset.sum_Ico_eq_sum_range, harmonic]
  push_cast
  refine Finset.sum_congr (by simp) fun i _ ↦ ?_
  rw [one_div, add_comm]

private lemma tendsto_harmonicIcoOne_sub_log :
    Tendsto (fun m : ℕ ↦ harmonicIcoOne m - Real.log (m : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [harmonicIcoOne_succ, Nat.cast_add, Nat.cast_one]
  exact Real.tendsto_harmonic_sub_log_add_one

private lemma sum_Ico_inv_eq_sub {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    ∑ n ∈ Finset.Ico u v, (1 : ℝ) / (n : ℝ) = harmonicIcoOne v - harmonicIcoOne u := by
  rw [harmonicIcoOne, harmonicIcoOne, ← Finset.sum_Ico_consecutive _ hu huv]
  ring

private lemma log_ceil_sub_log_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Real.log (⌈x⌉₊ : ℝ) - Real.log x ∧ Real.log (⌈x⌉₊ : ℝ) - Real.log x ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hc0 : (0 : ℝ) < (⌈x⌉₊ : ℝ) := lt_of_lt_of_le hx0 h1
  refine ⟨by linarith [Real.log_le_log hx0 h1], ?_⟩
  rw [← Real.log_div hc0.ne' hx0.ne']
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (⌈x⌉₊ : ℝ) / x by positivity)
  have h3 : (⌈x⌉₊ : ℝ) / x - 1 ≤ 1 / x := by
    rw [div_sub_one hx0.ne', div_le_div_iff_of_pos_right hx0]
    linarith
  linarith

private lemma abs_log_ceil_rpow_le (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    |Real.log (⌈(2 : ℝ) ^ ((k : ℝ) + c)⌉₊ : ℝ) - ((k : ℝ) + c) * Real.log 2| ≤
      (1 / 2 : ℝ) ^ k := by
  have hx : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((k : ℝ) + c) := two_pow_le_rpow_add k hc
  have h := log_ceil_sub_log_bounds ((one_le_pow₀ one_le_two).trans hx)
  rw [Real.log_rpow two_pos] at h
  have h4 : 1 / (2 : ℝ) ^ ((k : ℝ) + c) ≤ (1 / 2 : ℝ) ^ k := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hx
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma tendsto_ceil_rpow_atTop (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun k : ℕ ↦ ⌈(2 : ℝ) ^ ((k : ℝ) + c)⌉₊) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ two_pow_le_ceil_rpow k hc)
    (tendsto_pow_atTop_atTop_of_one_lt (r := 2) one_lt_two)

private lemma tendsto_log_ceil_rpow (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun k : ℕ ↦ Real.log (⌈(2 : ℝ) ^ ((k : ℝ) + c)⌉₊ : ℝ) - ((k : ℝ) + c) * Real.log 2)
      atTop (𝓝 0) :=
  squeeze_zero_norm (fun k ↦ abs_log_ceil_rpow_le k hc)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private lemma tendsto_dyadic_harmonic_block :
    Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      logScaleSet.indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n)
      atTop (𝓝 (3 / 10 * Real.log 2)) := by
  have hV := tendsto_harmonicIcoOne_sub_log.comp (tendsto_ceil_rpow_atTop (13 / 20) (by norm_num))
  have hU := tendsto_harmonicIcoOne_sub_log.comp (tendsto_ceil_rpow_atTop (7 / 20) (by norm_num))
  have hlV := tendsto_log_ceil_rpow (13 / 20) (by norm_num)
  have hlU := tendsto_log_ceil_rpow (7 / 20) (by norm_num)
  have h := (((hV.sub hU).add hlV).sub hlU).add_const (3 / 10 * Real.log 2)
  simp only [sub_self, add_zero, zero_add] at h
  refine h.congr fun k ↦ ?_
  rw [block_harmonic_sum_eq, sum_Ico_inv_eq_sub
    (le_trans Nat.one_le_two_pow (two_pow_le_dyadicBlockStart k))
    (dyadicBlockStart_le_dyadicBlockEnd k)]
  simp only [Function.comp, dyadicBlockStart, dyadicBlockEnd]
  ring

/-- The normalized harmonic partial sums `(1 / log N) ∑_{n ∈ logScaleSet ∩ [1, N]} 1 / n` converge
to `3 / 10` as `N → ∞`. -/
theorem tendsto_harmonicPrefixSum_logScaleSet :
    Tendsto (fun N : ℕ ↦ harmonicPrefixSum logScaleSet N / Real.log (N : ℝ))
      atTop (𝓝 (3 / 10)) := by
  classical
  set f : ℕ → ℝ := logScaleSet.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by
    rw [hf, Set.indicator_apply]
    split_ifs <;> positivity
  set blk : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n
  have hdec : ∀ K, ∑ n ∈ Finset.Ico 1 (2 ^ K), f n = ∑ k ∈ Finset.range K, blk k := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
        (Nat.pow_le_pow_right two_pos (Nat.le_succ K))]
  have hblk1 : ∀ k, blk k ≤ 1 := by
    intro k
    have hle : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n ≤ (1 / 2 : ℝ) ^ k := by
      intro n hn
      have hn1 : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hn).1
      rw [hf, Set.indicator_apply]
      split_ifs
      · rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) hn1
      · positivity
    refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega]
    push_cast
    rw [← mul_pow]
    norm_num
  have hblim : Tendsto blk atTop (𝓝 (3 / 10 * Real.log 2)) := tendsto_dyadic_harmonic_block
  set K : ℕ → ℕ := fun N ↦ Nat.log 2 N
  have hKt : Tendsto K atTop atTop :=
    tendsto_atTop.2 fun m ↦ eventually_atTop.2 ⟨2 ^ m, fun N hN ↦
      Nat.le_log_of_pow_le one_lt_two hN⟩
  have hK1 : ∀ N, 1 ≤ N → 2 ^ K N ≤ N := fun N hN ↦ Nat.pow_log_le_self 2 (by omega)
  have hK2 : ∀ N, N < 2 ^ (K N + 1) := fun N ↦ Nat.lt_pow_succ_log_self one_lt_two N
  set P : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Ico (2 ^ K N) (N + 1), f n
  have hS : ∀ N, 1 ≤ N → harmonicPrefixSum logScaleSet N = ∑ k ∈ Finset.range (K N), blk k + P N :=
    fun N hN ↦ by
      have heq : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [harmonicPrefixSum_def, heq, ← Finset.sum_Ico_consecutive _ (Nat.one_le_two_pow (n := K N))
        (show 2 ^ K N ≤ N + 1 by have := hK1 N hN; omega), hdec]
  have hPb : ∀ N, 1 ≤ N → 0 ≤ P N ∧ P N ≤ 1 := by
    intro N _
    refine ⟨Finset.sum_nonneg fun n _ ↦ hf0 n, le_trans ?_ (hblk1 (K N))⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hn).1,
        by have := Finset.mem_Ico.1 hn; have := hK2 N; omega⟩)
      (fun n _ _ ↦ hf0 n)
  have hc : Tendsto (fun N ↦ ((K N : ℝ)⁻¹ * ∑ k ∈ Finset.range (K N), blk k)) atTop
      (𝓝 (3 / 10 * Real.log 2)) := hblim.cesaro.comp hKt
  have hinvK : Tendsto (fun N ↦ 1 / (K N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hKt
  have hKpos : ∀ᶠ N in atTop, 1 ≤ K N := hKt.eventually (eventually_ge_atTop 1)
  have hPK : Tendsto (fun N ↦ P N / (K N : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinvK ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact div_nonneg (hPb N hN).1 (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 1, hKpos] with N hN _
      exact div_le_div_of_nonneg_right (hPb N hN).2 (Nat.cast_nonneg _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb : ∀ N, 1 ≤ N → (K N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) < ((K N : ℝ) + 1) * Real.log 2 := by
    intro N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    refine ⟨?_, ?_⟩
    · rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hK1 N hN)
    · have hcast : (K N : ℝ) + 1 = ((K N + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, ← Real.log_pow]
      exact Real.log_lt_log hN0 (by exact_mod_cast hK2 N)
  have hlogK : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (K N : ℝ)) atTop (𝓝 (Real.log 2)) := by
    have hup : Tendsto (fun N : ℕ ↦ Real.log 2 + Real.log 2 * (1 / (K N : ℝ))) atTop
        (𝓝 (Real.log 2)) := by
      simpa using tendsto_const_nhds.add (hinvK.const_mul (Real.log 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hKpos] with N hN hKN
      have hKN' : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hKN
      rw [le_div_iff₀ hKN', mul_comm]
      exact (hlogb N hN).1
    · filter_upwards [eventually_ge_atTop 1, hKpos] with N hN hKN
      have hKN' : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hKN
      rw [div_le_iff₀ hKN', show (Real.log 2 + Real.log 2 * (1 / (K N : ℝ))) * (K N : ℝ) =
        ((K N : ℝ) + 1) * Real.log 2 by field_simp]
      exact (hlogb N hN).2.le
  have hlim := (hc.add hPK).div hlogK hlog2.ne'
  rw [add_zero, mul_div_assoc, div_self hlog2.ne', mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hKpos] with N hN hKN
  have hKN' : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hKN
  have hlogN : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) (hlogb N hN).1
  simp only [Pi.div_apply, hS N hN]
  field_simp

/-- Both the upper and lower harmonic logarithmic densities of `logScaleSet` equal `3 / 10`. -/
theorem harmonicLogDensity_logScaleSet :
    upperHarmonicLogDensity logScaleSet = 3 / 10 ∧
      lowerHarmonicLogDensity logScaleSet = 3 / 10 :=
  ⟨by rw [upperHarmonicLogDensity_def]; exact tendsto_harmonicPrefixSum_logScaleSet.limsup_eq,
   by rw [lowerHarmonicLogDensity_def]; exact tendsto_harmonicPrefixSum_logScaleSet.liminf_eq⟩

/-! ### 4. Part (ii): Aperiodicity of `logScaleSet` -/

/-- A subset `A ⊆ ℕ` is *aperiodic* if `(1 / N) ∑_{n=1}^N 1_A(n) exp(2π i α n) → 0` as `N → ∞` for
every rational `α ∈ ℚ \ ℤ`. -/
def IsAperiodicSet (A : Set ℕ) : Prop :=
  ∀ α : ℚ, (∀ z : ℤ, (z : ℚ) ≠ α) →
    Tendsto
      (fun N : ℕ ↦ ((N : ℂ))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N,
          A.indicator
            (fun m : ℕ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℝ) * (m : ℝ)))) n)
      atTop (𝓝 0)

lemma isAperiodicSet_def (A : Set ℕ) :
    IsAperiodicSet A ↔
      ∀ α : ℚ, (∀ z : ℤ, (z : ℚ) ≠ α) →
        Tendsto
          (fun N : ℕ ↦ ((N : ℂ))⁻¹ *
            ∑ n ∈ Finset.Icc 1 N,
              A.indicator
                (fun m : ℕ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℝ) * (m : ℝ)))) n)
          atTop (𝓝 0) := by
  unfold IsAperiodicSet
  rfl

private lemma mul_sum_Ico_pow_eq (ζ : ℂ) (u : ℕ) :
    ∀ d : ℕ, (1 - ζ) * ∑ n ∈ Finset.Ico u (u + d), ζ ^ n = ζ ^ u - ζ ^ (u + d)
  | 0 => by simp
  | d + 1 => by
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right u d), mul_add,
      mul_sum_Ico_pow_eq ζ u d]
    ring

private lemma norm_sum_Ico_pow_le {ζ : ℂ} (hζ1 : ζ ≠ 1) (hζn : ‖ζ‖ = 1) (u v : ℕ) :
    ‖∑ n ∈ Finset.Ico u v, ζ ^ n‖ ≤ 2 / ‖1 - ζ‖ := by
  have hpos : 0 < ‖1 - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hζ1.symm)
  rcases le_or_gt v u with hvu | huv
  · rw [Finset.Ico_eq_empty (not_lt.2 hvu), Finset.sum_empty, norm_zero]
    positivity
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv.le
    rw [le_div_iff₀ hpos, mul_comm, ← norm_mul, mul_sum_Ico_pow_eq]
    calc ‖ζ ^ u - ζ ^ (u + d)‖
        ≤ ‖ζ ^ u‖ + ‖ζ ^ (u + d)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hζn, one_pow, one_pow]; norm_num

/-- `logScaleSet` is aperiodic: for every `α ∈ ℚ \ ℤ`, the exponential averages
`(1 / N) ∑_{n=1}^N 1_{logScaleSet}(n) exp(2π i α n)` converge to `0`. -/
theorem isAperiodicSet_logScaleSet : IsAperiodicSet logScaleSet := by
  classical
  rw [isAperiodicSet_def]
  intro α hα
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℝ)) with hζ_def
  have hζ_norm : ‖ζ‖ = 1 := by
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (α : ℝ) =
        (((2 * Real.pi * (α : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [hζ_def, hexp]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h1
    have hne0 : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
        Complex.I_ne_zero
    have heqC : ((α : ℝ) : ℂ) = ((z : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hne0
      push_cast
      linear_combination hz
    exact hα z (by exact_mod_cast (Complex.ofReal_injective heqC).symm)
  have hpow : ∀ m : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℝ) * (m : ℝ))) = ζ ^ m := fun m ↦ by
    rw [hζ_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hmaj : Tendsto
      (fun N : ℕ ↦ (((Nat.log 2 N : ℝ) + 1) / (N : ℝ)) * (2 / ‖1 - ζ‖)) atTop (𝓝 0) := by
    simpa using (tendsto_nat_log_add_div_atTop 1).mul_const (2 / ‖1 - ζ‖)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with N _
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 N,
        logScaleSet.indicator
          (fun m : ℕ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℝ) * (m : ℝ)))) n) =
      ∑ k ∈ Finset.range (Nat.log 2 N + 1),
        ∑ n ∈ Finset.Ico (dyadicBlockStart k) (min (dyadicBlockEnd k) (N + 1)), ζ ^ n := by
    have hind :
        (∑ n ∈ Finset.Icc 1 N,
          logScaleSet.indicator
            (fun m : ℕ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℝ) * (m : ℝ)))) n) =
        ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ logScaleSet), ζ ^ n := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [Set.indicator_apply, hpow n]
    rw [hind, filter_Icc_logScaleSet_eq_biUnion N,
      Finset.sum_biUnion (pairwiseDisjoint_dyadicBlocks (Nat.log 2 N + 1) N)]
  rw [norm_mul, norm_inv, Complex.norm_natCast, hsum_eq]
  have hnorm_le :
      ‖∑ k ∈ Finset.range (Nat.log 2 N + 1),
          ∑ n ∈ Finset.Ico (dyadicBlockStart k) (min (dyadicBlockEnd k) (N + 1)), ζ ^ n‖ ≤
        ((Nat.log 2 N : ℝ) + 1) * (2 / ‖1 - ζ‖) := by
    calc ‖∑ k ∈ Finset.range (Nat.log 2 N + 1),
            ∑ n ∈ Finset.Ico (dyadicBlockStart k) (min (dyadicBlockEnd k) (N + 1)), ζ ^ n‖
        ≤ ∑ k ∈ Finset.range (Nat.log 2 N + 1),
            ‖∑ n ∈ Finset.Ico (dyadicBlockStart k) (min (dyadicBlockEnd k) (N + 1)), ζ ^ n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (Nat.log 2 N + 1), (2 / ‖1 - ζ‖) :=
          Finset.sum_le_sum fun k _ ↦ norm_sum_Ico_pow_le hζ_ne_one hζ_norm _ _
      _ = ((Nat.log 2 N : ℝ) + 1) * (2 / ‖1 - ζ‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc ((N : ℝ))⁻¹ *
        ‖∑ k ∈ Finset.range (Nat.log 2 N + 1),
            ∑ n ∈ Finset.Ico (dyadicBlockStart k) (min (dyadicBlockEnd k) (N + 1)), ζ ^ n‖
      ≤ ((N : ℝ))⁻¹ * (((Nat.log 2 N : ℝ) + 1) * (2 / ‖1 - ζ‖)) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = (((Nat.log 2 N : ℝ) + 1) / (N : ℝ)) * (2 / ‖1 - ζ‖) := by ring

/-! ### 5. Part (iii): Exact Upper and Lower Natural Densities of `logScaleSet` -/

private noncomputable def rpowA : ℝ := (2 : ℝ) ^ ((7 : ℝ) / 20)
private noncomputable def rpowB : ℝ := (2 : ℝ) ^ ((13 : ℝ) / 20)

private lemma rpow_k_add_a (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) + 7 / 20) = (2 : ℝ) ^ k * rpowA := by
  rw [Real.rpow_add two_pos, Real.rpow_natCast, rpowA]

private lemma rpow_k_add_b (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) + 13 / 20) = (2 : ℝ) ^ k * rpowB := by
  rw [Real.rpow_add two_pos, Real.rpow_natCast, rpowB]

private lemma rpowB_div_rpowA : rpowB / rpowA = (2 : ℝ) ^ ((3 : ℝ) / 10) := by
  rw [rpowB, rpowA, ← Real.rpow_sub two_pos]; norm_num

private lemma two_mul_rpowA_div_rpowB : 2 * rpowA / rpowB = (2 : ℝ) ^ ((7 : ℝ) / 10) := by
  have h2a : 2 * rpowA = (2 : ℝ) ^ ((27 : ℝ) / 20) := by
    calc 2 * rpowA = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 20) := by rw [Real.rpow_one, rpowA]
      _ = (2 : ℝ) ^ ((1 : ℝ) + 7 / 20) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ ((27 : ℝ) / 20) := by norm_num
  rw [h2a, rpowB, ← Real.rpow_sub two_pos]; norm_num

private lemma rpowA_gt_one : 1 < rpowA :=
  Real.one_lt_rpow one_lt_two (by norm_num)

private lemma rpowA_lt_rpowB : rpowA < rpowB :=
  Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)

private lemma rpowB_lt_two : rpowB < 2 :=
  (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (13 : ℝ) / 20 < 1)).trans_eq
    (Real.rpow_one 2)

private lemma rpowB_lt_two_mul_rpowA : rpowB < 2 * rpowA := by
  have h2a : 2 * rpowA = (2 : ℝ) ^ ((27 : ℝ) / 20) := by
    calc 2 * rpowA = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 20) := by rw [Real.rpow_one, rpowA]
      _ = (2 : ℝ) ^ ((1 : ℝ) + 7 / 20) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ ((27 : ℝ) / 20) := by norm_num
  rw [h2a, rpowB]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)

private lemma rpow_seven_tenths_lt_seven_fourths :
    (2 : ℝ) ^ ((7 : ℝ) / 10) < 7 / 4 := by
  have hpow : ((2 : ℝ) ^ ((7 : ℝ) / 10)) ^ (10 : ℕ) < (7 / 4 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show ((7 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow

private lemma rpow_three_tenths_lt_five_fourths :
    (2 : ℝ) ^ ((3 : ℝ) / 10) < 5 / 4 := by
  have hpow : ((2 : ℝ) ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) < (5 / 4 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show ((3 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow

private lemma prefixCardIcc_logScaleSet_split {N : ℕ} (hN : 1 ≤ N) :
    Dynamics.prefixCardIcc logScaleSet N =
      (∑ k ∈ Finset.range (Nat.log 2 N), (dyadicBlockEnd k - dyadicBlockStart k)) +
        (min (dyadicBlockEnd (Nat.log 2 N)) (N + 1) - dyadicBlockStart (Nat.log 2 N)) := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter, filter_Icc_logScaleSet_eq_biUnion N,
    Finset.card_biUnion (pairwiseDisjoint_dyadicBlocks (Nat.log 2 N + 1) N),
    Finset.sum_range_succ]
  simp only [Nat.card_Ico]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hle : dyadicBlockEnd k ≤ N + 1 :=
    (dyadicBlockEnd_le_two_pow_succ k).trans
      ((Nat.pow_le_pow_right (by norm_num) hk).trans
        ((Nat.pow_log_le_self 2 (by omega)).trans (Nat.le_succ N)))
  rw [min_eq_left hle]

private lemma abs_prefixCardIcc_sub_model_le {N : ℕ} (hN : 1 ≤ N) :
    |(Dynamics.prefixCardIcc logScaleSet N : ℝ) -
      ((rpowB - rpowA) * (2 : ℝ) ^ Nat.log 2 N +
        max 0 (min ((2 : ℝ) ^ Nat.log 2 N * rpowB) (N : ℝ) -
          (2 : ℝ) ^ Nat.log 2 N * rpowA))| ≤ (Nat.log 2 N : ℝ) + 2 := by
  set K := Nat.log 2 N
  have hcast : (Dynamics.prefixCardIcc logScaleSet N : ℝ) =
      (∑ k ∈ Finset.range K, ((dyadicBlockEnd k - dyadicBlockStart k : ℕ) : ℝ)) +
        ((min (dyadicBlockEnd K) (N + 1) - dyadicBlockStart K : ℕ) : ℝ) := by
    rw [prefixCardIcc_logScaleSet_split hN]; push_cast; rfl
  have hblk_err : ∀ k : ℕ,
      |((dyadicBlockEnd k - dyadicBlockStart k : ℕ) : ℝ) - (rpowB - rpowA) * (2 : ℝ) ^ k| ≤ 1 := by
    intro k
    rw [Nat.cast_sub (dyadicBlockStart_le_dyadicBlockEnd k)]
    have hU1 : (2 : ℝ) ^ k * rpowA ≤ (dyadicBlockStart k : ℝ) := by
      rw [← rpow_k_add_a]; exact Nat.le_ceil _
    have hU2 : (dyadicBlockStart k : ℝ) < (2 : ℝ) ^ k * rpowA + 1 := by
      rw [← rpow_k_add_a]; exact Nat.ceil_lt_add_one (by positivity)
    have hV1 : (2 : ℝ) ^ k * rpowB ≤ (dyadicBlockEnd k : ℝ) := by
      rw [← rpow_k_add_b]; exact Nat.le_ceil _
    have hV2 : (dyadicBlockEnd k : ℝ) < (2 : ℝ) ^ k * rpowB + 1 := by
      rw [← rpow_k_add_b]; exact Nat.ceil_lt_add_one (by positivity)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsum_pow : ∑ k ∈ Finset.range K, (2 : ℝ) ^ k = (2 : ℝ) ^ K - 1 := by
    have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) K
    linarith
  have hsum_err :
      |(∑ k ∈ Finset.range K, ((dyadicBlockEnd k - dyadicBlockStart k : ℕ) : ℝ)) -
        (rpowB - rpowA) * (2 : ℝ) ^ K| ≤ (K : ℝ) + 1 := by
    have h1 :
        |(∑ k ∈ Finset.range K, ((dyadicBlockEnd k - dyadicBlockStart k : ℕ) : ℝ)) -
          ∑ k ∈ Finset.range K, (rpowB - rpowA) * (2 : ℝ) ^ k| ≤ (K : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hblk_err k).trans (by simp))
    have h2 : ∑ k ∈ Finset.range K, (rpowB - rpowA) * (2 : ℝ) ^ k =
        (rpowB - rpowA) * (2 : ℝ) ^ K - (rpowB - rpowA) := by
      rw [← Finset.mul_sum, hsum_pow]; ring
    rw [h2] at h1
    have hba0 : 0 < rpowB - rpowA := sub_pos.2 rpowA_lt_rpowB
    have hba1 : rpowB - rpowA < 1 := by linarith [rpowA_gt_one, rpowB_lt_two]
    rw [abs_le] at h1 ⊢
    exact ⟨by linarith, by linarith⟩
  have htail_cast :
      ((min (dyadicBlockEnd K) (N + 1) - dyadicBlockStart K : ℕ) : ℝ) =
        max 0 (min (dyadicBlockEnd K : ℝ) ((N : ℝ) + 1) - (dyadicBlockStart K : ℝ)) := by
    rcases le_or_gt (dyadicBlockStart K) (min (dyadicBlockEnd K) (N + 1)) with hle | hgt
    · rw [Nat.cast_sub hle, Nat.cast_min, Nat.cast_add, Nat.cast_one, max_eq_right]
      have hleR : (dyadicBlockStart K : ℝ) ≤ min (dyadicBlockEnd K : ℝ) ((N : ℝ) + 1) := by
        rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min]; exact_mod_cast hle
      linarith
    · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero, max_eq_left]
      have hgtR : min (dyadicBlockEnd K : ℝ) ((N : ℝ) + 1) < (dyadicBlockStart K : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min]; exact_mod_cast hgt
      linarith
  have htail_err :
      |((min (dyadicBlockEnd K) (N + 1) - dyadicBlockStart K : ℕ) : ℝ) -
        max 0 (min ((2 : ℝ) ^ K * rpowB) (N : ℝ) - (2 : ℝ) ^ K * rpowA)| ≤ 1 := by
    rw [htail_cast]
    have hU1 : (2 : ℝ) ^ K * rpowA ≤ (dyadicBlockStart K : ℝ) := by
      rw [← rpow_k_add_a]; exact Nat.le_ceil _
    have hU2 : (dyadicBlockStart K : ℝ) < (2 : ℝ) ^ K * rpowA + 1 := by
      rw [← rpow_k_add_a]; exact Nat.ceil_lt_add_one (by positivity)
    have hV1 : (2 : ℝ) ^ K * rpowB ≤ (dyadicBlockEnd K : ℝ) := by
      rw [← rpow_k_add_b]; exact Nat.le_ceil _
    have hV2 : (dyadicBlockEnd K : ℝ) < (2 : ℝ) ^ K * rpowB + 1 := by
      rw [← rpow_k_add_b]; exact Nat.ceil_lt_add_one (by positivity)
    have hmin1 : min ((2 : ℝ) ^ K * rpowB) (N : ℝ) ≤
        min (dyadicBlockEnd K : ℝ) ((N : ℝ) + 1) := min_le_min hV1 (by linarith)
    have hmin2 : min (dyadicBlockEnd K : ℝ) ((N : ℝ) + 1) ≤
        min ((2 : ℝ) ^ K * rpowB) (N : ℝ) + 1 := by
      rcases le_total ((2 : ℝ) ^ K * rpowB) (N : ℝ) with h | h
      · rw [min_eq_left h]; exact le_trans (min_le_left _ _) hV2.le
      · rw [min_eq_right h]; exact min_le_right _ _
    set X := min (dyadicBlockEnd K : ℝ) ((N : ℝ) + 1) - (dyadicBlockStart K : ℝ)
    set Y := min ((2 : ℝ) ^ K * rpowB) (N : ℝ) - (2 : ℝ) ^ K * rpowA
    have hXY : -1 ≤ X - Y ∧ X - Y ≤ 1 := ⟨by linarith, by linarith⟩
    rw [abs_le]
    rcases le_total 0 X with hX | hX <;> rcases le_total 0 Y with hY | hY
    · rw [max_eq_right hX, max_eq_right hY]; exact hXY
    · rw [max_eq_right hX, max_eq_left hY]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hX, max_eq_right hY]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hX, max_eq_left hY]; norm_num
  rw [hcast]
  rw [abs_le] at hsum_err htail_err ⊢
  exact ⟨by linarith, by linarith⟩

private lemma dyadic_model_bounds {P x : ℝ} (hP : 0 < P) (hx1 : P ≤ x) (hx2 : x ≤ 2 * P) :
    ((2 : ℝ) ^ ((3 : ℝ) / 10) - 1) * x ≤
        (rpowB - rpowA) * P + max 0 (min (P * rpowB) x - P * rpowA) ∧
      (rpowB - rpowA) * P + max 0 (min (P * rpowB) x - P * rpowA) ≤
        (2 - (2 : ℝ) ^ ((7 : ℝ) / 10)) * x := by
  have ha1 : 1 < rpowA := rpowA_gt_one
  have ha0 : 0 < rpowA := by linarith
  have hab : rpowA < rpowB := rpowA_lt_rpowB
  have hb0 : 0 < rpowB := by linarith
  have hb2 : rpowB < 2 := rpowB_lt_two
  have hb2a : rpowB < 2 * rpowA := rpowB_lt_two_mul_rpowA
  rw [← rpowB_div_rpowA, ← two_mul_rpowA_div_rpowB]
  have hlo_coeff : rpowB / rpowA - 1 = (rpowB - rpowA) / rpowA := by field_simp
  have hhi_coeff : 2 - 2 * rpowA / rpowB = 2 * (rpowB - rpowA) / rpowB := by field_simp
  rw [hlo_coeff, hhi_coeff]
  rcases le_total x (P * rpowA) with hxa | hax
  · have hmin : min (P * rpowB) x = x := min_eq_right (hxa.trans (by nlinarith))
    rw [hmin, max_eq_left (by linarith), add_zero]
    refine ⟨by rw [div_mul_eq_mul_div, div_le_iff₀ ha0]; nlinarith, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
    have h1 : P * rpowB ≤ 2 * x := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ rpowB - rpowA by linarith)
    linarith
  · rcases le_total x (P * rpowB) with hxb | hbx
    · rw [min_eq_right hxb, max_eq_right (by linarith)]
      exact ⟨by rw [div_mul_eq_mul_div, div_le_iff₀ ha0]; nlinarith,
        by rw [div_mul_eq_mul_div, le_div_iff₀ hb0]; nlinarith⟩
    · rw [min_eq_left hbx, max_eq_right (by nlinarith)]
      refine ⟨?_, by rw [div_mul_eq_mul_div, le_div_iff₀ hb0]; nlinarith⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ ha0]
      have h1 : x ≤ 2 * P * rpowA := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ rpowB - rpowA by linarith)
      linarith

private lemma nat_log_ceil_rpow_eq {c : ℝ} (hc0 : 0 ≤ c) (hc74 : (2 : ℝ) ^ c < 7 / 4)
    {K : ℕ} (hK : 2 ≤ K) : Nat.log 2 ⌈(2 : ℝ) ^ ((K : ℝ) + c)⌉₊ = K := by
  apply le_antisymm
  · refine Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow ?_ ?_)
    · exact Nat.ne_of_gt (lt_of_lt_of_le (by positivity) (two_pow_le_ceil_rpow K hc0))
    · have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hK
      have hc : (⌈(2 : ℝ) ^ ((K : ℝ) + c)⌉₊ : ℝ) < (2 : ℝ) ^ K * (2 : ℝ) ^ c + 1 := by
        have h0 := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ ((K : ℝ) + c) by positivity)
        rwa [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      have hceil : (⌈(2 : ℝ) ^ ((K : ℝ) + c)⌉₊ : ℝ) < ((2 ^ (K + 1) : ℕ) : ℝ) := by
        push_cast [pow_succ]; nlinarith
      exact_mod_cast hceil
  · exact Nat.le_log_of_pow_le one_lt_two (two_pow_le_ceil_rpow K hc0)

private lemma tendsto_ceil_rpow_div_two_pow (c : ℝ) :
    Tendsto (fun K : ℕ ↦ (⌈(2 : ℝ) ^ ((K : ℝ) + c)⌉₊ : ℝ) / (2 : ℝ) ^ K)
      atTop (𝓝 ((2 : ℝ) ^ c)) := by
  have hpow_inv : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hup : Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ c + (1 / 2 : ℝ) ^ K) atTop (𝓝 ((2 : ℝ) ^ c)) := by
    simpa using tendsto_const_nhds.add hpow_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with K
    rw [le_div_iff₀ (by positivity), mul_comm, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
    exact Nat.le_ceil _
  · filter_upwards with K
    rw [div_le_iff₀ (by positivity), add_mul, one_div_pow,
      div_mul_cancel₀ _ (by positivity), mul_comm ((2 : ℝ) ^ c), ← Real.rpow_natCast,
      ← Real.rpow_add two_pos]
    exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The upper natural density of `logScaleSet` equals `2 - 2 ^ (7 / 10)`. -/
theorem upperNaturalDensity_logScaleSet :
    Dynamics.upperNaturalDensity logScaleSet = 2 - (2 : ℝ) ^ ((7 : ℝ) / 10) := by
  set c_up : ℝ := 2 - (2 : ℝ) ^ ((7 : ℝ) / 10)
  apply le_antisymm
  · have herr : Tendsto (fun N : ℕ ↦ ((Nat.log 2 N : ℝ) + 2) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_nat_log_add_div_atTop 2
    have hlim : Tendsto (fun N : ℕ ↦ c_up + ((Nat.log 2 N : ℝ) + 2) / (N : ℝ)) atTop (𝓝 c_up) :=
      by simpa using tendsto_const_nhds.add herr
    refine Dynamics.upperNaturalDensity_le_of_eventually_le_limsup hlim.isBoundedUnder_le
      hlim.limsup_eq.le ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    set K := Nat.log 2 N
    have hP1 : (2 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hP2 : (N : ℝ) ≤ 2 * (2 : ℝ) ^ K := by
      have hle : (N : ℝ) ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
      push_cast [pow_succ] at hle; linarith
    have hmod := (dyadic_model_bounds (by positivity) hP1 hP2).2
    have habs := (abs_le.1 (abs_prefixCardIcc_sub_model_le hN)).2
    rw [div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']
    linarith
  · have hseq_atTop : Tendsto dyadicBlockEnd atTop atTop :=
      tendsto_ceil_rpow_atTop (13 / 20) (by norm_num)
    have hb74 : rpowB < 7 / 4 :=
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (13 : ℝ) / 20 < 7 / 10)).trans
        rpow_seven_tenths_lt_seven_fourths
    have hlog_eq : ∀ K : ℕ, 2 ≤ K → Nat.log 2 (dyadicBlockEnd K) = K := fun K hK ↦
      nat_log_ceil_rpow_eq (by norm_num) hb74 hK
    have hsub_lim : Tendsto
        (fun K : ℕ ↦ (Dynamics.prefixCardIcc logScaleSet (dyadicBlockEnd K) : ℝ) /
          (dyadicBlockEnd K : ℝ))
        atTop (𝓝 c_up) := by
      have hb0_ne : rpowB ≠ 0 := by linarith [rpowA_gt_one, rpowA_lt_rpowB]
      have hc_eq : c_up = 2 * (rpowB - rpowA) / rpowB := by
        simp only [c_up, ← two_mul_rpowA_div_rpowB]; field_simp
      rw [hc_eq]
      have hV_ratio : Tendsto (fun K : ℕ ↦ (dyadicBlockEnd K : ℝ) / (2 : ℝ) ^ K)
          atTop (𝓝 rpowB) := tendsto_ceil_rpow_div_two_pow (13 / 20)
      have herr_K : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 2) / (dyadicBlockEnd K : ℝ)) atTop (𝓝 0) :=
        ((tendsto_nat_log_add_div_atTop 2).comp hseq_atTop).congr'
          (by filter_upwards [eventually_ge_atTop 2] with K hK; simp [hlog_eq K hK])
      have hmain_K : Tendsto
          (fun K : ℕ ↦ (2 * (rpowB - rpowA)) / ((dyadicBlockEnd K : ℝ) / (2 : ℝ) ^ K))
          atTop (𝓝 (2 * (rpowB - rpowA) / rpowB)) := tendsto_const_nhds.div hV_ratio hb0_ne
      have hlo : Tendsto
          (fun K ↦ (2 * (rpowB - rpowA)) / ((dyadicBlockEnd K : ℝ) / (2 : ℝ) ^ K) -
            ((K : ℝ) + 2) / (dyadicBlockEnd K : ℝ))
          atTop (𝓝 (2 * (rpowB - rpowA) / rpowB)) := by simpa using hmain_K.sub herr_K
      have hhi : Tendsto
          (fun K ↦ (2 * (rpowB - rpowA)) / ((dyadicBlockEnd K : ℝ) / (2 : ℝ) ^ K) +
            ((K : ℝ) + 2) / (dyadicBlockEnd K : ℝ))
          atTop (𝓝 (2 * (rpowB - rpowA) / rpowB)) := by simpa using hmain_K.add herr_K
      have hbound_K : ∀ᶠ K in atTop,
          |(Dynamics.prefixCardIcc logScaleSet (dyadicBlockEnd K) : ℝ) -
            2 * (rpowB - rpowA) * (2 : ℝ) ^ K| ≤ (K : ℝ) + 2 ∧
          (0 : ℝ) < (dyadicBlockEnd K : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with K hK
        have hVK_ge : 1 ≤ dyadicBlockEnd K :=
          le_trans Nat.one_le_two_pow
            ((two_pow_le_dyadicBlockStart K).trans (dyadicBlockStart_le_dyadicBlockEnd K))
        have habs := abs_prefixCardIcc_sub_model_le hVK_ge
        rw [hlog_eq K hK] at habs
        have hV_ge_b : (2 : ℝ) ^ K * rpowB ≤ (dyadicBlockEnd K : ℝ) := by
          rw [← rpow_k_add_b]; exact Nat.le_ceil _
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        rw [min_eq_left hV_ge_b, max_eq_right (by have := rpowA_lt_rpowB; nlinarith)] at habs
        exact ⟨by convert habs using 2; ring, by exact_mod_cast hVK_ge⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hbound_K] with K ⟨habs, hVK_pos⟩
        have h1 := (abs_le.1 habs).1
        rw [show (2 * (rpowB - rpowA)) / ((dyadicBlockEnd K : ℝ) / (2 : ℝ) ^ K) -
            ((K : ℝ) + 2) / (dyadicBlockEnd K : ℝ) =
            (2 * (rpowB - rpowA) * (2 : ℝ) ^ K - ((K : ℝ) + 2)) / (dyadicBlockEnd K : ℝ) by
            field_simp, div_le_div_iff_of_pos_right hVK_pos]
        linarith
      · filter_upwards [hbound_K] with K ⟨habs, hVK_pos⟩
        have h1 := (abs_le.1 habs).2
        rw [show (2 * (rpowB - rpowA)) / ((dyadicBlockEnd K : ℝ) / (2 : ℝ) ^ K) +
            ((K : ℝ) + 2) / (dyadicBlockEnd K : ℝ) =
            (2 * (rpowB - rpowA) * (2 : ℝ) ^ K + ((K : ℝ) + 2)) / (dyadicBlockEnd K : ℝ) by
            field_simp, div_le_div_iff_of_pos_right hVK_pos]
        linarith
    exact Dynamics.le_upperNaturalDensity_of_le_liminf_subseq_Icc hseq_atTop hsub_lim.liminf_eq.ge

/-- The lower natural density of `logScaleSet` equals `2 ^ (3 / 10) - 1`. -/
theorem lowerNaturalDensity_logScaleSet :
    Dynamics.lowerNaturalDensity logScaleSet = (2 : ℝ) ^ ((3 : ℝ) / 10) - 1 := by
  set c_lo : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 10) - 1
  apply le_antisymm
  · have hseq_atTop : Tendsto dyadicBlockStart atTop atTop :=
      tendsto_ceil_rpow_atTop (7 / 20) (by norm_num)
    have ha74 : rpowA < 7 / 4 :=
      rpowA_lt_rpowB.trans
        ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (13 : ℝ) / 20 < 7 / 10)).trans
          rpow_seven_tenths_lt_seven_fourths)
    have hlog_eq : ∀ K : ℕ, 2 ≤ K → Nat.log 2 (dyadicBlockStart K) = K := fun K hK ↦
      nat_log_ceil_rpow_eq (by norm_num) ha74 hK
    have hsub_lim : Tendsto
        (fun K : ℕ ↦ (Dynamics.prefixCardIcc logScaleSet (dyadicBlockStart K) : ℝ) /
          (dyadicBlockStart K : ℝ))
        atTop (𝓝 c_lo) := by
      have ha0_ne : rpowA ≠ 0 := by linarith [rpowA_gt_one]
      have hc_eq : c_lo = (rpowB - rpowA) / rpowA := by
        simp only [c_lo, ← rpowB_div_rpowA]; field_simp
      rw [hc_eq]
      have hU_ratio : Tendsto (fun K : ℕ ↦ (dyadicBlockStart K : ℝ) / (2 : ℝ) ^ K)
          atTop (𝓝 rpowA) := tendsto_ceil_rpow_div_two_pow (7 / 20)
      have herr_K : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 3) / (dyadicBlockStart K : ℝ)) atTop (𝓝 0) :=
        ((tendsto_nat_log_add_div_atTop 3).comp hseq_atTop).congr'
          (by filter_upwards [eventually_ge_atTop 2] with K hK; simp [hlog_eq K hK])
      have hmain_K : Tendsto
          (fun K : ℕ ↦ (rpowB - rpowA) / ((dyadicBlockStart K : ℝ) / (2 : ℝ) ^ K))
          atTop (𝓝 ((rpowB - rpowA) / rpowA)) := tendsto_const_nhds.div hU_ratio ha0_ne
      have hlo : Tendsto
          (fun K ↦ (rpowB - rpowA) / ((dyadicBlockStart K : ℝ) / (2 : ℝ) ^ K) -
            ((K : ℝ) + 3) / (dyadicBlockStart K : ℝ))
          atTop (𝓝 ((rpowB - rpowA) / rpowA)) := by simpa using hmain_K.sub herr_K
      have hhi : Tendsto
          (fun K ↦ (rpowB - rpowA) / ((dyadicBlockStart K : ℝ) / (2 : ℝ) ^ K) +
            ((K : ℝ) + 3) / (dyadicBlockStart K : ℝ))
          atTop (𝓝 ((rpowB - rpowA) / rpowA)) := by simpa using hmain_K.add herr_K
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with K hK
        have hUK_ge : 1 ≤ dyadicBlockStart K :=
          le_trans Nat.one_le_two_pow (two_pow_le_dyadicBlockStart K)
        have hUK_pos : (0 : ℝ) < (dyadicBlockStart K : ℝ) := by exact_mod_cast hUK_ge
        have habs := abs_prefixCardIcc_sub_model_le hUK_ge
        rw [hlog_eq K hK] at habs
        have hmax0 : 0 ≤ max 0 (min ((2 : ℝ) ^ K * rpowB) (dyadicBlockStart K : ℝ) -
            (2 : ℝ) ^ K * rpowA) := le_max_left _ _
        have h1 := (abs_le.1 habs).1
        rw [show (rpowB - rpowA) / ((dyadicBlockStart K : ℝ) / (2 : ℝ) ^ K) -
            ((K : ℝ) + 3) / (dyadicBlockStart K : ℝ) =
            ((rpowB - rpowA) * (2 : ℝ) ^ K - ((K : ℝ) + 3)) / (dyadicBlockStart K : ℝ) by
            field_simp, div_le_div_iff_of_pos_right hUK_pos]
        linarith
      · filter_upwards [eventually_ge_atTop 2] with K hK
        have hUK_ge : 1 ≤ dyadicBlockStart K :=
          le_trans Nat.one_le_two_pow (two_pow_le_dyadicBlockStart K)
        have hUK_pos : (0 : ℝ) < (dyadicBlockStart K : ℝ) := by exact_mod_cast hUK_ge
        have habs := abs_prefixCardIcc_sub_model_le hUK_ge
        rw [hlog_eq K hK] at habs
        have hU_lt : (dyadicBlockStart K : ℝ) < (2 : ℝ) ^ K * rpowA + 1 := by
          rw [← rpow_k_add_a]; exact Nat.ceil_lt_add_one (by positivity)
        have hmax1 : max 0 (min ((2 : ℝ) ^ K * rpowB) (dyadicBlockStart K : ℝ) -
            (2 : ℝ) ^ K * rpowA) ≤ 1 := by
          refine max_le (by norm_num) ?_
          have hmin_le := min_le_right ((2 : ℝ) ^ K * rpowB) (dyadicBlockStart K)
          linarith
        have h1 := (abs_le.1 habs).2
        rw [show (rpowB - rpowA) / ((dyadicBlockStart K : ℝ) / (2 : ℝ) ^ K) +
            ((K : ℝ) + 3) / (dyadicBlockStart K : ℝ) =
            ((rpowB - rpowA) * (2 : ℝ) ^ K + ((K : ℝ) + 3)) / (dyadicBlockStart K : ℝ) by
            field_simp, div_le_div_iff_of_pos_right hUK_pos]
        linarith
    let u : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc logScaleSet N : ℝ) / (N : ℝ)
    calc Dynamics.lowerNaturalDensity logScaleSet
        = Filter.liminf u atTop := Dynamics.lowerNaturalDensity_def logScaleSet
      _ ≤ Filter.liminf (u ∘ dyadicBlockStart) atTop :=
          hseq_atTop.liminf_le_liminf_comp
            (Filter.isCoboundedUnder_ge_of_le (Filter.map dyadicBlockStart atTop)
              (Dynamics.prefixCardIcc_div_le_one logScaleSet))
            (Dynamics.isBoundedUnder_ge_prefixCardIcc_div logScaleSet)
      _ = c_lo := hsub_lim.liminf_eq
  · have herr : Tendsto (fun N : ℕ ↦ ((Nat.log 2 N : ℝ) + 2) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_nat_log_add_div_atTop 2
    have hlim : Tendsto (fun N : ℕ ↦ c_lo - ((Nat.log 2 N : ℝ) + 2) / (N : ℝ)) atTop (𝓝 c_lo) :=
      by simpa using tendsto_const_nhds.sub herr
    rw [Dynamics.lowerNaturalDensity_def, ← hlim.liminf_eq]
    refine Filter.liminf_le_liminf ?_ hlim.isBoundedUnder_ge
      (Dynamics.isCoboundedUnder_ge_prefixCardIcc_div logScaleSet)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    set K := Nat.log 2 N
    have hP1 : (2 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hP2 : (N : ℝ) ≤ 2 * (2 : ℝ) ^ K := by
      have hle : (N : ℝ) ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
      push_cast [pow_succ] at hle; linarith
    have hmod := (dyadic_model_bounds (by positivity) hP1 hP2).1
    have habs := (abs_le.1 (abs_prefixCardIcc_sub_model_le hN)).1
    rw [le_div_iff₀ hN_pos, sub_mul, div_mul_cancel₀ _ hN_pos.ne']
    linarith

/-- Strict inequality `d̲(logScaleSet) < d̄(logScaleSet)`. -/
theorem lowerNaturalDensity_lt_upperNaturalDensity_logScaleSet :
    Dynamics.lowerNaturalDensity logScaleSet < Dynamics.upperNaturalDensity logScaleSet := by
  rw [lowerNaturalDensity_logScaleSet, upperNaturalDensity_logScaleSet]
  linarith [rpow_three_tenths_lt_five_fourths, rpow_seven_tenths_lt_seven_fourths]

/-- The natural density of `logScaleSet` does not exist. -/
theorem not_exists_naturalDensity_logScaleSet :
    ¬ ∃ d : ℝ,
      Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc logScaleSet N : ℝ) / (N : ℝ)) atTop (𝓝 d) := by
  rintro ⟨d, hd⟩
  have hup : Dynamics.upperNaturalDensity logScaleSet = d := by
    rw [Dynamics.upperNaturalDensity_def]; exact hd.limsup_eq
  have hlo : Dynamics.lowerNaturalDensity logScaleSet = d := by
    rw [Dynamics.lowerNaturalDensity_def]; exact hd.liminf_eq
  linarith [lowerNaturalDensity_lt_upperNaturalDensity_logScaleSet]

/-- Since `logScaleSet` contains intervals `[dyadicBlockStart k, dyadicBlockEnd k)` of unbounded
length, `logScaleSet` is thick and has interval upper Banach density `1`. -/
theorem upperBanachDensityNat_logScaleSet :
    Dynamics.upperBanachDensityNat logScaleSet = 1 := by
  have hall : ∀ n : ℕ, 1 ≤ n →
      ∃ k : ℕ, Dynamics.natIntervalCount logScaleSet k n = n := by
    intro n _
    obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) + 1) / (rpowB - rpowA))
    have hba : 0 < rpowB - rpowA := sub_pos.2 rpowA_lt_rpowB
    rw [div_lt_iff₀ hba] at hm
    have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have hU : (dyadicBlockStart m : ℝ) < (2 : ℝ) ^ m * rpowA + 1 := by
      rw [← rpow_k_add_a]; exact Nat.ceil_lt_add_one (by positivity)
    have hV : (2 : ℝ) ^ m * rpowB ≤ (dyadicBlockEnd m : ℝ) := by
      rw [← rpow_k_add_b]; exact Nat.le_ceil _
    have hn_le : dyadicBlockStart m + n ≤ dyadicBlockEnd m := by
      exact_mod_cast (show (dyadicBlockStart m : ℝ) + (n : ℝ) < (dyadicBlockEnd m : ℝ) by
        nlinarith).le
    refine ⟨dyadicBlockStart m, ?_⟩
    rw [Dynamics.natIntervalCount_eq_ncard]
    have hset : logScaleSet ∩ Set.Ico (dyadicBlockStart m) (dyadicBlockStart m + n) =
        Set.Ico (dyadicBlockStart m) (dyadicBlockStart m + n) := by
      refine Set.inter_eq_right.2 fun x hx ↦ ?_
      rw [Set.mem_Ico] at hx
      have h1 : 2 ^ m ≤ x := (two_pow_le_dyadicBlockStart m).trans hx.1
      have h2 : x < 2 ^ (m + 1) :=
        lt_of_lt_of_le (lt_of_lt_of_le hx.2 hn_le) (dyadicBlockEnd_le_two_pow_succ m)
      exact (mem_logScaleSet_iff_rpow_of_dyadic h1 h2).2
        ⟨Nat.ceil_le.1 hx.1, Nat.lt_ceil.1 (lt_of_lt_of_le hx.2 hn_le)⟩
    rw [hset, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
    omega
  have hev : ∀ᶠ n : ℕ in atTop,
      (Dynamics.maxNatIntervalCount logScaleSet n : ℝ) / (n : ℝ) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, hk⟩ := hall n hn
    have hmax_eq : Dynamics.maxNatIntervalCount logScaleSet n = n :=
      le_antisymm (Dynamics.maxNatIntervalCount_le logScaleSet n)
        (calc n = Dynamics.natIntervalCount logScaleSet k n := hk.symm
          _ ≤ Dynamics.maxNatIntervalCount logScaleSet n :=
            Dynamics.natIntervalCount_le_maxNatIntervalCount logScaleSet k n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hmax_eq, div_self hn_pos.ne']
  exact tendsto_nhds_unique (Dynamics.tendsto_maxNatIntervalCount_div logScaleSet)
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Complete density and Fourier characterization of `logScaleSet`:
(i) its harmonic logarithmic density exists and equals `3 / 10`;
(ii) it is aperiodic;
(iii) its upper and lower natural densities equal `2 - 2 ^ (7 / 10)` and `2 ^ (3 / 10) - 1`, so
its natural density does not exist. -/
theorem prop_Aprops :
    (Tendsto (fun N : ℕ ↦ harmonicPrefixSum logScaleSet N / Real.log (N : ℝ))
      atTop (𝓝 (3 / 10)) ∧
      upperHarmonicLogDensity logScaleSet = 3 / 10 ∧
      lowerHarmonicLogDensity logScaleSet = 3 / 10) ∧
    IsAperiodicSet logScaleSet ∧
    (Dynamics.upperNaturalDensity logScaleSet = 2 - (2 : ℝ) ^ ((7 : ℝ) / 10) ∧
      Dynamics.lowerNaturalDensity logScaleSet = (2 : ℝ) ^ ((3 : ℝ) / 10) - 1 ∧
      ¬ ∃ d : ℝ,
        Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc logScaleSet N : ℝ) / (N : ℝ))
          atTop (𝓝 d)) :=
  ⟨⟨tendsto_harmonicPrefixSum_logScaleSet, harmonicLogDensity_logScaleSet.1,
    harmonicLogDensity_logScaleSet.2⟩,
   isAperiodicSet_logScaleSet,
   ⟨upperNaturalDensity_logScaleSet, lowerNaturalDensity_logScaleSet,
    not_exists_naturalDensity_logScaleSet⟩⟩

/-! ### 6. Phase-Shift Lemma and Shifted Sum-Product Obstructions -/

private lemma logb_two_lt_of_pow_lt {r : ℝ} (hr : 0 < r) {n m : ℕ} (hn : 0 < n)
    (h : r ^ n < (2 : ℝ) ^ m) : Real.logb 2 r < (m : ℝ) / (n : ℝ) := by
  have h1 := Real.logb_lt_logb one_lt_two (pow_pos hr n) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
  rw [lt_div_iff₀ (by exact_mod_cast hn)]
  linarith

private lemma logb_two_le_of_pow_le {r : ℝ} (hr : 0 < r) {n m : ℕ} (hn : 0 < n)
    (h : r ^ n ≤ (2 : ℝ) ^ m) : Real.logb 2 r ≤ (m : ℝ) / (n : ℝ) := by
  have h1 := Real.logb_le_logb_of_le one_lt_two (pow_pos hr n) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  linarith

private lemma fract_add_eq_of_mem_Ico {w e : ℝ} (h0 : 0 ≤ Int.fract w + e)
    (h1 : Int.fract w + e < 1) : Int.fract (w + e) = Int.fract w + e :=
  Int.fract_eq_iff.2 ⟨h0, h1, ⌊w⌋, by rw [← Int.self_sub_fract]; ring⟩

private lemma fract_not_mem_logScaleInterval {z u : ℝ} (hzu : ∃ k : ℤ, z - u = (k : ℝ))
    (h1 : 13 / 20 ≤ u) (h2 : u < 27 / 20) : Int.fract z ∉ logScaleInterval := by
  obtain ⟨k, hk⟩ := hzu
  rcases lt_or_ge u 1 with hu | hu
  · rw [show Int.fract z = u from Int.fract_eq_iff.2 ⟨by linarith, hu, k, hk⟩,
      mem_logScaleInterval_iff]
    exact fun h ↦ absurd h.2 (not_lt.2 h1)
  · rw [show Int.fract z = u - 1 from
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, k + 1, by push_cast; linarith⟩,
      mem_logScaleInterval_iff]
    exact fun h ↦ by linarith [h.1]

private lemma eps_lt_seven_twentieths (M : ℕ) (hM : 4 ≤ M) :
    Real.logb 2 (1 + 1 / (M : ℝ)) < 7 / 20 := by
  have hM' : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1 : Real.logb 2 (1 + 1 / (M : ℝ)) ≤ Real.logb 2 (5 / 4) := by
    apply Real.logb_le_logb_of_le one_lt_two (by positivity)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hM']
  have h2 : Real.logb 2 (5 / 4) < ((7 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) :=
    logb_two_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num)
  push_cast at h2; linarith

private lemma eps_fifty_eight_lt : Real.logb 2 (1 + 1 / (58 : ℝ)) < 1 / 40 := by
  have h := logb_two_lt_of_pow_lt (r := 1 + 1 / (58 : ℝ)) (n := 40) (m := 1) (by norm_num)
    (by norm_num) (by norm_num)
  push_cast at h; exact h

private lemma abs_logb_add_sub_le {y s : ℝ} (hy : 0 < y) (hs : 100 * |s| ≤ y) :
    |Real.logb 2 (y + s) - Real.logb 2 y| ≤ 1 / 60 := by
  have hs' := abs_le.1 (show |s| ≤ y / 100 by linarith)
  have hys : 0 < y + s := by linarith
  rw [← Real.logb_div hys.ne' hy.ne', abs_le]
  have hr0 : 0 < (y + s) / y := div_pos hys hy
  have hup : (y + s) / y ≤ 101 / 100 := by rw [div_le_iff₀ hy]; linarith
  have hlo : 99 / 100 ≤ (y + s) / y := by rw [le_div_iff₀ hy]; linarith
  constructor
  · have h1 := Real.logb_le_logb_of_le one_lt_two (by norm_num) hlo
    have h2 : Real.logb 2 (100 / 99) ≤ ((1 : ℕ) : ℝ) / ((60 : ℕ) : ℝ) :=
      logb_two_le_of_pow_le (by norm_num) (by norm_num) (by norm_num)
    have h3 : Real.logb 2 (99 / 100) = -Real.logb 2 (100 / 99) := by rw [← Real.logb_inv]; norm_num
    push_cast at h2; linarith
  · have h1 := Real.logb_le_logb_of_le one_lt_two hr0 hup
    have h2 : Real.logb 2 (101 / 100) ≤ ((1 : ℕ) : ℝ) / ((60 : ℕ) : ℝ) :=
      logb_two_le_of_pow_le (by norm_num) (by norm_num) (by norm_num)
    push_cast at h2; linarith

private lemma fract_near_logScaleInterval {z w δ : ℝ} (hw : Int.fract w ∈ logScaleInterval)
    (hzw : |z - w| ≤ δ) (hδ : δ ≤ 7 / 20) :
    7 / 20 - δ ≤ Int.fract z ∧ Int.fract z < 13 / 20 + δ := by
  have h := abs_le.1 hzw
  obtain ⟨hw1, hw2⟩ := mem_logScaleInterval_iff.1 hw
  have heq : Int.fract z = Int.fract w + (z - w) := by
    rw [← fract_add_eq_of_mem_Ico (by linarith) (by linarith)]; ring_nf
  rw [heq]; exact ⟨by linarith, by linarith⟩

/-- General phase-shift lemma: for every `M ≥ 4` and `x, y : ℕ` satisfying `M * x ≤ y` and
`x + y ∈ logScaleSet`, the fractional part `{log₂ y}` lies in `[7 / 20 - log₂(1 + 1 / M), 13 / 20)`.
-/
theorem lem_shiftphase_general (M : ℕ) (hM : 4 ≤ M) {x y : ℕ} (hxy : M * x ≤ y)
    (h : x + y ∈ logScaleSet) :
    Int.fract (Real.logb 2 (y : ℝ)) ∈
      Set.Ico (7 / 20 - Real.logb 2 (1 + 1 / (M : ℝ))) (13 / 20) := by
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with rfl | h0
    · have hx0 : x = 0 := by
        rcases Nat.mul_eq_zero.1 (show M * x = 0 by omega) with h1 | h1
        · omega
        · exact h1
      subst hx0
      exact absurd h zero_not_mem_logScaleSet
    · exact h0
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hxyR : (M : ℝ) * (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  have hA : Int.fract (Real.logb 2 ((x : ℝ) + (y : ℝ))) ∈ logScaleInterval := by
    have hm := (mem_logScaleSet_iff.1 h).2; rwa [Nat.cast_add] at hm
  set e := Real.logb 2 (((x : ℝ) + (y : ℝ)) / (y : ℝ)) with he
  have hxy_pos : (0 : ℝ) < (x : ℝ) + (y : ℝ) := by positivity
  have hsplit : Real.logb 2 ((x : ℝ) + (y : ℝ)) = Real.logb 2 (y : ℝ) + e := by
    rw [he, Real.logb_div hxy_pos.ne' hyR.ne']; ring
  have he0 : 0 ≤ e := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hyR]; simp)
  have heM : e ≤ Real.logb 2 (1 + 1 / (M : ℝ)) := by
    apply Real.logb_le_logb_of_le one_lt_two (div_pos hxy_pos hyR)
    rw [div_le_iff₀ hyR, add_mul, one_mul, add_comm (y : ℝ), one_div, inv_mul_eq_div,
      add_le_add_iff_right, le_div_iff₀ hMR, mul_comm]
    exact hxyR
  have heps := eps_lt_seven_twentieths M hM
  obtain ⟨h1, h2⟩ := mem_logScaleInterval_iff.1 hA
  have e1 : Int.fract (Real.logb 2 (y : ℝ)) =
      Int.fract (Real.logb 2 ((x : ℝ) + (y : ℝ))) + (-e) := by
    rw [← fract_add_eq_of_mem_Ico (by linarith) (by linarith), hsplit]; ring_nf
  rw [e1, Set.mem_Ico]
  exact ⟨by linarith, by linarith⟩

/-- Phase-shift lemma at `M = 58`: if `x, y ∈ posNatSet` satisfy `58 * x ≤ y` and
`x + y ∈ logScaleSet`, then `{log₂ y} ∈ [7 / 20 - log₂(1 + 1 / 58), 13 / 20)`. -/
theorem lem_shiftphase {x y : ℕ} (_hx : x ∈ posNatSet) (_hy : y ∈ posNatSet) (hxy : 58 * x ≤ y)
    (h : x + y ∈ logScaleSet) :
    Int.fract (Real.logb 2 (y : ℝ)) ∈
      Set.Ico (7 / 20 - Real.logb 2 (1 + 1 / (58 : ℝ))) (13 / 20) :=
  lem_shiftphase_general 58 (by norm_num) hxy h

/-- Quantitative ratio-`58` obstruction: there are no `b₀, c₀, b, c ∈ posNatSet` and
`τ ∈ ({0, 1} : Set ℕ)` with `58 * c₀ ≤ b` and `58 * b₀ ≤ c` such that `b₀ + c ∈ logScaleSet`,
`c₀ + b ∈ logScaleSet`, and `b * c + τ ∈ logScaleSet`. -/
theorem thm_q54_a {b₀ c₀ b c τ : ℕ} (hb₀ : b₀ ∈ posNatSet) (hc₀ : c₀ ∈ posNatSet)
    (_hb_pos : b ∈ posNatSet) (_hc_pos : c ∈ posNatSet)
    (hτ : τ ∈ ({0, 1} : Set ℕ)) (hb : 58 * c₀ ≤ b) (hc : 58 * b₀ ≤ c) :
    ¬ (b₀ + c ∈ logScaleSet ∧ c₀ + b ∈ logScaleSet ∧ b * c + τ ∈ logScaleSet) := by
  rintro ⟨h1, h2, h3⟩
  have hc' := Set.mem_Ico.1 (lem_shiftphase hb₀ _hc_pos hc h1)
  have hb' := Set.mem_Ico.1 (lem_shiftphase hc₀ _hb_pos hb h2)
  have hε := eps_fifty_eight_lt
  rw [mem_posNatSet_iff] at hb₀ hc₀
  have hbR : (58 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 58 ≤ b by omega)
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hτR : (τ : ℝ) ≤ 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
  have hbc : (58 : ℝ) ≤ (b : ℝ) * (c : ℝ) := by nlinarith
  have hbc0 : (0 : ℝ) < (b : ℝ) * (c : ℝ) := by linarith
  set η := Real.logb 2 (((b : ℝ) * (c : ℝ) + (τ : ℝ)) / ((b : ℝ) * (c : ℝ))) with hη
  have hη0 : 0 ≤ η := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hbc0]; linarith)
  have hηε : η ≤ Real.logb 2 (1 + 1 / (58 : ℝ)) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) (by rw [div_le_iff₀ hbc0]; nlinarith)
  have hz : Real.logb 2 ((b : ℝ) * (c : ℝ) + (τ : ℝ)) =
      Real.logb 2 (b : ℝ) + Real.logb 2 (c : ℝ) + η := by
    rw [hη, Real.logb_div (by positivity) hbc0.ne',
      Real.logb_mul (by positivity) (by positivity)]; ring
  have h3' : Int.fract (Real.logb 2 ((b : ℝ) * (c : ℝ) + (τ : ℝ))) ∈ logScaleInterval := by
    have hm := (mem_logScaleSet_iff.1 h3).2; push_cast at hm; exact hm
  refine fract_not_mem_logScaleInterval
    (u := Int.fract (Real.logb 2 (b : ℝ)) + Int.fract (Real.logb 2 (c : ℝ)) + η)
    ⟨⌊Real.logb 2 (b : ℝ)⌋ + ⌊Real.logb 2 (c : ℝ)⌋, ?_⟩ (by linarith [hb'.1, hc'.1])
    (by linarith [hb'.2, hc'.2]) h3'
  have e1 := Int.self_sub_fract (Real.logb 2 (b : ℝ))
  have e2 := Int.self_sub_fract (Real.logb 2 (c : ℝ))
  rw [hz]; push_cast; linarith

/-- General integer-shift obstruction: for any `t₁, t₂ : ℤ`, there are no infinite sets
`B, C ⊆ ℕ` (in particular no infinite `B, C ⊆ posNatSet`) such that `b + c + t₁` and `b * c + t₂`
lie in `((↑) : ℕ → ℤ) '' logScaleSet` for all `b ∈ B` and `c ∈ C`. -/
theorem thm_q54_b (t₁ t₂ : ℤ) :
    ¬ ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧
      (∀ b ∈ B, ∀ c ∈ C,
        ((b : ℤ) + (c : ℤ) + t₁) ∈ ((↑) : ℕ → ℤ) '' logScaleSet ∧
          ((b : ℤ) * (c : ℤ) + t₂) ∈ ((↑) : ℕ → ℤ) '' logScaleSet) := by
  rintro ⟨B, C, hB, hC, hBC⟩
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  set S : ℝ := |(b₀ : ℝ) + (t₁ : ℝ)| + |(c₀ : ℝ) + (t₁ : ℝ)| + |(t₂ : ℝ)| with hS
  obtain ⟨c, hcC, hcS⟩ := hC.exists_gt ⌈100 * S⌉₊
  obtain ⟨b, hbB, hbS⟩ := hB.exists_gt ⌈100 * S⌉₊
  have hcS' : 100 * S < (c : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hcS)
  have hbS' : 100 * S < (b : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hbS)
  have hS1 : |(b₀ : ℝ) + (t₁ : ℝ)| ≤ S := by
    rw [hS]; linarith [abs_nonneg ((c₀ : ℝ) + (t₁ : ℝ)), abs_nonneg (t₂ : ℝ)]
  have hS2 : |(c₀ : ℝ) + (t₁ : ℝ)| ≤ S := by
    rw [hS]; linarith [abs_nonneg ((b₀ : ℝ) + (t₁ : ℝ)), abs_nonneg (t₂ : ℝ)]
  have hS3 : |(t₂ : ℝ)| ≤ S := by
    rw [hS]; linarith [abs_nonneg ((b₀ : ℝ) + (t₁ : ℝ)), abs_nonneg ((c₀ : ℝ) + (t₁ : ℝ))]
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS3
  have hcpos : (0 : ℝ) < (c : ℝ) := lt_of_le_of_lt (by positivity) hcS'
  have hbpos : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (by positivity) hbS'
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by exact_mod_cast hcpos)
  obtain ⟨⟨n₁, hn₁A, hn₁⟩, -⟩ := hBC b₀ hb₀ c hcC
  have hn₁R : (n₁ : ℝ) = (c : ℝ) + ((b₀ : ℝ) + (t₁ : ℝ)) := by
    have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) hn₁; push_cast at hcast; linarith
  have hc_near := fract_near_logScaleInterval (z := Real.logb 2 (c : ℝ))
    (w := Real.logb 2 (n₁ : ℝ)) (δ := 1 / 60) (mem_logScaleSet_iff.1 hn₁A).2
    (by rw [abs_sub_comm, hn₁R]; exact abs_logb_add_sub_le hcpos (by linarith)) (by norm_num)
  obtain ⟨⟨n₂, hn₂A, hn₂⟩, -⟩ := hBC b hbB c₀ hc₀
  have hn₂R : (n₂ : ℝ) = (b : ℝ) + ((c₀ : ℝ) + (t₁ : ℝ)) := by
    have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) hn₂; push_cast at hcast; linarith
  have hb_near := fract_near_logScaleInterval (z := Real.logb 2 (b : ℝ))
    (w := Real.logb 2 (n₂ : ℝ)) (δ := 1 / 60) (mem_logScaleSet_iff.1 hn₂A).2
    (by rw [abs_sub_comm, hn₂R]; exact abs_logb_add_sub_le hbpos (by linarith)) (by norm_num)
  obtain ⟨-, ⟨n₃, hn₃A, hn₃⟩⟩ := hBC b hbB c hcC
  have hn₃R : (n₃ : ℝ) = (b : ℝ) * (c : ℝ) + (t₂ : ℝ) := by
    have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) hn₃; push_cast at hcast; linarith
  have hbc : (b : ℝ) ≤ (b : ℝ) * (c : ℝ) := by nlinarith
  have hη' := abs_le.1 (abs_logb_add_sub_le (y := (b : ℝ) * (c : ℝ)) (s := (t₂ : ℝ))
    (by positivity) (by linarith))
  set η := Real.logb 2 ((b : ℝ) * (c : ℝ) + (t₂ : ℝ)) - Real.logb 2 ((b : ℝ) * (c : ℝ))
    with hηdef
  have hz : Real.logb 2 (n₃ : ℝ) = Real.logb 2 (b : ℝ) + Real.logb 2 (c : ℝ) + η := by
    rw [hηdef, hn₃R, Real.logb_mul hbpos.ne' hcpos.ne']; ring
  refine fract_not_mem_logScaleInterval (z := Real.logb 2 (n₃ : ℝ))
    (u := Int.fract (Real.logb 2 (b : ℝ)) + Int.fract (Real.logb 2 (c : ℝ)) + η)
    ⟨⌊Real.logb 2 (b : ℝ)⌋ + ⌊Real.logb 2 (c : ℝ)⌋, ?_⟩ (by linarith [hb_near.1, hc_near.1])
    (by linarith [hb_near.2, hc_near.2]) (mem_logScaleSet_iff.1 hn₃A).2
  have e1 := Int.self_sub_fract (Real.logb 2 (b : ℝ))
  have e2 := Int.self_sub_fract (Real.logb 2 (c : ℝ))
  rw [hz]; push_cast; linarith

/-- Literal statement of Question 5.4: does every `A ⊆ posNatSet` with
`0 < upperHarmonicLogDensity A` contain `B + C` and `B * C + 1` for some infinite sets
`B, C ⊆ posNatSet`? -/
def Question54 : Prop :=
  ∀ A : Set ℕ, A ⊆ posNatSet → 0 < upperHarmonicLogDensity A →
    ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      B + C ⊆ A ∧ (· + 1) '' (B * C) ⊆ A

lemma question54_def :
    Question54 ↔
      ∀ A : Set ℕ, A ⊆ posNatSet → 0 < upperHarmonicLogDensity A →
        ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
          B + C ⊆ A ∧ (· + 1) '' (B * C) ⊆ A := by
  unfold Question54
  rfl

/-- Combined statement of the logarithmic-scale obstruction theorem:
(a) the quantitative ratio-`58` obstruction holds for `τ ∈ {0, 1}`;
(b) for every `t₁, t₂ : ℤ`, no infinite sets `B, C ⊆ posNatSet` satisfy `b + c + t₁ ∈ logScaleSet`
and `b * c + t₂ ∈ logScaleSet`;
in particular, `logScaleSet` has harmonic logarithmic density `3 / 10` yet contains no `B + C`
together with `B * C + 1` for infinite `B, C ⊆ posNatSet`. -/
theorem thm_q54 :
    (∀ b₀ ∈ posNatSet, ∀ c₀ ∈ posNatSet, ∀ b ∈ posNatSet, ∀ c ∈ posNatSet,
      ∀ τ ∈ ({0, 1} : Set ℕ), 58 * c₀ ≤ b → 58 * b₀ ≤ c →
        ¬ (b₀ + c ∈ logScaleSet ∧ c₀ + b ∈ logScaleSet ∧ b * c + τ ∈ logScaleSet)) ∧
    (∀ t₁ t₂ : ℤ, ¬ ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      ∀ b ∈ B, ∀ c ∈ C,
        ((b : ℤ) + (c : ℤ) + t₁) ∈ ((↑) : ℕ → ℤ) '' logScaleSet ∧
          ((b : ℤ) * (c : ℤ) + t₂) ∈ ((↑) : ℕ → ℤ) '' logScaleSet) ∧
    (upperHarmonicLogDensity logScaleSet = 3 / 10 ∧
      lowerHarmonicLogDensity logScaleSet = 3 / 10 ∧
      ¬ ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
        B + C ⊆ logScaleSet ∧ (· + 1) '' (B * C) ⊆ logScaleSet) := by
  refine ⟨fun b₀ hb₀ c₀ hc₀ b hb c hc τ hτ hcb hbc ↦ thm_q54_a hb₀ hc₀ hb hc hτ hcb hbc,
    fun t₁ t₂ ⟨B, C, _, _, hBi, hCi, hBC⟩ ↦ thm_q54_b t₁ t₂ ⟨B, C, hBi, hCi, hBC⟩,
    harmonicLogDensity_logScaleSet.1, harmonicLogDensity_logScaleSet.2, ?_⟩
  rintro ⟨B, C, _, _, hBi, hCi, hsum, hprod⟩
  refine thm_q54_b 0 1 ⟨B, C, hBi, hCi, fun b hb c hc ↦ ⟨?_, ?_⟩⟩
  · exact ⟨b + c, hsum ⟨b, hb, c, hc, rfl⟩, by push_cast; ring⟩
  · exact ⟨b * c + 1, hprod ⟨b * c, ⟨b, hb, c, hc, rfl⟩, rfl⟩, by push_cast; ring⟩

/-- Question 5.4 has a negative answer. -/
theorem not_question_54 : ¬ Question54 := by
  rw [question54_def]
  intro hQ
  have hpos : 0 < upperHarmonicLogDensity logScaleSet := by
    rw [harmonicLogDensity_logScaleSet.1]; norm_num
  exact thm_q54.2.2.2.2 (hQ logScaleSet logScaleSet_subset_posNatSet hpos)

/-- Unshifted consequence for Question 5.2: `logScaleSet ⊆ posNatSet` is aperiodic, has positive
lower natural density, positive upper natural density, positive lower and upper harmonic
logarithmic density (`3 / 10`), and upper Banach density `1`, its natural density does not exist,
and there are no infinite sets `B, C ⊆ posNatSet` with `B + C ⊆ logScaleSet` and
`B * C ⊆ logScaleSet`. -/
theorem rem_q52 :
    logScaleSet ⊆ posNatSet ∧
    IsAperiodicSet logScaleSet ∧
    0 < Dynamics.lowerNaturalDensity logScaleSet ∧
    0 < Dynamics.upperNaturalDensity logScaleSet ∧
    0 < lowerHarmonicLogDensity logScaleSet ∧
    0 < upperHarmonicLogDensity logScaleSet ∧
    0 < Dynamics.upperBanachDensityNat logScaleSet ∧
    (¬ ∃ d : ℝ,
      Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc logScaleSet N : ℝ) / (N : ℝ)) atTop (𝓝 d)) ∧
    ¬ ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      B + C ⊆ logScaleSet ∧ B * C ⊆ logScaleSet := by
  have hlo_pos : 0 < Dynamics.lowerNaturalDensity logScaleSet := by
    rw [lowerNaturalDensity_logScaleSet]
    linarith [Real.one_lt_rpow one_lt_two (by norm_num : (0 : ℝ) < (3 : ℝ) / 10)]
  have hup_pos : 0 < Dynamics.upperNaturalDensity logScaleSet :=
    lt_trans hlo_pos lowerNaturalDensity_lt_upperNaturalDensity_logScaleSet
  have hlog_lo_pos : 0 < lowerHarmonicLogDensity logScaleSet := by
    rw [harmonicLogDensity_logScaleSet.2]; norm_num
  have hlog_up_pos : 0 < upperHarmonicLogDensity logScaleSet := by
    rw [harmonicLogDensity_logScaleSet.1]; norm_num
  have hban_pos : 0 < Dynamics.upperBanachDensityNat logScaleSet := by
    rw [upperBanachDensityNat_logScaleSet]; norm_num
  refine ⟨logScaleSet_subset_posNatSet, isAperiodicSet_logScaleSet, hlo_pos, hup_pos,
    hlog_lo_pos, hlog_up_pos, hban_pos, not_exists_naturalDensity_logScaleSet, ?_⟩
  rintro ⟨B, C, _, _, hBi, hCi, hsum, hprod⟩
  refine thm_q54_b 0 0 ⟨B, C, hBi, hCi, fun b hb c hc ↦ ⟨?_, ?_⟩⟩
  · exact ⟨b + c, hsum ⟨b, hb, c, hc, rfl⟩, by push_cast; ring⟩
  · exact ⟨b * c, hprod ⟨b, hb, c, hc, rfl⟩, by push_cast; ring⟩

end Papers.arxiv_2610_39637
