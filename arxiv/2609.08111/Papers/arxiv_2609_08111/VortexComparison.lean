module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Prasetyo, U. Ubaydillah, H. S. Ramadhan,
   "Bogomol'nyi equations for Kruglov strings", arXiv:2609.08111 (v5),
   https://arxiv.org/abs/2609.08111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08111.ExplicitCases
public import Papers.arxiv_2609_08111.ThreeFourthsCase
public import Papers.arxiv_2609_08111.ThreeHalvesCase
public import Papers.arxiv_2609_08111.CubicCases
public import Papers.arxiv_2609_08111.CubicTwoCase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Section 5.6 and Fig. 5 Analytical Gauge-Ratio Ordering and Core Monotonicity

This module formalizes the analytical ordering of the Bogomol'nyi gauge-field ratios `a' / r`
across all six representative Kruglov models (`σ ∈ {1/2, 3/4, 1, 5/4, 3/2, 2}`) supporting
Section 5.6 and Fig. 5 (`profil_vortex.pdf`, `main.tex:803-807`) of Prasetyo--Ubaydillah--Ramadhan
(`arXiv:2609.08111v5`), together with the strict monotonicity signs (`f' > 0`, `a' < 0`) of radial
BPS vortex profiles on the core (`0 < f < 1`, `a > 0`).

## Main declarations

* `bornInfeldGaugeRatio_lt_threeFourthsGaugeRatio`: strict comparison between the Born--Infeld
  (`σ = 1/2`) and `σ = 3/4` gauge ratios under the Born--Infeld admissibility condition
  `β e^2 (f^2 - 1)^2 < 1`.
* `gaugeRatio_ordering_sigma_ge_threeFourths`: unconditional (`β > 0`) strict ordering across
  `σ ∈ {3/4, 1, 5/4, 3/2, 2}`.
* `gaugeRatio_ordering_fig5`: combined Fig. 5 analytical ordering across all six representative
  models on the interior vortex core `f^2 < 1`.
* `sec5_6_gaugeRatio_ordering_at_params`: specialization to the Section 5.6 numerical parameters
  `β = 9/10`, `e = 1` on `f ∈ [0, 1)`.
* `bps_profile_monotone_signs_on_core` and `bps_profile_strictMono_strictAnti_on_core`: strict
  derivative signs (`0 < deriv f s`, `deriv a s < 0`) and strict monotonicity/antitonicity on
  core intervals where `0 < f < 1` and `a > 0`.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 5.6 (`\label{fig:numSolbeta0.9}`, `main.tex:800-814`, `profil_vortex.pdf`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

/-! ### Private Constitutive Branch Helpers on the Vortex Core -/

private lemma one_lt_threeFourthsY_of_sq_lt_one {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 < 1) : 1 < threeFourthsY β e f := by
  have hle := one_le_threeFourthsY hβ.le e f
  refine lt_of_le_of_ne hle fun h1 ↦ ?_
  have hphi := constitutivePhi_threeFourthsY hβ.le e f
  rw [← h1, constitutivePhi_one, higgsSourceG_apply] at hphi
  have hx : 0 < (β * e ^ 2 / (2 * (3 / 4 : ℝ))) * (f ^ 2 - 1) ^ 2 := by
    have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
    have hf1 : f ^ 2 - 1 ≠ 0 := by linarith
    positivity
  linarith

private lemma one_lt_fiveFourthsY_of_sq_lt_one {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 < 1) : 1 < fiveFourthsY β e f := by
  have hle := one_le_fiveFourthsY hβ.le e f
  refine lt_of_le_of_ne hle fun h1 ↦ ?_
  have hphi := constitutivePhi_fiveFourthsY hβ.le e f
  rw [← h1, constitutivePhi_one, higgsSourceG_apply] at hphi
  have hx : 0 < (β * e ^ 2 / (2 * (5 / 4 : ℝ))) * (f ^ 2 - 1) ^ 2 := by
    have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
    have hf1 : f ^ 2 - 1 ≠ 0 := by linarith
    positivity
  linarith

private lemma one_lt_threeHalvesY_of_sq_lt_one {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 < 1) : 1 < threeHalvesY β e f := by
  have hle := one_le_threeHalvesY hβ.le e f
  refine lt_of_le_of_ne hle fun h1 ↦ ?_
  have hphi := constitutivePhi_threeHalvesY hβ.le e f
  rw [← h1, constitutivePhi_one, higgsSourceG_apply] at hphi
  have hx : 0 < (β * e ^ 2 / (2 * (3 / 2 : ℝ))) * (f ^ 2 - 1) ^ 2 := by
    have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
    have hf1 : f ^ 2 - 1 ≠ 0 := by linarith
    positivity
  linarith

private lemma one_lt_cubicTwoY_of_sq_lt_one {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 < 1) : 1 < cubicTwoY β e f := by
  have hle := one_le_cubicTwoY hβ.le e f
  refine lt_of_le_of_ne hle fun h1 ↦ ?_
  have hphi := constitutivePhi_cubicTwoY hβ.le e f
  rw [← h1, constitutivePhi_one, higgsSourceG_apply] at hphi
  have hx : 0 < (β * e ^ 2 / (2 * (2 : ℝ))) * (f ^ 2 - 1) ^ 2 := by
    have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
    have hf1 : f ^ 2 - 1 ≠ 0 := by linarith
    positivity
  linarith

/-! ### Analytical Gauge-Ratio Ordering Across `σ ∈ {1/2, 3/4, 1, 5/4, 3/2, 2}` -/

/-- Under the Born--Infeld admissibility bound `β e^2 (f^2 - 1)^2 < 1`, the Born--Infeld
(`σ = 1/2`) gauge ratio lies strictly below the `σ = 3/4` gauge ratio on `f^2 < 1`. -/
theorem bornInfeldGaugeRatio_lt_threeFourthsGaugeRatio {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 < 1) (hdom : β * e ^ 2 * (f ^ 2 - 1) ^ 2 < 1) :
    bornInfeldGaugeRatio β e f < threeFourthsGaugeRatio β e f := by
  set x : ℝ := β * e ^ 2 * (f ^ 2 - 1) ^ 2
  set Y : ℝ := threeFourthsY β e f
  set u : ℝ := Y ^ ((1 : ℝ) / 4)
  have hY1 : 1 < Y := one_lt_threeFourthsY_of_sq_lt_one hβ he hf
  have hYpos : 0 < Y := lt_trans zero_lt_one hY1
  have hu1 : 1 < u := Real.one_lt_rpow hY1 (by norm_num)
  have hupos : 0 < u := lt_trans zero_lt_one hu1
  have hu4 : u ^ 4 = Y := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have hYm12 : Y ^ (-(1 / 2 : ℝ)) = (u ^ 2)⁻¹ := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le, ← Real.rpow_neg hYpos.le]
    norm_num
  have hphi := constitutivePhi_threeFourthsY hβ.le e f
  rw [constitutivePhi_apply, higgsSourceG_apply,
    show 2 * (3 / 4 : ℝ) - 2 = -(1 / 2 : ℝ) by norm_num] at hphi
  change (Y - 1) * Y ^ (-(1 / 2 : ℝ)) = _ at hphi
  rw [hYm12, ← hu4] at hphi
  have hrel : 3 * (u ^ 4 - 1) = 2 * x * u ^ 2 := by
    have hphi' : (u ^ 4 - 1) * (u ^ 2)⁻¹ = 2 * x / 3 := by
      have hx : (β * e ^ 2 / (2 * (3 / 4 : ℝ))) * (f ^ 2 - 1) ^ 2 = 2 * x / 3 := by
        dsimp [x]; ring
      linarith
    field_simp [hupos.ne'] at hphi'
    linarith
  have hrad_pos : 0 < 1 - x := sub_pos.mpr hdom
  have hsq_lt : (1 - x) * u ^ 2 < 1 := by
    have hpos : 0 < (u ^ 2 - 1) * (3 * u ^ 2 + 1) := by nlinarith
    linarith [show 2 * (1 - (1 - x) * u ^ 2) =
      (u ^ 2 - 1) * (3 * u ^ 2 + 1) + (2 * x * u ^ 2 - 3 * (u ^ 4 - 1)) by ring]
  have hsqrt_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hrad_pos
  have husq : (u * Real.sqrt (1 - x)) ^ 2 = (1 - x) * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    ring
  have hu_sqrt : u * Real.sqrt (1 - x) < 1 := by
    have hprod_pos : 0 < u * Real.sqrt (1 - x) := mul_pos hupos hsqrt_pos
    nlinarith [husq]
  have hu_lt_inv : u < (Real.sqrt (1 - x))⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hsqrt_pos).mpr (by simpa using hu_sqrt)
  have hneg : e ^ 2 * (f ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero he) (sub_neg.mpr hf)
  rw [bornInfeldGaugeRatio_apply, threeFourthsGaugeRatio_apply, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_left hu_lt_inv hneg

/-- Unconditional (`β > 0`) strict ordering of the gauge-field ratios `a'/r` across
`σ ∈ {3/4, 1, 5/4, 3/2, 2}` on the interior vortex core `f^2 < 1`. -/
theorem gaugeRatio_ordering_sigma_ge_threeFourths {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 < 1) :
    threeFourthsGaugeRatio β e f < maxwellGaugeRatio e f ∧
      maxwellGaugeRatio e f < fiveFourthsGaugeRatio β e f ∧
      fiveFourthsGaugeRatio β e f < threeHalvesGaugeRatio β e f ∧
      threeHalvesGaugeRatio β e f < cubicTwoGaugeRatio β e f ∧
      cubicTwoGaugeRatio β e f < 0 := by
  set x : ℝ := β * e ^ 2 * (f ^ 2 - 1) ^ 2
  have hneg : e ^ 2 * (f ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero he) (sub_neg.mpr hf)
  -- `σ = 3/4` vs `σ = 1`
  set u : ℝ := threeFourthsY β e f ^ ((1 : ℝ) / 4)
  have hu1 : 1 < u := Real.one_lt_rpow (one_lt_threeFourthsY_of_sq_lt_one hβ he hf) (by norm_num)
  have h34_lt_1 : threeFourthsGaugeRatio β e f < maxwellGaugeRatio e f := by
    rw [threeFourthsGaugeRatio_apply, maxwellGaugeRatio_apply]
    change e ^ 2 * (f ^ 2 - 1) * u < e ^ 2 * (f ^ 2 - 1)
    simpa [mul_one] using mul_lt_mul_of_neg_left hu1 hneg
  -- `σ = 1` vs `σ = 5/4`
  set Y54 : ℝ := fiveFourthsY β e f
  have hY54_gt : 1 < Y54 := one_lt_fiveFourthsY_of_sq_lt_one hβ he hf
  have hY54_pos : 0 < Y54 := lt_trans zero_lt_one hY54_gt
  set s : ℝ := Y54 ^ ((1 : ℝ) / 4)
  have hs1 : 1 < s := Real.one_lt_rpow hY54_gt (by norm_num)
  have hs_pos : 0 < s := lt_trans zero_lt_one hs1
  have hs_inv : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
  have h1_lt_54 : maxwellGaugeRatio e f < fiveFourthsGaugeRatio β e f := by
    rw [maxwellGaugeRatio_apply, fiveFourthsGaugeRatio_apply, Real.rpow_neg hY54_pos.le]
    simpa [mul_one, s, Y54] using mul_lt_mul_of_neg_left hs_inv hneg
  -- `σ = 5/4` vs `σ = 3/2`
  set Y32 : ℝ := threeHalvesY β e f
  have hY32_gt : 1 < Y32 := one_lt_threeHalvesY_of_sq_lt_one hβ he hf
  have hY32_pos : 0 < Y32 := lt_trans zero_lt_one hY32_gt
  set w : ℝ := Y32 ^ ((1 : ℝ) / 2)
  have hw1 : 1 < w := Real.one_lt_rpow hY32_gt (by norm_num)
  have hw_pos : 0 < w := lt_trans zero_lt_one hw1
  have hs4 : s ^ 4 = Y54 := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY54_pos.le]; norm_num
  have hs2 : Y54 ^ ((1 : ℝ) / 2) = s ^ 2 := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY54_pos.le]; norm_num
  have hw2 : w ^ 2 = Y32 := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY32_pos.le]; norm_num
  have hphi54 : 5 * (s ^ 6 - s ^ 2) = 2 * x := by
    have hphi := constitutivePhi_fiveFourthsY hβ.le e f
    rw [constitutivePhi_apply, higgsSourceG_apply,
      show 2 * (5 / 4 : ℝ) - 2 = (1 : ℝ) / 2 by norm_num] at hphi
    change (Y54 - 1) * Y54 ^ ((1 : ℝ) / 2) = _ at hphi
    rw [hs2, ← hs4] at hphi
    have hx : (β * e ^ 2 / (2 * (5 / 4 : ℝ))) * (f ^ 2 - 1) ^ 2 = 2 * x / 5 := by
      dsimp [x]; ring
    linarith
  have hphi32 : 3 * (w ^ 4 - w ^ 2) = x := by
    have hphi := constitutivePhi_threeHalvesY hβ.le e f
    rw [constitutivePhi_apply, higgsSourceG_apply,
      show 2 * (3 / 2 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at hphi
    change (Y32 - 1) * Y32 = _ at hphi
    rw [← hw2] at hphi
    have hx : (β * e ^ 2 / (2 * (3 / 2 : ℝ))) * (f ^ 2 - 1) ^ 2 = x / 3 := by
      dsimp [x]; ring
    linarith
  have hsw : s < w := by
    by_contra hle
    push Not at hle
    have hmono : w ^ 4 - w ^ 2 ≤ s ^ 4 - s ^ 2 := by
      have hfac : (s ^ 4 - s ^ 2) - (w ^ 4 - w ^ 2) = (s ^ 2 - w ^ 2) * (s ^ 2 + w ^ 2 - 1) := by
        ring
      have h1 : 0 ≤ s ^ 2 - w ^ 2 := by nlinarith [hs1, hw1, hle]
      have h2 : 0 ≤ s ^ 2 + w ^ 2 - 1 := by nlinarith [hs1, hw1]
      have hge0 : 0 ≤ (s ^ 2 - w ^ 2) * (s ^ 2 + w ^ 2 - 1) := mul_nonneg h1 h2
      linarith
    have hpos : 0 < s ^ 2 * (s ^ 2 - 1) * (5 * s ^ 2 - 1) := by
      have h1 : 0 < s ^ 2 - 1 := by nlinarith [hs1]
      have h2 : 0 < 5 * s ^ 2 - 1 := by nlinarith [hs1]
      positivity
    have hid : 5 * (s ^ 6 - s ^ 2) - 6 * (s ^ 4 - s ^ 2) =
        s ^ 2 * (s ^ 2 - 1) * (5 * s ^ 2 - 1) := by ring
    linarith
  have h54_lt_32 : fiveFourthsGaugeRatio β e f < threeHalvesGaugeRatio β e f := by
    rw [fiveFourthsGaugeRatio_apply, threeHalvesGaugeRatio_apply,
      Real.rpow_neg hY54_pos.le, Real.rpow_neg hY32_pos.le]
    exact mul_lt_mul_of_neg_left (inv_strictAnti₀ hs_pos hsw) hneg
  -- `σ = 3/2` vs `σ = 2`
  set Y2 : ℝ := cubicTwoY β e f
  have hY2_gt : 1 < Y2 := one_lt_cubicTwoY_of_sq_lt_one hβ he hf
  have hphi2 : 4 * (Y2 ^ 3 - Y2 ^ 2) = x := by
    have hphi := constitutivePhi_cubicTwoY hβ.le e f
    rw [constitutivePhi_apply, higgsSourceG_apply,
      show 2 * (2 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hphi
    change (Y2 - 1) * Y2 ^ 2 = _ at hphi
    have hx : (β * e ^ 2 / (2 * (2 : ℝ))) * (f ^ 2 - 1) ^ 2 = x / 4 := by
      dsimp [x]; ring
    linarith
  have hwY2 : w < Y2 := by
    by_contra hle
    push Not at hle
    have hmono : Y2 ^ 3 - Y2 ^ 2 ≤ w ^ 3 - w ^ 2 := by
      have hfac : (w ^ 3 - w ^ 2) - (Y2 ^ 3 - Y2 ^ 2) =
          (w - Y2) * (w * (w - 1) + Y2 * (Y2 - 1) + w * Y2) := by ring
      have h1 : 0 ≤ w - Y2 := by linarith
      have h2 : 0 ≤ w * (w - 1) + Y2 * (Y2 - 1) + w * Y2 := by nlinarith [hw1, hY2_gt]
      have hge0 : 0 ≤ (w - Y2) * (w * (w - 1) + Y2 * (Y2 - 1) + w * Y2) := mul_nonneg h1 h2
      linarith
    have hpos : 0 < w ^ 2 * (w - 1) * (3 * w - 1) := by
      have h1 : 0 < w - 1 := sub_pos.mpr hw1
      have h2 : 0 < 3 * w - 1 := by linarith
      positivity
    have hid : 3 * (w ^ 4 - w ^ 2) - 4 * (w ^ 3 - w ^ 2) = w ^ 2 * (w - 1) * (3 * w - 1) := by
      ring
    linarith
  have h32_lt_2 : threeHalvesGaugeRatio β e f < cubicTwoGaugeRatio β e f := by
    rw [threeHalvesGaugeRatio_apply, cubicTwoGaugeRatio_apply,
      Real.rpow_neg hY32_pos.le, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_left (inv_strictAnti₀ hw_pos hwY2) hneg
  have h2_neg : cubicTwoGaugeRatio β e f < 0 := by
    rw [cubicTwoGaugeRatio_apply]
    exact div_neg_of_neg_of_pos hneg (lt_trans zero_lt_one hY2_gt)
  exact ⟨h34_lt_1, h1_lt_54, h54_lt_32, h32_lt_2, h2_neg⟩

/-- Complete Section 5.6 / Fig. 5 analytical ordering of the Bogomol'nyi gauge-field ratios
`a'/r` across all six representative models (`σ ∈ {1/2, 3/4, 1, 5/4, 3/2, 2}`) on `f^2 < 1`:
the ordering for `σ ≥ 3/4` holds unconditionally for all `β > 0`, and under the Born--Infeld
admissibility condition `β e^2 (f^2 - 1)^2 < 1` the `σ = 1/2` ratio lies strictly below `σ = 3/4`.
-/
theorem gaugeRatio_ordering_fig5 {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0) (hf : f ^ 2 < 1) :
    (threeFourthsGaugeRatio β e f < maxwellGaugeRatio e f ∧
      maxwellGaugeRatio e f < fiveFourthsGaugeRatio β e f ∧
      fiveFourthsGaugeRatio β e f < threeHalvesGaugeRatio β e f ∧
      threeHalvesGaugeRatio β e f < cubicTwoGaugeRatio β e f ∧
      cubicTwoGaugeRatio β e f < 0) ∧
    (β * e ^ 2 * (f ^ 2 - 1) ^ 2 < 1 →
      bornInfeldGaugeRatio β e f < threeFourthsGaugeRatio β e f) :=
  ⟨gaugeRatio_ordering_sigma_ge_threeFourths hβ he hf,
    fun hdom ↦ bornInfeldGaugeRatio_lt_threeFourthsGaugeRatio hβ he hf hdom⟩

/-- Specialization of the Fig. 5 gauge-ratio ordering to the Section 5.6 numerical parameters
`β = 9/10`, `e = 1` across `f ∈ [0, 1)` (`main.tex:800-807`, `profil_vortex.pdf`). -/
theorem sec5_6_gaugeRatio_ordering_at_params {f : ℝ} (hf : f ∈ Set.Ico (0 : ℝ) 1) :
    bornInfeldGaugeRatio (9 / 10) 1 f < threeFourthsGaugeRatio (9 / 10) 1 f ∧
      threeFourthsGaugeRatio (9 / 10) 1 f < maxwellGaugeRatio 1 f ∧
      maxwellGaugeRatio 1 f < fiveFourthsGaugeRatio (9 / 10) 1 f ∧
      fiveFourthsGaugeRatio (9 / 10) 1 f < threeHalvesGaugeRatio (9 / 10) 1 f ∧
      threeHalvesGaugeRatio (9 / 10) 1 f < cubicTwoGaugeRatio (9 / 10) 1 f ∧
      cubicTwoGaugeRatio (9 / 10) 1 f < 0 := by
  have hf_sq : f ^ 2 < 1 := by nlinarith [hf.1, hf.2]
  have hdom : (9 / 10 : ℝ) * (1 : ℝ) ^ 2 * (f ^ 2 - 1) ^ 2 < 1 :=
    bornInfeld_sq_lt_one_of_mem_Icc (by norm_num) one_ne_zero (by norm_num)
      (Set.Ico_subset_Icc_self hf)
  obtain ⟨hrest, hbi⟩ :=
    gaugeRatio_ordering_fig5 (β := 9 / 10) (e := 1) (f := f) (by norm_num) one_ne_zero hf_sq
  exact ⟨hbi hdom, hrest⟩

/-! ### Monotonicity Signs of Radial BPS Vortex Profiles on the Core -/

/-- On the interior vortex core (`0 < f s < 1`, `0 < a s`, `e ≠ 0`), any radial BPS profile `(f, a)`
satisfying `f' = a f / r` and `a'/r = e^2 (f^2 - 1) Y^(1 - σ)` with `Y > 0` has `f'(s) > 0`
and `a'(s) < 0` (matching Fig. 5, where `f(r)` increases and `a(r)` decreases). -/
theorem bps_profile_monotone_signs_on_core {σ e : ℝ} (he : e ≠ 0) {f a Y : ℝ → ℝ}
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (hY_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < Y s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv a s / s = e ^ 2 * (f s ^ 2 - 1) * Y s ^ (1 - σ))
    {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ))
    (hf0 : 0 < f s) (hf1 : f s < 1) (ha0 : 0 < a s) :
    0 < deriv f s ∧ deriv a s < 0 := by
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  have hf_deriv : deriv f s = a s * f s / s := (hf_bps s hs).deriv
  have ha_eq : deriv a s = s * (e ^ 2 * (f s ^ 2 - 1) * Y s ^ (1 - σ)) := by
    have h := ha_bps s hs
    rw [div_eq_iff hs_pos.ne'] at h
    linarith
  have hf_pos : 0 < deriv f s := by
    rw [hf_deriv]
    positivity
  have hneg : e ^ 2 * (f s ^ 2 - 1) * Y s ^ (1 - σ) < 0 := by
    have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
    have hf_sub : f s ^ 2 - 1 < 0 := by nlinarith
    have hYp : 0 < Y s ^ (1 - σ) := Real.rpow_pos_of_pos (hY_pos s hs) (1 - σ)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he2 hf_sub) hYp
  have ha_neg : deriv a s < 0 := by
    rw [ha_eq]
    exact mul_neg_of_pos_of_neg hs_pos hneg
  exact ⟨hf_pos, ha_neg⟩

/-- Interval monotonicity corollary (`Fig. 5`): on any compact core interval `[r₁, r₂] ⊂ (0, ∞)`
where `0 < f < 1` and `0 < a`, the Higgs profile `f` is strictly increasing and the gauge profile
`a` is strictly decreasing. -/
theorem bps_profile_strictMono_strictAnti_on_core {σ e : ℝ} (he : e ≠ 0) {f a Y : ℝ → ℝ}
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (hY_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < Y s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv a s / s = e ^ 2 * (f s ^ 2 - 1) * Y s ^ (1 - σ))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hcore : ∀ s ∈ Set.Icc r₁ r₂, 0 < f s ∧ f s < 1 ∧ 0 < a s) :
    StrictMonoOn f (Set.Icc r₁ r₂) ∧ StrictAntiOn a (Set.Icc r₁ r₂) := by
  have hsub : ∀ s ∈ Set.Icc r₁ r₂, s ∈ Set.Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le hr₁ hs.1
  have hcont_f : ContinuousOn f (Set.Icc r₁ r₂) :=
    fun s hs ↦ (hf_bps s (hsub s hs)).continuousAt.continuousWithinAt
  have hcont_a : ContinuousOn a (Set.Icc r₁ r₂) :=
    fun s hs ↦ (ha_deriv s (hsub s hs)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc r₁ r₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r₁ r₂) hcont_f fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hmem := Set.Ioo_subset_Icc_self hs
    obtain ⟨hf0, hf1, ha0⟩ := hcore s hmem
    exact (bps_profile_monotone_signs_on_core he hf_bps hY_pos ha_bps
      (hsub s hmem) hf0 hf1 ha0).1
  have hanti : StrictAntiOn a (Set.Icc r₁ r₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₁ r₂) hcont_a fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hmem := Set.Ioo_subset_Icc_self hs
    obtain ⟨hf0, hf1, ha0⟩ := hcore s hmem
    exact (bps_profile_monotone_signs_on_core he hf_bps hY_pos ha_bps
      (hsub s hmem) hf0 hf1 ha0).2
  exact ⟨hmono, hanti⟩

end Papers.arxiv_2609_08111
end
