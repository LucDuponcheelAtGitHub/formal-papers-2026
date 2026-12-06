/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.CriticalResolvent
public import Papers.arxiv_2606_20685.HopfNormalForm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bootstrap Constants and Pointwise Nonlinear Forcing Bounds at $\delta = \pi/2$

Defines the universal renormalization block period `critBlockPeriod`, amplification factor
`critBootM`, remainder and cubic normal-form constants (`critNextRemC`, `critResRemC`,
`critBlockDamping`, `critKappa`, `critStepEps`, `critInitEnergyBound`, `critDecCoeff`,
`critGlobalAmpC`), and pointwise Taylor forcing bounds on `critNonlin` needed for the
single-block normal-form bootstrap.

## Main declarations

* `Papers.arxiv_2606_20685.critBlockPeriod`,
  `Papers.arxiv_2606_20685.critBootM`,
  `Papers.arxiv_2606_20685.critNextRemC`,
  `Papers.arxiv_2606_20685.critResRemC`,
  `Papers.arxiv_2606_20685.critBlockDamping`,
  `Papers.arxiv_2606_20685.critKappa`,
  `Papers.arxiv_2606_20685.critStepEps`,
  `Papers.arxiv_2606_20685.critInitEnergyBound`,
  `Papers.arxiv_2606_20685.critDecCoeff`,
  `Papers.arxiv_2606_20685.critGlobalAmpC`.
* `Papers.arxiv_2606_20685.one_lt_critBlockDamping`,
  `Papers.arxiv_2606_20685.abs_critTildeForcing_le`,
  `Papers.arxiv_2606_20685.abs_critTildeForcing_sub_cubic_le`,
  `Papers.arxiv_2606_20685.abs_integral_critTildeY_mul_le`.

## Source correspondence

* Supports the formal disproof analysis of `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`).

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology

/-! ### 1. Universal Constants and Analytic Helpers -/

section BootstrapConstants

/-- Remainder kernel exponential prefactor from `exists_abs_critTildeY_le_exp`. -/
noncomputable def critDecayK : ℝ :=
  Classical.choose exists_abs_critTildeY_le_exp

/-- Nonnegativity of `critDecayK`. -/
theorem critDecayK_nonneg : 0 ≤ critDecayK :=
  (Classical.choose_spec exists_abs_critTildeY_le_exp).1

/-- Exponential decay bound `|critTildeY τ| ≤ critDecayK * Real.exp (-τ / 4)` for `0 ≤ τ`. -/
theorem abs_critTildeY_le_exp {τ : ℝ} (hτ : 0 ≤ τ) :
    |critTildeY τ| ≤ critDecayK * Real.exp (-τ / 4) :=
  (Classical.choose_spec exists_abs_critTildeY_le_exp).2 τ hτ

/-- Uniform bound `|critTildeY τ| ≤ critDecayK` for `0 ≤ τ`. -/
theorem abs_critTildeY_le {τ : ℝ} (hτ : 0 ≤ τ) : |critTildeY τ| ≤ critDecayK := by
  have hexp : Real.exp (-τ / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (abs_critTildeY_le_exp hτ).trans (mul_le_of_le_one_right critDecayK_nonneg hexp)

private lemma exists_critBlockPeriodNat :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      3 * critDecayK * Real.exp (-(((m₀ : ℝ) * (2 * Real.pi) - Real.pi) / 4)) ≤ 1 / 8 := by
  have hlim : Tendsto (fun m : ℕ ↦
      3 * critDecayK * Real.exp (-(((m : ℝ) * (2 * Real.pi) - Real.pi) / 4))) atTop (𝓝 0) := by
    have harg : Tendsto (fun m : ℕ ↦ -(((m : ℝ) * (2 * Real.pi) - Real.pi) / 4))
        atTop atBot := by
      have hlin : Tendsto (fun m : ℕ ↦ -(Real.pi / 2) * (m : ℝ) + Real.pi / 4) atTop atBot := by
        simpa only [neg_div, neg_sub] using
          ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
            (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0)).atBot_add
            (tendsto_const_nhds (x := Real.pi / 4)))
      refine hlin.congr fun m ↦ ?_
      ring
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp harg).const_mul (3 * critDecayK)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  exact ⟨max N 1, le_max_right _ _, (hN (max N 1) (le_max_left _ _)).le⟩

/-- Integer number of $2\pi$ periods in a single discrete renormalization block. -/
noncomputable def critBlockPeriodNat : ℕ :=
  Classical.choose exists_critBlockPeriodNat

private lemma one_le_critBlockPeriodNat : 1 ≤ critBlockPeriodNat :=
  (Classical.choose_spec exists_critBlockPeriodNat).1

/-- Block duration $T_0 = 2\pi m_0$ chosen so $3 K e^{-(T_0 - \pi)/4} \le 1 / 8$. -/
noncomputable def critBlockPeriod : ℝ :=
  (critBlockPeriodNat : ℝ) * (2 * Real.pi)

/-- Definitional unfolding of `critBlockPeriod`. -/
theorem critBlockPeriod_def : critBlockPeriod = (critBlockPeriodNat : ℝ) * (2 * Real.pi) := by rfl

/-- Lower bound `2 * Real.pi ≤ critBlockPeriod`. -/
theorem two_pi_le_critBlockPeriod : 2 * Real.pi ≤ critBlockPeriod := by
  rw [critBlockPeriod_def]
  have hm : (1 : ℝ) ≤ critBlockPeriodNat := by exact_mod_cast one_le_critBlockPeriodNat
  nlinarith [Real.pi_pos]

/-- Strict positivity of `critBlockPeriod`. -/
theorem critBlockPeriod_pos : 0 < critBlockPeriod := by
  linarith [Real.pi_pos, two_pi_le_critBlockPeriod]

/-- Delay separation bound `critDelay ≤ critBlockPeriod - critDelay`. -/
theorem critDelay_lt_critBlockPeriod_sub :
    critDelay ≤ critBlockPeriod - critDelay := by
  rw [critDelay_def]
  linarith [Real.pi_pos, two_pi_le_critBlockPeriod]

/-- Kernel contraction bound `3 * critDecayK * Real.exp (-(critBlockPeriod - Real.pi) / 4) ≤ 1 / 8`.
-/
theorem critDecay_contract :
    3 * critDecayK * Real.exp (-(critBlockPeriod - Real.pi) / 4) ≤ 1 / 8 := by
  have h := (Classical.choose_spec exists_critBlockPeriodNat).2
  change 3 * critDecayK * Real.exp (-((critBlockPeriod - Real.pi) / 4)) ≤ 1 / 8 at h
  rwa [neg_div]

/-- Uniform bound on `∫ s in 0..τ, Real.exp (-(τ - s) / 4) ≤ 4`. -/
theorem integral_exp_neg_quarter_le (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, Real.exp (-(τ - s) / 4) ≤ 4 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun r : ℝ ↦ Real.exp (-r / 4)) τ (a := (0 : ℝ)) (b := τ)
  rw [sub_self, sub_zero] at hcomp
  have hexp_fn : (fun r : ℝ ↦ Real.exp (-r / 4)) = fun r ↦ Real.exp (-(1 / 4 : ℝ) * r) := by
    ext r; ring_nf
  rw [hcomp, hexp_fn, intervalIntegral.integral_comp_mul_left Real.exp
    (by norm_num : (-(1 / 4 : ℝ)) ≠ 0), mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]
  have hpos : 0 < Real.exp (-(1 / 4 : ℝ) * τ) := Real.exp_pos _
  nlinarith

private lemma pow_three_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b), add_nonneg ha hb]

private lemma pow_four_add_le (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h4 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h2 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring]

/-- Continuity bootstrap principle on `[t₀, t₀ + T]`: if `f t₀ < 0` and nonpositivity on
`[t₀, t₁]` implies `f t₁ < 0` for all `t₁ ∈ (t₀, t₀ + T]`, then `f < 0` on `[t₀, t₀ + T]`. -/
theorem forall_Icc_lt_zero_of_shift_bootstrap {t₀ T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc t₀ (t₀ + T))) (hf0 : f t₀ < 0)
    (hboot : ∀ t₁ ∈ Ioc t₀ (t₀ + T), (∀ t ∈ Icc t₀ t₁, f t ≤ 0) → f t₁ < 0) :
    ∀ t ∈ Icc t₀ (t₀ + T), f t < 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_hit, ht_mem, ht_ge⟩ := hnot
  let S : Set ℝ := {t ∈ Icc t₀ (t₀ + T) | 0 ≤ f t}
  have hS_ne : S.Nonempty := ⟨t_hit, ht_mem, ht_ge⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ h ↦ h.1.1⟩
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_ne : t₁ ≠ t₀ := fun h0 ↦ by rw [h0] at ht₁_mem; linarith [ht₁_mem.2]
  have ht₁_gt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 ht₁_ne.symm
  have ht₁_le : ∀ t ∈ Icc t₀ t₁, f t ≤ 0 := fun t ht ↦ by
    rcases ht.2.lt_or_eq with hlt | rfl
    · by_contra hgt; push Not at hgt
      exact not_le_of_gt hlt (csInf_le hS_bdd ⟨⟨ht.1, hlt.le.trans ht₁_mem.1.2⟩, hgt.le⟩)
    · let seq : ℕ → ℝ := fun n ↦ t₁ - (t₁ - t₀) / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Icc t₀ t₁ := fun n ↦ by
        have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < (t₁ - t₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₁_gt) (by linarith)
        have hle_half : (t₁ - t₀) / ((n : ℝ) + 2) ≤ (t₁ - t₀) / 2 :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr ht₁_gt.le) (by norm_num) hden
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_lt : ∀ n : ℕ, f (seq n) ≤ 0 := fun n ↦ by
        have hpos : 0 < (t₁ - t₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₁_gt) (by positivity)
        have hlt : seq n < t₁ := by dsimp [seq]; linarith
        by_contra hgt; push Not at hgt
        exact not_le_of_gt hlt (csInf_le hS_bdd
          ⟨⟨(hseq_mem n).1, (hseq_mem n).2.trans ht₁_mem.1.2⟩, hgt.le⟩)
      have hseq_lim : Tendsto seq atTop (𝓝 t₁) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (t₁ - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [seq, sub_zero] using tendsto_const_nhds.sub hdiv
      have hcont_t₁ : ContinuousWithinAt f (Icc t₀ t₁) t₁ :=
        (hf t₁ ht₁_mem.1).mono (Icc_subset_Icc_right ht₁_mem.1.2)
      exact le_of_tendsto (hcont_t₁.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall hseq_mem))) (Eventually.of_forall hseq_lt)
  linarith [hboot t₁ ⟨ht₁_gt, ht₁_mem.1.2⟩ ht₁_le, ht₁_mem.2]

/-- Forcing-integral factor multiplying $\tilde{g}$ inside single-block remainder estimates. -/
noncomputable def critForcingFactor : ℝ := 4 * critDecayK + 2 * critBlockPeriod + 4

/-- Definitional unfolding of `critForcingFactor`. -/
theorem critForcingFactor_def :
    critForcingFactor = 4 * critDecayK + 2 * critBlockPeriod + 4 := by rfl

/-- Strict positivity of `critForcingFactor`. -/
theorem critForcingFactor_pos : 0 < critForcingFactor := by
  dsimp [critForcingFactor]; linarith [critDecayK_nonneg, critBlockPeriod_pos]

/-- Bootstrap amplification constant `M_boot` bounding `critRemCurve v t₀` on `[t₀, t₀ + T₀]`. -/
noncomputable def critBootM : ℝ := max (6 * critDecayK + 10) (600 * critForcingFactor)

/-- Lower bound `6 * critDecayK + 10 ≤ critBootM`. -/
theorem critBootM_ge_decay : 6 * critDecayK + 10 ≤ critBootM := le_max_left _ _

/-- Lower bound `600 * critForcingFactor ≤ critBootM`. -/
theorem critBootM_ge_forcing : 600 * critForcingFactor ≤ critBootM := le_max_right _ _

/-- Lower bound `6 ≤ critBootM`. -/
theorem six_le_critBootM : 6 ≤ critBootM :=
  (by linarith [critDecayK_nonneg] : (6 : ℝ) ≤ 6 * critDecayK + 10).trans (le_max_left _ _)

/-- Next-block remainder coefficient `C_D` in $D_1 \le \frac{1}{4} D_0 + C_D (A_0^3 + D_0^2)$. -/
noncomputable def critNextRemC : ℝ :=
  300 * (4 * critDecayK + 6) * (critBootM + 1) ^ 2 +
    (28 * critBlockPeriod + 14) * 300 * (critBootM + 1) ^ 2 + 1

/-- Definitional unfolding of `critNextRemC`. -/
theorem critNextRemC_def :
    critNextRemC = 300 * (4 * critDecayK + 6) * (critBootM + 1) ^ 2 +
      (28 * critBlockPeriod + 14) * 300 * (critBootM + 1) ^ 2 + 1 := by rfl

/-- Strict positivity of `critNextRemC`. -/
theorem critNextRemC_pos : 0 < critNextRemC := by
  dsimp [critNextRemC]
  have := critDecayK_nonneg; have := critBlockPeriod_pos; have := six_le_critBootM; positivity

/-- Next-block cubic amplitude remainder coefficient `C_c` in `‖R_c‖ ≤ C_c (A₀^4 + A₀ D₀ + D₀^2)`.
-/
noncomputable def critResRemC : ℝ := critBlockPeriod * (2000 * (critBootM + 1) ^ 2)

/-- Definitional unfolding of `critResRemC`. -/
theorem critResRemC_def : critResRemC = critBlockPeriod * (2000 * (critBootM + 1) ^ 2) := by rfl

/-- Strict positivity of `critResRemC`. -/
theorem critResRemC_pos : 0 < critResRemC := by
  dsimp [critResRemC]; have := critBlockPeriod_pos; have := six_le_critBootM; positivity

/-- Real damping rate $-T_0 \mathrm{Re}(\beta_{21}) > 0$ per renormalization block. -/
noncomputable def critBlockDamping : ℝ := -critBlockPeriod * critHopfCoeff.re

/-- Definitional unfolding of `critBlockDamping`. -/
theorem critBlockDamping_def : critBlockDamping = -critBlockPeriod * critHopfCoeff.re := by rfl

/-- Strict positivity of `critBlockDamping`. -/
theorem critBlockDamping_pos : 0 < critBlockDamping := by
  dsimp [critBlockDamping]
  have h1 := critBlockPeriod_pos
  have h2 := critHopfCoeff_re_neg
  nlinarith

/-- Quantitative lower bound `1 < critBlockDamping` (since $T_0 \ge 2\pi$ and
$-\mathrm{Re}(\beta_{21}) > \frac{7}{40}$). -/
theorem one_lt_critBlockDamping : 1 < critBlockDamping := by
  rw [critBlockDamping_def, critHopfCoeff_re_eq]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hnum_lo : (7.42 : ℝ) < 3 * Real.pi - 2 := by linarith
  have hden_pos : 0 < 10 * (1 + Real.pi ^ 2 / 4) := by positivity
  have hden_hi : 10 * (1 + Real.pi ^ 2 / 4) < 35 := by nlinarith
  have hrate_lo : (7.42 : ℝ) / 35 < -(2 - 3 * Real.pi) / (10 * (1 + Real.pi ^ 2 / 4)) := by
    have hneg : -(2 - 3 * Real.pi) = 3 * Real.pi - 2 := by ring
    rw [hneg, div_lt_div_iff₀ (by norm_num) hden_pos]
    nlinarith
  have hT_lo : (6.28 : ℝ) < critBlockPeriod := by linarith [two_pi_le_critBlockPeriod]
  calc (1 : ℝ) < 6.28 * (7.42 / 35) := by norm_num
    _ < critBlockPeriod * (-(2 - 3 * Real.pi) / (10 * (1 + Real.pi ^ 2 / 4))) := by
        exact mul_lt_mul' hT_lo.le hrate_lo (by norm_num) (by positivity)
    _ = -critBlockPeriod * ((2 - 3 * Real.pi) / (10 * (1 + Real.pi ^ 2 / 4))) := by ring

/-- Remainder weight $\kappa$ in the coupled Lyapunov energy $L_k = \|c_k\|^2 + \kappa D_k^2$. -/
noncomputable def critKappa : ℝ := 4 * critResRemC ^ 2 / critBlockDamping + 1

/-- Definitional unfolding of `critKappa`. -/
theorem critKappa_def : critKappa = 4 * critResRemC ^ 2 / critBlockDamping + 1 := by rfl

/-- Lower bound `1 ≤ critKappa`. -/
theorem one_le_critKappa : 1 ≤ critKappa := by
  dsimp [critKappa]; have h1 := critBlockDamping_pos
  linarith [div_nonneg (by positivity : 0 ≤ 4 * critResRemC ^ 2) h1.le]

/-- Universal small-amplitude threshold $\varepsilon_1$ for single-block normal-form contraction. -/
noncomputable def critStepEps : ℝ :=
  min (1 / (100 * (critBootM + 1)))
    (min (1 / (16 * critForcingFactor * 450 * (critBootM + 1) + 1))
      (min (1 / (8 * (300 * (4 * critDecayK + 6) * (critBootM + 1) ^ 2 +
          (28 * critBlockPeriod + 14) * 300 * (critBootM + 1) ^ 2 + 1)))
        (min (critBlockDamping / (4 * (2 * critResRemC + 2 * critBlockDamping ^ 2 +
            2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 + 4 * critResRemC ^ 2 + 1)))
          (1 / (8 * (2 * critResRemC + 4 * critResRemC ^ 2 +
            4 * critKappa * critNextRemC ^ 2 + 1))))))

/-- Definitional unfolding of `critStepEps`. -/
theorem critStepEps_def : critStepEps =
    min (1 / (100 * (critBootM + 1)))
      (min (1 / (16 * critForcingFactor * 450 * (critBootM + 1) + 1))
        (min (1 / (8 * (300 * (4 * critDecayK + 6) * (critBootM + 1) ^ 2 +
            (28 * critBlockPeriod + 14) * 300 * (critBootM + 1) ^ 2 + 1)))
          (min (critBlockDamping / (4 * (2 * critResRemC + 2 * critBlockDamping ^ 2 +
              2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 + 4 * critResRemC ^ 2 + 1)))
            (1 / (8 * (2 * critResRemC + 4 * critResRemC ^ 2 +
              4 * critKappa * critNextRemC ^ 2 + 1)))))) := by rfl

/-- Strict positivity of `critStepEps`. -/
theorem critStepEps_pos : 0 < critStepEps := by
  dsimp [critStepEps]
  have := six_le_critBootM; have := critForcingFactor_pos; have := critDecayK_nonneg
  have := critBlockPeriod_pos; have := critBlockDamping_pos; have := critResRemC_pos
  have := critNextRemC_pos; have := one_le_critKappa
  repeat apply lt_min
  all_goals positivity

/-- First branch bound on `critStepEps`. -/
theorem critStepEps_le_one_div_boot : critStepEps ≤ 1 / (100 * (critBootM + 1)) := by
  dsimp [critStepEps]; exact min_le_left _ _

/-- Second branch bound on `critStepEps`. -/
theorem critStepEps_le_branch2 :
    critStepEps ≤ 1 / (16 * critForcingFactor * 450 * (critBootM + 1) + 1) := by
  dsimp [critStepEps]; exact (min_le_right _ _).trans (min_le_left _ _)

/-- Third branch bound on `critStepEps`. -/
theorem critStepEps_le_branch3 :
    critStepEps ≤ 1 / (8 * (300 * (4 * critDecayK + 6) * (critBootM + 1) ^ 2 +
      (28 * critBlockPeriod + 14) * 300 * (critBootM + 1) ^ 2 + 1)) := by
  dsimp [critStepEps]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)

/-- Fourth branch bound on `critStepEps`. -/
theorem critStepEps_le_branch4 :
    critStepEps ≤ critBlockDamping / (4 * (2 * critResRemC + 2 * critBlockDamping ^ 2 +
      2 * critBlockPeriod ^ 2 * ‖critHopfCoeff‖ ^ 2 + 4 * critResRemC ^ 2 + 1)) := by
  dsimp [critStepEps]
  exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_left _ _)

/-- Fifth branch bound on `critStepEps`. -/
theorem critStepEps_le_branch5 :
    critStepEps ≤ 1 / (8 * (2 * critResRemC + 4 * critResRemC ^ 2 +
      4 * critKappa * critNextRemC ^ 2 + 1)) := by
  dsimp [critStepEps]
  exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)

/-- Universal bound `critStepEps ≤ 1 / 40`. -/
theorem critStepEps_le_40 : critStepEps ≤ 1 / 40 := by
  have hM := six_le_critBootM
  exact critStepEps_le_one_div_boot.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)

/-- Bootstrap ceiling bound `critBootM * (D₀ + A₀ ^ 3) + critStepEps ≤ 1 / 40`. -/
theorem critBootM_sum_le_40 {D₀ A₀ : ℝ} (hD₀ : D₀ ≤ critStepEps) (hA₀ : A₀ ≤ critStepEps)
    (hA₀_nn : 0 ≤ A₀) :
    critBootM * (D₀ + A₀ ^ 3) + critStepEps ≤ 1 / 40 := by
  have hM := six_le_critBootM
  have heps_boot := critStepEps_le_one_div_boot
  have heps_le1 : critStepEps ≤ 1 := critStepEps_le_40.trans (by norm_num)
  have hA3 : A₀ ^ 3 ≤ critStepEps := by
    have h1 : A₀ ≤ 1 := hA₀.trans heps_le1
    calc A₀ ^ 3 = A₀ ^ 2 * A₀ := by ring
      _ ≤ 1 * critStepEps := mul_le_mul (by nlinarith) hA₀ hA₀_nn zero_le_one
      _ = critStepEps := one_mul _
  have hmul : critBootM * critStepEps ≤ 1 / 100 := by
    calc critBootM * critStepEps
        ≤ critBootM * (1 / (100 * (critBootM + 1))) :=
          mul_le_mul_of_nonneg_left heps_boot (by linarith)
      _ = (critBootM / (critBootM + 1)) * (1 / 100) := by
          field_simp [(by linarith : critBootM + 1 ≠ 0)]
      _ ≤ 1 * (1 / 100) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
      _ = 1 / 100 := one_mul _
  have hD_bd : critBootM * D₀ ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hD₀ (by linarith)).trans hmul
  have hA_bd : critBootM * A₀ ^ 3 ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left hA3 (by linarith)).trans hmul
  linarith [show critStepEps ≤ 1 / 200 by
    calc critStepEps ≤ 1 / (100 * (critBootM + 1)) := heps_boot
      _ ≤ 1 / (100 * (6 + 1)) :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      _ ≤ 1 / 200 := by norm_num]

/-- Universal initial Lyapunov energy bound ensuring $A_k, D_k \le \mathrm{critStepEps}$
throughout the iteration. -/
noncomputable def critInitEnergyBound : ℝ := critStepEps ^ 2

/-- Definitional unfolding of `critInitEnergyBound`. -/
theorem critInitEnergyBound_def : critInitEnergyBound = critStepEps ^ 2 := by rfl

/-- Strictly positive quadratic decay coefficient in $L_{k+1} \le L_k - c_{\mathrm{dec}} L_k^2$. -/
noncomputable def critDecCoeff : ℝ := min (critBlockDamping / 2) (1 / (4 * critKappa ^ 2))

/-- Definitional unfolding of `critDecCoeff`. -/
theorem critDecCoeff_def : critDecCoeff = min (critBlockDamping / 2) (1 / (4 * critKappa ^ 2)) := by
  rfl

/-- Strict positivity of `critDecCoeff`. -/
theorem critDecCoeff_pos : 0 < critDecCoeff := by
  dsimp [critDecCoeff]; have h1 := critBlockDamping_pos; have := one_le_critKappa
  exact lt_min (by linarith) (by positivity)

/-- Global logarithmic amplitude constant in $|v(t)| \le C_v \sqrt{L_0}$. -/
noncomputable def critGlobalAmpC : ℝ := 3 + 14 * critStepEps + critBootM * (1 + critStepEps ^ 2)

/-- Definitional unfolding of `critGlobalAmpC`. -/
theorem critGlobalAmpC_def :
    critGlobalAmpC = 3 + 14 * critStepEps + critBootM * (1 + critStepEps ^ 2) := by rfl

/-- Strict positivity of `critGlobalAmpC`. -/
theorem critGlobalAmpC_pos : 0 < critGlobalAmpC := by
  dsimp [critGlobalAmpC]; have := six_le_critBootM; have := critStepEps_pos; positivity

end BootstrapConstants

/-! ### 2. Pointwise Nonlinear Forcing and Projection Integral Helpers -/

section PointwiseForcing

/-- Uniform norm bound `‖critAlpha‖ ≤ 1`. -/
theorem norm_critAlpha_le : ‖critAlpha‖ ≤ 1 := by
  rw [critAlpha_def, norm_inv]
  refine inv_le_one_of_one_le₀ ?_
  have hsq : 1 ≤ ‖1 + Complex.I * (critDelay : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg critDelay]
  nlinarith [norm_nonneg (1 + Complex.I * (critDelay : ℂ))]

/-- Pointwise quadratic-subtracted forcing bound on `critNonlin (v s) - critQuad (critMode c₀ s)`.
-/
theorem abs_critTildeForcing_le {v : ℝ → ℝ} {t₀ s : ℝ}
    (hc : ‖critAlpha * critZ v t₀‖ ≤ 1 / 40) (he : |critRemCurve v t₀ s| ≤ 1 / 40) :
    |critNonlin (v s) - critQuad (critMode (critAlpha * critZ v t₀) s)| ≤
      150 * (‖critAlpha * critZ v t₀‖ ^ 3 +
        ‖critAlpha * critZ v t₀‖ * |critRemCurve v t₀ s| + |critRemCurve v t₀ s| ^ 2) := by
  let c₀ : ℂ := critAlpha * critZ v t₀
  let u₁ : ℝ := critMode c₀ s
  let q_tail : ℝ := critQuadCorr c₀ s + critMode (critEta1 c₀ t₀) s
  let e₀ : ℝ := critRemCurve v t₀ s
  have hv_eq : v s = u₁ + q_tail + e₀ := by
    dsimp [u₁, q_tail, e₀, c₀]; rw [critRemCurve_def, critApprox_def]; ring
  have hu₁ : |u₁| ≤ 2 * ‖c₀‖ := abs_critMode_le c₀ s
  have hq : |q_tail| ≤ 14 * ‖c₀‖ ^ 2 := by
    have hQ := abs_critQuadCorr_le c₀ s
    have hE0 := norm_critEta1_le c₀ t₀
    have hE1 := abs_critMode_le (critEta1 c₀ t₀) s
    have hE : |critMode (critEta1 c₀ t₀) s| ≤ 12 * ‖c₀‖ ^ 2 := by linarith
    dsimp [q_tail]; exact (abs_add_le _ _).trans (by linarith)
  have hc14 : 14 * ‖c₀‖ ≤ 1 := by linarith [hc]
  have hΔ : |v s - u₁| ≤ 14 * ‖c₀‖ ^ 2 + |e₀| := by
    rw [hv_eq, show u₁ + q_tail + e₀ - u₁ = q_tail + e₀ by ring]
    exact (abs_add_le _ _).trans (add_le_add hq le_rfl)
  have hy_abs : |v s| ≤ 3 * ‖c₀‖ + |e₀| := by
    calc |v s| = |u₁ + (q_tail + e₀)| := by rw [hv_eq]; ring_nf
      _ ≤ |u₁| + |q_tail + e₀| := abs_add_le _ _
      _ ≤ 2 * ‖c₀‖ + (14 * ‖c₀‖ ^ 2 + |e₀|) :=
          add_le_add hu₁ ((abs_add_le _ _).trans (add_le_add hq le_rfl))
      _ ≤ 3 * ‖c₀‖ + |e₀| := by nlinarith [norm_nonneg c₀]
  have hy1 : |v s| ≤ 1 := by
    calc |v s| ≤ 3 * ‖c₀‖ + |e₀| := hy_abs
      _ ≤ 3 * (1 / 40) + 1 / 40 := by
          linarith [show ‖c₀‖ ≤ 1 / 40 from hc, show |e₀| ≤ 1 / 40 from he]
      _ ≤ 1 := by norm_num
  have hrem_q : |critNonlin (v s) - critQuad (v s)| ≤ |v s| ^ 3 :=
    abs_critNonlin_sub_quad_le hy1
  have hcub : |v s| ^ 3 ≤ 108 * ‖c₀‖ ^ 3 + 4 * |e₀| ^ 2 := by
    have hp1 : |v s| ^ 3 ≤ (3 * ‖c₀‖ + |e₀|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 3
    have hp2 : (3 * ‖c₀‖ + |e₀|) ^ 3 ≤ 4 * ((3 * ‖c₀‖) ^ 3 + |e₀| ^ 3) :=
      pow_three_add_le (by positivity) (abs_nonneg _)
    have he1 : |e₀| ≤ 1 := (show |e₀| ≤ 1 / 40 from he).trans (by norm_num)
    have he3 : |e₀| ^ 3 ≤ |e₀| ^ 2 := by nlinarith [abs_nonneg e₀]
    linarith [hp1.trans hp2]
  have hqd : |critQuad (v s) - critQuad u₁| ≤
      35 * ‖c₀‖ ^ 3 + 4 * ‖c₀‖ * |e₀| + |e₀| ^ 2 := by
    rw [critQuad_def, critQuad_def,
      show -(1 / 2 : ℝ) * (v s) ^ 2 - -(1 / 2 : ℝ) * u₁ ^ 2 =
        -(1 / 2 : ℝ) * (v s + u₁) * (v s - u₁) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum_abs : |v s + u₁| ≤ 5 * ‖c₀‖ + |e₀| := (abs_add_le _ _).trans (by linarith)
    calc (1 / 2 : ℝ) * |v s + u₁| * |v s - u₁|
        ≤ (1 / 2 : ℝ) * (5 * ‖c₀‖ + |e₀|) * (14 * ‖c₀‖ ^ 2 + |e₀|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_abs (by norm_num)) hΔ
            (abs_nonneg _) (by positivity)
      _ = 35 * ‖c₀‖ ^ 3 + (5 / 2 : ℝ) * ‖c₀‖ * |e₀| + 7 * ‖c₀‖ ^ 2 * |e₀| +
            (1 / 2 : ℝ) * |e₀| ^ 2 := by ring
      _ ≤ 35 * ‖c₀‖ ^ 3 + 4 * ‖c₀‖ * |e₀| + |e₀| ^ 2 := by
          have hle : 7 * ‖c₀‖ ≤ 3 / 2 := by linarith [hc]
          have h7 : 7 * ‖c₀‖ ^ 2 * |e₀| ≤ (3 / 2 : ℝ) * ‖c₀‖ * |e₀| := by
            have := mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg c₀) (abs_nonneg e₀))
            linarith
          nlinarith [sq_nonneg e₀]
  calc |critNonlin (v s) - critQuad u₁|
      = |(critNonlin (v s) - critQuad (v s)) + (critQuad (v s) - critQuad u₁)| := by ring_nf
    _ ≤ |critNonlin (v s) - critQuad (v s)| + |critQuad (v s) - critQuad u₁| := abs_add_le _ _
    _ ≤ (108 * ‖c₀‖ ^ 3 + 4 * |e₀| ^ 2) + (35 * ‖c₀‖ ^ 3 + 4 * ‖c₀‖ * |e₀| + |e₀| ^ 2) :=
        add_le_add (hrem_q.trans hcub) hqd
    _ ≤ 150 * (‖c₀‖ ^ 3 + ‖c₀‖ * |e₀| + |e₀| ^ 2) := by
        linarith [pow_nonneg (norm_nonneg c₀) 3, mul_nonneg (norm_nonneg c₀) (abs_nonneg e₀),
          sq_nonneg |e₀|]

/-- Pointwise cubic normal-form residual bound after subtracting the resonant cubic terms. -/
theorem abs_critTildeForcing_sub_cubic_le {v : ℝ → ℝ} {t₀ s : ℝ}
    (hc : ‖critAlpha * critZ v t₀‖ ≤ 1 / 40) (he : |critRemCurve v t₀ s| ≤ 1 / 40) :
    |(critNonlin (v s) - critQuad (critMode (critAlpha * critZ v t₀) s)) -
        (-critMode (critAlpha * critZ v t₀) s * critQuadCorr (critAlpha * critZ v t₀) s -
          critMode (critAlpha * critZ v t₀) s *
            critMode (critEta1 (critAlpha * critZ v t₀) t₀) s +
          critCubic (critMode (critAlpha * critZ v t₀) s))| ≤
      1000 * (‖critAlpha * critZ v t₀‖ ^ 4 +
        ‖critAlpha * critZ v t₀‖ * |critRemCurve v t₀ s| + |critRemCurve v t₀ s| ^ 2) := by
  let c₀ : ℂ := critAlpha * critZ v t₀
  let u₁ : ℝ := critMode c₀ s
  let Q : ℝ := critQuadCorr c₀ s
  let uη : ℝ := critMode (critEta1 c₀ t₀) s
  let e₀ : ℝ := critRemCurve v t₀ s
  have hv_eq : v s = u₁ + Q + uη + e₀ := by
    dsimp [u₁, Q, uη, e₀, c₀]; rw [critRemCurve_def, critApprox_def]; ring
  have hu₁ : |u₁| ≤ 2 * ‖c₀‖ := abs_critMode_le c₀ s
  have hQ : |Q| ≤ 2 * ‖c₀‖ ^ 2 := abs_critQuadCorr_le c₀ s
  have huη : |uη| ≤ 12 * ‖c₀‖ ^ 2 := by
    have hE0 := norm_critEta1_le c₀ t₀; have hE1 := abs_critMode_le (critEta1 c₀ t₀) s; linarith
  have hq : |Q + uη| ≤ 14 * ‖c₀‖ ^ 2 := by have := abs_add_le Q uη; linarith
  have hΔ : |v s - u₁| ≤ 14 * ‖c₀‖ ^ 2 + |e₀| := by
    rw [hv_eq, show u₁ + Q + uη + e₀ - u₁ = Q + uη + e₀ by ring]
    exact (abs_add_le _ _).trans (add_le_add hq le_rfl)
  have hy_abs : |v s| ≤ 3 * ‖c₀‖ + |e₀| := by
    calc |v s| = |u₁ + (Q + uη + e₀)| := by rw [hv_eq]; ring_nf
      _ ≤ |u₁| + |Q + uη + e₀| := abs_add_le _ _
      _ ≤ 2 * ‖c₀‖ + (14 * ‖c₀‖ ^ 2 + |e₀|) :=
          add_le_add hu₁ ((abs_add_le _ _).trans (add_le_add hq le_rfl))
      _ ≤ 3 * ‖c₀‖ + |e₀| := by nlinarith [norm_nonneg c₀, show ‖c₀‖ ≤ 1 / 40 from hc]
  have hy1 : |v s| ≤ 1 := by
    calc |v s| ≤ 3 * ‖c₀‖ + |e₀| := hy_abs
      _ ≤ 3 * (1 / 40) + 1 / 40 := by
          linarith [show ‖c₀‖ ≤ 1 / 40 from hc, show |e₀| ≤ 1 / 40 from he]
      _ ≤ 1 := by norm_num
  have hrem4 : |critRem3 (v s)| ≤ (v s) ^ 4 := abs_critRem3_le hy1
  have hy4 : (v s) ^ 4 ≤ 648 * ‖c₀‖ ^ 4 + 8 * |e₀| ^ 2 := by
    have h0 : (v s) ^ 4 ≤ |v s| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hp1 : |v s| ^ 4 ≤ (3 * ‖c₀‖ + |e₀|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 4
    have hp2 : (3 * ‖c₀‖ + |e₀|) ^ 4 ≤ 8 * ((3 * ‖c₀‖) ^ 4 + |e₀| ^ 4) :=
      pow_four_add_le _ _
    have he1 : |e₀| ≤ 1 := (show |e₀| ≤ 1 / 40 from he).trans (by norm_num)
    have he4 : |e₀| ^ 4 ≤ |e₀| ^ 2 := by
      have : |e₀| ^ 2 ≤ 1 := by nlinarith [abs_nonneg e₀]
      nlinarith [sq_nonneg e₀, abs_nonneg e₀]
    nlinarith [h0.trans (hp1.trans hp2)]
  have hcub_diff : |critCubic (v s) - critCubic u₁| ≤
      110 * ‖c₀‖ ^ 4 + 10 * ‖c₀‖ * |e₀| + 10 * |e₀| ^ 2 := by
    rw [critCubic_def, critCubic_def,
      show -(1 / 6 : ℝ) * (v s) ^ 3 - -(1 / 6 : ℝ) * u₁ ^ 3 =
        -(1 / 6 : ℝ) * (v s - u₁) * ((v s) ^ 2 + v s * u₁ + u₁ ^ 2) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have hquad_bd : |(v s) ^ 2 + v s * u₁ + u₁ ^ 2| ≤ 44 * ‖c₀‖ ^ 2 + 4 * |e₀| ^ 2 := by
      have hy2 : (v s) ^ 2 ≤ 18 * ‖c₀‖ ^ 2 + 2 * |e₀| ^ 2 := by
        have : (v s) ^ 2 ≤ (3 * ‖c₀‖ + |e₀|) ^ 2 := by
          rw [← sq_abs (v s)]; exact pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
        nlinarith [sq_nonneg (3 * ‖c₀‖ - |e₀|)]
      have hu2 : u₁ ^ 2 ≤ 4 * ‖c₀‖ ^ 2 := by rw [← sq_abs u₁]; nlinarith [abs_nonneg u₁, hu₁]
      calc |(v s) ^ 2 + v s * u₁ + u₁ ^ 2|
          ≤ |(v s) ^ 2 + v s * u₁| + |u₁ ^ 2| := abs_add_le _ _
        _ ≤ |(v s) ^ 2| + |v s * u₁| + u₁ ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg u₁)]; exact add_le_add (abs_add_le _ _) le_rfl
        _ = (v s) ^ 2 + |v s| * |u₁| + u₁ ^ 2 := by rw [abs_of_nonneg (sq_nonneg _), abs_mul]
        _ ≤ 2 * (v s) ^ 2 + 2 * u₁ ^ 2 := by
            nlinarith [sq_nonneg (|v s| - |u₁|), sq_abs (v s), sq_abs u₁]
        _ ≤ 44 * ‖c₀‖ ^ 2 + 4 * |e₀| ^ 2 := by linarith
    calc (1 / 6 : ℝ) * |v s - u₁| * |(v s) ^ 2 + v s * u₁ + u₁ ^ 2|
        ≤ (1 / 6 : ℝ) * (14 * ‖c₀‖ ^ 2 + |e₀|) * (44 * ‖c₀‖ ^ 2 + 4 * |e₀| ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΔ (by norm_num)) hquad_bd
            (abs_nonneg _) (by positivity)
      _ ≤ 110 * ‖c₀‖ ^ 4 + 10 * ‖c₀‖ * |e₀| + 10 * |e₀| ^ 2 := by
          have hc_nn := norm_nonneg c₀
          have he_nn := abs_nonneg e₀
          have hc1 : ‖c₀‖ ^ 2 ≤ ‖c₀‖ := by nlinarith [show ‖c₀‖ ≤ 1 / 40 from hc]
          have hc2 : 56 * ‖c₀‖ ^ 2 ≤ 4 := by nlinarith [show ‖c₀‖ ≤ 1 / 40 from hc]
          have hc3 : 56 * ‖c₀‖ ^ 2 * |e₀| ^ 2 ≤ 4 * |e₀| ^ 2 :=
            mul_le_mul_of_nonneg_right hc2 (sq_nonneg |e₀|)
          nlinarith [sq_nonneg ‖c₀‖, sq_nonneg |e₀|]
  have hu1_e0 : |-u₁ * e₀| ≤ 2 * ‖c₀‖ * |e₀| := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hu₁ (abs_nonneg _)
  have hdelta_sq : |-(1 / 2 : ℝ) * (v s - u₁) ^ 2| ≤ 196 * ‖c₀‖ ^ 4 + |e₀| ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (sq_nonneg _), ← sq_abs (v s - u₁)]
    have hsq : |v s - u₁| ^ 2 ≤ 2 * ((14 * ‖c₀‖ ^ 2) ^ 2 + |e₀| ^ 2) := by
      have hp : |v s - u₁| ^ 2 ≤ (14 * ‖c₀‖ ^ 2 + |e₀|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hΔ 2
      nlinarith [sq_nonneg (14 * ‖c₀‖ ^ 2 - |e₀|)]
    linarith
  have hid : (critNonlin (v s) - critQuad u₁) -
      (-u₁ * Q - u₁ * uη + critCubic u₁) =
      critRem3 (v s) + (critCubic (v s) - critCubic u₁) + (-u₁ * e₀) +
        (-(1 / 2 : ℝ) * (v s - u₁) ^ 2) := by
    rw [critRem3_def, critCubic_def, critCubic_def, critQuad_def, critQuad_def]
    have hv2 : (v s) ^ 2 = (u₁ + Q + uη + e₀) ^ 2 := by rw [hv_eq]
    have hdiff : (v s - u₁) ^ 2 = (Q + uη + e₀) ^ 2 := by rw [hv_eq]; ring_nf
    rw [hdiff]
    linear_combination -(1 / 2 : ℝ) * hv2
  rw [hid]
  have htri : |critRem3 (v s) + (critCubic (v s) - critCubic u₁) + (-u₁ * e₀) +
        (-(1 / 2 : ℝ) * (v s - u₁) ^ 2)| ≤
      |critRem3 (v s)| + |critCubic (v s) - critCubic u₁| + |-u₁ * e₀| +
        |-(1 / 2 : ℝ) * (v s - u₁) ^ 2| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
      le_rfl)
  calc |critRem3 (v s) + (critCubic (v s) - critCubic u₁) + (-u₁ * e₀) +
        (-(1 / 2 : ℝ) * (v s - u₁) ^ 2)|
      ≤ (648 * ‖c₀‖ ^ 4 + 8 * |e₀| ^ 2) + (110 * ‖c₀‖ ^ 4 + 10 * ‖c₀‖ * |e₀| + 10 * |e₀| ^ 2) +
          2 * ‖c₀‖ * |e₀| + (196 * ‖c₀‖ ^ 4 + |e₀| ^ 2) := by
          linarith [htri, hrem4.trans hy4, hcub_diff, hu1_e0, hdelta_sq]
    _ ≤ 1000 * (‖c₀‖ ^ 4 + ‖c₀‖ * |e₀| + |e₀| ^ 2) := by
        nlinarith [norm_nonneg c₀, abs_nonneg e₀, sq_nonneg ‖c₀‖, sq_nonneg e₀]

/-- Continuity of `critRemCurve v t₀` on any set where `v` is continuous. -/
theorem continuousOn_critRemCurve {v : ℝ → ℝ} {t₀ : ℝ} {s : Set ℝ}
    (hv : ContinuousOn v s) : ContinuousOn (critRemCurve v t₀) s := by
  let c₀ : ℂ := critAlpha * critZ v t₀
  have heq : critRemCurve v t₀ = fun r ↦
      v r - (critMode c₀ r + critQuadCorr c₀ r + critMode (critEta1 c₀ t₀) r) := by
    ext r; rw [critRemCurve_def, critApprox_def]
  rw [heq]
  have hm1 : Continuous (critMode c₀) := by
    have : critMode c₀ = fun r : ℝ ↦ 2 * (c₀ * Complex.exp (Complex.I * (r : ℂ))).re :=
      funext (critMode_def c₀)
    rw [this]; fun_prop
  have hm2 : Continuous (critMode (critEta1 c₀ t₀)) := by
    have : critMode (critEta1 c₀ t₀) = fun r : ℝ ↦
        2 * (critEta1 c₀ t₀ * Complex.exp (Complex.I * (r : ℂ))).re :=
      funext (critMode_def (critEta1 c₀ t₀))
    rw [this]; fun_prop
  exact hv.sub ((hm1.add (continuous_critQuadCorr c₀)).add hm2).continuousOn

/-- Convolution integral estimate `|∫ s in 0..τ, critTildeY (τ - s) * φ s| ≤ (4 * critDecayK) * G`.
-/
theorem abs_integral_critTildeY_mul_le {τ G : ℝ} (hτ : 0 ≤ τ) (hG : 0 ≤ G)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc 0 τ)) (hφ_bd : ∀ s ∈ Icc 0 τ, |φ s| ≤ G) :
    |∫ s in (0 : ℝ)..τ, critTildeY (τ - s) * φ s| ≤ (4 * critDecayK) * G := by
  have hint_abs : ‖∫ s in (0 : ℝ)..τ, critTildeY (τ - s) * φ s‖ ≤
      ∫ s in (0 : ℝ)..τ, ‖critTildeY (τ - s) * φ s‖ :=
    intervalIntegral.norm_integral_le_integral_norm hτ
  have hbd : ∀ s ∈ Icc 0 τ,
      |critTildeY (τ - s) * φ s| ≤ (critDecayK * G) * Real.exp (-(τ - s) / 4) := fun s hs ↦ by
    rw [abs_mul]
    calc |critTildeY (τ - s)| * |φ s|
        ≤ (critDecayK * Real.exp (-(τ - s) / 4)) * G :=
          mul_le_mul (abs_critTildeY_le_exp (sub_nonneg.mpr hs.2)) (hφ_bd s hs)
            (abs_nonneg _) (mul_nonneg critDecayK_nonneg (Real.exp_pos _).le)
      _ = (critDecayK * G) * Real.exp (-(τ - s) / 4) := by ring
  have hY_cont : ContinuousOn critFundY (Ici 0) := by
    change ContinuousOn (fun r ↦ critFundY r) (Ici 0)
    simp_rw [critFundY_def]
    exact (continuous_apply (0 : Fin 1)).comp_continuousOn
      ((continuous_apply (0 : Fin 1)).comp_continuousOn
        (continuousOn_fundamentalMatrix critA isInteractionDelay_critDelayMat critXStar))
  have h_integrand_cont : ContinuousOn (fun s ↦ ‖critTildeY (τ - s) * φ s‖) (Icc 0 τ) := by
    refine ContinuousOn.norm (ContinuousOn.mul ?_ hφ_cont)
    have hY : ContinuousOn (fun s ↦ critFundY (τ - s)) (Icc 0 τ) :=
      hY_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
        simpa using sub_nonneg.mpr hs.2
    have heq : (fun s ↦ critTildeY (τ - s)) = fun s ↦ critFundY (τ - s) -
        2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re := by
      ext s; rw [critTildeY_def]
    rw [heq]; exact hY.sub (Continuous.continuousOn (by fun_prop))
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ (critDecayK * G) * Real.exp (-(τ - s) / 4)) volume 0 τ :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hτ
  have hmono := intervalIntegral.integral_mono_on hτ
    (h_integrand_cont.intervalIntegrable_of_Icc hτ) hint_rhs
    fun s hs ↦ by simpa only [Real.norm_eq_abs] using hbd s hs
  rw [intervalIntegral.integral_const_mul] at hmono
  have hq := mul_le_mul_of_nonneg_left (integral_exp_neg_quarter_le τ)
    (mul_nonneg critDecayK_nonneg hG)
  rw [Real.norm_eq_abs] at hint_abs
  exact hint_abs.trans (hmono.trans (hq.trans_eq (by ring)))

/-- Differential equations satisfied on `[t₀, t₀ + T]` by `vtilde := v - critQuadCorr c₀` and
`critRemCurve v t₀`. -/
theorem hasDerivWithinAt_vtilde_and_rem {v : ℝ → ℝ} {t₀ T : ℝ}
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay)))
        (Icc t₀ (t₀ + T)) t) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    let vtilde : ℝ → ℝ := fun s ↦ v s - critQuadCorr c₀ s
    let gtilde : ℝ → ℝ := fun t ↦
      critNonlin (v (t - critDelay)) - critQuad (critMode c₀ (t - critDelay))
    (∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivWithinAt vtilde (-vtilde (t - critDelay) + gtilde t) (Icc t₀ (t₀ + T)) t) ∧
    (∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivWithinAt (critRemCurve v t₀)
        (-critRemCurve v t₀ (t - critDelay) + gtilde t) (Icc t₀ (t₀ + T)) t) := by
  intro c₀ vtilde gtilde
  have hv_til : ∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivWithinAt vtilde (-vtilde (t - critDelay) + gtilde t) (Icc t₀ (t₀ + T)) t := by
    intro t ht
    have hq := (hasDerivAt_critQuadCorr c₀ t).hasDerivWithinAt (s := Icc t₀ (t₀ + T))
    refine ((hv_deriv t ht).sub hq).congr_deriv ?_
    dsimp [vtilde, gtilde]
    ring
  refine ⟨hv_til, fun t ht ↦ ?_⟩
  have hm1 := (hasDerivAt_critMode c₀ t).hasDerivWithinAt (s := Icc t₀ (t₀ + T))
  have hq := (hasDerivAt_critQuadCorr c₀ t).hasDerivWithinAt (s := Icc t₀ (t₀ + T))
  have hm2 := (hasDerivAt_critMode (critEta1 c₀ t₀) t).hasDerivWithinAt (s := Icc t₀ (t₀ + T))
  have hdiff := (hv_deriv t ht).sub ((hm1.add hq).add hm2)
  have hfun : v - (critMode c₀ + critQuadCorr c₀ + critMode (critEta1 c₀ t₀)) =
      critRemCurve v t₀ := by
    ext s; simp only [Pi.sub_apply, Pi.add_apply, critRemCurve_def, critApprox_def, c₀]
  rw [hfun] at hdiff
  refine hdiff.congr_deriv ?_
  dsimp [gtilde]
  rw [critRemCurve_def, critApprox_def]
  ring

/-- Continuity of the subtracted quadratic forcing `gtilde` on `[t₀, t₀ + T]`. -/
theorem continuousOn_gtilde {v : ℝ → ℝ} {t₀ T : ℝ}
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + T))) (c₀ : ℂ) :
    ContinuousOn (fun t : ℝ ↦
      critNonlin (v (t - critDelay)) - critQuad (critMode c₀ (t - critDelay)))
      (Icc t₀ (t₀ + T)) := by
  have hv_del : ContinuousOn (fun t ↦ v (t - critDelay)) (Icc t₀ (t₀ + T)) :=
    hv_cont.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2, critDelay_pos]⟩
  have hgn : ContinuousOn (fun t ↦ critNonlin (v (t - critDelay))) (Icc t₀ (t₀ + T)) := by
    have heq : (fun t ↦ critNonlin (v (t - critDelay))) =
        fun t ↦ 1 + v (t - critDelay) - Real.exp (v (t - critDelay)) := by
      ext t; rw [critNonlin_def]
    rw [heq]
    exact (continuousOn_const.add hv_del).sub (Real.continuous_exp.comp_continuousOn hv_del)
  have hgq : ContinuousOn (fun t ↦ critQuad (critMode c₀ (t - critDelay)))
      (Icc t₀ (t₀ + T)) := by
    have heq : (fun t ↦ critQuad (critMode c₀ (t - critDelay))) =
        fun t ↦ -(1 / 2 : ℝ) * (2 * (c₀ * Complex.exp (Complex.I *
          ((t - critDelay : ℝ) : ℂ))).re) ^ 2 := by
      ext t; rw [critQuad_def, critMode_def]
    rw [heq]
    exact Continuous.continuousOn (by fun_prop)
  exact hgn.sub hgq

end PointwiseForcing

end Papers.arxiv_2606_20685
