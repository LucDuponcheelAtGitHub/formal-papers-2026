/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang, Neil S. Trudinger, Qiao-Qiao
   Xu, "On a class of Cauchy problems with applications in nonlinear partial differential
   equations", arXiv:2601.05550, https://arxiv.org/abs/2601.05550, DOI:
   https://doi.org/10.1016/j.jde.2026.114525. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05550.LocalRegularity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Zorn
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences

/-!
# Local Existence, Theorem 1.1, and Maximal Extension for the Cauchy Problem (`arXiv:2601.05550`)

Constructs local solutions of the singular/degenerate Cauchy problem (1.1) via Euler polygonal
approximations and Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`), proves Theorem 1.1
(local existence and regularity regimes (i), (ii), (iii)), and establishes the maximal-interval
extension dichotomy (`exists_maximal_cauchy_solution`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2601_05550

/-! ### 1. Shifted RHS Operator for Unified Local Existence and Continuation -/

private def shiftedRHS (C q τ θ r₀ I₀ : ℝ) (g w : ℝ → ℝ) (r : ℝ) : ℝ :=
  C * r ^ (-q) * (I₀ + ∫ s in r₀..r, s ^ (τ - 1) * g (w s)) ^ (1 / θ)

private lemma shiftedRHS_zero_eq {C q τ θ : ℝ} {g w : ℝ → ℝ} :
    shiftedRHS C q τ θ 0 0 g w = cauchyRHS C q τ θ g w := by
  funext r
  simp [shiftedRHS, cauchyRHS_def]

private lemma intervalIntegrable_rpow_mul_g_on {τ r₀ r : ℝ} {g w : ℝ → ℝ}
    (hg_cont : Continuous g) (hτ : 0 < τ) (hrr : r₀ ≤ r)
    (hw : ContinuousOn w (Icc r₀ r)) :
    IntervalIntegrable (fun s ↦ s ^ (τ - 1) * g (w s)) volume r₀ r := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (τ - 1)) volume r₀ r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : ContinuousOn (fun s ↦ g (w s)) (uIcc r₀ r) := by
    rw [uIcc_of_le hrr]
    exact hg_cont.comp_continuousOn hw
  exact h1.mul_continuousOn h2

private lemma integral_rpow_sub_one_on {τ a b : ℝ} (hτ : 0 < τ) :
    ∫ s in a..b, s ^ (τ - 1) = (b ^ τ - a ^ τ) / τ := by
  rw [integral_rpow (Or.inl (by linarith : -1 < τ - 1)), sub_add_cancel]

private lemma integral_rpow_mul_g_on_bounds {τ r₀ r M : ℝ} {g w : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (hτ : 0 < τ)
    (hr₀ : 0 ≤ r₀) (hrr : r₀ ≤ r) (hw : ContinuousOn w (Icc r₀ r))
    (hM : ∀ s ∈ Icc r₀ r, g (w s) ≤ M) :
    0 ≤ (∫ s in r₀..r, s ^ (τ - 1) * g (w s)) ∧
    (∫ s in r₀..r, s ^ (τ - 1) * g (w s)) ≤ M * ((r ^ τ - r₀ ^ τ) / τ) := by
  have hint := intervalIntegrable_rpow_mul_g_on hg_cont hτ hrr hw
  have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (τ - 1)) volume r₀ r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  constructor
  · refine intervalIntegral.integral_nonneg hrr fun s hs ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg (le_trans hr₀ hs.1) _) (hg_pos _).le
  · have hupp : ∫ s in r₀..r, s ^ (τ - 1) * g (w s) ≤
        ∫ s in r₀..r, s ^ (τ - 1) * M := by
      refine intervalIntegral.integral_mono_on hrr hint (hrpow.mul_const M) fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_left (hM s hs) (Real.rpow_nonneg (le_trans hr₀ hs.1) _)
    rw [intervalIntegral.integral_mul_const, integral_rpow_sub_one_on hτ, mul_comm] at hupp
    exact hupp

private lemma shiftedRHS_congr_le {C q τ θ r₀ I₀ r : ℝ} {g w₁ w₂ : ℝ → ℝ}
    (hrr : r₀ ≤ r) (heq : ∀ s ∈ Icc r₀ r, w₁ s = w₂ s) :
    shiftedRHS C q τ θ r₀ I₀ g w₁ r = shiftedRHS C q τ θ r₀ I₀ g w₂ r := by
  simp only [shiftedRHS]
  congr 3
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hrr] at hs
  rw [heq s hs]

private lemma shiftedRHS_nonneg {C q τ θ r₀ I₀ r : ℝ} {g w : ℝ → ℝ}
    (hg_pos : ∀ t, 0 < g t) (hC : 0 < C) (hr₀ : 0 ≤ r₀) (hI₀ : 0 ≤ I₀) (hrr : r₀ ≤ r) :
    0 ≤ shiftedRHS C q τ θ r₀ I₀ g w r := by
  have hr : 0 ≤ r := le_trans hr₀ hrr
  have hint : 0 ≤ ∫ s in r₀..r, s ^ (τ - 1) * g (w s) :=
    intervalIntegral.integral_nonneg hrr fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (le_trans hr₀ hs.1) _) (hg_pos _).le
  exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hr _))
    (Real.rpow_nonneg (add_nonneg hI₀ hint) _)

private lemma shiftedRHS_le_bound {C q τ θ r₀ I₀ a₀ l : ℝ} {g w : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ)
    (hr₀ : 0 ≤ r₀) (hI₀ : 0 ≤ I₀) (hzero : r₀ = 0 → I₀ = 0)
    (hl_le : l ≤ 1)
    (hw_cont : ContinuousOn w (Icc r₀ (r₀ + l)))
    (hw_le : ∀ s ∈ Icc r₀ (r₀ + l), w s ≤ a₀ + 1) :
    ∀ r ∈ Icc r₀ (r₀ + l), shiftedRHS C q τ θ r₀ I₀ g w r ≤
      if r₀ = 0 then C * (g (a₀ + 1) / τ) ^ (1 / θ)
      else C * r₀ ^ (-q) * (I₀ + g (a₀ + 1) * ((r₀ + 1) ^ τ / τ)) ^ (1 / θ) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hga1 : 0 < g (a₀ + 1) := hg_pos (a₀ + 1)
  intro r hr
  have hsub : Icc r₀ r ⊆ Icc r₀ (r₀ + l) := Icc_subset_Icc_right hr.2
  have hbd := integral_rpow_mul_g_on_bounds hg_cont hg_pos hτ_pos hr₀ hr.1 (hw_cont.mono hsub)
    (fun s hs ↦ hg_mono (hw_le s (hsub hs)))
  split_ifs with hr0
  · subst hr0
    have hI : I₀ = 0 := hzero rfl
    subst hI
    simp only [shiftedRHS, zero_add] at hr ⊢
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [intervalIntegral.integral_same, Real.zero_rpow (one_div_ne_zero hθ.ne'), mul_zero]
      positivity
    · have hbd' : (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (w s)) ≤ g (a₀ + 1) * (r ^ τ / τ) := by
        simpa [Real.zero_rpow hτ_pos.ne'] using hbd.2
      have hpow_le : (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (w s)) ^ (1 / θ) ≤
          (g (a₀ + 1) / τ * r ^ τ) ^ (1 / θ) := by
        refine Real.rpow_le_rpow hbd.1 ?_ (by positivity)
        linarith [show g (a₀ + 1) * (r ^ τ / τ) = g (a₀ + 1) / τ * r ^ τ by ring]
      have hr_pow : r ^ (-q) * (r ^ τ) ^ (1 / θ) = r ^ ((τ - θ * q) / θ) := by
        rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; field_simp [hθ.ne']; ring
      have hr_le_one : r ^ ((τ - θ * q) / θ) ≤ 1 := by
        have h1 : r ≤ 1 := le_trans hr.2 hl_le
        have hexp : 0 ≤ (τ - θ * q) / θ := div_nonneg (by nlinarith) hθ.le
        simpa using Real.rpow_le_rpow hr_pos.le h1 hexp
      calc C * r ^ (-q) * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (w s)) ^ (1 / θ)
          ≤ C * r ^ (-q) * (g (a₀ + 1) / τ * r ^ τ) ^ (1 / θ) :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC.le (Real.rpow_nonneg hr_pos.le _))
        _ = C * (g (a₀ + 1) / τ) ^ (1 / θ) * (r ^ (-q) * (r ^ τ) ^ (1 / θ)) := by
            rw [Real.mul_rpow (div_nonneg hga1.le hτ_pos.le) (Real.rpow_nonneg hr_pos.le _)]
            ring
        _ = C * (g (a₀ + 1) / τ) ^ (1 / θ) * r ^ ((τ - θ * q) / θ) := by rw [hr_pow]
        _ ≤ C * (g (a₀ + 1) / τ) ^ (1 / θ) * 1 := by gcongr
        _ = C * (g (a₀ + 1) / τ) ^ (1 / θ) := mul_one _
  · have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀ (Ne.symm hr0)
    simp only [shiftedRHS]
    have hrq_le : r ^ (-q) ≤ r₀ ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hr₀_pos hr.1 (neg_nonpos.mpr hq)
    have hrτ_le : (r ^ τ - r₀ ^ τ) / τ ≤ (r₀ + 1) ^ τ / τ := by
      have h1 : r ^ τ ≤ (r₀ + 1) ^ τ :=
        Real.rpow_le_rpow (le_trans hr₀ hr.1) (by linarith [hr.2]) hτ_pos.le
      have h2 : 0 ≤ r₀ ^ τ := Real.rpow_nonneg hr₀ τ
      exact div_le_div_of_nonneg_right (by linarith) hτ_pos.le
    have hI_le : I₀ + (∫ s in r₀..r, s ^ (τ - 1) * g (w s)) ≤
        I₀ + g (a₀ + 1) * ((r₀ + 1) ^ τ / τ) := by
      have h1 := mul_le_mul_of_nonneg_left hrτ_le hga1.le
      linarith [hbd.2]
    have hpow_le : (I₀ + ∫ s in r₀..r, s ^ (τ - 1) * g (w s)) ^ (1 / θ) ≤
        (I₀ + g (a₀ + 1) * ((r₀ + 1) ^ τ / τ)) ^ (1 / θ) :=
      Real.rpow_le_rpow (add_nonneg hI₀ hbd.1) hI_le (by positivity)
    calc C * r ^ (-q) * (I₀ + ∫ s in r₀..r, s ^ (τ - 1) * g (w s)) ^ (1 / θ)
        ≤ C * r₀ ^ (-q) * (I₀ + g (a₀ + 1) * ((r₀ + 1) ^ τ / τ)) ^ (1 / θ) := by
          gcongr
          exact Real.rpow_nonneg (add_nonneg hI₀ hbd.1) _

/-! ### 2. Uniform Equicontinuity of the Shifted Operator -/

private lemma shiftedRHS_unif_equicont_pos {C q τ θ r₀ I₀ a₀ l rbar : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ)
    (hr₀ : 0 ≤ r₀) (hI₀ : 0 ≤ I₀) (hrbar_pos : 0 < rbar) (hrbar_ge : r₀ ≤ rbar)
    (hl_pos : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (w : ℝ → ℝ), ContinuousOn w (Icc r₀ (r₀ + l)) →
      (∀ s ∈ Icc r₀ (r₀ + l), w s ≤ a₀ + 1) →
      ∀ r₁ ∈ Icc rbar (r₀ + l), ∀ r₂ ∈ Icc rbar (r₀ + l),
        |r₁ - r₂| < δ →
        |shiftedRHS C q τ θ r₀ I₀ g w r₁ - shiftedRHS C q τ θ r₀ I₀ g w r₂| < ε := by
  have hτ_pos : 0 < τ := by nlinarith
  set B : ℝ := I₀ + g (a₀ + 1) * ((r₀ + l) ^ τ / τ)
  have hB_nn : 0 ≤ B := by
    have := hg_pos (a₀ + 1)
    positivity
  set K₁ : ℝ := rbar ^ (-q) + 1
  set K₂ : ℝ := B ^ (1 / θ) + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  -- Uniform continuity of `r ↦ r ^ (-q)` on `[rbar, r₀ + l]`.
  have huc_rq : UniformContinuousOn (fun r : ℝ ↦ r ^ (-q)) (Icc rbar (r₀ + l)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous fun r hr ↦
      (Real.continuousAt_rpow_const r (-q)
        (Or.inl (lt_of_lt_of_le hrbar_pos hr.1).ne')).continuousWithinAt
  -- Uniform continuity of `x ↦ x ^ (1 / θ)` on `[0, B]`.
  have huc_pow : UniformContinuousOn (fun x : ℝ ↦ x ^ (1 / θ)) (Icc 0 B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_rpow_const (by positivity)).continuousOn
  -- Uniform continuity of `r ↦ r ^ τ` on `[r₀, r₀ + l]`.
  have huc_rτ : UniformContinuousOn (fun r : ℝ ↦ r ^ τ) (Icc r₀ (r₀ + l)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_rpow_const hτ_pos.le).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_rq huc_pow huc_rτ
  obtain ⟨δ_rq, hδ_rq, hprop_rq⟩ := huc_rq (ε / (2 * C * K₂)) (by positivity)
  obtain ⟨η, hη, hprop_pow⟩ := huc_pow (ε / (2 * C * K₁)) (by positivity)
  obtain ⟨δ_rτ, hδ_rτ, hprop_rτ⟩ := huc_rτ (η * τ / g (a₀ + 1)) (by
    have := hg_pos (a₀ + 1); positivity)
  refine ⟨min δ_rq δ_rτ, lt_min hδ_rq hδ_rτ, fun w hw_cont hw_le r₁ hr₁ r₂ hr₂ hdist ↦ ?_⟩
  have hr₁_in : r₁ ∈ Icc r₀ (r₀ + l) := ⟨le_trans hrbar_ge hr₁.1, hr₁.2⟩
  have hr₂_in : r₂ ∈ Icc r₀ (r₀ + l) := ⟨le_trans hrbar_ge hr₂.1, hr₂.2⟩
  set J₁ := I₀ + ∫ s in r₀..r₁, s ^ (τ - 1) * g (w s)
  set J₂ := I₀ + ∫ s in r₀..r₂, s ^ (τ - 1) * g (w s)
  have hJ_mem : ∀ r ∈ Icc r₀ (r₀ + l),
      I₀ + (∫ s in r₀..r, s ^ (τ - 1) * g (w s)) ∈ Icc 0 B := by
    intro r hr
    have hsub : Icc r₀ r ⊆ Icc r₀ (r₀ + l) := Icc_subset_Icc_right hr.2
    have hbd := integral_rpow_mul_g_on_bounds hg_cont hg_pos hτ_pos hr₀ hr.1 (hw_cont.mono hsub)
      (fun s hs ↦ hg_mono (hw_le s (hsub hs)))
    refine ⟨add_nonneg hI₀ hbd.1, ?_⟩
    have hrτ_le : (r ^ τ - r₀ ^ τ) / τ ≤ (r₀ + l) ^ τ / τ := by
      have h1 : r ^ τ ≤ (r₀ + l) ^ τ :=
        Real.rpow_le_rpow (le_trans hr₀ hr.1) hr.2 hτ_pos.le
      have h2 : 0 ≤ r₀ ^ τ := Real.rpow_nonneg hr₀ τ
      exact div_le_div_of_nonneg_right (by linarith) hτ_pos.le
    have h1 := mul_le_mul_of_nonneg_left hrτ_le (hg_pos (a₀ + 1)).le
    linarith [hbd.2]
  have hJ₁_mem : J₁ ∈ Icc 0 B := hJ_mem r₁ hr₁_in
  have hJ₂_mem : J₂ ∈ Icc 0 B := hJ_mem r₂ hr₂_in
  have hJ_diff : |J₁ - J₂| < η := by
    have hsub_diff : |J₁ - J₂| ≤ g (a₀ + 1) * (|r₁ ^ τ - r₂ ^ τ| / τ) := by
      have hint1 := intervalIntegrable_rpow_mul_g_on hg_cont hτ_pos hr₁_in.1
        (hw_cont.mono (Icc_subset_Icc_right hr₁_in.2))
      have hint2 := intervalIntegrable_rpow_mul_g_on hg_cont hτ_pos hr₂_in.1
        (hw_cont.mono (Icc_subset_Icc_right hr₂_in.2))
      rcases le_total r₁ r₂ with hle | hle
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1
          (intervalIntegrable_rpow_mul_g_on hg_cont hτ_pos hle
            (hw_cont.mono (Icc_subset_Icc hr₁_in.1 hr₂_in.2)))
        have hbd := integral_rpow_mul_g_on_bounds hg_cont hg_pos hτ_pos
          (le_trans hr₀ hr₁_in.1) hle (hw_cont.mono (Icc_subset_Icc hr₁_in.1 hr₂_in.2))
          (fun s hs ↦ hg_mono (hw_le s ⟨le_trans hr₁_in.1 hs.1, le_trans hs.2 hr₂_in.2⟩))
        have heq : J₁ - J₂ = -(∫ s in r₁..r₂, s ^ (τ - 1) * g (w s)) := by
          simp only [J₁, J₂]; linarith
        rw [heq, abs_neg, abs_of_nonneg hbd.1]
        have hr_pow_le : r₁ ^ τ ≤ r₂ ^ τ := Real.rpow_le_rpow (le_trans hr₀ hr₁_in.1) hle hτ_pos.le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr_pow_le)]
        exact hbd.2
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals hint2
          (intervalIntegrable_rpow_mul_g_on hg_cont hτ_pos hle
            (hw_cont.mono (Icc_subset_Icc hr₂_in.1 hr₁_in.2)))
        have hbd := integral_rpow_mul_g_on_bounds hg_cont hg_pos hτ_pos
          (le_trans hr₀ hr₂_in.1) hle (hw_cont.mono (Icc_subset_Icc hr₂_in.1 hr₁_in.2))
          (fun s hs ↦ hg_mono (hw_le s ⟨le_trans hr₂_in.1 hs.1, le_trans hs.2 hr₁_in.2⟩))
        have heq : J₁ - J₂ = ∫ s in r₂..r₁, s ^ (τ - 1) * g (w s) := by
          simp only [J₁, J₂]; linarith
        rw [heq, abs_of_nonneg hbd.1]
        have hr_pow_le : r₂ ^ τ ≤ r₁ ^ τ := Real.rpow_le_rpow (le_trans hr₀ hr₂_in.1) hle hτ_pos.le
        rw [abs_of_nonneg (sub_nonneg.mpr hr_pow_le)]
        exact hbd.2
    have hlt_rτ : |r₁ ^ τ - r₂ ^ τ| < η * τ / g (a₀ + 1) := by
      simpa [Real.dist_eq] using hprop_rτ r₁ hr₁_in r₂ hr₂_in
        (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _))
    have h1 : g (a₀ + 1) * (|r₁ ^ τ - r₂ ^ τ| / τ) < g (a₀ + 1) * (η * τ / g (a₀ + 1) / τ) := by
      gcongr
      exact hg_pos (a₀ + 1)
    have h2 : g (a₀ + 1) * (η * τ / g (a₀ + 1) / τ) = η := by
      field_simp [(hg_pos (a₀ + 1)).ne', hτ_pos.ne']
    linarith
  have h1 : |r₁ ^ (-q) - r₂ ^ (-q)| < ε / (2 * C * K₂) := by
    simpa [Real.dist_eq] using hprop_rq r₁ hr₁ r₂ hr₂
      (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 : |J₁ ^ (1 / θ) - J₂ ^ (1 / θ)| < ε / (2 * C * K₁) := by
    simpa [Real.dist_eq] using hprop_pow J₁ hJ₁_mem J₂ hJ₂_mem (by rwa [Real.dist_eq])
  have hr₁_le : |r₁ ^ (-q)| ≤ K₁ := by
    rw [abs_of_nonneg (Real.rpow_nonneg (le_trans hr₀ hr₁_in.1) _)]
    have := Real.rpow_le_rpow_of_nonpos hrbar_pos hr₁.1 (neg_nonpos.mpr hq)
    linarith
  have hJ₂_le : |J₂ ^ (1 / θ)| ≤ K₂ := by
    rw [abs_of_nonneg (Real.rpow_nonneg hJ₂_mem.1 _)]
    have := Real.rpow_le_rpow hJ₂_mem.1 hJ₂_mem.2 (by positivity : 0 ≤ 1 / θ)
    linarith
  have htri : |shiftedRHS C q τ θ r₀ I₀ g w r₁ - shiftedRHS C q τ θ r₀ I₀ g w r₂| ≤
      C * |r₁ ^ (-q) - r₂ ^ (-q)| * |J₂ ^ (1 / θ)| +
      C * |r₁ ^ (-q)| * |J₁ ^ (1 / θ) - J₂ ^ (1 / θ)| := by
    have heq : shiftedRHS C q τ θ r₀ I₀ g w r₁ - shiftedRHS C q τ θ r₀ I₀ g w r₂ =
        C * (r₁ ^ (-q) - r₂ ^ (-q)) * J₂ ^ (1 / θ) +
        C * r₁ ^ (-q) * (J₁ ^ (1 / θ) - J₂ ^ (1 / θ)) := by
      simp only [shiftedRHS, J₁, J₂]; ring
    rw [heq]
    calc |C * (r₁ ^ (-q) - r₂ ^ (-q)) * J₂ ^ (1 / θ) +
            C * r₁ ^ (-q) * (J₁ ^ (1 / θ) - J₂ ^ (1 / θ))|
        ≤ |C * (r₁ ^ (-q) - r₂ ^ (-q)) * J₂ ^ (1 / θ)| +
          |C * r₁ ^ (-q) * (J₁ ^ (1 / θ) - J₂ ^ (1 / θ))| := abs_add_le _ _
      _ = C * |r₁ ^ (-q) - r₂ ^ (-q)| * |J₂ ^ (1 / θ)| +
          C * |r₁ ^ (-q)| * |J₁ ^ (1 / θ) - J₂ ^ (1 / θ)| := by
          simp [abs_mul, abs_of_pos hC]
  have ht1 : C * |r₁ ^ (-q) - r₂ ^ (-q)| * |J₂ ^ (1 / θ)| < ε / 2 := by
    calc C * |r₁ ^ (-q) - r₂ ^ (-q)| * |J₂ ^ (1 / θ)|
        ≤ C * |r₁ ^ (-q) - r₂ ^ (-q)| * K₂ := by gcongr
      _ < C * (ε / (2 * C * K₂)) * K₂ := by gcongr
      _ = ε / 2 := by field_simp [hC.ne', hK₂_pos.ne']
  have ht2 : C * |r₁ ^ (-q)| * |J₁ ^ (1 / θ) - J₂ ^ (1 / θ)| < ε / 2 := by
    calc C * |r₁ ^ (-q)| * |J₁ ^ (1 / θ) - J₂ ^ (1 / θ)|
        ≤ C * K₁ * |J₁ ^ (1 / θ) - J₂ ^ (1 / θ)| := by gcongr
      _ < C * K₁ * (ε / (2 * C * K₁)) := by gcongr
      _ = ε / 2 := by field_simp [hC.ne', hK₁_pos.ne']
  linarith

private lemma shiftedRHS_unif_equicont {C q τ θ r₀ I₀ a₀ l : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ)
    (hr₀ : 0 ≤ r₀) (hI₀ : 0 ≤ I₀) (hzero : r₀ = 0 → I₀ = 0)
    (hl_pos : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (w : ℝ → ℝ), ContinuousOn w (Icc r₀ (r₀ + l)) →
      (∀ s ∈ Icc r₀ (r₀ + l), w s ≤ a₀ + 1) →
      ∀ r₁ ∈ Icc r₀ (r₀ + l), ∀ r₂ ∈ Icc r₀ (r₀ + l),
        |r₁ - r₂| < δ →
        |shiftedRHS C q τ θ r₀ I₀ g w r₁ - shiftedRHS C q τ θ r₀ I₀ g w r₂| < ε := by
  have hτ_pos : 0 < τ := by nlinarith
  have hga1 : 0 < g (a₀ + 1) := hg_pos (a₀ + 1)
  rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
  · have hI : I₀ = 0 := hzero rfl
    subst hI
    set K₀ : ℝ := C * (g (a₀ + 1) / τ) ^ (1 / θ)
    have hK₀_pos : 0 < K₀ := by positivity
    have hexp : 0 < (τ - θ * q) / θ := div_pos (by nlinarith) hθ
    have hlim : Tendsto (fun t : ℝ ↦ K₀ * (2 * t) ^ ((τ - θ * q) / θ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (2 * t) ^ ((τ - θ * q) / θ)) (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ (2 * t) ^ ((τ - θ * q) / θ)) 0 :=
          ((Real.continuous_rpow_const hexp.le).comp (continuous_const.mul continuous_id)
            ).continuousAt
        simpa [Real.zero_rpow hexp.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.const_mul K₀
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), K₀ * (2 * t) ^ ((τ - θ * q) / θ) < ε / 2 :=
      hlim.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨rbar, hrbar_small, hrbar_ioo⟩ :=
      (hev.and (Ioo_mem_nhdsGT (show 0 < l / 2 by positivity))).exists
    have hrbar_pos : 0 < rbar := hrbar_ioo.1
    obtain ⟨δ₂, hδ₂, hprop₂⟩ := shiftedRHS_unif_equicont_pos hg_cont hg_mono hg_pos hq hθ hC hτ
      le_rfl le_rfl hrbar_pos hrbar_pos.le hl_pos hε
    refine ⟨min rbar δ₂, lt_min hrbar_pos hδ₂, fun w hw_cont hw_le r₁ hr₁ r₂ hr₂ hdist ↦ ?_⟩
    have hsmall : ∀ r ∈ Icc 0 l, r ≤ 2 * rbar →
        shiftedRHS C q τ θ 0 0 g w r < ε / 2 := by
      intro r hr hle
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp only [shiftedRHS, zero_add, intervalIntegral.integral_same,
          Real.zero_rpow (one_div_ne_zero hθ.ne'), mul_zero]
        positivity
      · have hsub : Icc 0 r ⊆ Icc 0 l := Icc_subset_Icc_right hr.2
        have hbd := integral_rpow_mul_g_on_bounds hg_cont hg_pos hτ_pos le_rfl hr.1
          (hw_cont.mono (by simpa using hsub))
          (fun s hs ↦ hg_mono (hw_le s (by simpa using hsub hs)))
        have hbd' : (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (w s)) ≤ g (a₀ + 1) / τ * r ^ τ := by
          have := hbd.2
          rw [Real.zero_rpow hτ_pos.ne', sub_zero] at this
          linarith [show g (a₀ + 1) * (r ^ τ / τ) = g (a₀ + 1) / τ * r ^ τ by ring]
        have hpow_le : (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (w s)) ^ (1 / θ) ≤
            (g (a₀ + 1) / τ * r ^ τ) ^ (1 / θ) :=
          Real.rpow_le_rpow hbd.1 hbd' (by positivity)
        have hr_pow : r ^ (-q) * (r ^ τ) ^ (1 / θ) = r ^ ((τ - θ * q) / θ) := by
          rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
          congr 1; field_simp [hθ.ne']; ring
        have hle_2 : r ^ ((τ - θ * q) / θ) ≤ (2 * rbar) ^ ((τ - θ * q) / θ) :=
          Real.rpow_le_rpow hr_pos.le hle hexp.le
        have hstep : shiftedRHS C q τ θ 0 0 g w r ≤ K₀ * (2 * rbar) ^ ((τ - θ * q) / θ) := by
          simp only [shiftedRHS, zero_add, K₀]
          calc C * r ^ (-q) * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (w s)) ^ (1 / θ)
              ≤ C * r ^ (-q) * (g (a₀ + 1) / τ * r ^ τ) ^ (1 / θ) :=
                mul_le_mul_of_nonneg_left hpow_le
                  (mul_nonneg hC.le (Real.rpow_nonneg hr_pos.le _))
            _ = C * (g (a₀ + 1) / τ) ^ (1 / θ) * (r ^ (-q) * (r ^ τ) ^ (1 / θ)) := by
                rw [Real.mul_rpow (div_nonneg hga1.le hτ_pos.le) (Real.rpow_nonneg hr_pos.le _)]
                ring
            _ = C * (g (a₀ + 1) / τ) ^ (1 / θ) * r ^ ((τ - θ * q) / θ) := by rw [hr_pow]
            _ ≤ C * (g (a₀ + 1) / τ) ^ (1 / θ) * (2 * rbar) ^ ((τ - θ * q) / θ) := by gcongr
        linarith
    by_cases hmin : min r₁ r₂ < rbar
    · have hlt_rbar : |r₁ - r₂| < rbar := lt_of_lt_of_le hdist (min_le_left _ _)
      have hr₁_le : r₁ ≤ 2 * rbar := by
        rcases min_cases r₁ r₂ with ⟨h1, _⟩ | ⟨h2, _⟩
        · linarith
        · linarith [(abs_lt.mp hlt_rbar).2]
      have hr₂_le : r₂ ≤ 2 * rbar := by
        rcases min_cases r₁ r₂ with ⟨h1, _⟩ | ⟨h2, _⟩
        · linarith [(abs_lt.mp hlt_rbar).1]
        · linarith
      have hs1 := hsmall r₁ (by simpa using hr₁) hr₁_le
      have hs2 := hsmall r₂ (by simpa using hr₂) hr₂_le
      have hnn1 := shiftedRHS_nonneg (C := C) (q := q) (τ := τ) (θ := θ) (I₀ := 0) (w := w)
        hg_pos hC le_rfl le_rfl hr₁.1
      have hnn2 := shiftedRHS_nonneg (C := C) (q := q) (τ := τ) (θ := θ) (I₀ := 0) (w := w)
        hg_pos hC le_rfl le_rfl hr₂.1
      rw [abs_lt]
      constructor <;> linarith
    · push Not at hmin
      have h1 : rbar ≤ r₁ := le_trans hmin (min_le_left _ _)
      have h2 : rbar ≤ r₂ := le_trans hmin (min_le_right _ _)
      exact hprop₂ w hw_cont hw_le r₁ ⟨h1, hr₁.2⟩ r₂ ⟨h2, hr₂.2⟩
        (lt_of_lt_of_le hdist (min_le_right _ _))
  · exact shiftedRHS_unif_equicont_pos hg_cont hg_mono hg_pos hq hθ hC hτ hr₀ hI₀
      hr₀_pos le_rfl hl_pos hε

/-! ### 3. Euler Polygonal Approximations and Arzelà–Ascoli Local Existence -/

private def eulerStep (C q τ θ r₀ I₀ a₀ h : ℝ) (g : ℝ → ℝ) : ℕ → (ℝ → ℝ)
  | 0 => fun _ ↦ a₀
  | k + 1 =>
    let f := eulerStep C q τ θ r₀ I₀ a₀ h g k
    let tk := r₀ + (k : ℝ) * h
    let tk1 := r₀ + ((k + 1 : ℕ) : ℝ) * h
    let mk := shiftedRHS C q τ θ r₀ I₀ g f tk
    fun r ↦ if r ≤ tk then f r else f tk + mk * (min r tk1 - tk)

private lemma eulerStep_eq_of_le {C q τ θ r₀ I₀ a₀ h : ℝ} {g : ℝ → ℝ}
    (hh : 0 ≤ h) :
    ∀ {k j : ℕ}, k ≤ j → ∀ r ≤ r₀ + (k : ℝ) * h,
      eulerStep C q τ θ r₀ I₀ a₀ h g j r = eulerStep C q τ θ r₀ I₀ a₀ h g k r := by
  intro k j hkj
  induction hkj with
  | refl => intro _ _; rfl
  | @step m hkm ih =>
    intro r hr
    have hle : r ≤ r₀ + (m : ℝ) * h := by
      have : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
      nlinarith
    simp only [eulerStep, hle, ↓reduceIte]
    exact ih r hr

private lemma eulerStep_props {C q τ θ r₀ I₀ a₀ l M : ℝ} {g : ℝ → ℝ} {N : ℕ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ)
    (hr₀ : 0 ≤ r₀) (hI₀ : 0 ≤ I₀) (hzero : r₀ = 0 → I₀ = 0)
    (hl_pos : 0 < l) (hl_le : l ≤ 1) (hN : 0 < N)
    (hM_def : M = if r₀ = 0 then C * (g (a₀ + 1) / τ) ^ (1 / θ)
      else C * r₀ ^ (-q) * (I₀ + g (a₀ + 1) * ((r₀ + 1) ^ τ / τ)) ^ (1 / θ))
    (hMl : M * l ≤ 1) :
    ∀ k ≤ N,
      let f := eulerStep C q τ θ r₀ I₀ a₀ (l / N) g k
      Continuous f ∧
      (∀ r, a₀ ≤ f r ∧ f r ≤ a₀ + M * (min (max r r₀) (r₀ + (k : ℝ) * (l / N)) - r₀)) ∧
      (∀ x y, |f x - f y| ≤ M * |x - y|) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hga1 : 0 < g (a₀ + 1) := hg_pos (a₀ + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set h : ℝ := l / (N : ℝ)
  have hh_pos : 0 < h := div_pos hl_pos hN_pos
  have hM_nn : 0 ≤ M := by
    rw [hM_def]
    split_ifs <;> positivity
  intro k hk
  induction k with
  | zero =>
    refine ⟨continuous_const, fun r ↦ ?_, fun x y ↦ ?_⟩
    · simp [eulerStep]
    · simp only [eulerStep, sub_self, abs_zero]
      exact mul_nonneg hM_nn (abs_nonneg _)
  | succ k ih =>
    obtain ⟨hf_cont, hf_bd, hf_lip⟩ := ih (Nat.le_of_succ_le hk)
    set f := eulerStep C q τ θ r₀ I₀ a₀ h g k
    set tk := r₀ + (k : ℝ) * h
    set tk1 := r₀ + ((k + 1 : ℕ) : ℝ) * h
    set mk := shiftedRHS C q τ θ r₀ I₀ g f tk
    have htk_ge : r₀ ≤ tk := by
      have : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
      linarith
    have htk1_le : tk1 ≤ r₀ + l := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      have h2 : ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
      have h3 : (N : ℝ) * h = l := mul_div_cancel₀ l hN_pos.ne'
      linarith
    have htk_lt : tk < tk1 := by
      simp only [tk, tk1, Nat.cast_add, Nat.cast_one]
      linarith
    have hf_le_a1 : ∀ s ∈ Icc r₀ (r₀ + l), f s ≤ a₀ + 1 := by
      intro s _
      have h1 := (hf_bd s).2
      have h2 : min (max s r₀) tk - r₀ ≤ l := by
        have := min_le_right (max s r₀) tk
        linarith
      have h3 : M * (min (max s r₀) tk - r₀) ≤ M * l := mul_le_mul_of_nonneg_left h2 hM_nn
      linarith
    have hmk_nn : 0 ≤ mk := shiftedRHS_nonneg hg_pos hC hr₀ hI₀ htk_ge
    have hmk_le : mk ≤ M := by
      rw [hM_def]
      exact shiftedRHS_le_bound hg_cont hg_mono hg_pos hq hθ hC hτ hr₀ hI₀ hzero hl_le
        hf_cont.continuousOn hf_le_a1 tk ⟨htk_ge, le_trans htk_lt.le htk1_le⟩
    have hcont_next : Continuous (eulerStep C q τ θ r₀ I₀ a₀ h g (k + 1)) := by
      have h2_cont : Continuous (fun r : ℝ ↦ f tk + mk * (min r tk1 - tk)) :=
        continuous_const.add (continuous_const.mul ((continuous_id.min continuous_const).sub
          continuous_const))
      have hglue : ∀ r, r = tk → f r = f tk + mk * (min r tk1 - tk) := by
        rintro r rfl
        rw [min_eq_left htk_lt.le, sub_self, mul_zero, add_zero]
      exact hf_cont.if_le h2_cont continuous_id continuous_const hglue
    have hbd_next : ∀ r, a₀ ≤ eulerStep C q τ θ r₀ I₀ a₀ h g (k + 1) r ∧
        eulerStep C q τ θ r₀ I₀ a₀ h g (k + 1) r ≤
          a₀ + M * (min (max r r₀) tk1 - r₀) := by
      intro r
      simp only [eulerStep]
      split_ifs with hr
      · refine ⟨(hf_bd r).1, le_trans (hf_bd r).2 ?_⟩
        gcongr
      · push Not at hr
        have hmin_ge : tk ≤ min r tk1 := le_min hr.le htk_lt.le
        have htk_bd := hf_bd tk
        have htk_upper : f tk ≤ a₀ + M * (tk - r₀) := by
          have h1 : min (max tk r₀) tk = tk := by
            rw [max_eq_left htk_ge, min_self]
          simpa [h1] using htk_bd.2
        constructor
        · have : 0 ≤ mk * (min r tk1 - tk) := mul_nonneg hmk_nn (sub_nonneg.mpr hmin_ge)
          linarith [htk_bd.1]
        · have hmax : max r r₀ = r := max_eq_left (le_trans htk_ge hr.le)
          rw [hmax]
          have h1 : mk * (min r tk1 - tk) ≤ M * (min r tk1 - tk) :=
            mul_le_mul_of_nonneg_right hmk_le (sub_nonneg.mpr hmin_ge)
          linarith
    have hlip_next : ∀ x y, |eulerStep C q τ θ r₀ I₀ a₀ h g (k + 1) x -
        eulerStep C q τ θ r₀ I₀ a₀ h g (k + 1) y| ≤ M * |x - y| := by
      have hlip_g2 : ∀ x y,
          |(f tk + mk * (min x tk1 - tk)) - (f tk + mk * (min y tk1 - tk))| ≤ M * |x - y| := by
        intro x y
        have heq : (f tk + mk * (min x tk1 - tk)) - (f tk + mk * (min y tk1 - tk)) =
            mk * (min x tk1 - min y tk1) := by ring
        rw [heq, abs_mul, abs_of_nonneg hmk_nn]
        have hmin_lip : |min x tk1 - min y tk1| ≤ |x - y| := by
          rcases le_total x tk1 with hx | hx <;> rcases le_total y tk1 with hy | hy
          · simp [min_eq_left hx, min_eq_left hy]
          · simp only [min_eq_left hx, min_eq_right hy]
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · simp only [min_eq_right hx, min_eq_left hy]
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · simp [min_eq_right hx, min_eq_right hy]
        calc mk * |min x tk1 - min y tk1| ≤ M * |min x tk1 - min y tk1| :=
              mul_le_mul_of_nonneg_right hmk_le (abs_nonneg _)
          _ ≤ M * |x - y| := mul_le_mul_of_nonneg_left hmin_lip hM_nn
      have hmain : ∀ x y, x ≤ y →
          |eulerStep C q τ θ r₀ I₀ a₀ h g (k + 1) x -
            eulerStep C q τ θ r₀ I₀ a₀ h g (k + 1) y| ≤ M * (y - x) := by
        intro x y hxy
        simp only [eulerStep]
        by_cases hy : y ≤ tk
        · have hx : x ≤ tk := le_trans hxy hy
          simp only [show x ≤ r₀ + ↑k * h from hx, show y ≤ r₀ + ↑k * h from hy, ↓reduceIte]
          simpa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using hf_lip x y
        · push Not at hy
          by_cases hx : x ≤ tk
          · simp only [show x ≤ r₀ + ↑k * h from hx,
              not_le.mpr (show r₀ + ↑k * h < y from hy), ↓reduceIte]
            have h1 := hf_lip x tk
            rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub] at h1
            have h2 := hlip_g2 tk y
            rw [min_eq_left htk_lt.le, sub_self, mul_zero, add_zero,
              abs_of_nonpos (sub_nonpos.mpr hy.le), neg_sub] at h2
            calc |f x - (f tk + mk * (min y tk1 - tk))|
                = |(f x - f tk) + (f tk - (f tk + mk * (min y tk1 - tk)))| := by ring_nf
              _ ≤ |f x - f tk| + |f tk - (f tk + mk * (min y tk1 - tk))| := abs_add_le _ _
              _ ≤ M * (tk - x) + M * (y - tk) := add_le_add h1 h2
              _ = M * (y - x) := by ring
          · simp only [show ¬(x ≤ r₀ + ↑k * h) from hx,
              not_le.mpr (show r₀ + ↑k * h < y from hy), ↓reduceIte]
            simpa [f, mk, tk, tk1, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using hlip_g2 x y
      intro x y
      rcases le_total x y with hxy | hyx
      · simpa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using hmain x y hxy
      · rw [abs_sub_comm, abs_sub_comm x y]
        simpa [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] using hmain y x hyx
    exact ⟨hcont_next, hbd_next, hlip_next⟩

private lemma eulerStep_residual {C q τ θ r₀ I₀ a₀ l M ε : ℝ} {g : ℝ → ℝ} {N : ℕ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ)
    (hr₀ : 0 ≤ r₀) (hI₀ : 0 ≤ I₀) (hzero : r₀ = 0 → I₀ = 0)
    (hl_pos : 0 < l) (hl_le : l ≤ 1) (hN : 0 < N)
    (hM_def : M = if r₀ = 0 then C * (g (a₀ + 1) / τ) ^ (1 / θ)
      else C * r₀ ^ (-q) * (I₀ + g (a₀ + 1) * ((r₀ + 1) ^ τ / τ)) ^ (1 / θ))
    (hMl : M * l ≤ 1) (_hε : 0 < ε)
    (hstep_small : ∀ (w : ℝ → ℝ), ContinuousOn w (Icc r₀ (r₀ + l)) →
      (∀ s ∈ Icc r₀ (r₀ + l), w s ≤ a₀ + 1) →
      ∀ r₁ ∈ Icc r₀ (r₀ + l), ∀ r₂ ∈ Icc r₀ (r₀ + l),
        |r₁ - r₂| ≤ l / (N : ℝ) →
        |shiftedRHS C q τ θ r₀ I₀ g w r₁ - shiftedRHS C q τ θ r₀ I₀ g w r₂| ≤ ε) :
    ∀ k ≤ N, ∀ r ∈ Icc r₀ (r₀ + (k : ℝ) * (l / (N : ℝ))),
      |(eulerStep C q τ θ r₀ I₀ a₀ (l / (N : ℝ)) g k r - a₀) -
        ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g
          (eulerStep C q τ θ r₀ I₀ a₀ (l / (N : ℝ)) g k) s| ≤ ε * (r - r₀) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hga1 : 0 < g (a₀ + 1) := hg_pos (a₀ + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set h : ℝ := l / (N : ℝ)
  have hh_pos : 0 < h := div_pos hl_pos hN_pos
  have hM_nn : 0 ≤ M := by rw [hM_def]; split_ifs <;> positivity
  have hG_cont : ∀ (w : ℝ → ℝ), ContinuousOn w (Icc r₀ (r₀ + l)) →
      (∀ s ∈ Icc r₀ (r₀ + l), w s ≤ a₀ + 1) →
      ContinuousOn (shiftedRHS C q τ θ r₀ I₀ g w) (Icc r₀ (r₀ + l)) := by
    intro w hw_cont hw_le r hr
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨δ, hδ, hδ_prop⟩ := shiftedRHS_unif_equicont hg_cont hg_mono hg_pos hq hθ hC hτ
      hr₀ hI₀ hzero hl_pos hη
    exact ⟨δ, hδ, fun s hs hdist ↦ hδ_prop w hw_cont hw_le s hs r hr (by rwa [← Real.dist_eq])⟩
  intro k hk
  induction k with
  | zero =>
    intro r hr
    have hrr : r = r₀ := le_antisymm (by simpa using hr.2) hr.1
    subst hrr
    simp [eulerStep]
  | succ k ih =>
    intro r hr
    set f := eulerStep C q τ θ r₀ I₀ a₀ h g k
    set f1 := eulerStep C q τ θ r₀ I₀ a₀ h g (k + 1)
    set tk := r₀ + (k : ℝ) * h
    set tk1 := r₀ + ((k + 1 : ℕ) : ℝ) * h
    have htk_ge : r₀ ≤ tk := by
      have : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
      linarith
    have htk1_le : tk1 ≤ r₀ + l := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      have h2 : ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
      have h3 : (N : ℝ) * h = l := mul_div_cancel₀ l hN_pos.ne'
      linarith
    have htk_lt : tk < tk1 := by
      simp only [tk, tk1, Nat.cast_add, Nat.cast_one]; linarith
    obtain ⟨hf_cont, hf_bd, _⟩ := eulerStep_props hg_cont hg_mono hg_pos hq hθ hC hτ hr₀ hI₀ hzero
      hl_pos hl_le hN hM_def hMl k (Nat.le_of_succ_le hk)
    obtain ⟨hf1_cont, hf1_bd, _⟩ := eulerStep_props hg_cont hg_mono hg_pos hq hθ hC hτ hr₀ hI₀ hzero
      hl_pos hl_le hN hM_def hMl (k + 1) hk
    have hf1_le : ∀ s ∈ Icc r₀ (r₀ + l), f1 s ≤ a₀ + 1 := by
      intro s _
      have h1 := (hf1_bd s).2
      have h2 : min (max s r₀) tk1 - r₀ ≤ l := by
        have := min_le_right (max s r₀) tk1; linarith
      have h3 : M * (min (max s r₀) tk1 - r₀) ≤ M * l := mul_le_mul_of_nonneg_left h2 hM_nn
      linarith
    have hagree : ∀ s ≤ tk, f1 s = f s := fun s hs ↦
      eulerStep_eq_of_le hh_pos.le (Nat.le_succ k) s hs
    by_cases hr_le : r ≤ tk
    · have h1 : f1 r = f r := hagree r hr_le
      have h2 : ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g f1 s =
          ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g f s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs
        exact shiftedRHS_congr_le hs.1 fun u hu ↦ hagree u (le_trans hu.2 (le_trans hs.2 hr_le))
      rw [h1, h2]
      exact ih (Nat.le_of_succ_le hk) r ⟨hr.1, hr_le⟩
    · push Not at hr_le
      have hG1_cont : ContinuousOn (shiftedRHS C q τ θ r₀ I₀ g f1) (Icc r₀ (r₀ + l)) :=
        hG_cont f1 hf1_cont.continuousOn hf1_le
      have hint1 : IntervalIntegrable (shiftedRHS C q τ θ r₀ I₀ g f1) volume r₀ tk := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le htk_ge]
        exact hG1_cont.mono (Icc_subset_Icc_right (le_trans htk_lt.le htk1_le))
      have hint2 : IntervalIntegrable (shiftedRHS C q τ θ r₀ I₀ g f1) volume tk r := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hr_le.le]
        exact hG1_cont.mono (Icc_subset_Icc htk_ge (le_trans hr.2 htk1_le))
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hint_eq : ∫ s in r₀..tk, shiftedRHS C q τ θ r₀ I₀ g f1 s =
          ∫ s in r₀..tk, shiftedRHS C q τ θ r₀ I₀ g f s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le htk_ge] at hs
        exact shiftedRHS_congr_le hs.1 fun u hu ↦ hagree u (le_trans hu.2 hs.2)
      set mk := shiftedRHS C q τ θ r₀ I₀ g f tk
      have hmk_eq : mk = shiftedRHS C q τ θ r₀ I₀ g f1 tk :=
        shiftedRHS_congr_le htk_ge fun u hu ↦ (hagree u hu.2).symm
      have hf1_val : f1 r = f tk + mk * (r - tk) := by
        have hr2 : r ≤ r₀ + ↑(k + 1) * h := hr.2
        have hr_le' : r₀ + ↑k * h < r := hr_le
        simp only [f1, eulerStep, not_le.mpr hr_le', ↓reduceIte, min_eq_left hr2, f, tk, mk]
      have hIH := ih (Nat.le_of_succ_le hk) tk ⟨htk_ge, le_rfl⟩
      have hstep_int : |mk * (r - tk) - ∫ s in tk..r, shiftedRHS C q τ θ r₀ I₀ g f1 s| ≤
          ε * (r - tk) := by
        have hmk_int : mk * (r - tk) = ∫ _ in tk..r, mk := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hmk_int, ← intervalIntegral.integral_sub intervalIntegrable_const hint2]
        have hbd : ‖∫ s in tk..r, (mk - shiftedRHS C q τ θ r₀ I₀ g f1 s)‖ ≤ ε * |r - tk| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le hr_le.le] at hs
          rw [Real.norm_eq_abs, hmk_eq]
          refine hstep_small f1 hf1_cont.continuousOn hf1_le
            tk ⟨htk_ge, le_trans htk_lt.le htk1_le⟩
            s ⟨le_trans htk_ge hs.1.le, le_trans (le_trans hs.2 hr.2) htk1_le⟩ ?_
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
          have htk1_sub : tk1 - tk = h := by
            simp only [tk, tk1, Nat.cast_add, Nat.cast_one]; ring
          linarith [hs.2, hr.2]
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr_le)] at hbd
        exact hbd
      rw [hf1_val, hsplit, hint_eq]
      have hrearr : (f tk + mk * (r - tk) - a₀) -
          ((∫ s in r₀..tk, shiftedRHS C q τ θ r₀ I₀ g f s) +
            ∫ s in tk..r, shiftedRHS C q τ θ r₀ I₀ g f1 s) =
          ((f tk - a₀) - ∫ s in r₀..tk, shiftedRHS C q τ θ r₀ I₀ g f s) +
          (mk * (r - tk) - ∫ s in tk..r, shiftedRHS C q τ θ r₀ I₀ g f1 s) := by ring
      rw [hrearr]
      calc |((f tk - a₀) - ∫ s in r₀..tk, shiftedRHS C q τ θ r₀ I₀ g f s) +
              (mk * (r - tk) - ∫ s in tk..r, shiftedRHS C q τ θ r₀ I₀ g f1 s)|
          ≤ |(f tk - a₀) - ∫ s in r₀..tk, shiftedRHS C q τ θ r₀ I₀ g f s| +
            |mk * (r - tk) - ∫ s in tk..r, shiftedRHS C q τ θ r₀ I₀ g f1 s| := abs_add_le _ _
        _ ≤ ε * (tk - r₀) + ε * (r - tk) := add_le_add hIH hstep_int
        _ = ε * (r - r₀) := by ring

/-- Unified Euler's method existence of an integral solution on `[r₀, r₀ + l]` using
Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`) and dominated convergence. -/
private lemma euler_local_integral_solution {C q τ θ r₀ I₀ a₀ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ)
    (hr₀ : 0 ≤ r₀) (hI₀ : 0 ≤ I₀) (hzero : r₀ = 0 → I₀ = 0) :
    ∃ l > 0, ∃ w : ℝ → ℝ,
      ContinuousOn w (Icc r₀ (r₀ + l)) ∧
      (∀ r ∈ Icc r₀ (r₀ + l), a₀ ≤ w r ∧ w r ≤ a₀ + 1) ∧
      (∀ r ∈ Icc r₀ (r₀ + l),
        w r = a₀ + ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g w s) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hga1 : 0 < g (a₀ + 1) := hg_pos (a₀ + 1)
  set M : ℝ := if r₀ = 0 then C * (g (a₀ + 1) / τ) ^ (1 / θ)
    else C * r₀ ^ (-q) * (I₀ + g (a₀ + 1) * ((r₀ + 1) ^ τ / τ)) ^ (1 / θ)
  have hM_nn : 0 ≤ M := by simp only [M]; split_ifs <;> positivity
  set l : ℝ := min 1 (1 / (M + 1))
  have hl_pos : 0 < l := lt_min one_pos (by positivity)
  have hl_le : l ≤ 1 := min_le_left _ _
  have hMl : M * l ≤ 1 := by
    calc M * l ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
      _ = M / (M + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  -- Sequence of Euler polygonal approximations `ψ n` with `n + 1` uniform steps.
  let ψ : ℕ → ℝ → ℝ := fun n ↦ eulerStep C q τ θ r₀ I₀ a₀ (l / (n + 1 : ℕ)) g (n + 1)
  have hψ_props : ∀ n, Continuous (ψ n) ∧
      (∀ r, a₀ ≤ ψ n r ∧ ψ n r ≤ a₀ + 1) ∧
      (∀ x y, |ψ n x - ψ n y| ≤ M * |x - y|) := by
    intro n
    obtain ⟨hc, hbd, hlip⟩ := eulerStep_props hg_cont hg_mono hg_pos hq hθ hC hτ hr₀ hI₀ hzero
      hl_pos hl_le (Nat.succ_pos n) rfl hMl (n + 1) le_rfl
    refine ⟨hc, fun r ↦ ⟨(hbd r).1, ?_⟩, hlip⟩
    have h1 := (hbd r).2
    have htn : ((n + 1 : ℕ) : ℝ) * (l / ((n + 1 : ℕ) : ℝ)) = l :=
      mul_div_cancel₀ l (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'
    have h2 : min (max r r₀) (r₀ + ((n + 1 : ℕ) : ℝ) * (l / ((n + 1 : ℕ) : ℝ))) - r₀ ≤ l := by
      rw [htn]; linarith [min_le_right (max r r₀) (r₀ + l)]
    have h3 : M * (min (max r r₀) (r₀ + ((n + 1 : ℕ) : ℝ) * (l / ((n + 1 : ℕ) : ℝ))) - r₀) ≤
        M * l := mul_le_mul_of_nonneg_left h2 hM_nn
    linarith
  -- Package `ψ n` on compact `K = Icc r₀ (r₀ + l)` for Arzelà–Ascoli.
  let K := ↥(Icc r₀ (r₀ + l))
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let Φ : ℕ → K →ᵇ ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ ψ n x.1, (hψ_props n).1.comp continuous_subtype_val⟩
  have hΦ_range : ∀ f ∈ range Φ, ∀ x : K, f x ∈ Icc a₀ (a₀ + 1) := by
    rintro _ ⟨n, rfl⟩ x
    exact (hψ_props n).2.1 x.1
  have hΦ_equi : Equicontinuous (fun (f : range Φ) ↦ (f.1 : K → ℝ)) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε / (M + 1), by positivity, fun x y hxy f ↦ ?_⟩
    obtain ⟨n, hn⟩ := f.2
    have hlip := (hψ_props n).2.2 x.1 y.1
    rw [← hn, Real.dist_eq]
    have hd : |x.1 - y.1| < ε / (M + 1) := by
      change dist x.1 y.1 < ε / (M + 1) at hxy
      rwa [Real.dist_eq] at hxy
    calc |ψ n x.1 - ψ n y.1| ≤ M * |x.1 - y.1| := hlip
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hd.le hM_nn
      _ < ε := by
        have hpos : 0 < M + 1 := by linarith
        rw [show M * (ε / (M + 1)) = M * ε / (M + 1) by ring, div_lt_iff₀ hpos]
        nlinarith
  have hcompact : IsCompact (closure (range Φ)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc a₀ (a₀ + 1)) isCompact_Icc (range Φ)
      (fun f x hf ↦ hΦ_range f hf x) hΦ_equi
  obtain ⟨v_b, _, φ, hφ_mono, hφ_lim⟩ :=
    hcompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  -- Extend `v_b` continuously to all of `ℝ` by clamping to `[r₀, r₀ + l]`.
  let clamp : ℝ → K := fun r ↦
    ⟨max r₀ (min r (r₀ + l)), le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  let w : ℝ → ℝ := fun r ↦ v_b (clamp r)
  have hw_eq : ∀ (r : ℝ) (hr : r ∈ Icc r₀ (r₀ + l)), w r = v_b ⟨r, hr⟩ := by
    intro r hr
    simp only [w, clamp]
    congr 1; apply Subtype.ext
    simp [min_eq_left hr.2, max_eq_right hr.1]
  have hw_cont : ContinuousOn w (Icc r₀ (r₀ + l)) := by
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk
        (continuous_const.max (continuous_id.min continuous_const)) _
    exact (v_b.continuous.comp hclamp_cont).continuousOn
  have hw_unif : Tendsto (fun k ↦ dist (Φ (φ k)) v_b) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hw_pt : ∀ r ∈ Icc r₀ (r₀ + l), Tendsto (fun k ↦ ψ (φ k) r) atTop (𝓝 (w r)) := by
    intro r hr
    rw [hw_eq r hr, tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ BoundedContinuousFunction.dist_coe_le_dist (f := Φ (φ k)) (g := v_b) ⟨r, hr⟩)
      hw_unif
  have hw_bd : ∀ r ∈ Icc r₀ (r₀ + l), a₀ ≤ w r ∧ w r ≤ a₀ + 1 := by
    intro r hr
    refine ⟨ge_of_tendsto (hw_pt r hr) (Eventually.of_forall fun k ↦ (hψ_props (φ k)).2.1 r |>.1),
      le_of_tendsto (hw_pt r hr) (Eventually.of_forall fun k ↦ (hψ_props (φ k)).2.1 r |>.2)⟩
  -- Pointwise convergence of `shiftedRHS ... (ψ (φ k)) s → shiftedRHS ... w s`.
  have hG_pt : ∀ s ∈ Icc r₀ (r₀ + l),
      Tendsto (fun k ↦ shiftedRHS C q τ θ r₀ I₀ g (ψ (φ k)) s) atTop
        (𝓝 (shiftedRHS C q τ θ r₀ I₀ g w s)) := by
    intro s hs
    simp only [shiftedRHS]
    have hJ_lim : Tendsto
        (fun k ↦ ∫ u in r₀..s, u ^ (τ - 1) * g (ψ (φ k) u)) atTop
        (𝓝 (∫ u in r₀..s, u ^ (τ - 1) * g (w u))) := by
      simp_rw [intervalIntegral.integral_of_le hs.1]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun u ↦ u ^ (τ - 1) * g (a₀ + 1)) ?_ ?_ ?_ ?_
      · intro k
        exact (intervalIntegrable_rpow_mul_g_on hg_cont hτ_pos hs.1
          (hψ_props (φ k)).1.continuousOn).1.aestronglyMeasurable
      · exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const (g (a₀ + 1))).1
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu_in : u ∈ Icc r₀ (r₀ + l) := ⟨hu.1.le, le_trans hu.2 hs.2⟩
        have hnn : 0 ≤ u ^ (τ - 1) * g (ψ (φ k) u) :=
          mul_nonneg (Real.rpow_nonneg (le_trans hr₀ hu_in.1) _) (hg_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hg_mono ((hψ_props (φ k)).2.1 u).2)
          (Real.rpow_nonneg (le_trans hr₀ hu_in.1) _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu_in : u ∈ Icc r₀ (r₀ + l) := ⟨hu.1.le, le_trans hu.2 hs.2⟩
        exact (hg_cont.continuousAt.tendsto.comp (hw_pt u hu_in)).const_mul _
    have hpow_lim : Tendsto
        (fun k ↦ (I₀ + ∫ u in r₀..s, u ^ (τ - 1) * g (ψ (φ k) u)) ^ (1 / θ)) atTop
        (𝓝 ((I₀ + ∫ u in r₀..s, u ^ (τ - 1) * g (w u)) ^ (1 / θ))) :=
      (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp (hJ_lim.const_add I₀)
    exact hpow_lim.const_mul (C * s ^ (-q))
  -- Pass to the limit in the Euler residual to get the integral equation for `w`.
  refine ⟨l, hl_pos, w, hw_cont, hw_bd, fun r hr ↦ ?_⟩
  have hint_lim : Tendsto
      (fun k ↦ a₀ + ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g (ψ (φ k)) s) atTop
      (𝓝 (a₀ + ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g w s)) := by
    refine Tendsto.const_add a₀ ?_
    simp_rw [intervalIntegral.integral_of_le hr.1]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun _ ↦ M) ?_ (integrableOn_const (by simp)) ?_ ?_
    · intro k
      have hG_c : ContinuousOn (shiftedRHS C q τ θ r₀ I₀ g (ψ (φ k))) (Icc r₀ (r₀ + l)) := by
        intro x hx
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        obtain ⟨δ, hδ, hδ_prop⟩ := shiftedRHS_unif_equicont hg_cont hg_mono hg_pos hq hθ hC hτ
          hr₀ hI₀ hzero hl_pos hη
        exact ⟨δ, hδ, fun y hy hdist ↦ hδ_prop (ψ (φ k)) (hψ_props (φ k)).1.continuousOn
          (fun s _ ↦ ((hψ_props (φ k)).2.1 s).2) y hy x hx (by rwa [← Real.dist_eq])⟩
      have hInt : IntervalIntegrable (shiftedRHS C q τ θ r₀ I₀ g (ψ (φ k))) volume r₀ r := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hr.1]
        exact hG_c.mono (Icc_subset_Icc_right hr.2)
      exact hInt.1.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_in : s ∈ Icc r₀ (r₀ + l) := ⟨hs.1.le, le_trans hs.2 hr.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (shiftedRHS_nonneg hg_pos hC hr₀ hI₀ hs_in.1)]
      exact shiftedRHS_le_bound hg_cont hg_mono hg_pos hq hθ hC hτ hr₀ hI₀ hzero hl_le
        (hψ_props (φ k)).1.continuousOn (fun u _ ↦ ((hψ_props (φ k)).2.1 u).2) s hs_in
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hG_pt s ⟨hs.1.le, le_trans hs.2 hr.2⟩
  have hres_lim : Tendsto
      (fun k ↦ ψ (φ k) r - (a₀ + ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g (ψ (φ k)) s))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := shiftedRHS_unif_equicont hg_cont hg_mono hg_pos hq hθ hC hτ
      hr₀ hI₀ hzero hl_pos (ε := ε / (2 * l)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (l / δ)
    refine ⟨N₀, fun k hk ↦ ?_⟩
    have hφk : N₀ ≤ φ k := le_trans hk (hφ_mono.id_le k)
    have hstep_lt : l / ((φ k + 1 : ℕ) : ℝ) < δ := by
      have hpos : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      rw [div_lt_iff₀ hpos, mul_comm]
      have h1 : l / δ < ((φ k + 1 : ℕ) : ℝ) := by
        have : (N₀ : ℝ) ≤ ((φ k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_trans hφk (Nat.le_succ _))
        linarith
      exact (div_lt_iff₀ hδ).mp h1
    have htn : r₀ + ((φ k + 1 : ℕ) : ℝ) * (l / ((φ k + 1 : ℕ) : ℝ)) = r₀ + l := by
      rw [mul_div_cancel₀ l (Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
    have hres := eulerStep_residual hg_cont hg_mono hg_pos hq hθ hC hτ hr₀ hI₀ hzero hl_pos hl_le
      (Nat.succ_pos (φ k)) rfl hMl (ε := ε / (2 * l)) (by positivity)
      (fun w' hw' hle' r₁ hr₁ r₂ hr₂ hd ↦
        (hδ_prop w' hw' hle' r₁ hr₁ r₂ hr₂ (lt_of_le_of_lt hd hstep_lt)).le)
      (φ k + 1) le_rfl r (by rw [htn]; exact hr)
    rw [Real.dist_eq, sub_zero]
    have heq : ψ (φ k) r - (a₀ + ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g (ψ (φ k)) s) =
        (ψ (φ k) r - a₀) - ∫ s in r₀..r, shiftedRHS C q τ θ r₀ I₀ g (ψ (φ k)) s := by ring
    rw [heq]
    have hrl : r - r₀ ≤ l := by linarith [hr.2]
    have hbound : ε / (2 * l) * (r - r₀) ≤ ε / 2 := by
      calc ε / (2 * l) * (r - r₀) ≤ ε / (2 * l) * l :=
            mul_le_mul_of_nonneg_left hrl (by positivity)
        _ = ε / 2 := by field_simp [hl_pos.ne']
    linarith
  have hdiff := (hw_pt r hr).sub hint_lim
  have hzero_eq := tendsto_nhds_unique hdiff hres_lim
  linarith

/-! ### 4. Theorem 1.1: Local Existence and Regularity -/

/-- Theorem 1.1 (`arXiv:2601.05550`, L113–123): for any initial value `a : ℝ`, there exists `R > 0`
and a solution `v` of the Cauchy problem (1.1) on `[0, R)` satisfying `IsCauchySolOn` and all three
regularity regimes (i) `θ (q + 1) < τ`, (ii) `τ = θ (q + 1)`, and (iii) `τ < θ (q + 1)`
(`W^{2, δ}(0, R)` via `TauCeti.Wkp`). -/
theorem theorem_1_1 {C q τ θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ) (a : ℝ) :
    ∃ R > 0, ∃ v : ℝ → ℝ,
      IsCauchySolOn C q τ θ a g v R ∧
      (θ * (q + 1) < τ →
        ContDiffOn ℝ 2 v (Ico 0 R) ∧ derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) 0 = 0) ∧
      (τ = θ * (q + 1) →
        ContDiffOn ℝ 2 v (Ico 0 R) ∧
        derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) 0 = C * (g a / τ) ^ (1 / θ)) ∧
      (τ < θ * (q + 1) →
        ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < θ / (θ * (q + 1) - τ) →
          MemW2pIoo R δ (le_of_lt hδ1) v) := by
  obtain ⟨l, hl_pos, v, hv_cont, _, hv_int⟩ :=
    euler_local_integral_solution (C := C) (q := q) (τ := τ) (θ := θ) (r₀ := 0) (I₀ := 0) (a₀ := a)
      hg_cont hg_mono hg_pos hq hθ hC hτ le_rfl le_rfl (fun _ ↦ rfl)
  simp only [zero_add, shiftedRHS_zero_eq] at hv_cont hv_int
  have hsol_l : IsCauchySolOn C q τ θ a g v l :=
    isCauchySolOn_of_integral_eq hg_cont hg_mono hg_pos hq hθ hC hτ hl_pos
      (hv_cont.mono Ico_subset_Icc_self) (fun r hr ↦ hv_int r (Ico_subset_Icc_self hr))
  refine ⟨l / 2, by positivity, v, isCauchySolOn_mono hsol_l (by positivity) (by linarith),
    fun hgt ↦ cauchy_reg_gt hg_cont hg_pos hq hθ hτ
      (isCauchySolOn_mono hsol_l (by positivity) (by linarith)) hgt,
    fun heq ↦ cauchy_reg_eq hg_cont hg_pos hq hθ hτ
      (isCauchySolOn_mono hsol_l (by positivity) (by linarith)) heq,
    fun hlt δ hδ1 hδ2 ↦ cauchy_reg_lt hg_cont hg_pos hq hθ hτ hsol_l
      ⟨by positivity, by linarith⟩ hlt hδ1 hδ2⟩

/-! ### 5. Maximal Extension Dichotomy via Zorn's Lemma -/

private def solDom (R : ℝ≥0∞) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r < R}

private lemma solDom_top : solDom ⊤ = Ici 0 := by
  ext r; simp [solDom]

private lemma solDom_ofReal {R : ℝ} (hR : 0 < R) : solDom (ENNReal.ofReal R) = Ico 0 R := by
  ext r
  simp only [solDom, Set.mem_ofPred_eq, mem_Ico, and_congr_right_iff]
  intro hr
  exact ENNReal.ofReal_lt_ofReal_iff hR

private structure PartialCauchySol (C q τ θ a : ℝ) (g : ℝ → ℝ) where
  R : ℝ≥0∞
  hR : 0 < R
  v : ℝ → ℝ
  hcont : ContinuousOn v (solDom R)
  hint : ∀ r ∈ solDom R, v r = a + ∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s
  hzero : ∀ r, r ∉ solDom R → v r = 0

private instance instPartialOrderPartialCauchySol {C q τ θ a : ℝ} {g : ℝ → ℝ} :
    PartialOrder (PartialCauchySol C q τ θ a g) where
  le s₁ s₂ := s₁.R ≤ s₂.R ∧ ∀ r ∈ solDom s₁.R, s₁.v r = s₂.v r
  le_refl s := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans s₁ s₂ s₃ h12 h23 := ⟨le_trans h12.1 h23.1, fun r hr ↦
    (h12.2 r hr).trans (h23.2 r ⟨hr.1, lt_of_lt_of_le hr.2 h12.1⟩)⟩
  le_antisymm s₁ s₂ h12 h21 := by
    have hR : s₁.R = s₂.R := le_antisymm h12.1 h21.1
    have hv : s₁.v = s₂.v := by
      funext r
      by_cases hr : r ∈ solDom s₁.R
      · exact h12.2 r hr
      · rw [s₁.hzero r hr, s₂.hzero r (hR ▸ hr)]
    cases s₁; cases s₂; simp only at hR hv; subst hR; subst hv; rfl

private lemma cauchyRHS_congr_Icc {C q τ θ r : ℝ} {g v₁ v₂ : ℝ → ℝ}
    (hr : 0 ≤ r) (heq : ∀ s ∈ Icc 0 r, v₁ s = v₂ s) :
    cauchyRHS C q τ θ g v₁ r = cauchyRHS C q τ θ g v₂ r := by
  simpa [shiftedRHS_zero_eq] using
    shiftedRHS_congr_le (C := C) (q := q) (τ := τ) (θ := θ) (I₀ := 0) (g := g) hr heq

/-- Maximal extension dichotomy for the Cauchy problem (1.1): for any `a : ℝ`, either there exists
an entire solution on `[0, +∞)`, or there exists a local solution on `[0, R)` with `R > 0` blowing
up to `+∞` as `r → R⁻`. -/
theorem exists_maximal_cauchy_solution {C q τ θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ) (a : ℝ) :
    (∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v) ∨
    (∃ R : ℝ, ∃ v : ℝ → ℝ, IsCauchySolOn C q τ θ a g v R ∧ Tendsto v (𝓝[<] R) atTop) := by
  classical
  have hτ_pos : 0 < τ := by nlinarith
  -- Step 1: `PartialCauchySol` is nonempty by local existence at `0`.
  have hne : Nonempty (PartialCauchySol C q τ θ a g) := by
    obtain ⟨l, hl_pos, v, hv_cont, _, hv_int⟩ :=
      euler_local_integral_solution (C := C) (q := q) (τ := τ) (θ := θ) (r₀ := 0) (I₀ := 0)
        (a₀ := a) hg_cont hg_mono hg_pos hq hθ hC hτ le_rfl le_rfl (fun _ ↦ rfl)
    simp only [zero_add, shiftedRHS_zero_eq] at hv_cont hv_int
    let v' : ℝ → ℝ := fun r ↦ if r ∈ Ico 0 l then v r else 0
    have hv'_eq : ∀ r ∈ Ico 0 l, v' r = v r := fun r hr ↦ by simp only [v', hr, ↓reduceIte]
    refine ⟨⟨ENNReal.ofReal l, ENNReal.ofReal_pos.mpr hl_pos, v', ?_, ?_, ?_⟩⟩
    · rw [solDom_ofReal hl_pos]
      exact (hv_cont.mono Ico_subset_Icc_self).congr hv'_eq
    · rw [solDom_ofReal hl_pos]
      intro r hr
      rw [hv'_eq r hr, hv_int r (Ico_subset_Icc_self hr)]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      exact (cauchyRHS_congr_Icc hs.1 fun u hu ↦
        hv'_eq u ⟨hu.1, lt_of_le_of_lt (le_trans hu.2 hs.2) hr.2⟩).symm
    · rw [solDom_ofReal hl_pos]
      intro r hr; simp only [v', hr, ↓reduceIte]
  -- Step 2: Every nonempty chain in `PartialCauchySol` has an upper bound.
  have hchain : ∀ c : Set (PartialCauchySol C q τ θ a g),
      IsChain (· ≤ ·) c → c.Nonempty → BddAbove c := by
    intro c hc ⟨s₀, hs₀⟩
    let R_sup : ℝ≥0∞ := ⨆ s ∈ c, s.R
    have hR_ge : ∀ s ∈ c, s.R ≤ R_sup :=
      fun s hs ↦ le_biSup (fun t : PartialCauchySol C q τ θ a g ↦ t.R) hs
    have hR_pos : 0 < R_sup := lt_of_lt_of_le s₀.hR (hR_ge s₀ hs₀)
    let v_sup : ℝ → ℝ := fun r ↦
      if h : ∃ s ∈ c, r ∈ solDom s.R then h.choose.v r else 0
    have hv_sup_eq : ∀ s ∈ c, ∀ r ∈ solDom s.R, v_sup r = s.v r := by
      intro s hs r hr
      have hex : ∃ t ∈ c, r ∈ solDom t.R := ⟨s, hs, hr⟩
      simp only [v_sup, hex, ↓reduceDIte]
      have ht_mem : hex.choose ∈ c := hex.choose_spec.1
      have hr_t : r ∈ solDom hex.choose.R := hex.choose_spec.2
      rcases hc.total ht_mem hs with hle | hle
      · exact hle.2 r hr_t
      · exact (hle.2 r hr).symm
    have hmem_dom : ∀ r ∈ solDom R_sup, ∃ s ∈ c, r ∈ solDom s.R := by
      intro r hr
      have hlt : ENNReal.ofReal r < ⨆ s ∈ c, s.R := hr.2
      rw [lt_iSup_iff] at hlt
      obtain ⟨s, hlt'⟩ := hlt
      rw [lt_iSup_iff] at hlt'
      obtain ⟨hs, hlt''⟩ := hlt'
      exact ⟨s, hs, hr.1, hlt''⟩
    have hv_sup_cont : ContinuousOn v_sup (solDom R_sup) := by
      intro r hr
      obtain ⟨s, hs, hrs⟩ := hmem_dom r hr
      have hnhds : solDom s.R ∈ 𝓝[solDom R_sup] r := by
        rcases eq_or_ne s.R ⊤ with htop | hntop
        · have hRtop : R_sup = ⊤ := top_unique (htop ▸ hR_ge s hs)
          rw [hRtop, htop]
          exact self_mem_nhdsWithin
        · have hRs_pos : 0 < s.R.toReal := ENNReal.toReal_pos s.hR.ne' hntop
          have hdom_s : solDom s.R = Ico 0 s.R.toReal := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hntop]
            exact solDom_ofReal hRs_pos
          rw [mem_nhdsWithin]
          refine ⟨Iio s.R.toReal, isOpen_Iio, ?_, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
          · rw [hdom_s] at hrs; exact hrs.2
          · rw [hdom_s]; exact ⟨hx2.1, hx1⟩
      have hcont_s : ContinuousWithinAt s.v (solDom s.R) r := s.hcont r hrs
      have hcont_s' : ContinuousWithinAt v_sup (solDom s.R) r :=
        hcont_s.congr (fun x hx ↦ hv_sup_eq s hs x hx) (hv_sup_eq s hs r hrs)
      exact hcont_s'.mono_of_mem_nhdsWithin hnhds
    have hv_sup_int : ∀ r ∈ solDom R_sup,
        v_sup r = a + ∫ t in (0 : ℝ)..r, cauchyRHS C q τ θ g v_sup t := by
      intro r hr
      obtain ⟨s, hs, hrs⟩ := hmem_dom r hr
      rw [hv_sup_eq s hs r hrs, s.hint r hrs]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hr.1] at ht
      exact (cauchyRHS_congr_Icc ht.1 fun u hu ↦
        hv_sup_eq s hs u ⟨hu.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_trans hu.2 ht.2))
          hrs.2⟩).symm
    have hv_sup_zero : ∀ r, r ∉ solDom R_sup → v_sup r = 0 := by
      intro r hr
      have hnex : ¬ ∃ s ∈ c, r ∈ solDom s.R := by
        rintro ⟨s, hs, hrs⟩
        exact hr ⟨hrs.1, lt_of_lt_of_le hrs.2 (hR_ge s hs)⟩
      simp only [v_sup, hnex, ↓reduceDIte]
    refine ⟨⟨R_sup, hR_pos, v_sup, hv_sup_cont, hv_sup_int, hv_sup_zero⟩,
      fun s hs ↦ ⟨hR_ge s hs, fun r hr ↦ (hv_sup_eq s hs r hr).symm⟩⟩
  -- Step 3: Extract a maximal partial solution `s` via Zorn's lemma.
  obtain ⟨s, hs_max⟩ := zorn_le_nonempty hchain
  rcases eq_or_ne s.R ⊤ with htop | hntop
  · -- Case 1: `s.R = ⊤`, giving an entire solution on `[0, +∞)`.
    left
    refine ⟨s.v, isEntireCauchySol_of_forall_isCauchySolOn fun R hR ↦ ?_⟩
    have hdom : solDom s.R = Ici 0 := htop ▸ solDom_top
    exact isCauchySolOn_of_integral_eq hg_cont hg_mono hg_pos hq hθ hC hτ hR
      (s.hcont.mono (hdom ▸ Ico_subset_Ici_self))
      (fun r hr ↦ s.hint r (hdom ▸ Ico_subset_Ici_self hr))
  · -- Case 2: `s.R ≠ ⊤`, so `R = s.R.toReal > 0` and `s.v` blows up as `r → R⁻`.
    right
    set R : ℝ := s.R.toReal
    have hR_pos : 0 < R := ENNReal.toReal_pos s.hR.ne' hntop
    have hR_eq : s.R = ENNReal.ofReal R := (ENNReal.ofReal_toReal hntop).symm
    have hdom : solDom s.R = Ico 0 R := hR_eq ▸ solDom_ofReal hR_pos
    have hsol : IsCauchySolOn C q τ θ a g s.v R :=
      isCauchySolOn_of_integral_eq hg_cont hg_mono hg_pos hq hθ hC hτ hR_pos
        (hdom ▸ s.hcont) (fun r hr ↦ s.hint r (hdom ▸ hr))
    refine ⟨R, s.v, hsol, ?_⟩
    -- `s.v` is monotone on `[0, R)`.
    have hv_mono : MonotoneOn s.v (Ico 0 R) := by
      have hsol' := hsol
      rw [isCauchySolOn_def] at hsol'
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 R) hsol'.2.1.continuousOn ?_ ?_
      · intro r hr
        have hioo : r ∈ Ioo 0 R := by simpa [interior_Ico] using hr
        exact ((hsol'.2.1.differentiableOn one_ne_zero r
            (Ioo_subset_Ico_self hioo)).differentiableAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hioo) Ioo_subset_Ico_self)
          ).differentiableWithinAt
      · intro r hr
        exact (hsol'.2.2.2.2.2 r (by simpa [interior_Ico] using hr)).2.1.le
    by_contra hnot
    -- If `s.v` does not tend to `atTop` as `r → R⁻`, then `s.v` is bounded above on `[0, R)`.
    have hbdd : BddAbove (s.v '' Ico 0 R) := by
      by_contra hnotbdd
      apply hnot
      rw [tendsto_atTop]
      intro b
      have hex : ∃ y ∈ s.v '' Ico 0 R, b < y := by
        by_contra hall
        push Not at hall
        exact hnotbdd ⟨b, hall⟩
      obtain ⟨_, ⟨r₁, hr₁, rfl⟩, hbr₁⟩ := hex
      filter_upwards [Ioo_mem_nhdsLT hr₁.2] with r hr
      exact le_trans hbr₁.le (hv_mono hr₁ ⟨le_trans hr₁.1 hr.1.le, hr.2⟩ hr.1.le)
    -- Hence `s.v r → L := sSup (s.v '' Ico 0 R)` as `r → R⁻`.
    set L : ℝ := sSup (s.v '' Ico 0 R)
    have hlim_L : Tendsto s.v (𝓝[<] R) (𝓝 L) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hne_im : (s.v '' Ico 0 R).Nonempty := ⟨s.v 0, 0, ⟨le_rfl, hR_pos⟩, rfl⟩
      obtain ⟨_, ⟨r₁, hr₁, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne_im (sub_lt_self L hε)
      refine ⟨R - r₁, sub_pos.mpr hr₁.2, fun r hr hdist ↦ ?_⟩
      have hr_ge : r₁ < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr), neg_sub] at hdist
        linarith
      have hr_in : r ∈ Ico 0 R := ⟨le_trans hr₁.1 hr_ge.le, hr⟩
      have hle_L : s.v r ≤ L := le_csSup hbdd ⟨r, hr_in, rfl⟩
      have hge_r1 : s.v r₁ ≤ s.v r := hv_mono hr₁ hr_in hr_ge.le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    -- Extend `s.v` continuously to `[0, R]` with value `L` at `R`.
    let v_cl : ℝ → ℝ := fun r ↦ if r < R then s.v r else L
    have hv_cl_cont : ContinuousOn v_cl (Icc 0 R) := by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
      · rw [ContinuousWithinAt]
        simp only [v_cl, lt_irrefl, ↓reduceIte]
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim_L ⊢
        intro ε hε
        obtain ⟨δ, hδ, hδ_prop⟩ := hlim_L ε hε
        refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · simpa [lt_irrefl] using hε
        · simpa only [hx_lt, ↓reduceIte] using hδ_prop hx_lt hxd
      · have hcont_s : ContinuousWithinAt s.v (Ico 0 R) r := (hdom ▸ s.hcont) r ⟨hr.1, hr_lt⟩
        have hnhds : Ico 0 R ∈ 𝓝[Icc 0 R] r := by
          rw [mem_nhdsWithin]
          exact ⟨Iio R, isOpen_Iio, hr_lt, fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1⟩⟩
        exact (hcont_s.congr (fun x hx ↦ by simp only [v_cl, hx.2, ↓reduceIte])
          (by simp only [v_cl, hr_lt, ↓reduceIte])).mono_of_mem_nhdsWithin hnhds
    -- Check that `v_cl R = L = a + ∫ t in 0..R, cauchyRHS C q τ θ g v_cl t`.
    have hL_int : L = a + ∫ t in (0 : ℝ)..R, cauchyRHS C q τ θ g v_cl t := by
      have hG_cont_cl : ContinuousOn (cauchyRHS C q τ θ g v_cl) (Icc 0 R) := by
        intro r hr
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨M_cl, hM_cl⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cl_cont
        obtain ⟨δ, hδ, hδ_prop⟩ := shiftedRHS_unif_equicont (C := C) (q := q) (τ := τ) (θ := θ)
          (r₀ := 0) (I₀ := 0) (a₀ := max M_cl 0) (l := R) hg_cont hg_mono hg_pos hq hθ hC hτ
          le_rfl le_rfl (fun _ ↦ rfl) hR_pos hε
        refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
        have hle_a1 : ∀ u ∈ Icc 0 (0 + R), v_cl u ≤ max M_cl 0 + 1 := by
          intro u hu
          have := hM_cl u (by simpa using hu)
          rw [Real.norm_eq_abs] at this
          linarith [le_abs_self (v_cl u), le_max_left M_cl 0]
        simpa [shiftedRHS_zero_eq, zero_add, Real.dist_eq] using
          hδ_prop v_cl (by simpa using hv_cl_cont) hle_a1 x (by simpa using hx)
            r (by simpa using hr) (by rwa [← Real.dist_eq])
      have hint_cont : ContinuousOn (fun r ↦ a + ∫ t in (0 : ℝ)..r, cauchyRHS C q τ θ g v_cl t)
          (Icc 0 R) := by
        refine continuousOn_const.add ?_
        have hInt : IntervalIntegrable (cauchyRHS C q τ θ g v_cl) volume 0 R :=
          (hG_cont_cl.mono (by rw [uIcc_of_le hR_pos.le])).intervalIntegrable
        have hprim := intervalIntegral.continuousOn_primitive_interval' hInt
          (by rw [uIcc_of_le hR_pos.le]; exact ⟨le_rfl, hR_pos.le⟩)
        rwa [uIcc_of_le hR_pos.le] at hprim
      have hlim_rhs : Tendsto (fun r ↦ a + ∫ t in (0 : ℝ)..r, cauchyRHS C q τ θ g v_cl t)
          (𝓝[<] R) (𝓝 (a + ∫ t in (0 : ℝ)..R, cauchyRHS C q τ θ g v_cl t)) := by
        have h1 : Tendsto (fun r ↦ a + ∫ t in (0 : ℝ)..r, cauchyRHS C q τ θ g v_cl t)
            (𝓝[Icc 0 R] R) (𝓝 (a + ∫ t in (0 : ℝ)..R, cauchyRHS C q τ θ g v_cl t)) :=
          hint_cont R ⟨hR_pos.le, le_rfl⟩
        rw [← nhdsWithin_Ioo_eq_nhdsLT hR_pos]
        exact h1.mono_left (nhdsWithin_mono R Ioo_subset_Icc_self)
      have hlim_eq : Tendsto s.v (𝓝[<] R)
          (𝓝 (a + ∫ t in (0 : ℝ)..R, cauchyRHS C q τ θ g v_cl t)) := by
        refine hlim_rhs.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hR_pos] with r hr
        have hr_ico : r ∈ Ico 0 R := ⟨hr.1.le, hr.2⟩
        rw [s.hint r (hdom ▸ hr_ico)]
        congr 1
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hr.1.le] at ht
        exact cauchyRHS_congr_Icc ht.1 fun u hu ↦ by
          have hlt_R : u < R := lt_of_le_of_lt (le_trans hu.2 ht.2) hr.2
          simp only [v_cl, hlt_R, ↓reduceIte]
      exact tendsto_nhds_unique hlim_L hlim_eq
    -- Step 4: Run shifted Euler at `r₀ = R`, `I₀ = ∫ s in 0..R, s^{τ-1} g(v_cl s)`, `a₀ = L`.
    set I₀ : ℝ := ∫ t in (0 : ℝ)..R, t ^ (τ - 1) * g (v_cl t)
    have hI₀_nn : 0 ≤ I₀ :=
      (integral_rpow_mul_g_on_bounds hg_cont hg_pos hτ_pos le_rfl hR_pos.le hv_cl_cont
        (M := g L) (fun t ht ↦ by
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
          · simp [v_cl]
          · simp only [v_cl, ht_lt, ↓reduceIte]
            exact hg_mono (le_csSup hbdd ⟨t, ⟨ht.1, ht_lt⟩, rfl⟩))).1
    obtain ⟨l, hl_pos, w, hw_cont, _, hw_int⟩ :=
      euler_local_integral_solution (C := C) (q := q) (τ := τ) (θ := θ) (r₀ := R) (I₀ := I₀)
        (a₀ := L) hg_cont hg_mono hg_pos hq hθ hC hτ hR_pos.le hI₀_nn
        (fun hR0 ↦ absurd hR0 hR_pos.ne')
    have hwR : w R = L := by simpa using hw_int R ⟨le_rfl, by linarith⟩
    -- Paste `s.v` on `[0, R)` and `w` on `[R, R + l)`.
    let v_big : ℝ → ℝ :=
      fun r ↦ if r ∈ Ico 0 R then s.v r else if r ∈ Ico R (R + l) then w r else 0
    have hv_big_lt : ∀ r ∈ Ico 0 R, v_big r = s.v r := fun r hr ↦ by
      simp only [v_big, hr, ↓reduceIte]
    have hv_big_ge : ∀ r ∈ Ico R (R + l), v_big r = w r := fun r hr ↦ by
      have hnot_lt : r ∉ Ico 0 R := fun h ↦ not_lt.mpr hr.1 h.2
      simp only [v_big, hnot_lt, hr, ↓reduceIte]
    have hv_big_cl : ∀ r ∈ Icc 0 R, v_big r = v_cl r := by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
      · rw [hv_big_ge R ⟨le_rfl, by linarith⟩, hwR]; simp [v_cl]
      · rw [hv_big_lt r ⟨hr.1, hr_lt⟩]; simp only [v_cl, hr_lt, ↓reduceIte]
    have hv_big_cont : ContinuousOn v_big (Ico 0 (R + l)) := by
      intro r hr
      rcases lt_trichotomy r R with hr_lt | rfl | hr_gt
      · have hnhds : Ico 0 R ∈ 𝓝[Ico 0 (R + l)] r := by
          rw [mem_nhdsWithin]
          exact ⟨Iio R, isOpen_Iio, hr_lt, fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1⟩⟩
        exact (((hdom ▸ s.hcont) r ⟨hr.1, hr_lt⟩).congr hv_big_lt (hv_big_lt r ⟨hr.1, hr_lt⟩)
          ).mono_of_mem_nhdsWithin hnhds
      · have hleft : ContinuousWithinAt v_big (Icc 0 R) R :=
          (hv_cl_cont R ⟨hR_pos.le, le_rfl⟩).congr hv_big_cl (hv_big_cl R ⟨hR_pos.le, le_rfl⟩)
        have hright : ContinuousWithinAt v_big (Ico R (R + l)) R :=
          ((hw_cont.mono Ico_subset_Icc_self) R ⟨le_rfl, by linarith⟩).congr
            hv_big_ge (hv_big_ge R ⟨le_rfl, by linarith⟩)
        have hunion : Ico 0 (R + l) = Icc 0 R ∪ Ico R (R + l) := by
          ext x; simp only [mem_Ico, mem_union, mem_Icc]
          constructor
          · intro ⟨h1, h2⟩; rcases le_or_gt x R with hx | hx
            · exact Or.inl ⟨h1, hx⟩
            · exact Or.inr ⟨hx.le, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, lt_of_le_of_lt h2 (by linarith)⟩
            · exact ⟨le_trans hR_pos.le h1, h2⟩
        rw [hunion]
        exact hleft.union hright
      · have hnhds : Ico R (R + l) ∈ 𝓝[Ico 0 (R + l)] r := by
          rw [mem_nhdsWithin]
          exact ⟨Ioi R, isOpen_Ioi, hr_gt, fun x ⟨hx1, hx2⟩ ↦ ⟨le_of_lt hx1, hx2.2⟩⟩
        exact (((hw_cont.mono Ico_subset_Icc_self) r ⟨hr_gt.le, hr.2⟩).congr
          hv_big_ge (hv_big_ge r ⟨hr_gt.le, hr.2⟩)).mono_of_mem_nhdsWithin hnhds
    have hv_big_int : ∀ r ∈ Ico 0 (R + l),
        v_big r = a + ∫ t in (0 : ℝ)..r, cauchyRHS C q τ θ g v_big t := by
      intro r hr
      rcases lt_or_ge r R with hr_lt | hr_ge
      · rw [hv_big_lt r ⟨hr.1, hr_lt⟩, s.hint r (hdom ▸ ⟨hr.1, hr_lt⟩)]
        congr 1
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hr.1] at ht
        exact (cauchyRHS_congr_Icc ht.1 fun u hu ↦
          hv_big_lt u ⟨hu.1, lt_of_le_of_lt (le_trans hu.2 ht.2) hr_lt⟩).symm
      · have hI₀_big : ∫ u in (0 : ℝ)..R, u ^ (τ - 1) * g (v_big u) = I₀ := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le hR_pos.le] at hu
          rw [hv_big_cl u hu]
        have hG_rhs_eq : ∀ t ∈ Icc R r,
            cauchyRHS C q τ θ g v_big t = shiftedRHS C q τ θ R I₀ g w t := by
          intro t ht
          simp only [cauchyRHS_def, shiftedRHS]
          congr 2
          have hint1 := intervalIntegrable_rpow_mul_g_on hg_cont hτ_pos hR_pos.le
            (hv_big_cont.mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩)
          have hint2 := intervalIntegrable_rpow_mul_g_on hg_cont hτ_pos ht.1
            (hv_big_cont.mono fun u hu ↦ ⟨le_trans hR_pos.le hu.1,
              lt_of_le_of_lt (le_trans hu.2 ht.2) hr.2⟩)
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI₀_big]
          congr 1
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le ht.1] at hu
          rw [hv_big_ge u ⟨hu.1, lt_of_le_of_lt (le_trans hu.2 ht.2) hr.2⟩]
        have hG_big_cont : ContinuousOn (cauchyRHS C q τ θ g v_big) (Icc 0 r) := by
          have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hr_ge
          have hv_icc : ContinuousOn v_big (Icc 0 r) :=
            hv_big_cont.mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hr.2⟩
          obtain ⟨M_b, hM_b⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_icc
          intro t ht
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, hδ_prop⟩ := shiftedRHS_unif_equicont (C := C) (q := q) (τ := τ) (θ := θ)
            (r₀ := 0) (I₀ := 0) (a₀ := max M_b 0) (l := r) hg_cont hg_mono hg_pos hq hθ hC hτ
            le_rfl le_rfl (fun _ ↦ rfl) hr_pos hε
          refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
          have hle_a1 : ∀ u ∈ Icc 0 (0 + r), v_big u ≤ max M_b 0 + 1 := by
            intro u hu
            have := hM_b u (by simpa using hu)
            rw [Real.norm_eq_abs] at this
            linarith [le_abs_self (v_big u), le_max_left M_b 0]
          simpa [shiftedRHS_zero_eq, zero_add, Real.dist_eq] using
            hδ_prop v_big (by simpa using hv_icc) hle_a1 x (by simpa using hx)
              t (by simpa using ht) (by rwa [← Real.dist_eq])
        have hint_0R : IntervalIntegrable (cauchyRHS C q τ θ g v_big) volume 0 R := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hR_pos.le]
          exact hG_big_cont.mono (Icc_subset_Icc_right hr_ge)
        have hint_Rr : IntervalIntegrable (cauchyRHS C q τ θ g v_big) volume R r := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hr_ge]
          exact hG_big_cont.mono (Icc_subset_Icc_left hR_pos.le)
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_0R hint_Rr).symm
        have hfirst : ∫ t in (0 : ℝ)..R, cauchyRHS C q τ θ g v_big t =
            ∫ t in (0 : ℝ)..R, cauchyRHS C q τ θ g v_cl t := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hR_pos.le] at ht
          exact cauchyRHS_congr_Icc ht.1 fun u hu ↦ hv_big_cl u ⟨hu.1, le_trans hu.2 ht.2⟩
        have hsecond : ∫ t in R..r, cauchyRHS C q τ θ g v_big t =
            ∫ t in R..r, shiftedRHS C q τ θ R I₀ g w t := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hr_ge] at ht
          exact hG_rhs_eq t ht
        rw [hv_big_ge r ⟨hr_ge, hr.2⟩, hw_int r ⟨hr_ge, hr.2.le⟩, hsplit, hfirst, hsecond, hL_int]
        ring
    -- Assemble `s_big : PartialCauchySol` strictly extending `s`, contradicting `hs_max`!
    have hRl_pos : 0 < R + l := by linarith
    have hdom_big : solDom (ENNReal.ofReal (R + l)) = Ico 0 (R + l) := solDom_ofReal hRl_pos
    let s_big : PartialCauchySol C q τ θ a g :=
      ⟨ENNReal.ofReal (R + l), ENNReal.ofReal_pos.mpr hRl_pos, v_big,
        hdom_big.symm ▸ hv_big_cont,
        fun r hr ↦ hv_big_int r (hdom_big ▸ hr),
        fun r hr ↦ by
          rw [hdom_big] at hr
          have h1 : r ∉ Ico 0 R := fun h ↦ hr ⟨h.1, lt_trans h.2 (by linarith)⟩
          have h2 : r ∉ Ico R (R + l) := fun h ↦ hr ⟨le_trans hR_pos.le h.1, h.2⟩
          simp only [v_big, h1, h2, ↓reduceIte]⟩
    have hs_le : s ≤ s_big := by
      refine ⟨?_, fun r hr ↦ ?_⟩
      · rw [hR_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [hdom] at hr; exact (hv_big_lt r hr).symm
    have hs_ge := hs_max hs_le
    have hlt : s.R < s_big.R := by
      rw [hR_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hRl_pos).mpr (by linarith)
    exact not_lt_of_ge hs_ge.1 hlt

end Papers.arxiv_2601_05550
