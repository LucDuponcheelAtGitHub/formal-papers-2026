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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_05550.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Regularity, Derivative Identities, and Asymptotics for the Cauchy Problem (`arXiv:2601.05550`)

Proves the regularity bootstrap from integral solutions of (1.1) to `IsCauchySolOn`, the explicit
second-derivative formula (422), the differential identity (3.1), the first- and second-derivative
asymptotics (2.25) and (448), the three regularity regimes (i), (ii), (iii) of Theorem 1.1
(including `W^{2, δ}(0, R')` membership via `TauCeti.Wkp`), and Lemma 2.1
(`JTX-Cauchy-2026.01.04.tex:476`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2601_05550

/-! ### 1. Weighted Integral Bounds and Asymptotics -/

private lemma intervalIntegrable_rpow_mul_g {τ r : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hτ : 0 < τ) (hr : 0 ≤ r)
    (hv : ContinuousOn v (Icc 0 r)) :
    IntervalIntegrable (fun s ↦ s ^ (τ - 1) * g (v s)) volume 0 r := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (τ - 1)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : ContinuousOn (fun s ↦ g (v s)) (uIcc 0 r) := by
    rw [uIcc_of_le hr]
    exact hg_cont.comp_continuousOn hv
  exact h1.mul_continuousOn h2

private lemma integral_rpow_sub_one_zero {τ r : ℝ} (hτ : 0 < τ) :
    ∫ s in (0 : ℝ)..r, s ^ (τ - 1) = r ^ τ / τ := by
  rw [integral_rpow (Or.inl (by linarith : -1 < τ - 1))]
  have hne : τ ≠ 0 := ne_of_gt hτ
  simp [Real.zero_rpow hne, sub_add_cancel]

private lemma integral_rpow_mul_g_ge {τ r m : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hτ : 0 < τ) (hr : 0 ≤ r)
    (hv : ContinuousOn v (Icc 0 r)) (hm : ∀ s ∈ Icc 0 r, m ≤ g (v s)) :
    m * (r ^ τ / τ) ≤ ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) := by
  have hint := intervalIntegrable_rpow_mul_g hg_cont hτ hr hv
  have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (τ - 1)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hlow : ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * m ≤
      ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) := by
    refine intervalIntegral.integral_mono_on hr (hrpow.mul_const m) hint fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (hm s hs) (Real.rpow_nonneg hs.1 _)
  rw [intervalIntegral.integral_mul_const, integral_rpow_sub_one_zero hτ, mul_comm] at hlow
  exact hlow

private lemma integral_rpow_mul_g_le {τ r M : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hτ : 0 < τ) (hr : 0 ≤ r)
    (hv : ContinuousOn v (Icc 0 r)) (hM : ∀ s ∈ Icc 0 r, g (v s) ≤ M) :
    (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ≤ M * (r ^ τ / τ) := by
  have hint := intervalIntegrable_rpow_mul_g hg_cont hτ hr hv
  have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (τ - 1)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hupp : ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) ≤
      ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * M := by
    refine intervalIntegral.integral_mono_on hr hint (hrpow.mul_const M) fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (hM s hs) (Real.rpow_nonneg hs.1 _)
  rw [intervalIntegral.integral_mul_const, integral_rpow_sub_one_zero hτ, mul_comm] at hupp
  exact hupp

private lemma integral_rpow_mul_g_pos {τ r : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (hτ : 0 < τ) (hr : 0 < r)
    (hv : ContinuousOn v (Icc 0 r)) :
    0 < ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) := by
  have hgv : ContinuousOn (fun s ↦ g (v s)) (Icc 0 r) := hg_cont.comp_continuousOn hv
  obtain ⟨s₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr.le) hgv
  have hbd := integral_rpow_mul_g_ge hg_cont hτ hr.le hv (fun s hs ↦ hmin hs)
  have hpos : 0 < g (v s₀) * (r ^ τ / τ) := by
    have := hg_pos (v s₀)
    positivity
  linarith

private lemma cauchyRHS_zero {C q τ θ : ℝ} {g v : ℝ → ℝ} (hθ : 0 < θ) :
    cauchyRHS C q τ θ g v 0 = 0 := by
  rw [cauchyRHS_def, intervalIntegral.integral_same,
    Real.zero_rpow (one_div_ne_zero hθ.ne'), mul_zero]

private lemma tendsto_integral_div_rpow {τ R a : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hτ : 0 < τ) (hR : 0 < R)
    (hv : ContinuousOn v (Ico 0 R)) (hv0 : v 0 = a) :
    Tendsto (fun r ↦ (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ τ)
      (𝓝[>] 0) (𝓝 (g a / τ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hgv_cont : ContinuousWithinAt (fun s ↦ g (v s)) (Ico 0 R) 0 :=
    hg_cont.continuousAt.comp_continuousWithinAt (hv 0 ⟨le_rfl, hR⟩)
  rw [Metric.continuousWithinAt_iff] at hgv_cont
  obtain ⟨δ, hδ, hδ_prop⟩ := hgv_cont (ε * τ / 2) (by positivity)
  have hmin : 0 < min δ R := lt_min hδ hR
  filter_upwards [Ioo_mem_nhdsGT hmin] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_lt_δ : r < δ := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hr_lt_R : r < R := lt_of_lt_of_le hr.2 (min_le_right _ _)
  have hsub : Icc 0 r ⊆ Ico 0 R := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr_lt_R⟩
  have hsmall : ∀ s ∈ Icc 0 r, |g (v s) - g a| < ε * τ / 2 := by
    intro s hs
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hr_lt_δ
    simpa [hv0, Real.dist_eq] using hδ_prop (hsub hs) hdist
  have hlow := integral_rpow_mul_g_ge hg_cont hτ hr_pos.le (hv.mono hsub)
    (m := g a - ε * τ / 2) (fun s hs ↦ by linarith [(abs_lt.mp (hsmall s hs)).1])
  have hupp := integral_rpow_mul_g_le hg_cont hτ hr_pos.le (hv.mono hsub)
    (M := g a + ε * τ / 2) (fun s hs ↦ by linarith [(abs_lt.mp (hsmall s hs)).2])
  have hrτ_pos : 0 < r ^ τ := Real.rpow_pos_of_pos hr_pos τ
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : (g a - ε * τ / 2) * (r ^ τ / τ) / r ^ τ ≤
        (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ τ :=
      div_le_div_of_nonneg_right hlow hrτ_pos.le
    have h2 : (g a - ε * τ / 2) * (r ^ τ / τ) / r ^ τ = g a / τ - ε / 2 := by
      field_simp [hrτ_pos.ne', hτ.ne']
    linarith
  · have h1 : (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ τ ≤
        (g a + ε * τ / 2) * (r ^ τ / τ) / r ^ τ :=
      div_le_div_of_nonneg_right hupp hrτ_pos.le
    have h2 : (g a + ε * τ / 2) * (r ^ τ / τ) / r ^ τ = g a / τ + ε / 2 := by
      field_simp [hrτ_pos.ne', hτ.ne']
    linarith

/-! ### 2. Derivative of `cauchyRHS` and Second-Derivative Formula -/

private lemma hasDerivAt_integral_rpow_mul_g {τ R r : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hτ : 0 < τ) (hv : ContinuousOn v (Ico 0 R)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s))
      (r ^ (τ - 1) * g (v r)) r := by
  have hcont_ioo : ContinuousOn (fun s ↦ s ^ (τ - 1) * g (v s)) (Ioo 0 R) := by
    refine ContinuousOn.mul ?_ (hg_cont.comp_continuousOn (hv.mono Ioo_subset_Ico_self))
    intro s hs
    exact (Real.continuousAt_rpow_const s (τ - 1) (Or.inl hs.1.ne')).continuousWithinAt
  have hcont_at : ContinuousAt (fun s ↦ s ^ (τ - 1) * g (v s)) r :=
    hcont_ioo.continuousAt (isOpen_Ioo.mem_nhds hr)
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ s ^ (τ - 1) * g (v s)) (𝓝 r) volume :=
    hcont_ioo.stronglyMeasurableAtFilter isOpen_Ioo r hr
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_rpow_mul_g hg_cont hτ hr.1.le
      (hv.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩))
    hmeas hcont_at

private lemma hasDerivAt_cauchyRHS {C q τ θ R r : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hv : ContinuousOn v (Ico 0 R)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (cauchyRHS C q τ θ g v)
      (C * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ^ (1 / θ - 1) *
        (g (v r) / (θ * r ^ (q + 1 - τ)) -
          q * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ (q + 1))) r := by
  have hτ_pos : 0 < τ := by nlinarith
  have hr_pos : 0 < r := hr.1
  have hsub : Icc 0 r ⊆ Ico 0 R := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩
  have hJ_pos : 0 < ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) :=
    integral_rpow_mul_g_pos hg_cont hg_pos hτ_pos hr_pos (hv.mono hsub)
  have hJ_deriv := hasDerivAt_integral_rpow_mul_g hg_cont hτ_pos hv hr
  have hJpow_deriv := hJ_deriv.rpow_const (p := 1 / θ) (Or.inl hJ_pos.ne')
  have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (-q)) ((-q) * r ^ (-q - 1)) r := by
    simpa [one_mul] using (hasDerivAt_id r).rpow_const (p := -q) (Or.inl hr_pos.ne')
  have hprod := (hrpow_deriv.const_mul C).mul hJpow_deriv
  have heq : cauchyRHS C q τ θ g v =
      fun t ↦ C * t ^ (-q) * (∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s)) ^ (1 / θ) := by
    funext t; exact cauchyRHS_def C q τ θ g v t
  rw [heq]
  convert hprod using 1
  set J := ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)
  have hJ_split : J ^ (1 / θ) = J ^ (1 / θ - 1) * J := by
    conv_lhs => rw [show (1 / θ : ℝ) = (1 / θ - 1) + 1 by ring]
    rw [Real.rpow_add hJ_pos, Real.rpow_one]
  have hr1 : r ^ (-q) * r ^ (τ - 1) = (r ^ (q + 1 - τ))⁻¹ := by
    rw [← Real.rpow_add hr_pos, ← Real.rpow_neg hr_pos.le]
    congr 1; ring
  have hr2 : r ^ (-q - 1) = (r ^ (q + 1))⁻¹ := by
    rw [← Real.rpow_neg hr_pos.le]
    congr 1; ring
  have hterm1 : C * r ^ (-q) * (r ^ (τ - 1) * g (v r) * (1 / θ) * J ^ (1 / θ - 1)) =
      C * J ^ (1 / θ - 1) * (g (v r) / (θ * r ^ (q + 1 - τ))) := by
    calc C * r ^ (-q) * (r ^ (τ - 1) * g (v r) * (1 / θ) * J ^ (1 / θ - 1))
        = C * J ^ (1 / θ - 1) * (g (v r) * (r ^ (-q) * r ^ (τ - 1)) / θ) := by ring
      _ = C * J ^ (1 / θ - 1) * (g (v r) * (r ^ (q + 1 - τ))⁻¹ / θ) := by rw [hr1]
      _ = C * J ^ (1 / θ - 1) * (g (v r) / (θ * r ^ (q + 1 - τ))) := by ring
  rw [hterm1, hJ_split, hr2]
  ring

private lemma tendsto_cauchyRHS_div_rpow {C q τ θ R a : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ) (hR : 0 < R)
    (hv : ContinuousOn v (Ico 0 R)) (hv0 : v 0 = a) :
    Tendsto (fun r ↦ cauchyRHS C q τ θ g v r / r ^ ((τ - θ * q) / θ))
      (𝓝[>] 0) (𝓝 (C * (g a / τ) ^ (1 / θ))) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hlim := tendsto_integral_div_rpow hg_cont hτ_pos hR hv hv0
  have hga_pos : 0 < g a / τ := div_pos (hg_pos a) hτ_pos
  have hcont : ContinuousAt (fun x : ℝ ↦ C * x ^ (1 / θ)) (g a / τ) :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hga_pos.ne'))
  have hcomp := hcont.tendsto.comp hlim
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hr_pos : 0 < r := hr.1
  have hrτ_pos : 0 < r ^ τ := Real.rpow_pos_of_pos hr_pos τ
  have hJ_pos : 0 < ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) :=
    integral_rpow_mul_g_pos hg_cont hg_pos hτ_pos hr_pos
      (hv.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩)
  have hpow : r ^ (-q) * (r ^ τ) ^ (1 / θ) = r ^ ((τ - θ * q) / θ) := by
    rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
    congr 1; field_simp [hθ.ne']; ring
  have hrpow_pos : 0 < r ^ ((τ - θ * q) / θ) := Real.rpow_pos_of_pos hr_pos _
  simp only [Function.comp_apply, cauchyRHS_def]
  rw [Real.div_rpow hJ_pos.le hrτ_pos.le]
  have h1 : r ^ (-q) = r ^ ((τ - θ * q) / θ) / (r ^ τ) ^ (1 / θ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hrτ_pos _).ne', hpow]
  rw [h1]
  field_simp [hrpow_pos.ne', (Real.rpow_pos_of_pos hrτ_pos _).ne']

private lemma tendsto_cauchyRHS_zero {C q τ θ R a : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ) (hR : 0 < R)
    (hv : ContinuousOn v (Ico 0 R)) (hv0 : v 0 = a) :
    Tendsto (cauchyRHS C q τ θ g v) (𝓝[>] 0) (𝓝 0) := by
  have hexp : 0 < (τ - θ * q) / θ := div_pos (by nlinarith) hθ
  have h1 := tendsto_cauchyRHS_div_rpow (C := C) hg_cont hg_pos hq hθ hτ hR hv hv0
  have h2 : Tendsto (fun r : ℝ ↦ r ^ ((τ - θ * q) / θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hexp.ne'] using
      ((Real.continuous_rpow_const hexp.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hmul := h1.mul h2
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne'

private lemma continuousOn_cauchyRHS {C q τ θ R : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ) (hR : 0 < R)
    (hv : ContinuousOn v (Ico 0 R)) :
    ContinuousOn (cauchyRHS C q τ θ g v) (Ico 0 R) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [ContinuousWithinAt, cauchyRHS_zero hθ]
    have hlim := tendsto_cauchyRHS_zero (C := C) hg_cont hg_pos hq hθ hτ hR hv rfl
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := hlim ε hε
    refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simpa [cauchyRHS_zero hθ] using hε
    · exact hδ_prop hx_pos hxd
  · exact ((hasDerivAt_cauchyRHS hg_cont hg_pos hq hθ hτ hv ⟨hr_pos, hr.2⟩).continuousAt
      ).continuousWithinAt

private lemma contDiffOn_one_cauchyRHS {C q τ θ R : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hv : ContinuousOn v (Ico 0 R)) :
    ContDiffOn ℝ 1 (cauchyRHS C q τ θ g v) (Ioo 0 R) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hdiff : DifferentiableOn ℝ (cauchyRHS C q τ θ g v) (Ioo 0 R) := fun r hr ↦
    (hasDerivAt_cauchyRHS hg_cont hg_pos hq hθ hτ hv hr).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (derivWithin (cauchyRHS C q τ θ g v) (Ioo 0 R))
      (fun r ↦ C * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ^ (1 / θ - 1) *
        (g (v r) / (θ * r ^ (q + 1 - τ)) -
          q * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ (q + 1))) (Ioo 0 R) := by
    intro r hr
    rw [derivWithin_of_isOpen isOpen_Ioo hr]
    exact (hasDerivAt_cauchyRHS hg_cont hg_pos hq hθ hτ hv hr).deriv
  have hJ_cont : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) (Ioo 0 R) :=
    fun r hr ↦ (hasDerivAt_integral_rpow_mul_g hg_cont hτ_pos hv hr).continuousAt.continuousWithinAt
  have hrhs_cont : ContinuousOn
      (fun r ↦ C * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ^ (1 / θ - 1) *
        (g (v r) / (θ * r ^ (q + 1 - τ)) -
          q * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ (q + 1))) (Ioo 0 R) := by
    refine ContinuousOn.mul (continuousOn_const.mul ?_) (ContinuousOn.sub ?_ ?_)
    · intro r hr
      have hJ_pos : 0 < ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) :=
        integral_rpow_mul_g_pos hg_cont hg_pos hτ_pos hr.1
          (hv.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩)
      exact (hJ_cont r hr).rpow_const (Or.inl hJ_pos.ne')
    · refine ContinuousOn.div (hg_cont.comp_continuousOn (hv.mono Ioo_subset_Ico_self))
        (continuousOn_const.mul fun r hr ↦
          (Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne')).continuousWithinAt)
        fun r hr ↦ mul_ne_zero hθ.ne' (Real.rpow_pos_of_pos hr.1 _).ne'
    · refine ContinuousOn.div (continuousOn_const.mul hJ_cont)
        (fun r hr ↦ (Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne')).continuousWithinAt)
        fun r hr ↦ (Real.rpow_pos_of_pos hr.1 _).ne'
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  exact hrhs_cont.congr hderiv_eq

/-! ### 3. Regularity Bootstrap from Integral Solutions -/

/-- Any continuous solution `v` of the integral equation
`v r = a + ∫ s in 0..r, cauchyRHS C q τ θ g v s` on `[0, R)` is a classical `IsCauchySolOn`
solution (`v ∈ C^1[0, R) ∩ C^2(0, R)`, `v(0) = a`, `v'(0) = 0`, `v' > 0`, `v'' > 0`). -/
theorem isCauchySolOn_of_integral_eq {C q τ θ a R : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ) (hR : 0 < R)
    (hv_cont : ContinuousOn v (Ico 0 R))
    (hint : ∀ r ∈ Ico 0 R, v r = a + ∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s) :
    IsCauchySolOn C q τ θ a g v R := by
  have hτ_pos : 0 < τ := by nlinarith
  have hG_cont : ContinuousOn (cauchyRHS C q τ θ g v) (Ico 0 R) :=
    continuousOn_cauchyRHS hg_cont hg_pos hq hθ hτ hR hv_cont
  have hv0 : v 0 = a := by
    have := hint 0 ⟨le_rfl, hR⟩
    simpa using this
  have hhasDerivWithin : ∀ r ∈ Ico 0 R,
      HasDerivWithinAt v (cauchyRHS C q τ θ g v r) (Ico 0 R) r := by
    intro r hr
    have hF_deriv : HasDerivWithinAt
        (fun t ↦ a + ∫ s in (0 : ℝ)..t, cauchyRHS C q τ θ g v s)
        (cauchyRHS C q τ θ g v r) (Ico 0 R) r := by
      have hInt : IntervalIntegrable (cauchyRHS C q τ θ g v) volume 0 r := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hr.1]
        exact hG_cont.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · rw [cauchyRHS_zero hθ, hasDerivWithinAt_iff_tendsto_slope]
        have hlim := tendsto_cauchyRHS_zero (C := C) hg_cont hg_pos hq hθ hτ hR hv_cont hv0
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hδ_prop⟩ := hlim (ε / 2) (by positivity)
        refine ⟨min δ R, lt_min hδ hR, fun r hr hdist ↦ ?_⟩
        have hr_pos : 0 < r := lt_of_le_of_ne hr.1.1 (Ne.symm hr.2)
        have hr_lt_δ : r < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hdist
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hbd : ‖∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s‖ ≤ (ε / 2) * |r - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le hr_pos.le] at hs
          have hs_dist : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
            exact lt_of_le_of_lt hs.2 hr_lt_δ
          have h1 := hδ_prop hs.1 hs_dist
          rw [Real.dist_eq, sub_zero] at h1
          exact h1.le
        simp only [slope_def_field, intervalIntegral.integral_same, add_zero, add_sub_cancel_left,
          sub_zero, Real.dist_eq, Real.norm_eq_abs] at hbd ⊢
        rw [abs_of_pos hr_pos] at hbd
        rw [abs_div, abs_of_pos hr_pos, div_lt_iff₀ hr_pos]
        nlinarith
      · have hioo : r ∈ Ioo 0 R := ⟨hr_pos, hr.2⟩
        have hmeas : StronglyMeasurableAtFilter (cauchyRHS C q τ θ g v) (𝓝 r) volume :=
          (hG_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo r hioo
        have hcont_at : ContinuousAt (cauchyRHS C q τ θ g v) r :=
          (hG_cont.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hioo)
        have hI := (intervalIntegral.integral_hasDerivAt_right hInt hmeas hcont_at).hasDerivWithinAt
          (s := Ico 0 R)
        simpa using hI.const_add a
    exact hF_deriv.congr (fun s hs ↦ hint s hs) (hint r hr)
  have hhasDerivAt : ∀ r ∈ Ioo 0 R, HasDerivAt v (cauchyRHS C q τ θ g v r) r := fun r hr ↦
    (hhasDerivWithin r (Ioo_subset_Ico_self hr)).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ico_self)
  have hderiv_eq : ∀ r ∈ Ioo 0 R, deriv v r = cauchyRHS C q τ θ g v r := fun r hr ↦
    (hhasDerivAt r hr).deriv
  have hderivWithin_eq : EqOn (derivWithin v (Ico 0 R)) (cauchyRHS C q τ θ g v) (Ico 0 R) :=
    fun r hr ↦ (hhasDerivWithin r hr).derivWithin (uniqueDiffOn_Ico 0 R r hr)
  have hv_c1 : ContDiffOn ℝ 1 v (Ico 0 R) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 R)]
    refine ⟨fun r hr ↦ (hhasDerivWithin r hr).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hG_cont.congr hderivWithin_eq
  have hv_c2 : ContDiffOn ℝ 2 v (Ioo 0 R) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun r hr ↦ (hhasDerivAt r hr).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    refine (contDiffOn_one_cauchyRHS (C := C) hg_cont hg_pos hq hθ hτ hv_cont).congr fun r hr ↦ ?_
    rw [derivWithin_of_isOpen isOpen_Ioo hr, hderiv_eq r hr]
  have hv_d0 : derivWithin v (Ico 0 R) 0 = 0 := by
    rw [hderivWithin_eq ⟨le_rfl, hR⟩, cauchyRHS_zero hθ]
  have hderiv_pos : ∀ r ∈ Ioo 0 R, 0 < deriv v r := by
    intro r hr
    rw [hderiv_eq r hr, cauchyRHS_def]
    have hJ := integral_rpow_mul_g_pos hg_cont hg_pos hτ_pos hr.1
      (hv_cont.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩)
    have hr_pos : 0 < r := hr.1
    positivity
  have hv_mono : MonotoneOn v (Ico 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 R) hv_cont
      (fun r hr ↦ (hhasDerivAt r
        (by simpa [interior_Ico] using hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hderiv_pos r (by simpa [interior_Ico] using hr)).le)
  have hdd_pos : ∀ r ∈ Ioo 0 R, 0 < deriv (deriv v) r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hsub : Icc 0 r ⊆ Ico 0 R := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩
    have hdd_eq : deriv (deriv v) r =
        C * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ^ (1 / θ - 1) *
          (g (v r) / (θ * r ^ (q + 1 - τ)) -
            q * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ (q + 1)) := by
      have hloc : deriv v =ᶠ[𝓝 r] cauchyRHS C q τ θ g v :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, hderiv_eq⟩
      rw [hloc.deriv_eq]
      exact (hasDerivAt_cauchyRHS hg_cont hg_pos hq hθ hτ hv_cont hr).deriv
    rw [hdd_eq]
    have hJ_pos : 0 < ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) :=
      integral_rpow_mul_g_pos hg_cont hg_pos hτ_pos hr_pos (hv_cont.mono hsub)
    have hJ_le : (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ≤ g (v r) * (r ^ τ / τ) :=
      integral_rpow_mul_g_le hg_cont hτ_pos hr_pos.le (hv_cont.mono hsub)
        (fun s hs ↦ hg_mono (hv_mono (hsub hs) (Ioo_subset_Ico_self hr) hs.2))
    have hcoeff : 0 < 1 / θ - q / τ := by
      rw [sub_pos, div_lt_div_iff₀ hτ_pos hθ]
      linarith
    have hbrack : g (v r) / (θ * r ^ (q + 1 - τ)) -
        q * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ (q + 1) ≥
        (1 / θ - q / τ) * g (v r) * r ^ (τ - (q + 1)) := by
      have hr_rel : r ^ τ / r ^ (q + 1) = r ^ (τ - (q + 1)) := by
        rw [← Real.rpow_sub hr_pos]
      have hr_rel2 : (r ^ (q + 1 - τ))⁻¹ = r ^ (τ - (q + 1)) := by
        rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
      have hqJ : q * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ (q + 1) ≤
          q * (g (v r) * (r ^ τ / τ)) / r ^ (q + 1) := by
        gcongr
      have hsimp1 : q * (g (v r) * (r ^ τ / τ)) / r ^ (q + 1) =
          (q / τ) * g (v r) * r ^ (τ - (q + 1)) := by
        rw [← hr_rel]; ring
      have hsimp2 : g (v r) / (θ * r ^ (q + 1 - τ)) =
          (1 / θ) * g (v r) * r ^ (τ - (q + 1)) := by
        rw [div_eq_mul_inv, mul_inv, hr_rel2]; ring
      linarith
    have hbrack_pos : 0 < g (v r) / (θ * r ^ (q + 1 - τ)) -
        q * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ (q + 1) := by
      have hgvr := hg_pos (v r)
      have : 0 < (1 / θ - q / τ) * g (v r) * r ^ (τ - (q + 1)) := by positivity
      linarith
    have hpow_pos : 0 < (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ^ (1 / θ - 1) :=
      Real.rpow_pos_of_pos hJ_pos _
    positivity
  rw [isCauchySolOn_def]
  exact ⟨hR, hv_c1, hv_c2, hv0, hv_d0, fun r hr ↦ ⟨hderiv_eq r hr, hderiv_pos r hr, hdd_pos r hr⟩⟩

/-- Restricting a local solution on `[0, R)` to `[0, R')` for `0 < R' ≤ R`. -/
theorem isCauchySolOn_mono {C q τ θ a R R' : ℝ} {g v : ℝ → ℝ}
    (hsol : IsCauchySolOn C q τ θ a g v R) (hR' : 0 < R') (hle : R' ≤ R) :
    IsCauchySolOn C q τ θ a g v R' := by
  rw [isCauchySolOn_def] at hsol ⊢
  obtain ⟨_, hc1, hc2, hv0, hd0, hpt⟩ := hsol
  have hsub_ico : Ico 0 R' ⊆ Ico 0 R := Ico_subset_Ico_right hle
  have hsub_ioo : Ioo 0 R' ⊆ Ioo 0 R := Ioo_subset_Ioo_right hle
  have hd0' : derivWithin v (Ico 0 R') 0 = 0 := by
    have h1 : derivWithin v (Ico 0 R') 0 = derivWithin v (Ico 0 R) 0 := by
      have hd : HasDerivWithinAt v (derivWithin v (Ico 0 R) 0) (Ico 0 R) 0 :=
        (hc1.differentiableOn one_ne_zero 0 ⟨le_rfl, lt_of_lt_of_le hR' hle⟩).hasDerivWithinAt
      exact (hd.mono hsub_ico).derivWithin (uniqueDiffOn_Ico 0 R' 0 ⟨le_rfl, hR'⟩)
    rw [h1, hd0]
  exact ⟨hR', hc1.mono hsub_ico, hc2.mono hsub_ioo, hv0, hd0', fun r hr ↦ hpt r (hsub_ioo hr)⟩

/-- Restricting an entire solution on `[0, +∞)` to `[0, R)` for any `R > 0`. -/
theorem isCauchySolOn_of_isEntireCauchySol {C q τ θ a R : ℝ} {g v : ℝ → ℝ}
    (hsol : IsEntireCauchySol C q τ θ a g v) (hR : 0 < R) :
    IsCauchySolOn C q τ θ a g v R := by
  rw [isEntireCauchySol_def] at hsol
  rw [isCauchySolOn_def]
  obtain ⟨hc1, hc2, hv0, hd0, hpt⟩ := hsol
  have hd0' : derivWithin v (Ico 0 R) 0 = 0 := by
    have hd : HasDerivWithinAt v (derivWithin v (Ici 0) 0) (Ici 0) 0 :=
      (hc1.differentiableOn one_ne_zero 0 self_mem_Ici).hasDerivWithinAt
    rw [(hd.mono Ico_subset_Ici_self).derivWithin (uniqueDiffOn_Ico 0 R 0 ⟨le_rfl, hR⟩), hd0]
  exact ⟨hR, hc1.mono Ico_subset_Ici_self, hc2.mono Ioo_subset_Ioi_self, hv0, hd0',
    fun r hr ↦ hpt r hr.1⟩

/-- Assembling an entire solution from local solutions on `[0, R)` for all `R > 0`. -/
theorem isEntireCauchySol_of_forall_isCauchySolOn {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hall : ∀ R > 0, IsCauchySolOn C q τ θ a g v R) :
    IsEntireCauchySol C q τ θ a g v := by
  rw [isEntireCauchySol_def]
  have h1 := hall 1 one_pos
  rw [isCauchySolOn_def] at h1
  refine ⟨?_, ?_, h1.2.2.2.1, ?_, ?_⟩
  · intro x hx
    have hR := hall (x + 1) (by linarith [mem_Ici.mp hx])
    rw [isCauchySolOn_def] at hR
    have hmem : Ico 0 (x + 1) ∈ 𝓝[Ici 0] x := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (x + 1), isOpen_Iio, show x ∈ Iio (x + 1) by simp, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩⟩
    exact (hR.2.1 x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hmem
  · intro x hx
    have hR := hall (x + 1) (by linarith [mem_Ioi.mp hx])
    rw [isCauchySolOn_def] at hR
    exact (hR.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds ⟨hx, by linarith⟩)).contDiffWithinAt
  · have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      rw [mem_nhdsWithin]
      exact ⟨Iio 1, isOpen_Iio, one_pos, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩⟩
    have hd : HasDerivWithinAt v (derivWithin v (Ico 0 1) 0) (Ico 0 1) 0 :=
      (h1.2.1.differentiableOn one_ne_zero 0 ⟨le_rfl, one_pos⟩).hasDerivWithinAt
    rw [(hd.mono_of_mem_nhdsWithin hmem).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici),
      h1.2.2.2.2.1]
  · intro r hr
    have hR := hall (r + 1) (by linarith [mem_Ioi.mp hr])
    rw [isCauchySolOn_def] at hR
    exact hR.2.2.2.2.2 r ⟨hr, by linarith⟩

/-! ### 4. Second-Derivative Formula, ODE Identity (3.1), and Asymptotics -/

/-- Explicit second-derivative formula (eq. (422)) for any local solution of (1.1) on `(0, R)`. -/
theorem cauchy_second_deriv_formula {C q τ θ a R r : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hr : r ∈ Ioo 0 R) :
    deriv (deriv v) r =
      C * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ^ (1 / θ - 1) *
        (g (v r) / (θ * r ^ (q + 1 - τ)) -
          q * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ (q + 1)) := by
  rw [isCauchySolOn_def] at hsol
  have hloc : deriv v =ᶠ[𝓝 r] cauchyRHS C q τ θ g v :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, fun s hs ↦ (hsol.2.2.2.2.2 s hs).1⟩
  rw [hloc.deriv_eq]
  exact (hasDerivAt_cauchyRHS hg_cont hg_pos hq hθ hτ hsol.2.1.continuousOn hr).deriv

/-- Differential identity (3.1) for any local solution of (1.1) on `(0, R)`:
`v''(r) (v'(r))^{θ - 1} + (q / r) (v'(r))^θ = (C^θ / θ) r^{τ - qθ - 1} g(v(r))`. -/
theorem cauchy_ode_identity {C q τ θ a R r : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hr : r ∈ Ioo 0 R) :
    deriv (deriv v) r * (deriv v r) ^ (θ - 1) + (q / r) * (deriv v r) ^ θ =
      (C ^ θ / θ) * r ^ (τ - q * θ - 1) * g (v r) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hr_pos : 0 < r := hr.1
  rw [isCauchySolOn_def] at hsol
  obtain ⟨_, hc1, hc2, _, _, hpt⟩ := hsol
  have hdv_pos : 0 < deriv v r := (hpt r hr).2.1
  have hdv_deriv : HasDerivAt (deriv v) (deriv (deriv v) r) r := by
    have hd_c1 : ContDiffOn ℝ 1 (derivWithin v (Ioo 0 R)) (Ioo 0 R) := by
      have h2 := hc2
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h2
      exact h2.2.2
    have hloc : derivWithin v (Ioo 0 R) =ᶠ[𝓝 r] deriv v :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, fun s hs ↦ derivWithin_of_isOpen isOpen_Ioo hs⟩
    exact ((hd_c1.differentiableOn one_ne_zero r hr).differentiableAt
      (isOpen_Ioo.mem_nhds hr)).congr_of_eventuallyEq hloc.symm |>.hasDerivAt
  have hpow_eq : (fun t ↦ (deriv v t) ^ θ * t ^ (q * θ)) =ᶠ[𝓝 r]
      (fun t ↦ C ^ θ * ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s)) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    have hJt : 0 < ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s) :=
      integral_rpow_mul_g_pos hg_cont hg_pos hτ_pos ht_pos
        (hc1.continuousOn.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
    dsimp only
    rw [(hpt t ht).1, cauchyRHS_def]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hJt.le _),
      Real.mul_rpow hC.le (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul hJt.le, one_div_mul_cancel hθ.ne', Real.rpow_one]
    have hcancel : t ^ (-q * θ) * t ^ (q * θ) = 1 := by
      rw [← Real.rpow_add ht.1, show -q * θ + q * θ = 0 by ring, Real.rpow_zero]
    calc C ^ θ * t ^ (-q * θ) * (∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s)) * t ^ (q * θ)
        = C ^ θ * (∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s)) * (t ^ (-q * θ) * t ^ (q * θ)) := by
          ring
      _ = C ^ θ * ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s) := by rw [hcancel, mul_one]
  have hLHS : HasDerivAt (fun t ↦ (deriv v t) ^ θ * t ^ (q * θ))
      ((deriv (deriv v) r * θ * (deriv v r) ^ (θ - 1)) * r ^ (q * θ) +
        (deriv v r) ^ θ * (q * θ * r ^ (q * θ - 1))) r := by
    have h1 := hdv_deriv.rpow_const (p := θ) (Or.inl hdv_pos.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (q * θ)) (q * θ * r ^ (q * θ - 1)) r := by
      simpa [one_mul] using (hasDerivAt_id r).rpow_const (p := q * θ) (Or.inl hr_pos.ne')
    exact h1.mul h2
  have hRHS : HasDerivAt (fun t ↦ C ^ θ * ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s))
      (C ^ θ * (r ^ (τ - 1) * g (v r))) r :=
    (hasDerivAt_integral_rpow_mul_g hg_cont hτ_pos hc1.continuousOn hr).const_mul (C ^ θ)
  have heq := (hLHS.congr_of_eventuallyEq hpow_eq.symm).unique hRHS
  have hrqθ_pos : 0 < r ^ (q * θ) := Real.rpow_pos_of_pos hr_pos _
  have hr_split1 : r ^ (q * θ - 1) = r ^ (q * θ) / r := by
    rw [Real.rpow_sub hr_pos, Real.rpow_one]
  have hr_split2 : r ^ (τ - 1) / r ^ (q * θ) = r ^ (τ - q * θ - 1) := by
    rw [← Real.rpow_sub hr_pos]; congr 1; ring
  have hdiv : ((deriv (deriv v) r * θ * (deriv v r) ^ (θ - 1)) * r ^ (q * θ) +
      (deriv v r) ^ θ * (q * θ * (r ^ (q * θ) / r))) / (θ * r ^ (q * θ)) =
      (C ^ θ * (r ^ (τ - 1) * g (v r))) / (θ * r ^ (q * θ)) := by
    rw [← hr_split1, heq]
  have hL : ((deriv (deriv v) r * θ * (deriv v r) ^ (θ - 1)) * r ^ (q * θ) +
      (deriv v r) ^ θ * (q * θ * (r ^ (q * θ) / r))) / (θ * r ^ (q * θ)) =
      deriv (deriv v) r * (deriv v r) ^ (θ - 1) + (q / r) * (deriv v r) ^ θ := by
    field_simp [hθ.ne', hrqθ_pos.ne', hr_pos.ne']
  have hR : (C ^ θ * (r ^ (τ - 1) * g (v r))) / (θ * r ^ (q * θ)) =
      (C ^ θ / θ) * r ^ (τ - q * θ - 1) * g (v r) := by
    rw [← hr_split2]
    field_simp [hθ.ne', hrqθ_pos.ne']
  linarith

/-- First-derivative asymptotic near `0` (eq. (2.25)):
`v'(r) / r ^ ((τ - θ q) / θ) → C (g(a) / τ) ^ (1 / θ)` as `r → 0+`. -/
theorem cauchy_deriv_asymp {C q τ θ a R : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hsol : IsCauchySolOn C q τ θ a g v R) :
    Tendsto (fun r ↦ deriv v r / r ^ ((τ - θ * q) / θ))
      (𝓝[>] 0) (𝓝 (C * (g a / τ) ^ (1 / θ))) := by
  rw [isCauchySolOn_def] at hsol
  obtain ⟨hR, hc1, _, hv0, _, hpt⟩ := hsol
  refine (tendsto_cauchyRHS_div_rpow hg_cont hg_pos hq hθ hτ hR hc1.continuousOn hv0).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  rw [(hpt r hr).1]

/-- Second-derivative asymptotic near `0` (eq. (448)/(452)):
`v''(r) / r ^ ((τ - θ(q + 1)) / θ) → C (1 / θ - q / τ) τ ^ (1 - 1 / θ) g(a) ^ (1 / θ)`. -/
theorem cauchy_second_deriv_asymp {C q τ θ a R : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hsol : IsCauchySolOn C q τ θ a g v R) :
    Tendsto (fun r ↦ deriv (deriv v) r / r ^ ((τ - θ * (q + 1)) / θ))
      (𝓝[>] 0) (𝓝 (C * (1 / θ - q / τ) * τ ^ (1 - 1 / θ) * (g a) ^ (1 / θ))) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hsol' := hsol
  rw [isCauchySolOn_def] at hsol'
  obtain ⟨hR, hc1, _, hv0, _, _⟩ := hsol'
  have hJ_lim := tendsto_integral_div_rpow hg_cont hτ_pos hR hc1.continuousOn hv0
  have hga_pos : 0 < g a := hg_pos a
  have hgaτ_pos : 0 < g a / τ := div_pos hga_pos hτ_pos
  have hgv_lim' : Tendsto (fun r ↦ g (v r)) (𝓝[>] 0) (𝓝 (g a)) := by
    have hcont : ContinuousWithinAt (fun r ↦ g (v r)) (Ico 0 R) 0 :=
      hg_cont.continuousAt.comp_continuousWithinAt (hc1.continuousOn 0 ⟨le_rfl, hR⟩)
    rw [ContinuousWithinAt, hv0] at hcont
    rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
    exact hcont.mono_left (nhdsWithin_mono 0 Ioo_subset_Ico_self)
  have hpow_lim : Tendsto
      (fun r ↦ ((∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ τ) ^ (1 / θ - 1))
      (𝓝[>] 0) (𝓝 ((g a / τ) ^ (1 / θ - 1))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hgaτ_pos.ne')).tendsto.comp hJ_lim
  have hbrack_lim : Tendsto
      (fun r ↦ g (v r) / θ - q * ((∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) / r ^ τ))
      (𝓝[>] 0) (𝓝 (g a / θ - q * (g a / τ))) :=
    (hgv_lim'.div_const θ).sub (hJ_lim.const_mul q)
  have hprod_lim := (hpow_lim.const_mul C).mul hbrack_lim
  have hlim_eq : C * (g a / τ) ^ (1 / θ - 1) * (g a / θ - q * (g a / τ)) =
      C * (1 / θ - q / τ) * τ ^ (1 - 1 / θ) * (g a) ^ (1 / θ) := by
    rw [Real.div_rpow hga_pos.le hτ_pos.le]
    have h1 : (g a) ^ (1 / θ - 1) * g a = (g a) ^ (1 / θ) := by
      conv_rhs => rw [show (1 / θ : ℝ) = (1 / θ - 1) + 1 by ring]
      rw [Real.rpow_add hga_pos, Real.rpow_one]
    have h2 : (τ ^ (1 / θ - 1))⁻¹ = τ ^ (1 - 1 / θ) := by
      rw [← Real.rpow_neg hτ_pos.le]; congr 1; ring
    calc C * ((g a) ^ (1 / θ - 1) / τ ^ (1 / θ - 1)) * (g a / θ - q * (g a / τ))
        = C * (1 / θ - q / τ) * (τ ^ (1 / θ - 1))⁻¹ * ((g a) ^ (1 / θ - 1) * g a) := by ring
      _ = C * (1 / θ - q / τ) * τ ^ (1 - 1 / θ) * (g a) ^ (1 / θ) := by rw [h1, h2]
  rw [hlim_eq] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  rw [cauchy_second_deriv_formula hg_cont hg_pos hq hθ hτ hsol hr]
  have hr_pos : 0 < r := hr.1
  have hrτ_pos : 0 < r ^ τ := Real.rpow_pos_of_pos hr_pos τ
  have hJ_pos : 0 < ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s) :=
    integral_rpow_mul_g_pos hg_cont hg_pos hτ_pos hr_pos
      (hc1.continuousOn.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩)
  set J := ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)
  rw [Real.div_rpow hJ_pos.le hrτ_pos.le]
  have hr_comb : (r ^ τ) ^ (1 / θ - 1) * r ^ (τ - (q + 1)) = r ^ ((τ - θ * (q + 1)) / θ) := by
    rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
    congr 1; field_simp [hθ.ne']; ring
  have hr1 : (r ^ (q + 1 - τ))⁻¹ = r ^ (τ - (q + 1)) := by
    rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
  have hr2 : (r ^ (q + 1))⁻¹ = r ^ (τ - (q + 1)) / r ^ τ := by
    rw [eq_div_iff hrτ_pos.ne', ← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
    congr 1; ring
  have hbrack : g (v r) / (θ * r ^ (q + 1 - τ)) - q * J / r ^ (q + 1) =
      r ^ (τ - (q + 1)) * (g (v r) / θ - q * (J / r ^ τ)) := by
    rw [div_eq_mul_inv (g (v r)), mul_inv, hr1, div_eq_mul_inv (q * J), hr2]
    ring
  rw [hbrack]
  have hrpow_pos : 0 < r ^ ((τ - θ * (q + 1)) / θ) := Real.rpow_pos_of_pos hr_pos _
  have hJ_denom_pos : 0 < (r ^ τ) ^ (1 / θ - 1) := Real.rpow_pos_of_pos hrτ_pos _
  rw [← hr_comb]
  field_simp [hJ_denom_pos.ne', (Real.rpow_pos_of_pos hr_pos (τ - (q + 1))).ne']

/-! ### 5. Regularity Regimes (i), (ii), (iii) of Theorem 1.1 -/

private lemma contDiffOn_two_Ico_of_tendsto {C q τ θ a R L : ℝ} {g v : ℝ → ℝ}
    (hsol : IsCauchySolOn C q τ θ a g v R)
    (hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L))
    (hlim2 : Tendsto (fun r ↦ deriv (deriv v) r) (𝓝[>] 0) (𝓝 L)) :
    ContDiffOn ℝ 2 v (Ico 0 R) ∧ derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) 0 = L := by
  rw [isCauchySolOn_def] at hsol
  obtain ⟨hR, hc1, hc2, _, hd0, _⟩ := hsol
  have hd_eq_ioo : ∀ r ∈ Ioo 0 R, derivWithin v (Ico 0 R) r = deriv v r := fun r hr ↦
    derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ico_self)
  have hd_deriv_zero : HasDerivWithinAt (derivWithin v (Ico 0 R)) L (Ico 0 R) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope_eq : slope (derivWithin v (Ico 0 R)) 0 =ᶠ[𝓝[Ico 0 R \ {0}] 0]
        fun r ↦ deriv v r / r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr_ioo : r ∈ Ioo 0 R := ⟨lt_of_le_of_ne hr.1.1 (Ne.symm hr.2), hr.1.2⟩
      simp only [slope_def_field, hd_eq_ioo r hr_ioo, hd0, sub_zero]
    have hnhds_eq : 𝓝[Ico 0 R \ {0}] (0 : ℝ) = 𝓝[>] 0 := by
      have hset : Ico 0 R \ {0} = Ioo 0 R := by
        ext x; simp only [Set.mem_sdiff, mem_Ico, mem_singleton_iff, mem_Ioo]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm h3), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩
      rw [hset]
      exact nhdsWithin_Ioo_eq_nhdsGT hR
    rw [hnhds_eq]
    exact hlim1.congr' (hnhds_eq ▸ hslope_eq.symm)
  have hd_c1_ioo : ContDiffOn ℝ 1 (derivWithin v (Ico 0 R)) (Ioo 0 R) := by
    have h2 := hc2
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h2
    refine h2.2.2.congr fun r hr ↦ ?_
    rw [hd_eq_ioo r hr, derivWithin_of_isOpen isOpen_Ioo hr]
  have hd_diff : DifferentiableOn ℝ (derivWithin v (Ico 0 R)) (Ico 0 R) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · exact hd_deriv_zero.differentiableWithinAt
    · exact ((hd_c1_ioo.differentiableOn one_ne_zero r ⟨hr_pos, hr.2⟩).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨hr_pos, hr.2⟩)).differentiableWithinAt
  have hdd0 : derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) 0 = L :=
    hd_deriv_zero.derivWithin (uniqueDiffOn_Ico 0 R 0 ⟨le_rfl, hR⟩)
  have hdd_ioo : ∀ r ∈ Ioo 0 R,
      derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) r = deriv (deriv v) r := by
    intro r hr
    have h1 : derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) r =
        deriv (derivWithin v (Ico 0 R)) r :=
      derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ico_self)
    have hloc : derivWithin v (Ico 0 R) =ᶠ[𝓝 r] deriv v :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, hd_eq_ioo⟩
    rw [h1, hloc.deriv_eq]
  have hdd_cont : ContinuousOn (derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R)) (Ico 0 R) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [ContinuousWithinAt, hdd0]
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim2 ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := hlim2 ε hε
      refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simpa [hdd0] using hε
      · rw [hdd_ioo x ⟨hx_pos, hx.2⟩]
        exact hδ_prop hx_pos hxd
    · have hcont_ioo :
          ContinuousOn (derivWithin (derivWithin v (Ico 0 R)) (Ioo 0 R)) (Ioo 0 R) := by
        have h1 := hd_c1_ioo
        rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
          contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h1
        rw [Nat.cast_zero, contDiffOn_zero] at h1
        exact h1.2.2
      have hloc : derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) =ᶠ[𝓝 r]
          derivWithin (derivWithin v (Ico 0 R)) (Ioo 0 R) := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 R, isOpen_Ioo.mem_nhds ⟨hr_pos, hr.2⟩,
          fun s hs ↦ ?_⟩
        rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
          Ioo_subset_Ico_self), derivWithin_of_isOpen isOpen_Ioo hs]
      exact ((hcont_ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hr_pos, hr.2⟩)).congr
        hloc.symm).continuousWithinAt
  have hv_c2 : ContDiffOn ℝ 2 v (Ico 0 R) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 R)]
    refine ⟨hc1.differentiableOn one_ne_zero, fun h ↦ by simp at h, ?_⟩
    rw [Nat.cast_one, show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 R)]
    refine ⟨hd_diff, fun h ↦ by simp at h, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hdd_cont
  exact ⟨hv_c2, hdd0⟩

/-- Regularity regime (i) of Theorem 1.1: if `θ (q + 1) < τ`, then `v ∈ C^2[0, R)` with
`v''(0) = 0`. -/
theorem cauchy_reg_gt {C q τ θ a R : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hsol : IsCauchySolOn C q τ θ a g v R) (hgt : θ * (q + 1) < τ) :
    ContDiffOn ℝ 2 v (Ico 0 R) ∧ derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) 0 = 0 := by
  have hexp : 0 < (τ - θ * (q + 1)) / θ := div_pos (by linarith) hθ
  have hrpow_zero : Tendsto (fun r : ℝ ↦ r ^ ((τ - θ * (q + 1)) / θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hexp.ne'] using
      ((Real.continuous_rpow_const hexp.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 0) := by
    have hmul := (cauchy_deriv_asymp hg_cont hg_pos hq hθ hτ hsol).mul hrpow_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hpow : r ^ ((τ - θ * q) / θ) / r ^ ((τ - θ * (q + 1)) / θ) = r := by
      rw [← Real.rpow_sub hr]
      have : (τ - θ * q) / θ - (τ - θ * (q + 1)) / θ = 1 := by field_simp [hθ.ne']; ring
      rw [this, Real.rpow_one]
    have h1 : r ^ ((τ - θ * q) / θ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have h2 : r ^ ((τ - θ * (q + 1)) / θ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    calc deriv v r / r ^ ((τ - θ * q) / θ) * r ^ ((τ - θ * (q + 1)) / θ)
        = deriv v r / (r ^ ((τ - θ * q) / θ) / r ^ ((τ - θ * (q + 1)) / θ)) := by
          field_simp [h1, h2]
      _ = deriv v r / r := by rw [hpow]
  have hlim2 : Tendsto (fun r ↦ deriv (deriv v) r) (𝓝[>] 0) (𝓝 0) := by
    have hmul := (cauchy_second_deriv_asymp hg_cont hg_pos hq hθ hτ hsol).mul hrpow_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne'
  exact contDiffOn_two_Ico_of_tendsto hsol hlim1 hlim2

/-- Regularity regime (ii) of Theorem 1.1: if `τ = θ (q + 1)`, then `v ∈ C^2[0, R)` with
`v''(0) = C (g(a) / τ) ^ (1 / θ)`. -/
theorem cauchy_reg_eq {C q τ θ a R : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hsol : IsCauchySolOn C q τ θ a g v R) (heq : τ = θ * (q + 1)) :
    ContDiffOn ℝ 2 v (Ico 0 R) ∧
      derivWithin (derivWithin v (Ico 0 R)) (Ico 0 R) 0 = C * (g a / τ) ^ (1 / θ) := by
  have hτ_pos : 0 < τ := by nlinarith
  have hexp1 : (τ - θ * q) / θ = 1 := by rw [heq]; field_simp [hθ.ne']; ring
  have hexp2 : (τ - θ * (q + 1)) / θ = 0 := by rw [heq]; simp
  have hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 (C * (g a / τ) ^ (1 / θ))) := by
    have h := cauchy_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
    rw [hexp1] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    rw [Real.rpow_one]
  have hlim2 : Tendsto (fun r ↦ deriv (deriv v) r) (𝓝[>] 0) (𝓝 (C * (g a / τ) ^ (1 / θ))) := by
    have h := cauchy_second_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
    rw [hexp2] at h
    have hval : C * (1 / θ - q / τ) * τ ^ (1 - 1 / θ) * (g a) ^ (1 / θ) =
        C * (g a / τ) ^ (1 / θ) := by
      have h1 : (1 / θ - q / τ) * τ = 1 := by
        rw [heq]; field_simp [hθ.ne', (show q + 1 ≠ 0 by linarith)]; ring
      have h2 : τ ^ (1 - 1 / θ) = τ / τ ^ (1 / θ) := by
        rw [Real.rpow_sub hτ_pos, Real.rpow_one]
      rw [h2, Real.div_rpow (hg_pos a).le hτ_pos.le]
      calc C * (1 / θ - q / τ) * (τ / τ ^ (1 / θ)) * (g a) ^ (1 / θ)
          = C * ((1 / θ - q / τ) * τ) * ((g a) ^ (1 / θ) / τ ^ (1 / θ)) := by ring
        _ = C * ((g a) ^ (1 / θ) / τ ^ (1 / θ)) := by rw [h1, mul_one]
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp
  exact contDiffOn_two_Ico_of_tendsto hsol hlim1 hlim2

/-- Regularity regime (iii) of Theorem 1.1: if `τ < θ (q + 1)`, then for every `R' ∈ (0, R)` and
`1 < δ < θ / (θ (q + 1) - τ)`, `v ∈ W^{2, δ}(0, R')` via `TauCeti.Wkp`. -/
theorem cauchy_reg_lt {C q τ θ a R R' δ : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hsol : IsCauchySolOn C q τ θ a g v R)
    (hR' : R' ∈ Ioo 0 R) (hlt : τ < θ * (q + 1))
    (hδ1 : 1 < δ) (hδ2 : δ < θ / (θ * (q + 1) - τ)) :
    MemW2pIoo R' δ (le_of_lt hδ1) v := by
  rw [memW2pIoo_def]
  have : Fact (1 ≤ ENNReal.ofReal δ) := ⟨by simpa using ENNReal.ofReal_le_ofReal hδ1.le⟩
  have hsol' := hsol
  rw [isCauchySolOn_def] at hsol'
  obtain ⟨_, hc1, hc2, _, _, _⟩ := hsol'
  have hc2' : ContDiffOn ℝ 2 v (Ioo 0 R') := hc2.mono (Ioo_subset_Ioo_right hR'.2.le)
  have hδ_pos : 0 < δ := by linarith
  have hp_ne_zero : ENNReal.ofReal δ ≠ 0 := by simp [hδ_pos]
  have hp_ne_top : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
  set μ : Measure ℝ := volume.restrict (Ioo 0 R')
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  refine TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn 2 hc2' ?_
  intro i hi
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i v) μ := by
    have hcont : ContinuousOn (iteratedFDeriv ℝ i v) (Ioo 0 R') :=
      (hc2'.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi)
        isOpen_Ioo.uniqueDiffOn).congr
        fun x hx ↦ (iteratedFDerivWithin_of_isOpen i isOpen_Ioo hx).symm
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hsub_icc : Icc 0 R' ⊆ Ico 0 R := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hR'.2⟩
  interval_cases i
  · -- `i = 0`: `v` is continuous on compact `[0, R']`, hence bounded on `(0, R')`.
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc1.continuousOn.mono hsub_icc)
    refine MemLp.of_bound hmeas M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero]
    exact hM x ⟨hx.1.le, hx.2.le⟩
  · -- `i = 1`: `deriv v` matches `derivWithin v (Ico 0 R)` on `(0, R')`, continuous on `[0, R']`.
    have hd_cont : ContinuousOn (derivWithin v (Ico 0 R)) (Icc 0 R') := by
      have h1 := hc1
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 R)] at h1
      rw [Nat.cast_zero, contDiffOn_zero] at h1
      exact h1.2.2.mono hsub_icc
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
    refine MemLp.of_bound hmeas M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one]
    have hx_ioo : x ∈ Ioo 0 R := ⟨hx.1, lt_trans hx.2 hR'.2⟩
    have heq : deriv v x = derivWithin v (Ico 0 R) x :=
      (derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_ioo)
        Ioo_subset_Ico_self)).symm
    rw [heq]
    exact hM x ⟨hx.1.le, hx.2.le⟩
  · -- `i = 2`: `|v''(r)| ≤ K * r ^ α` on `(0, R')` with `α = (τ - θ(q+1)) / θ` and `-1 < α * δ`.
    set α : ℝ := (τ - θ * (q + 1)) / θ
    have hα_neg : α < 0 := div_neg_of_neg_of_pos (by linarith) hθ
    have hαδ_gt : -1 < α * δ := by
      have hpos : 0 < θ * (q + 1) - τ := by linarith
      have h1 : δ * (θ * (q + 1) - τ) < θ := (lt_div_iff₀ hpos).mp hδ2
      have h2 : α * δ = -(δ * (θ * (q + 1) - τ)) / θ := by
        simp only [α]; ring
      rw [h2, lt_div_iff₀ hθ]
      linarith
    have hasymp := cauchy_second_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
    set L := C * (1 / θ - q / τ) * τ ^ (1 - 1 / θ) * (g a) ^ (1 / θ)
    rw [Metric.tendsto_nhds] at hasymp
    have hev := hasymp 1 one_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε₀, hε₀, hε₀_prop⟩ := hev
    set ε : ℝ := min (ε₀ / 2) (R' / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by linarith [hR'.1])
    have hε_lt_R' : ε < R' := lt_of_le_of_lt (min_le_right _ _) (by linarith [hR'.1])
    have hε_lt_ε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    -- Bound on `[ε, R']`: `v''` is continuous on compact `[ε, R'] ⊆ (0, R)`.
    have hdd_cont : ContinuousOn (fun r ↦ deriv (deriv v) r) (Icc ε R') := by
      have hsub : Icc ε R' ⊆ Ioo 0 R :=
        fun r hr ↦ ⟨lt_of_lt_of_le hε_pos hr.1, lt_of_le_of_lt hr.2 hR'.2⟩
      have h2 := hc2
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h2
      have h1 := h2.2.2
      rw [Nat.cast_one, show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h1
      rw [Nat.cast_zero, contDiffOn_zero] at h1
      refine (h1.2.2.mono hsub).congr fun r hr ↦ ?_
      have hr_ioo : r ∈ Ioo 0 R := hsub hr
      have hloc : derivWithin v (Ioo 0 R) =ᶠ[𝓝 r] deriv v :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr_ioo, fun s hs ↦ derivWithin_of_isOpen isOpen_Ioo hs⟩
      rw [derivWithin_of_isOpen isOpen_Ioo hr_ioo, hloc.deriv_eq]
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hdd_cont
    set K : ℝ := max (|L| + 1) (max M₂ 0 * R' ^ (-α))
    have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
    have hbound : ∀ x ∈ Ioo 0 R', ‖iteratedFDeriv ℝ 2 v x‖ ≤ K * x ^ α := by
      intro x hx
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one,
        Real.norm_eq_abs]
      have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx.1 α
      by_cases hlt_ε : x < ε
      · have hdist : dist x 0 < ε₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
          exact lt_trans hlt_ε hε_lt_ε₀
        have h1 := hε₀_prop hdist hx.1
        rw [Real.dist_eq] at h1
        have h2 : |deriv (deriv v) x / x ^ α| ≤ |L| + 1 := by
          have := abs_sub_abs_le_abs_sub (deriv (deriv v) x / x ^ α) L
          linarith
        rw [abs_div, abs_of_pos hxα_pos, div_le_iff₀ hxα_pos] at h2
        exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hxα_pos.le)
      · push Not at hlt_ε
        have h1 : |deriv (deriv v) x| ≤ M₂ := by
          simpa [Real.norm_eq_abs] using hM₂ x ⟨hlt_ε, hx.2.le⟩
        have h2 : M₂ ≤ max M₂ 0 := le_max_left _ _
        have h3 : (1 : ℝ) ≤ R' ^ (-α) * x ^ α := by
          have hpow_le : x ^ (-α) ≤ R' ^ (-α) :=
            Real.rpow_le_rpow hx.1.le hx.2.le (by linarith)
          have hmul : x ^ (-α) * x ^ α = 1 := by
            rw [← Real.rpow_add hx.1, neg_add_cancel, Real.rpow_zero]
          nlinarith
        have h4 : |deriv (deriv v) x| ≤ max M₂ 0 * R' ^ (-α) * x ^ α := by
          calc |deriv (deriv v) x| ≤ max M₂ 0 := le_trans h1 h2
            _ = max M₂ 0 * 1 := (mul_one _).symm
            _ ≤ max M₂ 0 * (R' ^ (-α) * x ^ α) :=
              mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
            _ = max M₂ 0 * R' ^ (-α) * x ^ α := by ring
        exact le_trans h4 (mul_le_mul_of_nonneg_right (le_max_right _ _) hxα_pos.le)
    -- Show `fun x ↦ K * x ^ α` is in `L^δ(Ioo 0 R')`.
    have hpow_memLp : MemLp (fun x : ℝ ↦ K * x ^ α) (ENNReal.ofReal δ) μ := by
      have hmeas_rhs : AEStronglyMeasurable (fun x : ℝ ↦ K * x ^ α) μ := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        exact continuousOn_const.mul fun x hx ↦
          (Real.continuousAt_rpow_const x α (Or.inl hx.1.ne')).continuousWithinAt
      rw [← integrable_norm_rpow_iff hmeas_rhs hp_ne_zero hp_ne_top]
      rw [ENNReal.toReal_ofReal hδ_pos.le]
      have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (α * δ)) (Ioo 0 R') volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hR'.1.le]
        exact intervalIntegral.intervalIntegrable_rpow' hαδ_gt
      refine (hint_rpow.const_mul (K ^ δ)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK_nn (Real.rpow_nonneg hx.1.le α)),
        Real.mul_rpow hK_nn (Real.rpow_nonneg hx.1.le α), ← Real.rpow_mul hx.1.le]
    refine hpow_memLp.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hbound x hx

/-! ### 6. Lemma 2.1 (`JTX-Cauchy-2026.01.04.tex:476`) -/

/-- Lemma 2.1 (`arXiv:2601.05550`, eq. (2.24), `JTX-Cauchy-2026.01.04.tex:476`): when `1 < p` and
`τ = θ (q + 1 / (p - 1))`, both `[(v'(r))^{p - 1}]'` and `(v'(r))^{p - 1} / r` converge to
`C^{p - 1} (g(a) / τ)^{(p - 1) / θ}` as `r → 0+`. -/
theorem lemma_2_2 {C q τ θ a R p : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : q * θ < τ)
    (hsol : IsCauchySolOn C q τ θ a g v R)
    (hp : 1 < p) (hτp : τ = θ * (q + 1 / (p - 1))) :
    Tendsto (fun r ↦ deriv (fun t ↦ (deriv v t) ^ (p - 1)) r) (𝓝[>] 0)
        (𝓝 (C ^ (p - 1) * (g a / τ) ^ ((p - 1) / θ))) ∧
    Tendsto (fun r ↦ (deriv v r) ^ (p - 1) / r) (𝓝[>] 0)
        (𝓝 (C ^ (p - 1) * (g a / τ) ^ ((p - 1) / θ))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hτ_pos : 0 < τ := by nlinarith
  have hga_pos : 0 < g a := hg_pos a
  have hgaτ_pos : 0 < g a / τ := div_pos hga_pos hτ_pos
  have hexp : (τ - θ * q) / θ = 1 / (p - 1) := by
    rw [hτp]; field_simp [hθ.ne', hp1.ne']; ring
  have hL_pos : 0 < C * (g a / τ) ^ (1 / θ) := by positivity
  have hlim1 := cauchy_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
  have hlim2 := cauchy_second_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
  have hpow_lim : C ^ (p - 1) * (g a / τ) ^ ((p - 1) / θ) =
      (C * (g a / τ) ^ (1 / θ)) ^ (p - 1) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hgaτ_pos.le _), ← Real.rpow_mul hgaτ_pos.le]
    congr 2; ring
  constructor
  · -- Limit of `deriv (fun t ↦ (deriv v t) ^ (p - 1)) r` as `r → 0+`.
    have hsol' := hsol
    rw [isCauchySolOn_def] at hsol'
    obtain ⟨hR, _, hc2, _, _, hpt⟩ := hsol'
    have hprod := (((Real.continuousAt_rpow_const _ (p - 2) (Or.inl hL_pos.ne')).tendsto.comp
      hlim1).const_mul (p - 1)).mul hlim2
    have hval : (p - 1) * (C * (g a / τ) ^ (1 / θ)) ^ (p - 2) *
        (C * (1 / θ - q / τ) * τ ^ (1 - 1 / θ) * (g a) ^ (1 / θ)) =
        C ^ (p - 1) * (g a / τ) ^ ((p - 1) / θ) := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hgaτ_pos.le _), ← Real.rpow_mul hgaτ_pos.le,
        Real.div_rpow hga_pos.le hτ_pos.le, Real.div_rpow hga_pos.le hτ_pos.le]
      have hC_comb : C ^ (p - 2) * C = C ^ (p - 1) := by
        conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
        rw [Real.rpow_add hC, Real.rpow_one]
      have hg_comb : (g a) ^ (1 / θ * (p - 2)) * (g a) ^ (1 / θ) = (g a) ^ ((p - 1) / θ) := by
        rw [← Real.rpow_add hga_pos]; congr 1; ring
      have hτ_comb : τ ^ (1 - 1 / θ) / τ ^ (1 / θ * (p - 2)) = τ / τ ^ ((p - 1) / θ) := by
        rw [← Real.rpow_sub hτ_pos]
        have hrhs : τ / τ ^ ((p - 1) / θ) = τ ^ (1 - (p - 1) / θ) := by
          rw [Real.rpow_sub hτ_pos, Real.rpow_one]
        rw [hrhs]
        congr 1; ring
      have hcoeff : (p - 1) * (1 / θ - q / τ) * τ = 1 := by
        rw [hτp]; field_simp [hθ.ne', hp1.ne']; ring
      calc (p - 1) * (C ^ (p - 2) * ((g a) ^ (1 / θ * (p - 2)) / τ ^ (1 / θ * (p - 2)))) *
              (C * (1 / θ - q / τ) * τ ^ (1 - 1 / θ) * (g a) ^ (1 / θ))
          = ((p - 1) * (1 / θ - q / τ)) * (C ^ (p - 2) * C) *
              ((g a) ^ (1 / θ * (p - 2)) * (g a) ^ (1 / θ)) *
              (τ ^ (1 - 1 / θ) / τ ^ (1 / θ * (p - 2))) := by ring
        _ = ((p - 1) * (1 / θ - q / τ)) * C ^ (p - 1) * (g a) ^ ((p - 1) / θ) *
              (τ / τ ^ ((p - 1) / θ)) := by rw [hC_comb, hg_comb, hτ_comb]
        _ = ((p - 1) * (1 / θ - q / τ) * τ) *
              (C ^ (p - 1) * ((g a) ^ ((p - 1) / θ) / τ ^ ((p - 1) / θ))) := by ring
        _ = C ^ (p - 1) * ((g a) ^ ((p - 1) / θ) / τ ^ ((p - 1) / θ)) := by rw [hcoeff, one_mul]
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hr_pos : 0 < r := hr.1
    have hdv_pos : 0 < deriv v r := (hpt r hr).2.1
    have hdv_deriv : HasDerivAt (deriv v) (deriv (deriv v) r) r := by
      have h2 := hc2
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h2
      have hloc : derivWithin v (Ioo 0 R) =ᶠ[𝓝 r] deriv v :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, fun s hs ↦ derivWithin_of_isOpen isOpen_Ioo hs⟩
      exact ((h2.2.2.differentiableOn one_ne_zero r hr).differentiableAt
        (isOpen_Ioo.mem_nhds hr)).congr_of_eventuallyEq hloc.symm |>.hasDerivAt
    have hchain : deriv (fun t ↦ (deriv v t) ^ (p - 1)) r =
        (p - 1) * (deriv v r) ^ (p - 2) * deriv (deriv v) r := by
      have h := (hdv_deriv.rpow_const (p := p - 1) (Or.inl hdv_pos.ne')).deriv
      have hsub : p - 1 - 1 = p - 2 := by ring
      rw [hsub] at h
      linarith
    rw [hchain]
    simp only [Function.comp_apply]
    have hpow_cancel : (r ^ ((τ - θ * q) / θ)) ^ (p - 2) * r ^ ((τ - θ * (q + 1)) / θ) = 1 := by
      rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
      have hzero : (τ - θ * q) / θ * (p - 2) + (τ - θ * (q + 1)) / θ = 0 := by
        rw [hτp]; field_simp [hθ.ne', hp1.ne']; ring
      rw [hzero, Real.rpow_zero]
    rw [Real.div_rpow hdv_pos.le (Real.rpow_nonneg hr_pos.le _)]
    have h1 : (r ^ ((τ - θ * q) / θ)) ^ (p - 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr_pos _) _).ne'
    have h2 : r ^ ((τ - θ * (q + 1)) / θ) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    calc (p - 1) * ((deriv v r) ^ (p - 2) / (r ^ ((τ - θ * q) / θ)) ^ (p - 2)) *
            (deriv (deriv v) r / r ^ ((τ - θ * (q + 1)) / θ))
        = (p - 1) * (deriv v r) ^ (p - 2) * deriv (deriv v) r /
            ((r ^ ((τ - θ * q) / θ)) ^ (p - 2) * r ^ ((τ - θ * (q + 1)) / θ)) := by
          field_simp [h1, h2]
      _ = (p - 1) * (deriv v r) ^ (p - 2) * deriv (deriv v) r := by rw [hpow_cancel, div_one]
  · -- Limit of `(deriv v r) ^ (p - 1) / r` as `r → 0+`.
    rw [hpow_lim]
    have hcomp := (Real.continuousAt_rpow_const _ (p - 1) (Or.inl hL_pos.ne')).tendsto.comp hlim1
    refine hcomp.congr' ?_
    have hsol' := hsol
    rw [isCauchySolOn_def] at hsol'
    filter_upwards [Ioo_mem_nhdsGT hsol'.1] with r hr
    have hr_pos : 0 < r := hr.1
    have hdv_pos : 0 < deriv v r := (hsol'.2.2.2.2.2 r hr).2.1
    simp only [Function.comp_apply]
    rw [Real.div_rpow hdv_pos.le (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le,
      hexp, one_div_mul_cancel hp1.ne', Real.rpow_one]

end Papers.arxiv_2601_05550
