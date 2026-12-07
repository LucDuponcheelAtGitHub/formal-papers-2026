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

public import Papers.arxiv_2601_05550.KellerOssermanCriteria

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unboundedness, Differential Identity, and Lemma 3.1 (`arXiv:2601.05550`)

Establishes unboundedness of entire solutions (`entire_cauchy_tendsto_atTop`), the differential
identity (3.1) for `τ > 0`, and Lemma 3.1 (`lemma_3_1_xi` and `lemma_3_1`). All results are proved
under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2601_05550

private lemma contDiffOn_derivWithin_Ioi_of_two {v : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 v (Ioi 0)) :
    ContDiffOn ℝ 1 (derivWithin v (Ioi 0)) (Ioi 0) := by
  have h2 := hc2
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn] at h2
  exact h2.2.2

/-- Every entire solution of (1.1) satisfies `v(r) → +∞` as `r → +∞` (p. 4, since `v' > 0` and
`v'' > 0` on `(0, +∞)`). -/
theorem entire_cauchy_tendsto_atTop {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hsol : IsEntireCauchySol C q τ θ a g v) :
    Tendsto v atTop atTop := by
  rw [isEntireCauchySol_def] at hsol
  obtain ⟨_, hc2, _, _, hpt⟩ := hsol
  have hd_c1 : ContDiffOn ℝ 1 (derivWithin v (Ioi 0)) (Ioi 0) :=
    contDiffOn_derivWithin_Ioi_of_two hc2
  have hd_eq : EqOn (derivWithin v (Ioi 0)) (deriv v) (Ioi 0) :=
    fun r hr ↦ derivWithin_of_isOpen isOpen_Ioi hr
  have hd_cont : ContinuousOn (deriv v) (Ioi 0) := hd_c1.continuousOn.congr hd_eq.symm
  have hd_mono : StrictMonoOn (deriv v) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hd_cont fun x hx ↦ by
      rw [interior_Ioi] at hx
      exact (hpt x hx).2.2
  have hv_lin : ∀ r ≥ (1 : ℝ), v 1 + deriv v 1 * (r - 1) ≤ v r := by
    intro r hr
    have hftc : ∫ s in (1 : ℝ)..r, deriv v s = v r - v 1 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro s hs
        rw [uIcc_of_le hr] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs.1
        exact ((hc2.differentiableOn (by norm_num) s hs_pos).differentiableAt
          (isOpen_Ioi.mem_nhds hs_pos)).hasDerivAt
      · exact (hd_cont.mono fun s hs ↦ by
          rw [uIcc_of_le hr] at hs; exact lt_of_lt_of_le one_pos hs.1).intervalIntegrable
    have hlow : ∫ _ in (1 : ℝ)..r, deriv v 1 ≤ ∫ s in (1 : ℝ)..r, deriv v s := by
      refine intervalIntegral.integral_mono_on hr
        (intervalIntegrable_const (μ := volume))
        (hd_cont.mono fun s hs ↦ by
          rw [uIcc_of_le hr] at hs; exact lt_of_lt_of_le one_pos hs.1).intervalIntegrable
        fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact le_rfl
      · exact (hd_mono one_pos (lt_of_lt_of_le one_pos hs.1) hlt).le
    rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hlow
    linarith
  have hd1_pos : 0 < deriv v 1 := (hpt 1 one_pos).2.1
  have hlin_div : Tendsto (fun r : ℝ ↦ v 1 + deriv v 1 * (r - 1)) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop (v 1)
      (Filter.Tendsto.const_mul_atTop hd1_pos (tendsto_id.atTop_add tendsto_const_nhds))
  refine Filter.tendsto_atTop_mono' atTop ?_ hlin_div
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact hv_lin r hr

private lemma cauchy_ode_identity_entire_of_pos {C q τ θ a r : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hθ : 0 < θ) (hC : 0 < C) (hτ : 0 < τ)
    (hsol : IsEntireCauchySol C q τ θ a g v) (hr : 0 < r) :
    deriv (deriv v) r * (deriv v r) ^ (θ - 1) + (q / r) * (deriv v r) ^ θ =
      (C ^ θ / θ) * r ^ (τ - q * θ - 1) * g (v r) := by
  rw [isEntireCauchySol_def] at hsol
  obtain ⟨hc1, hc2, _, _, hpt⟩ := hsol
  have hdv_pos : 0 < deriv v r := (hpt r hr).2.1
  have hdv_deriv : HasDerivAt (deriv v) (deriv (deriv v) r) r := by
    have hd_c1 := contDiffOn_derivWithin_Ioi_of_two hc2
    have hloc : derivWithin v (Ioi 0) =ᶠ[𝓝 r] deriv v :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hr, fun s hs ↦ derivWithin_of_isOpen isOpen_Ioi hs⟩
    exact ((hd_c1.differentiableOn one_ne_zero r hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr)).congr_of_eventuallyEq hloc.symm |>.hasDerivAt
  have hint_pos : ∀ t > 0, 0 < ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s) := by
    intro t ht
    have hgv : ContinuousOn (fun s ↦ g (v s)) (Icc 0 t) :=
      hg_cont.comp_continuousOn (hc1.continuousOn.mono fun s hs ↦ hs.1)
    obtain ⟨s₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hgv
    have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (τ - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint : IntervalIntegrable (fun s ↦ s ^ (τ - 1) * g (v s)) volume 0 t :=
      hrpow.mul_continuousOn (by rwa [uIcc_of_le ht.le])
    have hlow : ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s₀) ≤
        ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s) :=
      intervalIntegral.integral_mono_on ht.le (hrpow.mul_const _) hint fun s hs ↦
        mul_le_mul_of_nonneg_left (hmin hs) (Real.rpow_nonneg hs.1 _)
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < τ - 1)),
      sub_add_cancel, Real.zero_rpow hτ.ne', sub_zero] at hlow
    have hpos : 0 < t ^ τ / τ * g (v s₀) := by
      have := hg_pos (v s₀); positivity
    linarith
  have hJ_deriv : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s))
      (r ^ (τ - 1) * g (v r)) r := by
    have hcont_ioi : ContinuousOn (fun s ↦ s ^ (τ - 1) * g (v s)) (Ioi 0) := by
      refine ContinuousOn.mul ?_
        (hg_cont.comp_continuousOn (hc1.continuousOn.mono Ioi_subset_Ici_self))
      intro s hs
      exact (Real.continuousAt_rpow_const s (τ - 1) (Or.inl hs.ne')).continuousWithinAt
    have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (τ - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint : IntervalIntegrable (fun s ↦ s ^ (τ - 1) * g (v s)) volume 0 r :=
      hrpow.mul_continuousOn (by
        rw [uIcc_of_le hr.le]
        exact hg_cont.comp_continuousOn (hc1.continuousOn.mono fun s hs ↦ hs.1))
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hcont_ioi.stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hcont_ioi.continuousAt (isOpen_Ioi.mem_nhds hr))
  have hpow_eq : (fun t ↦ (deriv v t) ^ θ * t ^ (q * θ)) =ᶠ[𝓝 r]
      (fun t ↦ C ^ θ * ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s)) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hr, fun t ht ↦ ?_⟩
    have hJt := hint_pos t ht
    have hrq_nn : 0 ≤ t ^ (-q) := Real.rpow_nonneg ht.le _
    dsimp only
    rw [(hpt t ht).1, cauchyRHS_def]
    rw [Real.mul_rpow (mul_nonneg hC.le hrq_nn) (Real.rpow_nonneg hJt.le _),
      Real.mul_rpow hC.le hrq_nn,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hJt.le, one_div_mul_cancel hθ.ne', Real.rpow_one]
    have hcancel : t ^ (-q * θ) * t ^ (q * θ) = 1 := by
      rw [← Real.rpow_add ht, show -q * θ + q * θ = 0 by ring, Real.rpow_zero]
    calc C ^ θ * t ^ (-q * θ) * (∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s)) * t ^ (q * θ)
        = C ^ θ * (∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s)) *
            (t ^ (-q * θ) * t ^ (q * θ)) := by ring
      _ = C ^ θ * ∫ s in (0 : ℝ)..t, s ^ (τ - 1) * g (v s) := by rw [hcancel, mul_one]
  have hLHS : HasDerivAt (fun t ↦ (deriv v t) ^ θ * t ^ (q * θ))
      ((deriv (deriv v) r * θ * (deriv v r) ^ (θ - 1)) * r ^ (q * θ) +
        (deriv v r) ^ θ * (q * θ * r ^ (q * θ - 1))) r := by
    have h1 := hdv_deriv.rpow_const (p := θ) (Or.inl hdv_pos.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (q * θ)) (q * θ * r ^ (q * θ - 1)) r := by
      simpa [one_mul] using (hasDerivAt_id r).rpow_const (p := q * θ) (Or.inl hr.ne')
    exact h1.mul h2
  have hRHS := hJ_deriv.const_mul (C ^ θ)
  have heq := (hLHS.congr_of_eventuallyEq hpow_eq.symm).unique hRHS
  have hrqθ_pos : 0 < r ^ (q * θ) := Real.rpow_pos_of_pos hr _
  have hr_split1 : r ^ (q * θ - 1) = r ^ (q * θ) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  have hr_split2 : r ^ (τ - 1) / r ^ (q * θ) = r ^ (τ - q * θ - 1) := by
    rw [← Real.rpow_sub hr]; congr 1; ring
  have hdiv : ((deriv (deriv v) r * θ * (deriv v r) ^ (θ - 1)) * r ^ (q * θ) +
      (deriv v r) ^ θ * (q * θ * (r ^ (q * θ) / r))) / (θ * r ^ (q * θ)) =
      (C ^ θ * (r ^ (τ - 1) * g (v r))) / (θ * r ^ (q * θ)) := by
    rw [← hr_split1, heq]
  have hL : ((deriv (deriv v) r * θ * (deriv v r) ^ (θ - 1)) * r ^ (q * θ) +
      (deriv v r) ^ θ * (q * θ * (r ^ (q * θ) / r))) / (θ * r ^ (q * θ)) =
      deriv (deriv v) r * (deriv v r) ^ (θ - 1) + (q / r) * (deriv v r) ^ θ := by
    field_simp [hθ.ne', hrqθ_pos.ne', hr.ne']
  have hR : (C ^ θ * (r ^ (τ - 1) * g (v r))) / (θ * r ^ (q * θ)) =
      (C ^ θ / θ) * r ^ (τ - q * θ - 1) * g (v r) := by
    rw [← hr_split2]
    field_simp [hθ.ne', hrqθ_pos.ne']
  linarith

private lemma entire_strictMonoOn {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hsol : IsEntireCauchySol C q τ θ a g v) :
    StrictMonoOn v (Ici 0) := by
  rw [isEntireCauchySol_def] at hsol
  exact strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hsol.1.continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx
    exact (hsol.2.2.2.2 x hx).2.1

private lemma entire_deriv_strictMonoOn {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hsol : IsEntireCauchySol C q τ θ a g v) :
    StrictMonoOn (deriv v) (Ioi 0) := by
  rw [isEntireCauchySol_def] at hsol
  obtain ⟨_, hc2, _, _, hpt⟩ := hsol
  have hd_c1 := contDiffOn_derivWithin_Ioi_of_two hc2
  have hd_cont : ContinuousOn (deriv v) (Ioi 0) :=
    hd_c1.continuousOn.congr fun r hr ↦ (derivWithin_of_isOpen isOpen_Ioi hr).symm
  exact strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hd_cont fun x hx ↦ by
    rw [interior_Ioi] at hx
    exact (hpt x hx).2.2

private lemma integral_pos_of_continuous_pos_cl {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) {a b : ℝ} (hab : a < b) :
    0 < ∫ s in a..b, g s := by
  obtain ⟨s₀, _, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hg_cont.continuousOn
  have hlow : ∫ _ in a..b, g s₀ ≤ ∫ s in a..b, g s :=
    intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume))
      (hg_cont.intervalIntegrable a b) (fun s hs ↦ hmin hs)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hpos : 0 < (b - a) * g s₀ := mul_pos (sub_pos.mpr hab) (hg_pos s₀)
  linarith

private lemma koIntegrand_pos_cl {θ : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) {t : ℝ} (ht : 0 < t) :
    0 < koIntegrand θ g t := by
  rw [koIntegrand_def]
  exact Real.rpow_pos_of_pos (integral_pos_of_continuous_pos_cl hg_cont hg_pos ht) _

private lemma exists_rpow_g_gt_sub {θ a : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hθ : 0 < θ) (hnotKO : ¬ SatisfiesKO θ g) :
    ∃ t₁ > max a 0, ∀ t > t₁, t - a < (g t) ^ (1 / θ) := by
  have hlim := tendsto_mul_koIntegrand_zero hg_cont hg_pos hθ hnotKO
  rw [Metric.tendsto_nhds] at hlim
  set ε : ℝ := (2 : ℝ) ^ (-(θ / (θ + 1)))
  have hε : 0 < ε := by positivity
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hlim ε hε)
  refine ⟨max T₀ (max (|a| + 1) (max a 0 + 1)), by
    have : max a 0 < max a 0 + 1 := by linarith
    exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_right _ _)), fun t ht ↦ ?_⟩
  have ht_T₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht.le
  have ht_a : |a| + 1 < t := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht_pos : 0 < t := by linarith [abs_nonneg a]
  have hsmall := hT₀ t ht_T₀
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg ht_pos.le (koIntegrand_pos_cl hg_cont hg_pos ht_pos).le)] at hsmall
  have hko_pos : 0 < t * koIntegrand θ g t :=
    mul_pos ht_pos (koIntegrand_pos_cl hg_cont hg_pos ht_pos)
  have hpow_gt : (2 : ℝ) ^ θ < (t * koIntegrand θ g t) ^ (-(θ + 1)) := by
    have h1 := Real.rpow_lt_rpow_of_neg hko_pos hsmall (show -(θ + 1) < 0 by linarith)
    have hε_pow : ε ^ (-(θ + 1)) = (2 : ℝ) ^ θ := by
      dsimp only [ε]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; field_simp [show θ + 1 ≠ 0 by linarith]
    rwa [hε_pow] at h1
  have hInt_pos : 0 < ∫ s in (0 : ℝ)..t, g s :=
    integral_pos_of_continuous_pos_cl hg_cont hg_pos ht_pos
  have hInt_le : ∫ s in (0 : ℝ)..t, g s ≤ t * g t := by
    have h := intervalIntegral.integral_mono_on ht_pos.le (hg_cont.intervalIntegrable 0 t)
      (intervalIntegrable_const (μ := volume)) fun s hs ↦ hg_mono hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h
  have hko_rewrite : (t * koIntegrand θ g t) ^ (-(θ + 1)) =
      (∫ s in (0 : ℝ)..t, g s) / t ^ (θ + 1) := by
    rw [koIntegrand_def, Real.mul_rpow ht_pos.le (Real.rpow_nonneg hInt_pos.le _),
      ← Real.rpow_mul hInt_pos.le]
    have h1 : -(1 / (θ + 1)) * -(θ + 1) = 1 := by
      field_simp [show θ + 1 ≠ 0 by linarith]
    rw [h1, Real.rpow_one, Real.rpow_neg ht_pos.le, inv_mul_eq_div]
  have hdiv_le : (∫ s in (0 : ℝ)..t, g s) / t ^ (θ + 1) ≤ g t / t ^ θ := by
    have hsplit : t ^ (θ + 1) = t * t ^ θ := by
      rw [Real.rpow_add ht_pos, Real.rpow_one, mul_comm]
    rw [hsplit]
    have h1 : (∫ s in (0 : ℝ)..t, g s) / (t * t ^ θ) ≤ (t * g t) / (t * t ^ θ) :=
      div_le_div_of_nonneg_right hInt_le (by positivity)
    have h2 : (t * g t) / (t * t ^ θ) = g t / t ^ θ := mul_div_mul_left _ _ ht_pos.ne'
    linarith
  have hgt_div : (2 : ℝ) ^ θ < g t / t ^ θ := lt_of_lt_of_le (hko_rewrite ▸ hpow_gt) hdiv_le
  have hgt_mul : (2 * t) ^ θ < g t := by
    rw [Real.mul_rpow (by norm_num) ht_pos.le]
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos ht_pos θ)).mp hgt_div
  have hgt_rpow : 2 * t < (g t) ^ (1 / θ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hgt_mul (show 0 < 1 / θ by positivity)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hθ.ne', Real.rpow_one] at h1
  have hsub_lt : t - a < 2 * t := by linarith [neg_abs_le a]
  linarith

/-- Generalized Lemma 3.1 (Remark 3.1, `JTX-Cauchy-2026.01.04.tex:611`): for any `ξ ∈ (0, 1)`
and any entire solution of (1.1) with `τ > max (θ (q - 1)) 0`, if the Keller–Osserman condition
fails, then `v''(r) (v'(r))^{θ - 1} > ξ (C^θ / θ) r^{τ - qθ - 1} g(v(r))` for all sufficiently
large `r`. -/
theorem lemma_3_1_xi {C q τ θ a ξ : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : max (θ * (q - 1)) 0 < τ)
    (hsol : IsEntireCauchySol C q τ θ a g v) (hnotKO : ¬ SatisfiesKO θ g)
    (hξ : ξ ∈ Ioo 0 1) :
    ∃ R₀ > 0, ∀ r > R₀,
      ξ * (C ^ θ / θ) * r ^ (τ - q * θ - 1) * g (v r) <
        deriv (deriv v) r * (deriv v r) ^ (θ - 1) := by
  have hτ_pos : 0 < τ := lt_of_le_of_lt (le_max_right _ _) hτ
  have hα_pos : 0 < τ - θ * (q - 1) := sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hτ)
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · refine ⟨1, one_pos, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := lt_trans one_pos hr
    have hode := cauchy_ode_identity_entire_of_pos hg_cont hg_pos hθ hC hτ_pos hsol hr_pos
    rw [zero_div, zero_mul, add_zero] at hode
    rw [hode]
    have hpos : 0 < (C ^ θ / θ) * r ^ (τ - 0 * θ - 1) * g (v r) := by
      have := hg_pos (v r); positivity
    nlinarith [hξ.2]
  obtain ⟨t₁, _, ht₁⟩ := exists_rpow_g_gt_sub (a := a) hg_cont hg_mono hg_pos hθ hnotKO
  obtain ⟨r_tilde, hr_tilde⟩ :=
    Filter.eventually_atTop.mp ((tendsto_atTop.mp (entire_cauchy_tendsto_atTop hsol)) (t₁ + 1))
  have hsol' := hsol
  rw [isEntireCauchySol_def] at hsol'
  obtain ⟨hc1, hc2, hv0, _, hpt⟩ := hsol'
  have hv_mono : StrictMonoOn v (Ici 0) := entire_strictMonoOn hsol
  have hd_mono : StrictMonoOn (deriv v) (Ioi 0) := entire_deriv_strictMonoOn hsol
  have hd_c1 := contDiffOn_derivWithin_Ioi_of_two hc2
  have hd_cont : ContinuousOn (deriv v) (Ioi 0) :=
    hd_c1.continuousOn.congr fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioi hs).symm
  have hdd_cont : ContinuousOn (deriv (deriv v)) (Ioi 0) := by
    have h0 : ContinuousOn (derivWithin (derivWithin v (Ioi 0)) (Ioi 0)) (Ioi 0) :=
      hd_c1.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl
    refine h0.congr fun s hs ↦ ?_
    have hloc : derivWithin v (Ioi 0) =ᶠ[𝓝 s] deriv v :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hs, fun u hu ↦ derivWithin_of_isOpen isOpen_Ioi hu⟩
    rw [derivWithin_of_isOpen isOpen_Ioi hs, hloc.deriv_eq]
  set c : ℝ := (1 / 2 : ℝ) ^ (1 / (θ + 1))
  have hc_pos : 0 < c := by positivity
  have hc_pow : c ^ (θ + 1) = 1 / 2 := by
    dsimp only [c]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_cancel (by linarith),
      Real.rpow_one]
  set K₁ : ℝ := max 1 ((2 : ℝ) ^ (q * θ + 1 - τ))
  have hK₁_ge : 1 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := by linarith
  set A₁ : ℝ := q * (2 * K₁ * ((θ + 1) / θ) * C ^ θ) ^ (θ / (θ + 1))
  set A₂ : ℝ := q * (2 / c) ^ θ
  set A : ℝ := A₁ + A₂
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  have hA_pos : 0 < A := by linarith
  set α : ℝ := τ - θ * (q - 1)
  have hdec : Tendsto (fun r : ℝ ↦ A * r ^ (-(α / (θ + 1)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < α / (θ + 1) by positivity)).const_mul A
  have htarget : 0 < (1 - ξ) * (C ^ θ / θ) := by
    have : 0 < 1 - ξ := sub_pos.mpr hξ.2
    positivity
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hdec.eventually (gt_mem_nhds htarget))
  refine ⟨max (max r_tilde 1) R₁, by
    exact lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_left _ _)), fun r hr ↦ ?_⟩
  have hr_gt1 : 1 < r := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr_pos : 0 < r := lt_trans one_pos hr_gt1
  have hr_rt : r_tilde ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr.le
  have hr_R₁ : R₁ ≤ r := le_trans (le_max_right _ _) hr.le
  have hv_gt : v r - a < (g (v r)) ^ (1 / θ) := ht₁ (v r) (by linarith [hr_rt, hr_tilde r hr_rt])
  have hode := cauchy_ode_identity_entire_of_pos hg_cont hg_pos hθ hC hτ_pos hsol hr_pos
  have hqr_bound : (q / r) * (deriv v r) ^ θ ≤
      A * r ^ (-(α / (θ + 1))) * r ^ (τ - q * θ - 1) * g (v r) := by
    have hvr2_gt_a : a < v (r / 2) := by
      rw [← hv0]
      exact hv_mono (a := 0) (b := r / 2) le_rfl (half_pos hr_pos).le (half_pos hr_pos)
    have hvr_diff_lt : v r - v (r / 2) < (g (v r)) ^ (1 / θ) := by linarith
    have hr2_le : r / 2 ≤ r := by linarith
    have hsub_u : uIcc (r / 2) r ⊆ Ioi 0 := fun s hs ↦ by
      rw [uIcc_of_le hr2_le] at hs; exact lt_of_lt_of_le (by linarith) hs.1
    have hftc_v : ∫ s in (r / 2)..r, deriv v s = v r - v (r / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro s hs
        have hs_pos := hsub_u hs
        exact ((hc2.differentiableOn (by norm_num) s hs_pos).differentiableAt
          (isOpen_Ioi.mem_nhds hs_pos)).hasDerivAt
      · exact (hd_cont.mono hsub_u).intervalIntegrable
    by_cases hcase : deriv v (r / 2) ≤ c * deriv v r
    · have hderiv_pow : ∀ s ∈ uIcc (r / 2) r,
          HasDerivAt (fun t ↦ (deriv v t) ^ (θ + 1))
            ((θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ) s := by
        intro s hs
        have hs_pos := hsub_u hs
        have hdv_d : HasDerivAt (deriv v) (deriv (deriv v) s) s := by
          have hloc : derivWithin v (Ioi 0) =ᶠ[𝓝 s] deriv v :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨Ioi 0, isOpen_Ioi.mem_nhds hs_pos, fun u hu ↦ derivWithin_of_isOpen isOpen_Ioi hu⟩
          exact ((hd_c1.differentiableOn one_ne_zero s hs_pos).differentiableAt
            (isOpen_Ioi.mem_nhds hs_pos)).congr_of_eventuallyEq hloc.symm |>.hasDerivAt
        have h1 := hdv_d.rpow_const (p := θ + 1) (Or.inl (hpt s hs_pos).2.1.ne')
        convert h1 using 1
        simp only [add_sub_cancel_right]
        ring
      have hcont_lhs : ContinuousOn
          (fun s ↦ (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ) (uIcc (r / 2) r) := by
        refine (continuousOn_const.mul (hdd_cont.mono hsub_u)).mul ?_
        intro s hs
        have hs_pos := hsub_u hs
        have hcont_rpow : ContinuousAt (fun x : ℝ ↦ x ^ θ) (deriv v s) :=
          Real.continuousAt_rpow_const _ θ (Or.inl (hpt s hs_pos).2.1.ne')
        exact (hcont_rpow.comp_continuousWithinAt (hd_cont s hs_pos)).mono hsub_u
      have hftc_lhs : ∫ s in (r / 2)..r, (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ =
          (deriv v r) ^ (θ + 1) - (deriv v (r / 2)) ^ (θ + 1) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_pow hcont_lhs.intervalIntegrable
      have hs_pow_bound : ∀ s ∈ Icc (r / 2) r,
          s ^ (τ - q * θ - 1) ≤ K₁ * r ^ (τ - q * θ - 1) := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs.1
        by_cases hexp : 0 ≤ τ - q * θ - 1
        · calc s ^ (τ - q * θ - 1)
              ≤ r ^ (τ - q * θ - 1) := Real.rpow_le_rpow hs_pos.le hs.2 hexp
            _ = 1 * r ^ (τ - q * θ - 1) := (one_mul _).symm
            _ ≤ K₁ * r ^ (τ - q * θ - 1) := by gcongr
        · push Not at hexp
          calc s ^ (τ - q * θ - 1)
              ≤ (r / 2) ^ (τ - q * θ - 1) :=
                Real.rpow_le_rpow_of_nonpos (by linarith) hs.1 hexp.le
            _ = (2 : ℝ) ^ (q * θ + 1 - τ) * r ^ (τ - q * θ - 1) := by
                rw [Real.div_rpow hr_pos.le (by norm_num : (0 : ℝ) ≤ 2),
                  div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
                congr 2; ring
            _ ≤ K₁ * r ^ (τ - q * θ - 1) := by
                gcongr; exact le_max_right _ _
      set M_const : ℝ := ((θ + 1) / θ) * C ^ θ * K₁ * r ^ (τ - q * θ - 1) * g (v r)
      have hint_mono : (deriv v r) ^ (θ + 1) - (deriv v (r / 2)) ^ (θ + 1) ≤
          M_const * (v r - v (r / 2)) := by
        rw [← hftc_lhs, ← hftc_v, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hr2_le hcont_lhs.intervalIntegrable
          ((hd_cont.mono hsub_u).intervalIntegrable.const_mul _) fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs.1
        have hdv_s := (hpt s hs_pos).2.1
        have hode_s := cauchy_ode_identity_entire_of_pos hg_cont hg_pos hθ hC hτ_pos hsol hs_pos
        have hq_nn : 0 ≤ (q / s) * (deriv v s) ^ θ := by positivity
        have hineq1 : deriv (deriv v) s * (deriv v s) ^ (θ - 1) ≤
            (C ^ θ / θ) * s ^ (τ - q * θ - 1) * g (v s) := by linarith
        have hpow_mul : (deriv v s) ^ (θ - 1) * deriv v s = (deriv v s) ^ θ := by
          conv_rhs => rw [show θ = (θ - 1) + 1 by ring]
          rw [Real.rpow_add hdv_s, Real.rpow_one]
        have hgv_le : g (v s) ≤ g (v r) := hg_mono (by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · exact le_rfl
          · exact (hv_mono hs_pos.le hr_pos.le hlt).le)
        have hsp_le := hs_pow_bound s hs
        calc (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ
            = (θ + 1) * (deriv (deriv v) s * (deriv v s) ^ (θ - 1)) * deriv v s := by
              rw [← hpow_mul]; ring
          _ ≤ (θ + 1) * ((C ^ θ / θ) * s ^ (τ - q * θ - 1) * g (v s)) * deriv v s := by
              gcongr
          _ ≤ (θ + 1) * ((C ^ θ / θ) * (K₁ * r ^ (τ - q * θ - 1)) * g (v r)) * deriv v s := by
              have := hg_pos (v s); gcongr
          _ = M_const * deriv v s := by dsimp only [M_const]; ring
      have hlhs_ge : (1 / 2) * (deriv v r) ^ (θ + 1) ≤
          (deriv v r) ^ (θ + 1) - (deriv v (r / 2)) ^ (θ + 1) := by
        have hdv_r := (hpt r hr_pos).2.1
        have hdv_r2 := (hpt (r / 2) (half_pos hr_pos)).2.1
        have hpow_le : (deriv v (r / 2)) ^ (θ + 1) ≤ (1 / 2) * (deriv v r) ^ (θ + 1) := by
          calc (deriv v (r / 2)) ^ (θ + 1)
              ≤ (c * deriv v r) ^ (θ + 1) := Real.rpow_le_rpow hdv_r2.le hcase (by linarith)
            _ = c ^ (θ + 1) * (deriv v r) ^ (θ + 1) := Real.mul_rpow hc_pos.le hdv_r.le
            _ = (1 / 2) * (deriv v r) ^ (θ + 1) := by rw [hc_pow]
        linarith
      have hdv_pow_le : (deriv v r) ^ (θ + 1) ≤
          (2 * K₁ * ((θ + 1) / θ) * C ^ θ) * r ^ (τ - q * θ - 1) * (g (v r)) ^ ((θ + 1) / θ) := by
        have hgvr_pos : 0 < g (v r) := hg_pos (v r)
        have hprod : g (v r) * (g (v r)) ^ (1 / θ) = (g (v r)) ^ ((θ + 1) / θ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (g (v r))]
          rw [← Real.rpow_add hgvr_pos]
          congr 1; field_simp [hθ.ne']
        have hM_nn : 0 ≤ M_const := by dsimp only [M_const]; positivity
        have h1 : M_const * (v r - v (r / 2)) ≤ M_const * (g (v r)) ^ (1 / θ) :=
          mul_le_mul_of_nonneg_left hvr_diff_lt.le hM_nn
        have h2 : 2 * (M_const * (g (v r)) ^ (1 / θ)) =
            (2 * K₁ * ((θ + 1) / θ) * C ^ θ) * r ^ (τ - q * θ - 1) *
              (g (v r)) ^ ((θ + 1) / θ) := by
          dsimp only [M_const]
          rw [← hprod]; ring
        linarith
      have hdv_r := (hpt r hr_pos).2.1
      have hgvr_pos : 0 < g (v r) := hg_pos (v r)
      have hpow_θ := Real.rpow_le_rpow (Real.rpow_nonneg hdv_r.le _) hdv_pow_le
        (show 0 ≤ θ / (θ + 1) by positivity)
      rw [← Real.rpow_mul hdv_r.le, show (θ + 1) * (θ / (θ + 1)) = θ by
        field_simp [show θ + 1 ≠ 0 by linarith]] at hpow_θ
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hgvr_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_pos.le _),
        ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hgvr_pos.le,
        show (θ + 1) / θ * (θ / (θ + 1)) = 1 by field_simp [hθ.ne', show θ + 1 ≠ 0 by linarith],
        Real.rpow_one] at hpow_θ
      have hr_exp : r ^ ((τ - q * θ - 1) * (θ / (θ + 1))) / r =
          r ^ (-(α / (θ + 1))) * r ^ (τ - q * θ - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        congr 1; dsimp only [α]; field_simp [show θ + 1 ≠ 0 by linarith]; ring
      calc (q / r) * (deriv v r) ^ θ
          ≤ (q / r) * ((2 * K₁ * ((θ + 1) / θ) * C ^ θ) ^ (θ / (θ + 1)) *
              r ^ ((τ - q * θ - 1) * (θ / (θ + 1))) * g (v r)) := by gcongr
        _ = A₁ * (r ^ ((τ - q * θ - 1) * (θ / (θ + 1))) / r) * g (v r) := by
            dsimp only [A₁]; ring
        _ = A₁ * r ^ (-(α / (θ + 1))) * r ^ (τ - q * θ - 1) * g (v r) := by rw [hr_exp]; ring
        _ ≤ A * r ^ (-(α / (θ + 1))) * r ^ (τ - q * θ - 1) * g (v r) := by
            have : A₁ ≤ A := by linarith
            gcongr
    · push Not at hcase
      have hlow : (r / 2) * deriv v (r / 2) ≤ v r - v (r / 2) := by
        rw [← hftc_v]
        have h := intervalIntegral.integral_mono_on hr2_le
          (intervalIntegrable_const (μ := volume))
          (hd_cont.mono hsub_u).intervalIntegrable
          fun s hs ↦ by
            rcases eq_or_lt_of_le hs.1 with rfl | hlt
            · exact le_rfl
            · exact (hd_mono (a := r / 2) (b := s) (half_pos hr_pos)
                (lt_of_lt_of_le (half_pos hr_pos) hs.1) hlt).le
        rw [intervalIntegral.integral_const, smul_eq_mul] at h
        linarith
      have hdv_lt : deriv v r ≤ (2 / c) * r⁻¹ * (g (v r)) ^ (1 / θ) := by
        have h1 : (c * r / 2) * deriv v r < (g (v r)) ^ (1 / θ) := by nlinarith
        have hcr : 0 < c * r / 2 := by positivity
        have h2 : deriv v r < (g (v r)) ^ (1 / θ) / (c * r / 2) := (lt_div_iff₀' hcr).mpr h1
        have h3 : (g (v r)) ^ (1 / θ) / (c * r / 2) = (2 / c) * r⁻¹ * (g (v r)) ^ (1 / θ) := by
          field_simp [hc_pos.ne', hr_pos.ne']
        linarith
      have hdv_r := (hpt r hr_pos).2.1
      have hgvr_pos : 0 < g (v r) := hg_pos (v r)
      have hpow_θ := Real.rpow_le_rpow hdv_r.le hdv_lt hθ.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hgvr_pos.le _),
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hr_pos.le),
        ← Real.rpow_mul hgvr_pos.le, one_div_mul_cancel hθ.ne', Real.rpow_one,
        ← Real.rpow_neg_one, ← Real.rpow_mul hr_pos.le] at hpow_θ
      have hr_exp : r ^ (-1 * θ) / r = r ^ (-α) * r ^ (τ - q * θ - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        congr 1; dsimp only [α]; ring
      have hr_cmp : r ^ (-α) ≤ r ^ (-(α / (θ + 1))) := by
        refine Real.rpow_le_rpow_of_exponent_le hr_gt1.le ?_
        have h1 : α / (θ + 1) ≤ α := div_le_self hα_pos.le (by linarith)
        linarith
      calc (q / r) * (deriv v r) ^ θ
          ≤ (q / r) * ((2 / c) ^ θ * r ^ (-1 * θ) * g (v r)) := by gcongr
        _ = A₂ * (r ^ (-1 * θ) / r) * g (v r) := by dsimp only [A₂]; ring
        _ = A₂ * r ^ (-α) * r ^ (τ - q * θ - 1) * g (v r) := by rw [hr_exp]; ring
        _ ≤ A₂ * r ^ (-(α / (θ + 1))) * r ^ (τ - q * θ - 1) * g (v r) := by gcongr
        _ ≤ A * r ^ (-(α / (θ + 1))) * r ^ (τ - q * θ - 1) * g (v r) := by
            have : A₂ ≤ A := by linarith
            gcongr
  have hsmall_r : A * r ^ (-(α / (θ + 1))) < (1 - ξ) * (C ^ θ / θ) := hR₁ r hr_R₁
  have hpos_rhs : 0 < r ^ (τ - q * θ - 1) * g (v r) := by
    have := hg_pos (v r); positivity
  have hqr_lt : (q / r) * (deriv v r) ^ θ <
      (1 - ξ) * (C ^ θ / θ) * r ^ (τ - q * θ - 1) * g (v r) := by
    calc (q / r) * (deriv v r) ^ θ
        ≤ A * r ^ (-(α / (θ + 1))) * (r ^ (τ - q * θ - 1) * g (v r)) := by linarith
      _ < (1 - ξ) * (C ^ θ / θ) * (r ^ (τ - q * θ - 1) * g (v r)) :=
          mul_lt_mul_of_pos_right hsmall_r hpos_rhs
      _ = (1 - ξ) * (C ^ θ / θ) * r ^ (τ - q * θ - 1) * g (v r) := by ring
  linarith

/-- Lemma 3.1 (eq. (3.2), `JTX-Cauchy-2026.01.04.tex:542`): under `τ > max (θ (q - 1)) 0`, if the
Keller–Osserman condition fails then any entire solution satisfies
`v''(r) (v'(r))^{θ - 1} > (C^θ / (2θ)) r^{τ - qθ - 1} g(v(r))` for all sufficiently large `r`. -/
theorem lemma_3_1 {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : max (θ * (q - 1)) 0 < τ)
    (hsol : IsEntireCauchySol C q τ θ a g v) (hnotKO : ¬ SatisfiesKO θ g) :
    ∃ R₀ > 0, ∀ r > R₀,
      (C ^ θ / (2 * θ)) * r ^ (τ - q * θ - 1) * g (v r) <
        deriv (deriv v) r * (deriv v r) ^ (θ - 1) := by
  obtain ⟨R₀, hR₀, hbound⟩ :=
    lemma_3_1_xi (ξ := 1 / 2) hg_cont hg_mono hg_pos hq hθ hC hτ hsol hnotKO
      ⟨by norm_num, by norm_num⟩
  refine ⟨R₀, hR₀, fun r hr ↦ ?_⟩
  have h := hbound r hr
  have heq : (1 / 2 : ℝ) * (C ^ θ / θ) = C ^ θ / (2 * θ) := by ring
  rwa [heq] at h

end Papers.arxiv_2601_05550
