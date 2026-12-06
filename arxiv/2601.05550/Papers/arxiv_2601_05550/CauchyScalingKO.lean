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
public import Papers.arxiv_2601_05550.LocalExistence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power-Type Scaling and Keller–Osserman Evaluations (`arXiv:2601.05550`)

Formalizes power-type scaling for local blow-up solutions (Remark 6.6 / Corollary 1.2) and explicit
Keller–Osserman characterizations for truncated power, nonnegative power, and exponential
nonlinearities (Corollaries 1.1–1.2). All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2601_05550

private lemma integral_pos_of_continuous_pos_cs {g : ℝ → ℝ} (hg_cont : Continuous g)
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

private lemma continuousOn_koIntegrand_cs {θ : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) :
    ContinuousOn (koIntegrand θ g) (Ioi 0) := by
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) :=
    intervalIntegral.continuous_primitive (fun b c ↦ hg_cont.intervalIntegrable b c) 0
  intro t ht
  have hpos : 0 < ∫ s in (0 : ℝ)..t, g s := integral_pos_of_continuous_pos_cs hg_cont hg_pos ht
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ (∫ s in (0 : ℝ)..u, g s) ^ (-(1 / (θ + 1))))
      (Ioi 0) t :=
    (hint_cont.continuousAt.rpow_const (Or.inl hpos.ne')).continuousWithinAt
  exact hcont.congr (fun u _ ↦ koIntegrand_def θ g u) (koIntegrand_def θ g t)

private lemma intervalIntegrable_koIntegrand_cs {θ t₁ t₂ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    IntervalIntegrable (koIntegrand θ g) volume t₁ t₂ := by
  refine ((continuousOn_koIntegrand_cs hg_cont hg_pos).mono ?_).intervalIntegrable
  intro x hx
  have hmin : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  exact lt_of_lt_of_le hmin hx.1

/-- Power-type scaling of a local blow-up solution (Remark 6.6 / Corollary 1.2): given a local
blow-up solution `v₁` on `[0, R₁)` with `v₁(0) = 1` for `g₁(t) = (max t 1)^γ`, for every `a > 0`
the rescaled function `v_a(r) = a * v₁ (lam * r)` with `lam = a ^ ((γ - θ) / (τ - θ * q + θ))` is
a local blow-up solution on `[0, R₁ / lam)` with `v_a(0) = a`, `v_a(r) ≥ a`, and nonlinearity
`g_a(t) = (max t a)^γ` (which agrees with `t^γ` along the range of `v_a`). -/
theorem cauchy_scaling_power {C q τ θ γ R₁ a : ℝ} {v₁ : ℝ → ℝ}
    (_hq : 0 ≤ q) (hθ : 0 < θ) (_hC : 0 < C) (hτ : q * θ < τ) (ha : 0 < a)
    (hsol₁ : IsCauchySolOn C q τ θ 1 (fun t ↦ (max t 1) ^ γ) v₁ R₁)
    (hblow₁ : Tendsto v₁ (𝓝[<] R₁) atTop) :
    let lam := a ^ ((γ - θ) / (τ - θ * q + θ))
    let v_a := fun r ↦ a * v₁ (lam * r)
    IsCauchySolOn C q τ θ a (fun t ↦ (max t a) ^ γ) v_a (R₁ / lam) ∧
      Tendsto v_a (𝓝[<] (R₁ / lam)) atTop ∧
      ∀ r ∈ Ico 0 (R₁ / lam), a ≤ v_a r := by
  intro lam v_a
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos ha _
  have hsol₁' := hsol₁
  rw [isCauchySolOn_def] at hsol₁'
  obtain ⟨hR₁, hc1₁, hc2₁, hv₁0, hd₁0, hpt₁⟩ := hsol₁'
  have hv₁_mono : StrictMonoOn v₁ (Ico 0 R₁) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 R₁) hc1₁.continuousOn fun x hx ↦ by
      rw [interior_Ico] at hx; exact (hpt₁ x hx).2.1
  have hge_a : ∀ r ∈ Ico 0 (R₁ / lam), a ≤ v_a r := by
    intro r hr
    have hlamr : lam * r ∈ Ico 0 R₁ :=
      ⟨mul_nonneg hlam_pos.le hr.1, (lt_div_iff₀' hlam_pos).mp hr.2⟩
    have hv₁_ge : 1 ≤ v₁ (lam * r) := by
      rcases eq_or_lt_of_le hlamr.1 with heq | hlt
      · rw [← heq, hv₁0]
      · rw [← hv₁0]; exact (hv₁_mono ⟨le_rfl, hR₁⟩ hlamr hlt).le
    change a ≤ a * v₁ (lam * r)
    nlinarith
  have hmaps_ico : MapsTo (fun r ↦ lam * r) (Ico 0 (R₁ / lam)) (Ico 0 R₁) :=
    fun r hr ↦ ⟨mul_nonneg hlam_pos.le hr.1, (lt_div_iff₀' hlam_pos).mp hr.2⟩
  have hmaps_ioo : MapsTo (fun r ↦ lam * r) (Ioo 0 (R₁ / lam)) (Ioo 0 R₁) :=
    fun r hr ↦ ⟨mul_pos hlam_pos hr.1, (lt_div_iff₀' hlam_pos).mp hr.2⟩
  have hmul_cd : ContDiff ℝ 2 (fun r : ℝ ↦ lam * r) := contDiff_const.mul contDiff_id
  have hc1_a : ContDiffOn ℝ 1 v_a (Ico 0 (R₁ / lam)) :=
    contDiffOn_const.mul (hc1₁.comp (hmul_cd.of_le (by norm_num)).contDiffOn hmaps_ico)
  have hc2_a : ContDiffOn ℝ 2 v_a (Ioo 0 (R₁ / lam)) :=
    contDiffOn_const.mul (hc2₁.comp hmul_cd.contDiffOn hmaps_ioo)
  have hva0 : v_a 0 = a := by simp [v_a, hv₁0]
  have hda0 : derivWithin v_a (Ico 0 (R₁ / lam)) 0 = 0 := by
    have h0 : HasDerivWithinAt v₁ (derivWithin v₁ (Ico 0 R₁) 0) (Ico 0 R₁) 0 :=
      (hc1₁.differentiableOn one_ne_zero 0 ⟨le_rfl, hR₁⟩).hasDerivWithinAt
    rw [hd₁0] at h0
    have h1 : HasDerivWithinAt v₁ 0 (Ico 0 R₁) (lam * 0) := by simpa [mul_zero] using h0
    have h2 : HasDerivWithinAt (fun r ↦ lam * r) lam (Ico 0 (R₁ / lam)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun r ↦ v₁ (lam * r)) (0 * lam) (Ico 0 (R₁ / lam)) 0 :=
      HasDerivWithinAt.comp 0 h1 h2 hmaps_ico
    have h4 : HasDerivWithinAt v_a (a * (0 * lam)) (Ico 0 (R₁ / lam)) 0 := h3.const_mul a
    rw [h4.derivWithin (uniqueDiffOn_Ico 0 (R₁ / lam) 0 ⟨le_rfl, div_pos hR₁ hlam_pos⟩)]
    ring
  have hdv_a : ∀ r ∈ Ioo 0 (R₁ / lam), deriv v_a r = a * lam * deriv v₁ (lam * r) := by
    intro r hr
    have hlamr := hmaps_ioo hr
    have h1 : HasDerivAt v₁ (deriv v₁ (lam * r)) (lam * r) :=
      ((hc2₁.differentiableOn (by norm_num) (lam * r) hlamr).differentiableAt
        (isOpen_Ioo.mem_nhds hlamr)).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ lam * t) lam r := by
      simpa using (hasDerivAt_id r).const_mul lam
    have h3 : HasDerivAt v_a (a * (deriv v₁ (lam * r) * lam)) r := (h1.comp r h2).const_mul a
    rw [h3.deriv]; ring
  have hdd_a : ∀ r ∈ Ioo 0 (R₁ / lam),
      deriv (deriv v_a) r = a * lam ^ 2 * deriv (deriv v₁) (lam * r) := by
    intro r hr
    have hlamr := hmaps_ioo hr
    have hloc : deriv v_a =ᶠ[𝓝 r] fun t ↦ a * lam * deriv v₁ (lam * t) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 (R₁ / lam), isOpen_Ioo.mem_nhds hr, hdv_a⟩
    rw [hloc.deriv_eq]
    have hd₁_c1 : ContDiffOn ℝ 1 (derivWithin v₁ (Ioo 0 R₁)) (Ioo 0 R₁) := by
      have h2 := hc2₁
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h2
      exact h2.2.2
    have hd₁_deriv : HasDerivAt (deriv v₁) (deriv (deriv v₁) (lam * r)) (lam * r) := by
      have hloc₁ : derivWithin v₁ (Ioo 0 R₁) =ᶠ[𝓝 (lam * r)] deriv v₁ :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 0 R₁, isOpen_Ioo.mem_nhds hlamr, fun u hu ↦ derivWithin_of_isOpen isOpen_Ioo hu⟩
      exact ((hd₁_c1.differentiableOn one_ne_zero (lam * r) hlamr).differentiableAt
        (isOpen_Ioo.mem_nhds hlamr)).congr_of_eventuallyEq hloc₁.symm |>.hasDerivAt
    have h2 : HasDerivAt (fun t ↦ lam * t) lam r := by
      simpa using (hasDerivAt_id r).const_mul lam
    have h3 : HasDerivAt (fun t ↦ a * lam * deriv v₁ (lam * t))
        (a * lam * (deriv (deriv v₁) (lam * r) * lam)) r :=
          (hd₁_deriv.comp r h2).const_mul (a * lam)
    rw [h3.deriv]; ring
  have hsol_a : IsCauchySolOn C q τ θ a (fun t ↦ (max t a) ^ γ) v_a (R₁ / lam) := by
    rw [isCauchySolOn_def]
    refine ⟨div_pos hR₁ hlam_pos, hc1_a, hc2_a, hva0, hda0, fun r hr ↦ ?_⟩
    have hlamr := hmaps_ioo hr
    have hpt_r := hpt₁ (lam * r) hlamr
    refine ⟨?_, ?_, ?_⟩
    · rw [hdv_a r hr, hpt_r.1, cauchyRHS_def, cauchyRHS_def]
      have hint_eq : ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * (max (v_a s) a) ^ γ =
          a ^ γ * lam ^ (-τ) * ∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ := by
        have hcongr : ∫ s in (0 : ℝ)..r, s ^ (τ - 1) * (max (v_a s) a) ^ γ =
            a ^ γ * lam ^ (-(τ - 1)) *
              ∫ s in (0 : ℝ)..r, (lam * s) ^ (τ - 1) * (max (v₁ (lam * s)) 1) ^ γ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hr.1.le] at hs
          have hs_ico : s ∈ Ico 0 (R₁ / lam) := ⟨hs.1, lt_of_le_of_lt hs.2 hr.2⟩
          have hv₁_ge : 1 ≤ v₁ (lam * s) := by
            have := hge_a s hs_ico; dsimp only [v_a] at this; nlinarith
          have hva_ge : a ≤ v_a s := hge_a s hs_ico
          rw [max_eq_left hva_ge, max_eq_left hv₁_ge]
          dsimp only [v_a]
          rw [Real.mul_rpow ha.le (by linarith), Real.mul_rpow hlam_pos.le hs.1]
          have hcancel : lam ^ (-(τ - 1)) * lam ^ (τ - 1) = 1 := by
            rw [← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero]
          calc s ^ (τ - 1) * (a ^ γ * v₁ (lam * s) ^ γ)
              = a ^ γ * (lam ^ (-(τ - 1)) * lam ^ (τ - 1)) *
                  (s ^ (τ - 1) * v₁ (lam * s) ^ γ) := by rw [hcancel]; ring
            _ = a ^ γ * lam ^ (-(τ - 1)) *
                  (lam ^ (τ - 1) * s ^ (τ - 1) * v₁ (lam * s) ^ γ) := by ring
        rw [hcongr]
        have hcomp := intervalIntegral.integral_comp_mul_left
          (f := fun u : ℝ ↦ u ^ (τ - 1) * (max (v₁ u) 1) ^ γ) (a := 0) (b := r) hlam_pos.ne'
        rw [mul_zero] at hcomp
        rw [hcomp, smul_eq_mul]
        have hlam_merge : lam ^ (-(τ - 1)) * lam⁻¹ = lam ^ (-τ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]
          congr 1; ring
        calc a ^ γ * lam ^ (-(τ - 1)) *
              (lam⁻¹ * ∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ)
            = a ^ γ * (lam ^ (-(τ - 1)) * lam⁻¹) *
                ∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ := by ring
          _ = a ^ γ * lam ^ (-τ) *
                ∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ := by rw [hlam_merge]
      rw [hint_eq]
      have hInt_nn : 0 ≤ ∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ :=
        intervalIntegral.integral_nonneg hlamr.1.le fun u hu ↦
          mul_nonneg (Real.rpow_nonneg hu.1 _)
            (Real.rpow_nonneg (by linarith [le_max_right (v₁ u) 1]) _)
      rw [Real.mul_rpow (by positivity) hInt_nn,
        Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hlam_pos.le _),
        ← Real.rpow_mul ha.le, ← Real.rpow_mul hlam_pos.le,
        Real.mul_rpow hlam_pos.le hr.1.le]
      have hscale : a * lam * lam ^ (-q) = a ^ (γ * (1 / θ)) * lam ^ (-τ * (1 / θ)) := by
        have hden : τ - θ * q + θ ≠ 0 := by nlinarith
        have hlhs : a * lam * lam ^ (-q) =
            a ^ ((1 : ℝ) + (γ - θ) / (τ - θ * q + θ) +
              (γ - θ) / (τ - θ * q + θ) * (-q)) := by
          dsimp only [lam]
          rw [← Real.rpow_mul ha.le, mul_assoc, ← Real.rpow_add ha]
          conv_lhs =>
            lhs
            rw [← Real.rpow_one a]
          rw [← Real.rpow_add ha]
          congr 1; ring
        have hrhs : a ^ (γ * (1 / θ)) * lam ^ (-τ * (1 / θ)) =
            a ^ (γ * (1 / θ) + (γ - θ) / (τ - θ * q + θ) * (-τ * (1 / θ))) := by
          dsimp only [lam]
          rw [← Real.rpow_mul ha.le, ← Real.rpow_add ha]
        rw [hlhs, hrhs]
        congr 1
        field_simp [hθ.ne', hden]
        ring
      calc a * lam * (C * (lam ^ (-q) * r ^ (-q)) *
              (∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ) ^ (1 / θ))
          = (a * lam * lam ^ (-q)) * C * r ^ (-q) *
              (∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ) ^ (1 / θ) := by ring
        _ = (a ^ (γ * (1 / θ)) * lam ^ (-τ * (1 / θ))) * C * r ^ (-q) *
              (∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ) ^ (1 / θ) := by
            rw [hscale]
        _ = C * r ^ (-q) * (a ^ (γ * (1 / θ)) * lam ^ (-τ * (1 / θ)) *
              (∫ u in (0 : ℝ)..(lam * r), u ^ (τ - 1) * (max (v₁ u) 1) ^ γ) ^ (1 / θ)) := by ring
    · rw [hdv_a r hr]; exact mul_pos (mul_pos ha hlam_pos) hpt_r.2.1
    · rw [hdd_a r hr]; exact mul_pos (mul_pos ha (sq_pos_of_pos hlam_pos)) hpt_r.2.2
  have hblow_a : Tendsto v_a (𝓝[<] (R₁ / lam)) atTop := by
    have hmap : Tendsto (fun r ↦ lam * r) (𝓝[<] (R₁ / lam)) (𝓝[<] R₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun r ↦ lam * r) (R₁ / lam) :=
          (continuous_const.mul continuous_id).continuousAt
        have heval : lam * (R₁ / lam) = R₁ := mul_div_cancel₀ R₁ hlam_pos.ne'
        have htend : Tendsto (fun r ↦ lam * r) (𝓝 (R₁ / lam)) (𝓝 R₁) := by
          simpa [heval] using hcont.tendsto
        exact htend.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : r < R₁ / lam)
        exact (lt_div_iff₀' hlam_pos).mp hr
    exact Filter.Tendsto.const_mul_atTop ha (hblow₁.comp hmap)
  exact ⟨hsol_a, hblow_a, hge_a⟩

/-- For `γ > θ > 0`, the truncated power nonlinearity `t ↦ (max t 1)^γ` fails the Keller–Osserman
condition (1.2). -/
theorem not_satisfiesKO_rpow_of_gt {θ γ : ℝ} (hθ : 0 < θ) (hγ : θ < γ) :
    ¬ SatisfiesKO θ (fun t ↦ (max t 1) ^ γ) := by
  have hg_cont : Continuous (fun t : ℝ ↦ (max t 1) ^ γ) := by
    refine Continuous.rpow_const (continuous_id.max continuous_const) fun t ↦ Or.inl ?_
    linarith [le_max_right t 1]
  have hg_pos : ∀ t : ℝ, 0 < (max t 1) ^ γ := fun t ↦
    Real.rpow_pos_of_pos (by linarith [le_max_right t 1]) γ
  rw [not_satisfiesKO_iff_bddAbove hg_cont hg_pos (show (0 : ℝ) < 2 by norm_num)]
  set p : ℝ := (γ + 1) / (θ + 1)
  have hγ_pos : 0 < γ + 1 := by linarith
  have hθ_pos : 0 < θ + 1 := by linarith
  have hp_gt1 : 1 < p := (one_lt_div hθ_pos).mpr (by linarith)
  have hα_pos : 0 < p - 1 := sub_pos.mpr hp_gt1
  set C₀ : ℝ := (2 * (γ + 1)) ^ (1 / (θ + 1))
  refine ⟨C₀ * (2 ^ (-(p - 1)) / (p - 1)), fun T hT ↦ ?_⟩
  have hle : ∀ t ∈ Icc (2 : ℝ) T,
      koIntegrand θ (fun s ↦ (max s 1) ^ γ) t ≤ C₀ * t ^ (-p) := by
    intro t ht
    rw [koIntegrand_def]
    have ht_ge2 : 2 ≤ t := ht.1
    have ht_pos : 0 < t := by linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 1 t) (μ := volume)
    have hnn01 : 0 ≤ ∫ s in (0 : ℝ)..1, (max s 1) ^ γ :=
      intervalIntegral.integral_nonneg zero_le_one (fun s _ ↦ (hg_pos s).le)
    have hcalc1t : ∫ s in (1 : ℝ)..t, (max s 1) ^ γ = (t ^ (γ + 1) - 1) / (γ + 1) := by
      have hcongr : ∫ s in (1 : ℝ)..t, (max s 1) ^ γ = ∫ s in (1 : ℝ)..t, s ^ γ := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith)] at hs
        rw [max_eq_left hs.1]
      rw [hcongr, integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    have htpow_ge2 : 2 ≤ t ^ (γ + 1) := by
      have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ t ^ (1 : ℝ) := by simpa using ht_ge2
      have h2 : t ^ (1 : ℝ) ≤ t ^ (γ + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_one] at h1
      exact le_trans h1 h2
    have hlow : (1 / (2 * (γ + 1))) * t ^ (γ + 1) ≤ ∫ s in (0 : ℝ)..t, (max s 1) ^ γ := by
      have : (1 / (2 * (γ + 1))) * t ^ (γ + 1) ≤ (t ^ (γ + 1) - 1) / (γ + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hγ_pos]
        nlinarith
      linarith
    have hpos_low : 0 < (1 / (2 * (γ + 1))) * t ^ (γ + 1) := by positivity
    calc (∫ s in (0 : ℝ)..t, (max s 1) ^ γ) ^ (-(1 / (θ + 1)))
        ≤ ((1 / (2 * (γ + 1))) * t ^ (γ + 1)) ^ (-(1 / (θ + 1))) :=
          Real.rpow_le_rpow_of_nonpos hpos_low hlow (neg_nonpos.mpr (by positivity))
      _ = C₀ * t ^ (-p) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
            ← Real.rpow_mul ht_pos.le, one_div, Real.inv_rpow (by positivity),
            Real.rpow_neg (by positivity), inv_inv]
          dsimp only [C₀, p]
          congr 2; ring
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ C₀ * t ^ (-p)) (uIcc 2 T) := by
    refine continuousOn_const.mul fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    exact (Real.continuousAt_rpow_const t (-p) (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on hT
    (intervalIntegrable_koIntegrand_cs hg_cont hg_pos (by norm_num) (by linarith))
    hcont_rhs.intervalIntegrable hle
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le hT]; intro h0; linarith [h0.1]⟩)] at hmono
  have hexp : -p + 1 = -(p - 1) := by ring
  rw [hexp] at hmono
  have hT_nn : 0 ≤ T ^ (-(p - 1)) := Real.rpow_nonneg (by linarith) _
  have hdiv : (T ^ (-(p - 1)) - 2 ^ (-(p - 1))) / -(p - 1) ≤ 2 ^ (-(p - 1)) / (p - 1) := by
    have heq : (T ^ (-(p - 1)) - 2 ^ (-(p - 1))) / -(p - 1) =
        (2 ^ (-(p - 1)) - T ^ (-(p - 1))) / (p - 1) := by field_simp [hα_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hα_pos.le
  have hC₀_nn : 0 ≤ C₀ := Real.rpow_nonneg (by positivity) _
  nlinarith

/-- For `0 ≤ γ ≤ θ`, the truncated power nonlinearity `t ↦ (max t 1)^γ` satisfies the
Keller–Osserman condition (1.2). -/
theorem satisfiesKO_rpow_of_le {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ θ) :
    SatisfiesKO θ (fun t ↦ (max t 1) ^ γ) := by
  have hg_cont : Continuous (fun t : ℝ ↦ (max t 1) ^ γ) := by
    refine Continuous.rpow_const (continuous_id.max continuous_const) fun t ↦ Or.inl ?_
    linarith [le_max_right t 1]
  have hg_pos : ∀ t : ℝ, 0 < (max t 1) ^ γ := fun t ↦
    Real.rpow_pos_of_pos (by linarith [le_max_right t 1]) γ
  rw [satisfiesKO_iff_exists hg_cont hg_pos]
  refine ⟨1, one_pos, ?_⟩
  set c₀ : ℝ := (2 : ℝ) ^ (-(1 / (θ + 1)))
  have hc₀_pos : 0 < c₀ := by positivity
  have hlog : Tendsto (fun T : ℝ ↦ c₀ * Real.log T) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc₀_pos Real.tendsto_log_atTop
  refine Filter.tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hinv_eq : ∫ t in (1 : ℝ)..T, t⁻¹ = Real.log T := by
    rw [integral_inv_of_pos one_pos (by linarith), div_one]
  rw [← hinv_eq, ← intervalIntegral.integral_const_mul]
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ c₀ * t⁻¹) (uIcc 1 T) := by
    refine continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦ ?_)
    rw [uIcc_of_le hT] at ht; exact (lt_of_lt_of_le one_pos ht.1).ne'
  refine intervalIntegral.integral_mono_on hT hcont_inv.intervalIntegrable
    (intervalIntegrable_koIntegrand_cs hg_cont hg_pos one_pos (by linarith)) fun t ht ↦ ?_
  rw [koIntegrand_def]
  have ht1 : 1 ≤ t := ht.1
  have ht_pos : 0 < t := by linarith
  have hInt_pos : 0 < ∫ s in (0 : ℝ)..t, (max s 1) ^ γ :=
    integral_pos_of_continuous_pos_cs hg_cont hg_pos ht_pos
  have hInt_le : ∫ s in (0 : ℝ)..t, (max s 1) ^ γ ≤ 2 * t ^ (γ + 1) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 1 t) (μ := volume)
    have h01 : ∫ s in (0 : ℝ)..1, (max s 1) ^ γ = 1 := by
      have hcongr : ∫ s in (0 : ℝ)..1, (max s 1) ^ γ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        rw [max_eq_right hs.2, Real.one_rpow]
      simp [hcongr]
    have h1t : ∫ s in (1 : ℝ)..t, (max s 1) ^ γ = (t ^ (γ + 1) - 1) / (γ + 1) := by
      have hcongr : ∫ s in (1 : ℝ)..t, (max s 1) ^ γ = ∫ s in (1 : ℝ)..t, s ^ γ := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht1] at hs
        rw [max_eq_left hs.1]
      rw [hcongr, integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    have ht_ge1 : 1 ≤ t ^ (γ + 1) := Real.one_le_rpow ht1 (by linarith)
    have hdiv_le : (t ^ (γ + 1) - 1) / (γ + 1) ≤ t ^ (γ + 1) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hexp_ge : -1 ≤ -((γ + 1) / (θ + 1)) := by
    have : (γ + 1) / (θ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hpow_mono : t ^ (-1 : ℝ) ≤ t ^ (-((γ + 1) / (θ + 1))) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hexp_ge
  calc c₀ * t⁻¹
      = c₀ * t ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    _ ≤ c₀ * t ^ (-((γ + 1) / (θ + 1))) := mul_le_mul_of_nonneg_left hpow_mono hc₀_pos.le
    _ = (2 * t ^ (γ + 1)) ^ (-(1 / (θ + 1))) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht_pos.le _),
          ← Real.rpow_mul ht_pos.le]
        dsimp only [c₀]; congr 2; ring
    _ ≤ (∫ s in (0 : ℝ)..t, (max s 1) ^ γ) ^ (-(1 / (θ + 1))) :=
        Real.rpow_le_rpow_of_nonpos hInt_pos hInt_le (neg_nonpos.mpr (by positivity))

/-- Equivalence characterization of the Keller–Osserman condition for `t ↦ (max t 1)^γ`. -/
theorem satisfiesKO_rpow_iff {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 ≤ γ) :
    SatisfiesKO θ (fun t ↦ (max t 1) ^ γ) ↔ γ ≤ θ :=
  ⟨fun h ↦ le_of_not_gt fun hgt ↦ not_satisfiesKO_rpow_of_gt hθ hgt h,
    fun hle ↦ satisfiesKO_rpow_of_le hθ hγ0 hle⟩

/-- Equivalence characterization of the weighted Keller–Osserman condition (1.3) for
`t ↦ (max t 1)^γ`: for any `κ > 0`, it holds if and only if `γ ≤ θ`. -/
theorem satisfiesKOWeighted_rpow_iff {θ κ γ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hγ0 : 0 ≤ γ) :
    SatisfiesKOWeighted θ κ (fun t ↦ (max t 1) ^ γ) ↔ γ ≤ θ := by
  rw [satisfiesKOWeighted_def]
  have hfn : (fun s : ℝ ↦ ((max s 1) ^ γ) ^ κ) = fun s ↦ (max s 1) ^ (γ * κ) := by
    funext s
    rw [← Real.rpow_mul (by linarith [le_max_right s 1])]
  rw [hfn, satisfiesKO_rpow_iff (mul_pos hκ hθ) (mul_nonneg hγ0 hκ.le)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Equivalence characterization of the Keller–Osserman condition for the nonnegative power
nonlinearity `t ↦ (max t 0)^γ` (Corollary 1.2): it holds if and only if `γ ≤ θ`. -/
theorem satisfiesKO_rpow_pos_iff {θ γ : ℝ} (hθ : 0 < θ) (hγ0 : 0 ≤ γ) :
    SatisfiesKO θ (fun t ↦ (max t 0) ^ γ) ↔ γ ≤ θ := by
  have hko_eq : ∀ t > (0 : ℝ),
      koIntegrand θ (fun s ↦ (max s 0) ^ γ) t =
        (γ + 1) ^ (1 / (θ + 1)) * t ^ (-((γ + 1) / (θ + 1))) := by
    intro t ht
    rw [koIntegrand_def]
    have hcongr : ∫ s in (0 : ℝ)..t, (max s 0) ^ γ = ∫ s in (0 : ℝ)..t, s ^ γ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.le] at hs
      rw [max_eq_left hs.1]
    rw [hcongr, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      Real.div_rpow (Real.rpow_nonneg ht.le _) (by linarith),
      div_eq_mul_inv, ← Real.rpow_neg (by linarith), neg_neg,
      ← Real.rpow_mul ht.le, mul_comm]
    congr 2; ring
  rw [satisfiesKO_def]
  constructor
  · intro hKO
    by_contra hgt
    push Not at hgt
    have hdiv := hKO 1 one_pos
    set p : ℝ := (γ + 1) / (θ + 1)
    have hp_gt1 : 1 < p := (one_lt_div (by linarith)).mpr (by linarith)
    have hα_pos : 0 < p - 1 := sub_pos.mpr hp_gt1
    set C₀ : ℝ := (γ + 1) ^ (1 / (θ + 1))
    have hbd : ∀ T ≥ (1 : ℝ),
        ∫ t in (1 : ℝ)..T, koIntegrand θ (fun s ↦ (max s 0) ^ γ) t ≤ C₀ / (p - 1) := by
      intro T hT
      have hcongr : ∫ t in (1 : ℝ)..T, koIntegrand θ (fun s ↦ (max s 0) ^ γ) t =
          C₀ * ∫ t in (1 : ℝ)..T, t ^ (-p) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT] at ht
        exact hko_eq t (lt_of_lt_of_le one_pos ht.1)
      rw [hcongr, integral_rpow (Or.inr ⟨by linarith, by
        rw [uIcc_of_le hT]; intro h0; linarith [h0.1]⟩)]
      have hexp : -p + 1 = -(p - 1) := by ring
      rw [hexp, Real.one_rpow]
      have h1 : (T ^ (-(p - 1)) - 1) / -(p - 1) = (1 - T ^ (-(p - 1))) / (p - 1) := by
        field_simp [hα_pos.ne']; ring
      rw [h1]
      have hT_nn : 0 ≤ T ^ (-(p - 1)) := Real.rpow_nonneg (by linarith) _
      have hle : (1 - T ^ (-(p - 1))) / (p - 1) ≤ 1 / (p - 1) :=
        div_le_div_of_nonneg_right (by linarith) hα_pos.le
      have hC₀_nn : 0 ≤ C₀ := Real.rpow_nonneg (by positivity) _
      calc C₀ * ((1 - T ^ (-(p - 1))) / (p - 1))
          ≤ C₀ * (1 / (p - 1)) := mul_le_mul_of_nonneg_left hle hC₀_nn
        _ = C₀ / (p - 1) := by ring
    obtain ⟨T, hTbig, hT1⟩ :=
      ((tendsto_atTop.mp hdiv (C₀ / (p - 1) + 1)).and (eventually_ge_atTop (1 : ℝ))).exists
    linarith [hbd T hT1]
  · intro hle t₀ ht₀
    set C₀ : ℝ := (γ + 1) ^ (1 / (θ + 1))
    have hC₀_pos : 0 < C₀ := by positivity
    set p : ℝ := (γ + 1) / (θ + 1)
    have hp_le1 : p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hlog : Tendsto (fun T : ℝ ↦
        (∫ t in t₀..(max t₀ 1), koIntegrand θ (fun s ↦ (max s 0) ^ γ) t) +
          C₀ * (Real.log T - Real.log (max t₀ 1))) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop _
        (Filter.Tendsto.const_mul_atTop hC₀_pos
          (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds))
    refine Filter.tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [eventually_ge_atTop (max t₀ 1)] with T hT
    set m : ℝ := max t₀ 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm_pos : 0 < m := lt_of_lt_of_le one_pos hm1
    have hcont : ∀ a b : ℝ, 0 < a → a ≤ b →
        IntervalIntegrable (koIntegrand θ (fun s ↦ (max s 0) ^ γ)) volume a b := by
      intro a b ha hab
      have hc : ContinuousOn (fun t : ℝ ↦ C₀ * t ^ (-p)) (uIcc a b) := by
        refine continuousOn_const.mul fun t ht ↦ ?_
        rw [uIcc_of_le hab] at ht
        exact (Real.continuousAt_rpow_const t (-p)
          (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
      exact hc.intervalIntegrable.congr fun t ht ↦ by
        rw [uIoc_of_le hab] at ht
        exact (hko_eq t (lt_trans ha ht.1)).symm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont t₀ m ht₀ (le_max_left _ _)) (hcont m T hm_pos hT)
    rw [← hsplit]
    have hinv_eq : ∫ t in m..T, t⁻¹ = Real.log T - Real.log m := by
      rw [integral_inv_of_pos hm_pos (lt_of_lt_of_le hm_pos hT), Real.log_div
        (lt_of_lt_of_le hm_pos hT).ne' hm_pos.ne']
    rw [← hinv_eq, ← intervalIntegral.integral_const_mul]
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ C₀ * t⁻¹) (uIcc m T) := by
      refine continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦ ?_)
      rw [uIcc_of_le hT] at ht; exact (lt_of_lt_of_le hm_pos ht.1).ne'
    have hmono := intervalIntegral.integral_mono_on hT hcont_inv.intervalIntegrable
      (hcont m T hm_pos hT) fun t ht ↦ by
        have ht1 : 1 ≤ t := le_trans hm1 ht.1
        rw [hko_eq t (lt_of_lt_of_le one_pos ht1), ← Real.rpow_neg_one]
        have hpow_le : t ^ (-1 : ℝ) ≤ t ^ (-p) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        exact mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le
    linarith

/-- Equivalence characterization of the weighted Keller–Osserman condition (1.3) for the
nonnegative power nonlinearity `t ↦ (max t 0)^γ`. -/
theorem satisfiesKOWeighted_rpow_pos_iff {θ κ γ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hγ0 : 0 ≤ γ) :
    SatisfiesKOWeighted θ κ (fun t ↦ (max t 0) ^ γ) ↔ γ ≤ θ := by
  rw [satisfiesKOWeighted_def]
  have hfn : (fun s : ℝ ↦ ((max s 0) ^ γ) ^ κ) = fun s ↦ (max s 0) ^ (γ * κ) := by
    funext s
    rw [← Real.rpow_mul (le_max_right s 0)]
  rw [hfn, satisfiesKO_rpow_pos_iff (mul_pos hκ hθ) (mul_nonneg hγ0 hκ.le)]
  constructor <;> intro h <;> nlinarith

/-- Equivalence characterization of the Keller–Osserman condition (1.2) for exponential
nonlinearities `t ↦ exp (c * t)` with `c ≥ 0` (Corollary 1.1): it holds if and only if `c = 0`. -/
theorem satisfiesKO_exp_iff {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) :
    SatisfiesKO θ (fun t ↦ Real.exp (c * t)) ↔ c = 0 := by
  have hg_cont : Continuous (fun t : ℝ ↦ Real.exp (c * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hg_pos : ∀ t : ℝ, 0 < Real.exp (c * t) := fun t ↦ Real.exp_pos _
  constructor
  · intro hKO
    by_contra hc_ne
    have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc_ne)
    set t₀ : ℝ := Real.log 2 / c + 1
    have ht₀_pos : 0 < t₀ := add_pos_of_nonneg_of_pos
      (div_nonneg (Real.log_nonneg (by norm_num)) hc_pos.le) one_pos
    have hnot : ¬ SatisfiesKO θ (fun t ↦ Real.exp (c * t)) := by
      rw [not_satisfiesKO_iff_bddAbove hg_cont hg_pos ht₀_pos]
      set α : ℝ := c / (θ + 1)
      have hα_pos : 0 < α := by positivity
      set C₀ : ℝ := (2 * c) ^ (1 / (θ + 1))
      refine ⟨C₀ * (Real.exp (-α * t₀) / α), fun T hT ↦ ?_⟩
      have hle : ∀ t ∈ Icc t₀ T,
          koIntegrand θ (fun s ↦ Real.exp (c * s)) t ≤ C₀ * Real.exp (-α * t) := by
        intro t ht
        rw [koIntegrand_def]
        have hint : ∫ s in (0 : ℝ)..t, Real.exp (c * s) = (Real.exp (c * t) - 1) / c := by
          have h := intervalIntegral.integral_comp_mul_left (f := Real.exp) (a := 0) (b := t)
            hc_pos.ne'
          rw [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul, inv_mul_eq_div] at h
          exact h
        rw [hint]
        have hct_ge : Real.log 2 ≤ c * t := by
          have h1 : Real.log 2 / c ≤ t := by linarith [ht.1]
          exact (div_le_iff₀' hc_pos).mp h1
        have hexp_ge2 : 2 ≤ Real.exp (c * t) := by
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (c * t) := Real.exp_le_exp.mpr hct_ge
        have hlow : (1 / (2 * c)) * Real.exp (c * t) ≤ (Real.exp (c * t) - 1) / c := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hc_pos]
          nlinarith
        have hpos_low : 0 < (1 / (2 * c)) * Real.exp (c * t) := by positivity
        calc ((Real.exp (c * t) - 1) / c) ^ (-(1 / (θ + 1)))
            ≤ ((1 / (2 * c)) * Real.exp (c * t)) ^ (-(1 / (θ + 1))) :=
              Real.rpow_le_rpow_of_nonpos hpos_low hlow (neg_nonpos.mpr (by positivity))
          _ = C₀ * Real.exp (-α * t) := by
              rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
                one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
                ← Real.exp_mul]
              dsimp only [C₀, α]
              congr 2; ring
      have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ C₀ * Real.exp (-α * t)) volume t₀ T :=
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).intervalIntegrable t₀ T).const_mul _
      have hmono := intervalIntegral.integral_mono_on hT
        (intervalIntegrable_koIntegrand_cs hg_cont hg_pos ht₀_pos (lt_of_lt_of_le ht₀_pos hT))
        hint_rhs hle
      rw [intervalIntegral.integral_const_mul] at hmono
      have hcalc : ∫ t in t₀..T, Real.exp (-α * t) =
          (Real.exp (-α * t₀) - Real.exp (-α * T)) / α := by
        have h := intervalIntegral.integral_comp_mul_left (f := Real.exp) (a := t₀) (b := T)
          (neg_ne_zero.mpr hα_pos.ne')
        rw [integral_exp, smul_eq_mul] at h
        rw [h]
        field_simp [hα_pos.ne']; ring
      rw [hcalc] at hmono
      have hsub_le : (Real.exp (-α * t₀) - Real.exp (-α * T)) / α ≤ Real.exp (-α * t₀) / α :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-α * T)]) hα_pos.le
      have hC₀_nn : 0 ≤ C₀ := Real.rpow_nonneg (by positivity) _
      nlinarith
    exact hnot hKO
  · rintro rfl
    rw [satisfiesKO_iff_exists hg_cont hg_pos]
    refine ⟨1, one_pos, ?_⟩
    have hpow_gt : 0 < θ / (θ + 1) := by positivity
    have hdiv : Tendsto (fun T : ℝ ↦ (T ^ (θ / (θ + 1)) - 1) / (θ / (θ + 1))) atTop atTop :=
      ((tendsto_rpow_atTop hpow_gt).atTop_add tendsto_const_nhds).atTop_div_const hpow_gt
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hcongr : ∫ t in (1 : ℝ)..T, koIntegrand θ (fun s ↦ Real.exp (0 * s)) t =
        ∫ t in (1 : ℝ)..T, t ^ (-(1 / (θ + 1))) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [koIntegrand_def]
    rw [hcongr, integral_rpow (Or.inl (by
      have : 1 / (θ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith))]
    have hexp : -(1 / (θ + 1)) + 1 = θ / (θ + 1) := by
      field_simp [show θ + 1 ≠ 0 by linarith]; ring
    rw [hexp, Real.one_rpow]

/-- Equivalence characterization of the weighted Keller–Osserman condition (1.3) for exponential
nonlinearities `t ↦ exp (c * t)` with `c ≥ 0` and `κ > 0`: it holds if and only if `c = 0`. -/
theorem satisfiesKOWeighted_exp_iff {θ κ c : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hc : 0 ≤ c) :
    SatisfiesKOWeighted θ κ (fun t ↦ Real.exp (c * t)) ↔ c = 0 := by
  rw [satisfiesKOWeighted_def]
  have hfn : (fun s : ℝ ↦ (Real.exp (c * s)) ^ κ) = fun s ↦ Real.exp ((c * κ) * s) := by
    funext s
    rw [← Real.exp_mul]
    congr 1; ring
  rw [hfn, satisfiesKO_exp_iff (mul_pos hκ hθ) (mul_nonneg hc hκ.le)]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_right hκ.ne', fun h ↦ by simp [h]⟩

end Papers.arxiv_2601_05550
