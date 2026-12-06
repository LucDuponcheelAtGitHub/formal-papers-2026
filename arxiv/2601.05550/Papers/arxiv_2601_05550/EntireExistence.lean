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

public import Papers.arxiv_2601_05550.CauchyLemma31
public import Papers.arxiv_2601_05550.KellerOssermanCriteria

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Entire Existence and Nonexistence for the Cauchy Problem (`arXiv:2601.05550`)

Formalizes Section 3 (regularity of entire solutions, Theorem 1.2, and Theorem 1.3). All results
are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2601_05550

private lemma integral_pos_of_continuous_pos_ee {g : ℝ → ℝ} (hg_cont : Continuous g)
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

private lemma continuousOn_shifted_ko_ee {θ a : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) :
    ContinuousOn (fun t : ℝ ↦ (∫ s in a..t, g s) ^ (-(1 / (θ + 1)))) (Ioi a) := by
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ s in a..t, g s) :=
    intervalIntegral.continuous_primitive (fun b c ↦ hg_cont.intervalIntegrable b c) a
  intro t ht
  have hpos : 0 < ∫ s in a..t, g s := integral_pos_of_continuous_pos_ee hg_cont hg_pos ht
  exact (hint_cont.continuousAt.rpow_const (Or.inl hpos.ne')).continuousWithinAt

private lemma intervalIntegrable_shifted_ko_ee {θ c b : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hθ : 0 < θ) (hcb : c ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (∫ s in c..t, g s) ^ (-(1 / (θ + 1)))) volume c b := by
  have hdom : IntervalIntegrable
      (fun t : ℝ ↦ (g c) ^ (-(1 / (θ + 1))) * (t - c) ^ (-(1 / (θ + 1)))) volume c b := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / (θ + 1)))) volume 0 (b - c) := by
      refine intervalIntegral.intervalIntegrable_rpow' ?_
      have : 1 / (θ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (t - c) ^ (-(1 / (θ + 1)))) volume c b := by
      simpa [sub_self] using h1.comp_sub_right c
    exact h2.const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (∫ s in c..t, g s) ^ (-(1 / (θ + 1))))
      (volume.restrict (uIoc c b)) := by
    have hcont := continuousOn_shifted_ko_ee (θ := θ) (a := c) hg_cont hg_pos
    have hsub : Ioc c b ⊆ Ioi c := fun t ht ↦ ht.1
    rw [uIoc_of_le hcb]
    exact (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc
  refine hdom.mono_fun hmeas ?_
  rw [uIoc_of_le hcb]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htc : 0 < t - c := sub_pos.mpr ht.1
  have hgc : 0 < g c := hg_pos c
  have hlow : g c * (t - c) ≤ ∫ s in c..t, g s := by
    have h := intervalIntegral.integral_mono_on ht.1.le intervalIntegrable_const
      (hg_cont.intervalIntegrable c t) (fun s hs ↦ hg_mono hs.1) (μ := volume)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hpos : 0 < ∫ s in c..t, g s := lt_of_lt_of_le (mul_pos hgc htc) hlow
  have hbound : (∫ s in c..t, g s) ^ (-(1 / (θ + 1))) ≤
      (g c) ^ (-(1 / (θ + 1))) * (t - c) ^ (-(1 / (θ + 1))) := by
    rw [← Real.mul_rpow hgc.le htc.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hgc htc) hlow (neg_nonpos.mpr (by positivity))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hgc.le _) (Real.rpow_nonneg htc.le _))]
  exact hbound

private lemma contDiffOn_two_Ici_of_forall_Ico {v : ℝ → ℝ}
    (hall : ∀ R > 0, ContDiffOn ℝ 2 v (Ico 0 R)) :
    ContDiffOn ℝ 2 v (Ici 0) := by
  intro x hx
  have hmem : Ico 0 (x + 1) ∈ 𝓝[Ici 0] x := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (x + 1), isOpen_Iio, show x ∈ Iio (x + 1) by simp, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩⟩
  exact (hall (x + 1) (by linarith [mem_Ici.mp hx]) x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma derivWithin_derivWithin_Ici_zero {v : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 v (Ico 0 1)) :
    derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 =
      derivWithin (derivWithin v (Ico 0 1)) (Ico 0 1) 0 := by
  have hmem : ∀ y ∈ Ico (0 : ℝ) 1, Ico (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] y := by
    intro y hy
    rw [mem_nhdsWithin]
    exact ⟨Iio 1, isOpen_Iio, hy.2, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1⟩⟩
  have hdv_eq : ∀ y ∈ Ico (0 : ℝ) 1, derivWithin v (Ici 0) y = derivWithin v (Ico 0 1) y := by
    intro y hy
    have hd : HasDerivWithinAt v (derivWithin v (Ico 0 1) y) (Ico 0 1) y :=
      (hc2.differentiableOn (by norm_num) y hy).hasDerivWithinAt
    exact (hd.mono_of_mem_nhdsWithin (hmem y hy)).derivWithin (uniqueDiffOn_Ici 0 y hy.1)
  have h2 := hc2
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 1)] at h2
  have hdd : HasDerivWithinAt (derivWithin v (Ico 0 1))
      (derivWithin (derivWithin v (Ico 0 1)) (Ico 0 1) 0) (Ico 0 1) 0 :=
    (h2.2.2.differentiableOn one_ne_zero 0 ⟨le_rfl, one_pos⟩).hasDerivWithinAt
  have hdd' : HasDerivWithinAt (derivWithin v (Ici 0))
      (derivWithin (derivWithin v (Ico 0 1)) (Ico 0 1) 0) (Ico 0 1) 0 :=
    hdd.congr hdv_eq (hdv_eq 0 ⟨le_rfl, one_pos⟩)
  exact (hdd'.mono_of_mem_nhdsWithin (hmem 0 ⟨le_rfl, one_pos⟩)).derivWithin
    (uniqueDiffOn_Ici 0 0 self_mem_Ici)

/-- Unboundedness and regularity regimes (i), (ii), (iii) for any entire solution of (1.1) under
`q * θ < τ`. -/
theorem entire_cauchy_regularity {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hτ : q * θ < τ)
    (hsol : IsEntireCauchySol C q τ θ a g v) :
    Tendsto v atTop atTop ∧
    (θ * (q + 1) < τ →
      ContDiffOn ℝ 2 v (Ici 0) ∧ derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 = 0) ∧
    (τ = θ * (q + 1) →
      ContDiffOn ℝ 2 v (Ici 0) ∧
        derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 = C * (g a / τ) ^ (1 / θ)) ∧
    (τ < θ * (q + 1) →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < θ / (θ * (q + 1) - τ) →
        MemW2pLocPos δ (le_of_lt hδ1) v) := by
  refine ⟨entire_cauchy_tendsto_atTop hsol, ?_, ?_, ?_⟩
  · intro hgt
    have hall : ∀ R > 0, ContDiffOn ℝ 2 v (Ico 0 R) := fun R hR ↦
      (cauchy_reg_gt hg_cont hg_pos hq hθ hτ (isCauchySolOn_of_isEntireCauchySol hsol hR) hgt).1
    have h1 := cauchy_reg_gt hg_cont hg_pos hq hθ hτ
      (isCauchySolOn_of_isEntireCauchySol hsol one_pos) hgt
    exact ⟨contDiffOn_two_Ici_of_forall_Ico hall,
      (derivWithin_derivWithin_Ici_zero h1.1).trans h1.2⟩
  · intro heq
    have hall : ∀ R > 0, ContDiffOn ℝ 2 v (Ico 0 R) := fun R hR ↦
      (cauchy_reg_eq hg_cont hg_pos hq hθ hτ (isCauchySolOn_of_isEntireCauchySol hsol hR) heq).1
    have h1 := cauchy_reg_eq hg_cont hg_pos hq hθ hτ
      (isCauchySolOn_of_isEntireCauchySol hsol one_pos) heq
    exact ⟨contDiffOn_two_Ici_of_forall_Ico hall,
      (derivWithin_derivWithin_Ici_zero h1.1).trans h1.2⟩
  · intro hlt δ hδ1 hδ2
    rw [memW2pLocPos_def]
    intro R hR
    exact cauchy_reg_lt hg_cont hg_pos hq hθ hτ
      (isCauchySolOn_of_isEntireCauchySol hsol (by linarith : 0 < R + 1))
      ⟨hR, by linarith⟩ hlt hδ1 hδ2

private lemma tendsto_deriv_zero_of_isCauchySolOn {C q τ θ a R : ℝ} {g v : ℝ → ℝ}
    (hsol : IsCauchySolOn C q τ θ a g v R) :
    Tendsto (deriv v) (𝓝[>] 0) (𝓝 0) := by
  rw [isCauchySolOn_def] at hsol
  obtain ⟨hR, hc1, _, _, hd0, _⟩ := hsol
  have hcont : ContinuousOn (derivWithin v (Ico 0 R)) (Ico 0 R) :=
    hc1.continuousOn_derivWithin (uniqueDiffOn_Ico 0 R) le_rfl
  have hlim' : Tendsto (derivWithin v (Ico 0 R)) (𝓝[Ioo 0 R] 0) (𝓝 0) := by
    have h0 := (hcont 0 ⟨le_rfl, hR⟩).tendsto
    rw [hd0] at h0
    exact h0.mono_left (nhdsWithin_mono 0 Ioo_subset_Ico_self)
  have hnhds : 𝓝[Ioo 0 R] (0 : ℝ) = 𝓝[>] 0 := nhdsWithin_Ioo_eq_nhdsGT hR
  rw [hnhds] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hd : HasDerivAt v (deriv v r) r :=
    ((hc1.differentiableOn one_ne_zero r (Ioo_subset_Ico_self hr)).differentiableAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ico_self)).hasDerivAt
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 R r (Ioo_subset_Ico_self hr))

private lemma false_of_blowup_ko_bound {θ' a R Cbar : ℝ} {h v : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_pos : ∀ t, 0 < h t) (hθ' : 0 < θ')
    (hKO : SatisfiesKO θ' h) (hR : 0 < R) (hCbar : 0 ≤ Cbar)
    (hc1 : ContDiffOn ℝ 1 v (Ico 0 R)) (hv0 : v 0 = a)
    (hd_pos : ∀ r ∈ Ioo 0 R, 0 < deriv v r)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    (hbound : ∀ r ∈ Ioo 0 R,
      (∫ s in a..(v r), h s) ^ (-(1 / (θ' + 1))) * deriv v r ≤ Cbar) :
    False := by
  have hv_mono : StrictMonoOn v (Ico 0 R) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 R) hc1.continuousOn fun x hx ↦ by
      rw [interior_Ico] at hx; exact hd_pos x hx
  set r₁ : ℝ := R / 2
  have hr₁_mem : r₁ ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have hvr₁_gt : a < v r₁ := by
    rw [← hv0]; exact hv_mono ⟨le_rfl, hR⟩ (Ioo_subset_Ico_self hr₁_mem) hr₁_mem.1
  have hdiv := satisfiesKO_shifted_diverge (a := a) (t₀ := v r₁) hh_cont hh_pos hθ' hKO hvr₁_gt
  have hcomp_div : Tendsto
      (fun r : ℝ ↦ ∫ u in (v r₁)..(v r), (∫ s in a..u, h s) ^ (-(1 / (θ' + 1))))
      (𝓝[<] R) atTop := hdiv.comp hblow
  have hbd : ∀ r ∈ Ico r₁ R,
      ∫ u in (v r₁)..(v r), (∫ s in a..u, h s) ^ (-(1 / (θ' + 1))) ≤ Cbar * R := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁_mem.1 hr.1
    have hvr_ge : v r₁ ≤ v r := by
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · exact le_rfl
      · exact (hv_mono (Ioo_subset_Ico_self hr₁_mem) ⟨hr_pos.le, hr.2⟩ hlt).le
    have hsub_u : uIcc r₁ r ⊆ Ioo 0 R := by
      rw [uIcc_of_le hr.1]
      exact fun s hs ↦ ⟨lt_of_lt_of_le hr₁_mem.1 hs.1, lt_of_le_of_lt hs.2 hr.2⟩
    have hsub_v : v '' uIcc r₁ r ⊆ Ioi a := by
      rintro _ ⟨s, hs, rfl⟩
      have hs_ioo := hsub_u hs
      rw [← hv0]
      exact hv_mono ⟨le_rfl, hR⟩ (Ioo_subset_Ico_self hs_ioo) hs_ioo.1
    have hdv_cont : ContinuousOn (deriv v) (uIcc r₁ r) := by
      have h1 : ContinuousOn (derivWithin v (Ico 0 R)) (Ico 0 R) :=
        hc1.continuousOn_derivWithin (uniqueDiffOn_Ico 0 R) le_rfl
      refine (h1.mono (hsub_u.trans Ioo_subset_Ico_self)).congr fun s hs ↦ ?_
      have hs_ioo := hsub_u hs
      have hd : HasDerivAt v (deriv v s) s :=
        ((hc1.differentiableOn one_ne_zero s (Ioo_subset_Ico_self hs_ioo)).differentiableAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs_ioo) Ioo_subset_Ico_self)).hasDerivAt
      exact (hd.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico 0 R s (Ioo_subset_Ico_self hs_ioo))).symm
    have hsubst := intervalIntegral.integral_comp_mul_deriv'
      (a := r₁) (b := r) (f := v) (f' := deriv v)
      (g := fun u : ℝ ↦ (∫ s in a..u, h s) ^ (-(1 / (θ' + 1))))
      (fun s hs ↦ ((hc1.differentiableOn one_ne_zero s
        (Ioo_subset_Ico_self (hsub_u hs))).differentiableAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hsub_u hs))
          Ioo_subset_Ico_self)).hasDerivAt)
      hdv_cont
      ((continuousOn_shifted_ko_ee (θ := θ') (a := a) hh_cont hh_pos).mono fun u hu ↦ by
        obtain ⟨s, hs, rfl⟩ := hu
        have hs_ioo := hsub_u hs
        rw [← hv0]
        exact hv_mono ⟨le_rfl, hR⟩ (Ioo_subset_Ico_self hs_ioo) hs_ioo.1)
    dsimp only [Function.comp_def] at hsubst
    rw [← hsubst]
    have hint_lhs : IntervalIntegrable
        (fun s ↦ (∫ t in a..(v s), h t) ^ (-(1 / (θ' + 1))) * deriv v s) volume r₁ r := by
      have h1 : ContinuousOn (fun s ↦ (∫ t in a..(v s), h t) ^ (-(1 / (θ' + 1)))) (uIcc r₁ r) :=
        (continuousOn_shifted_ko_ee (θ := θ') (a := a) hh_cont hh_pos).comp
          (hc1.continuousOn.mono (hsub_u.trans Ioo_subset_Ico_self))
          (fun s hs ↦ hsub_v ⟨s, hs, rfl⟩)
      exact (h1.mul hdv_cont).intervalIntegrable
    have hle := intervalIntegral.integral_mono_on hr.1 hint_lhs
      (intervalIntegrable_const (μ := volume))
      (fun s hs ↦ hbound s (hsub_u (by rwa [uIcc_of_le hr.1])))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : r - r₁ ≤ R := by linarith [hr.2, hr₁_mem.1]
    nlinarith
  have hev := (tendsto_atTop.mp hcomp_div) (Cbar * R + 1)
  have hmem : Ioo r₁ R ∈ 𝓝[<] R := Ioo_mem_nhdsLT hr₁_mem.2
  obtain ⟨r, hr_big, hr_ioo⟩ := (hev.and hmem).exists
  have hr_bd := hbd r ⟨hr_ioo.1.le, hr_ioo.2⟩
  linarith

/-- Sufficiency part of Theorem 1.2: when `τ ≥ θ * q + 1`, the Keller–Osserman condition (1.2)
implies that for every initial value `a : ℝ`, the Cauchy problem (1.1) has an entire solution. -/
theorem theorem_1_2_sufficiency {C q τ θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : θ * q + 1 ≤ τ)
    (hKO : SatisfiesKO θ g) (a : ℝ) :
    ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v := by
  have hτ_gt : q * θ < τ := by linarith
  rcases exists_maximal_cauchy_solution hg_cont hg_mono hg_pos hq hθ hC hτ_gt a with
    hex | ⟨R, v, hsol, hblow⟩
  · exact hex
  · exfalso
    have hsol' := hsol
    rw [isCauchySolOn_def] at hsol'
    obtain ⟨hR, hc1, hc2, hv0, _, hpt⟩ := hsol'
    have hv_mono : StrictMonoOn v (Ico 0 R) :=
      strictMonoOn_of_deriv_pos (convex_Ico 0 R) hc1.continuousOn fun x hx ↦ by
        rw [interior_Ico] at hx; exact (hpt x hx).2.1
    have hd_c1 : ContDiffOn ℝ 1 (derivWithin v (Ioo 0 R)) (Ioo 0 R) := by
      have h2 := hc2
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h2
      exact h2.2.2
    have hd_cont : ContinuousOn (deriv v) (Ioo 0 R) :=
      hd_c1.continuousOn.congr fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).symm
    have hdd_cont : ContinuousOn (deriv (deriv v)) (Ioo 0 R) := by
      have h0 : ContinuousOn (derivWithin (derivWithin v (Ioo 0 R)) (Ioo 0 R)) (Ioo 0 R) :=
        hd_c1.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl
      refine h0.congr fun s hs ↦ ?_
      have hloc : derivWithin v (Ioo 0 R) =ᶠ[𝓝 s] deriv v :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hs, fun u hu ↦ derivWithin_of_isOpen isOpen_Ioo hu⟩
      rw [derivWithin_of_isOpen isOpen_Ioo hs, hloc.deriv_eq]
    set K : ℝ := ((θ + 1) / θ) * C ^ θ * R ^ (τ - q * θ - 1)
    have hK_pos : 0 < K := by positivity
    have hkey : ∀ r ∈ Ioo 0 R, (deriv v r) ^ (θ + 1) ≤ K * ∫ u in a..(v r), g u := by
      intro r hr
      have hsub_le : ∀ r₀ ∈ Ioo 0 r,
          (deriv v r) ^ (θ + 1) - (deriv v r₀) ^ (θ + 1) ≤ K * ∫ u in a..(v r), g u := by
        intro r₀ hr₀
        have hsub : Icc r₀ r ⊆ Ioo 0 R :=
          fun s hs ↦ ⟨lt_of_lt_of_le hr₀.1 hs.1, lt_of_le_of_lt hs.2 hr.2⟩
        have hsub_u : uIcc r₀ r ⊆ Ioo 0 R := by
          rw [uIcc_of_le hr₀.2.le]; exact hsub
        have hderiv_pow : ∀ s ∈ uIcc r₀ r,
            HasDerivAt (fun t ↦ (deriv v t) ^ (θ + 1))
              ((θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ) s := by
          intro s hs
          have hs_ioo := hsub_u hs
          have hdv_d : HasDerivAt (deriv v) (deriv (deriv v) s) s := by
            have hloc : derivWithin v (Ioo 0 R) =ᶠ[𝓝 s] deriv v :=
              Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hs_ioo,
                  fun u hu ↦ derivWithin_of_isOpen isOpen_Ioo hu⟩
            exact ((hd_c1.differentiableOn one_ne_zero s hs_ioo).differentiableAt
              (isOpen_Ioo.mem_nhds hs_ioo)).congr_of_eventuallyEq hloc.symm |>.hasDerivAt
          have h1 := hdv_d.rpow_const (p := θ + 1) (Or.inl (hpt s hs_ioo).2.1.ne')
          convert h1 using 1
          simp only [add_sub_cancel_right]; ring
        have hcont_lhs : ContinuousOn
            (fun s ↦ (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ) (uIcc r₀ r) := by
          refine (continuousOn_const.mul (hdd_cont.mono hsub_u)).mul ?_
          intro s hs
          have hs_ioo := hsub_u hs
          have hcont_rpow : ContinuousAt (fun x : ℝ ↦ x ^ θ) (deriv v s) :=
            Real.continuousAt_rpow_const _ θ (Or.inl (hpt s hs_ioo).2.1.ne')
          exact (hcont_rpow.comp_continuousWithinAt (hd_cont s hs_ioo)).mono hsub_u
        have hftc_lhs : ∫ s in r₀..r, (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ =
            (deriv v r) ^ (θ + 1) - (deriv v r₀) ^ (θ + 1) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_pow hcont_lhs.intervalIntegrable
        have hsubst := intervalIntegral.integral_comp_mul_deriv'
          (a := r₀) (b := r) (f := v) (f' := deriv v) (g := g)
          (fun s hs ↦ ((hc2.differentiableOn (by norm_num) s
            (hsub_u hs)).differentiableAt
            (isOpen_Ioo.mem_nhds (hsub_u hs))).hasDerivAt)
          (hd_cont.mono hsub_u)
          hg_cont.continuousOn
        dsimp only [Function.comp_def] at hsubst
        have hint_rhs : IntervalIntegrable (fun s ↦ K * (g (v s) * deriv v s)) volume r₀ r := by
          have h1 : ContinuousOn (fun s ↦ g (v s)) (uIcc r₀ r) :=
            hg_cont.comp_continuousOn (hc1.continuousOn.mono (hsub_u.trans Ioo_subset_Ico_self))
          exact ((h1.mul (hd_cont.mono hsub_u)).intervalIntegrable).const_mul K
        have hineq : (deriv v r) ^ (θ + 1) - (deriv v r₀) ^ (θ + 1) ≤
            K * ∫ u in (v r₀)..(v r), g u := by
          rw [← hftc_lhs, ← hsubst, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hr₀.2.le
            hcont_lhs.intervalIntegrable hint_rhs fun s hs ↦ ?_
          have hs_ioo := hsub hs
          have hdv_s := (hpt s hs_ioo).2.1
          have hode := cauchy_ode_identity hg_cont hg_pos hq hθ hC hτ_gt hsol hs_ioo
          have hq_nn : 0 ≤ (q / s) * (deriv v s) ^ θ :=
            mul_nonneg (div_nonneg hq hs_ioo.1.le) (Real.rpow_nonneg hdv_s.le _)
          have h1 : deriv (deriv v) s * (deriv v s) ^ (θ - 1) ≤
              (C ^ θ / θ) * s ^ (τ - q * θ - 1) * g (v s) := by linarith
          have hs_le_R : s ^ (τ - q * θ - 1) ≤ R ^ (τ - q * θ - 1) :=
            Real.rpow_le_rpow hs_ioo.1.le hs_ioo.2.le (by linarith)
          have hpow_mul : (deriv v s) ^ (θ - 1) * deriv v s = (deriv v s) ^ θ := by
            conv_rhs => rw [show θ = (θ - 1) + 1 by ring]
            rw [Real.rpow_add hdv_s, Real.rpow_one]
          calc (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ
              = (θ + 1) * (deriv (deriv v) s * (deriv v s) ^ (θ - 1)) * deriv v s := by
                rw [← hpow_mul]; ring
            _ ≤ (θ + 1) * ((C ^ θ / θ) * s ^ (τ - q * θ - 1) * g (v s)) * deriv v s := by
                gcongr
            _ ≤ (θ + 1) * ((C ^ θ / θ) * R ^ (τ - q * θ - 1) * g (v s)) * deriv v s := by
                have := hg_pos (v s); gcongr
            _ = K * (g (v s) * deriv v s) := by dsimp only [K]; ring
        have hvr₀_ge : a ≤ v r₀ := by
          rw [← hv0]; exact (hv_mono ⟨le_rfl, hR⟩ ⟨hr₀.1.le, lt_trans hr₀.2 hr.2⟩ hr₀.1).le
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable a (v r₀)) (hg_cont.intervalIntegrable (v r₀) (v r))
          (μ := volume)
        have hnn : 0 ≤ ∫ u in a..(v r₀), g u :=
          intervalIntegral.integral_nonneg hvr₀_ge (fun u _ ↦ (hg_pos u).le)
        nlinarith
      have hlim_lhs : Tendsto (fun r₀ ↦ (deriv v r) ^ (θ + 1) - (deriv v r₀) ^ (θ + 1))
          (𝓝[>] 0) (𝓝 ((deriv v r) ^ (θ + 1))) := by
        have h0 := ((Real.continuous_rpow_const (show 0 ≤
          θ + 1 by linarith)).continuousAt.tendsto.comp
          (tendsto_deriv_zero_of_isCauchySolOn hsol))
        rw [Real.zero_rpow (by linarith)] at h0
        simpa [sub_zero] using tendsto_const_nhds.sub h0
      exact le_of_tendsto hlim_lhs (by
        filter_upwards [Ioo_mem_nhdsGT hr.1] with r₀ hr₀
        exact hsub_le r₀ hr₀)
    refine false_of_blowup_ko_bound hg_cont hg_pos hθ hKO hR (by positivity) hc1 hv0
      (fun r hr ↦ (hpt r hr).2.1) hblow (Cbar := K ^ (1 / (θ + 1))) ?_
    intro r hr
    have hvr_gt : a < v r := by
      rw [← hv0]; exact hv_mono ⟨le_rfl, hR⟩ (Ioo_subset_Ico_self hr) hr.1
    have hInt_pos : 0 < ∫ u in a..(v r), g u :=
      integral_pos_of_continuous_pos_ee hg_cont hg_pos hvr_gt
    have hdv_pos := (hpt r hr).2.1
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hdv_pos.le _) (hkey r hr)
      (show 0 ≤ 1 / (θ + 1) by positivity)
    rw [← Real.rpow_mul hdv_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one,
      Real.mul_rpow hK_pos.le hInt_pos.le] at h1
    have hinv : (∫ u in a..(v r), g u) ^ (-(1 / (θ + 1))) *
        (∫ u in a..(v r), g u) ^ (1 / (θ + 1)) = 1 := by
      rw [← Real.rpow_add hInt_pos, neg_add_cancel, Real.rpow_zero]
    calc (∫ u in a..(v r), g u) ^ (-(1 / (θ + 1))) * deriv v r
        ≤ (∫ u in a..(v r), g u) ^ (-(1 / (θ + 1))) *
            (K ^ (1 / (θ + 1)) * (∫ u in a..(v r), g u) ^ (1 / (θ + 1))) := by gcongr
      _ = K ^ (1 / (θ + 1)) * ((∫ u in a..(v r), g u) ^ (-(1 / (θ + 1))) *
            (∫ u in a..(v r), g u) ^ (1 / (θ + 1))) := by ring
      _ = K ^ (1 / (θ + 1)) := by rw [hinv, mul_one]

private lemma false_of_entire_not_satisfiesKO {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : max (θ * (q - 1)) 0 < τ)
    (hsol : IsEntireCauchySol C q τ θ a g v) (hnotKO : ¬ SatisfiesKO θ g) :
    False := by
  obtain ⟨R₀, hR₀_pos, hlem⟩ := lemma_3_1 hg_cont hg_mono hg_pos hq hθ hC hτ hsol hnotKO
  obtain ⟨R', hR'⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (entire_cauchy_tendsto_atTop hsol)) 1)
  set R₂ : ℝ := max (R₀ + 1) R'
  have hR₂_gt : R₀ < R₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR₂_pos : 0 < R₂ := lt_trans hR₀_pos hR₂_gt
  have hc_pos : 0 < v R₂ := lt_of_lt_of_le one_pos (hR' R₂ (le_max_right _ _))
  obtain ⟨M, hM⟩ := not_satisfiesKO_shifted_bddAbove (c := v R₂) hg_cont hg_mono hg_pos hθ
    hnotKO hc_pos
  have hsol' := hsol
  rw [isEntireCauchySol_def] at hsol'
  obtain ⟨hc1, hc2, _, _, hpt⟩ := hsol'
  have hv_mono : StrictMonoOn v (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hc1.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; exact (hpt x hx).2.1
  have hd_c1 : ContDiffOn ℝ 1 (derivWithin v (Ioi 0)) (Ioi 0) := by
    have h2 := hc2
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn] at h2
    exact h2.2.2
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
  set K₀ : ℝ := ((θ + 1) / (2 * θ)) * C ^ θ
  have hK₀_pos : 0 < K₀ := by positivity
  set μ_exp : ℝ := min (τ - q * θ - 1) 0
  have hlow_pow : ∀ r > R₂,
      K₀ * R₂ ^ (max (τ - q * θ - 1) 0) * r ^ μ_exp * ∫ u in (v R₂)..(v r), g u ≤
        (deriv v r) ^ (θ + 1) := by
    intro r hr
    have hsub : Icc R₂ r ⊆ Ioi 0 := fun s hs ↦ lt_of_lt_of_le hR₂_pos hs.1
    have hsub_u : uIcc R₂ r ⊆ Ioi 0 := by rw [uIcc_of_le hr.le]; exact hsub
    have hderiv_pow : ∀ s ∈ uIcc R₂ r,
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
      simp only [add_sub_cancel_right]; ring
    have hcont_lhs : ContinuousOn
        (fun s ↦ (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ) (uIcc R₂ r) := by
      refine (continuousOn_const.mul (hdd_cont.mono hsub_u)).mul ?_
      intro s hs
      have hs_pos := hsub_u hs
      have hcont_rpow : ContinuousAt (fun x : ℝ ↦ x ^ θ) (deriv v s) :=
        Real.continuousAt_rpow_const _ θ (Or.inl (hpt s hs_pos).2.1.ne')
      exact (hcont_rpow.comp_continuousWithinAt (hd_cont s hs_pos)).mono hsub_u
    have hftc_lhs : ∫ s in R₂..r, (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ =
        (deriv v r) ^ (θ + 1) - (deriv v R₂) ^ (θ + 1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_pow hcont_lhs.intervalIntegrable
    have hsubst := intervalIntegral.integral_comp_mul_deriv'
      (a := R₂) (b := r) (f := v) (f' := deriv v) (g := g)
      (fun s hs ↦ ((hc2.differentiableOn (by norm_num) s
        (hsub_u hs)).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub_u hs))).hasDerivAt)
      (hd_cont.mono hsub_u)
      hg_cont.continuousOn
    dsimp only [Function.comp_def] at hsubst
    set coeff : ℝ := K₀ * R₂ ^ (max (τ - q * θ - 1) 0) * r ^ μ_exp
    have hint_low : IntervalIntegrable (fun s ↦ coeff * (g (v s) * deriv v s)) volume R₂ r := by
      have h1 : ContinuousOn (fun s ↦ g (v s)) (uIcc R₂ r) :=
        hg_cont.comp_continuousOn (hc1.continuousOn.mono (hsub_u.trans Ioi_subset_Ici_self))
      exact ((h1.mul (hd_cont.mono hsub_u)).intervalIntegrable).const_mul _
    have hmono : coeff * ∫ u in (v R₂)..(v r), g u ≤
        (deriv v r) ^ (θ + 1) - (deriv v R₂) ^ (θ + 1) := by
      rw [← hftc_lhs, ← hsubst, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr.le hint_low
        hcont_lhs.intervalIntegrable fun s hs ↦ ?_
      have hs_pos := hsub hs
      have hs_gt : R₀ < s := lt_of_lt_of_le hR₂_gt hs.1
      have hdv_s := (hpt s hs_pos).2.1
      have hlem_s := hlem s hs_gt
      have hpow_mul : (deriv v s) ^ (θ - 1) * deriv v s = (deriv v s) ^ θ := by
        conv_rhs => rw [show θ = (θ - 1) + 1 by ring]
        rw [Real.rpow_add hdv_s, Real.rpow_one]
      have hs_ge : R₂ ^ (max (τ - q * θ - 1) 0) * r ^ μ_exp ≤ s ^ (τ - q * θ - 1) := by
        by_cases hexp : 0 ≤ τ - q * θ - 1
        · rw [max_eq_left hexp, show μ_exp = 0 from min_eq_right hexp, Real.rpow_zero, mul_one]
          exact Real.rpow_le_rpow hR₂_pos.le hs.1 hexp
        · push Not at hexp
          rw [max_eq_right hexp.le, Real.rpow_zero, one_mul,
            show μ_exp = τ - q * θ - 1 from min_eq_left hexp.le]
          exact Real.rpow_le_rpow_of_nonpos hs_pos hs.2 hexp.le
      calc coeff * (g (v s) * deriv v s)
          = (θ + 1) * ((C ^ θ / (2 * θ)) * (R₂ ^ (max (τ - q * θ - 1) 0) * r ^ μ_exp) *
              g (v s)) * deriv v s := by dsimp only [coeff, K₀]; ring
        _ ≤ (θ + 1) * ((C ^ θ / (2 * θ)) * s ^ (τ - q * θ - 1) * g (v s)) * deriv v s := by
            have := hg_pos (v s); gcongr
        _ ≤ (θ + 1) * (deriv (deriv v) s * (deriv v s) ^ (θ - 1)) * deriv v s := by
            have h1 : (C ^ θ / (2 * θ)) * s ^ (τ - q * θ - 1) * g (v s) ≤
                deriv (deriv v) s * (deriv v s) ^ (θ - 1) := hlem_s.le
            gcongr
        _ = (θ + 1) * deriv (deriv v) s * (deriv v s) ^ θ := by
            rw [← hpow_mul]; ring
    have hdv_R₂_nn : 0 ≤ (deriv v R₂) ^ (θ + 1) := Real.rpow_nonneg (hpt R₂ hR₂_pos).2.1.le _
    linarith
  set R₃ : ℝ := R₂ + 1
  have hR₃_gt : R₂ < R₃ := by linarith
  have hR₃_pos : 0 < R₃ := lt_trans hR₂_pos hR₃_gt
  set K₁ : ℝ := (K₀ * R₂ ^ (max (τ - q * θ - 1) 0)) ^ (1 / (θ + 1))
  have hK₁_pos : 0 < K₁ := by positivity
  have hlow_int : ∀ r ≥ R₃,
      K₁ * ∫ s in R₃..r, s ^ (μ_exp / (θ + 1)) ≤ M := by
    intro r hr
    have hsub : Icc R₃ r ⊆ Ioi 0 := fun s hs ↦ lt_of_lt_of_le hR₃_pos hs.1
    have hsub_u : uIcc R₃ r ⊆ Ioi 0 := by rw [uIcc_of_le hr]; exact hsub
    have hvr₃_gt : v R₂ < v R₃ := hv_mono hR₂_pos.le hR₃_pos.le hR₃_gt
    have hvr_ge : v R₃ ≤ v r := by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact le_rfl
      · exact (hv_mono hR₃_pos.le (lt_of_lt_of_le hR₃_pos hr).le hlt).le
    have hsubst := intervalIntegral.integral_comp_mul_deriv'
      (a := R₃) (b := r) (f := v) (f' := deriv v)
      (g := fun u : ℝ ↦ (∫ t in (v R₂)..u, g t) ^ (-(1 / (θ + 1))))
      (fun s hs ↦ ((hc2.differentiableOn (by norm_num) s
        (hsub_u hs)).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub_u hs))).hasDerivAt)
      (hd_cont.mono hsub_u)
      ((continuousOn_shifted_ko_ee (θ := θ) (a := v R₂) hg_cont hg_pos).mono fun u hu ↦ by
        obtain ⟨s, hs, rfl⟩ := hu
        rw [uIcc_of_le hr] at hs
        exact hv_mono hR₂_pos.le (hsub hs).le (lt_of_lt_of_le hR₃_gt hs.1))
    dsimp only [Function.comp_def] at hsubst
    have hInt_bd : ∫ u in (v R₃)..(v r), (∫ t in (v R₂)..u, g t) ^ (-(1 / (θ + 1))) ≤ M := by
      have hvr_ge₂ : v R₂ ≤ v r := le_trans hvr₃_gt.le hvr_ge
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_shifted_ko_ee (θ := θ) hg_cont hg_mono hg_pos hθ hvr₃_gt.le)
        ((continuousOn_shifted_ko_ee (θ := θ) (a := v R₂) hg_cont hg_pos).mono fun u hu ↦ by
          rw [uIcc_of_le hvr_ge] at hu; exact lt_of_lt_of_le hvr₃_gt hu.1).intervalIntegrable
      have hnn : 0 ≤ ∫ u in (v R₂)..(v R₃), (∫ t in (v R₂)..u, g t) ^ (-(1 / (θ + 1))) :=
        intervalIntegral.integral_nonneg hvr₃_gt.le fun u hu ↦
          Real.rpow_nonneg (intervalIntegral.integral_nonneg hu.1 (fun t _ ↦ (hg_pos t).le)) _
      linarith [hM (v r) hvr_ge₂]
    have hcont_pow : ContinuousOn (fun s : ℝ ↦ s ^ (μ_exp / (θ + 1))) (uIcc R₃ r) := by
      intro s hs
      exact (Real.continuousAt_rpow_const s _ (Or.inl (hsub_u hs).ne')).continuousWithinAt
    have hcont_rhs : ContinuousOn
        (fun s ↦ (∫ t in (v R₂)..(v s), g t) ^ (-(1 / (θ + 1))) * deriv v s) (uIcc R₃ r) := by
      have h1 : ContinuousOn (fun s ↦ (∫ t in (v R₂)..(v s), g t) ^ (-(1 / (θ + 1))))
          (uIcc R₃ r) :=
        (continuousOn_shifted_ko_ee (θ := θ) (a := v R₂) hg_cont hg_pos).comp
          (hc1.continuousOn.mono (hsub_u.trans Ioi_subset_Ici_self))
          fun s hs ↦ by
            rw [uIcc_of_le hr] at hs
            exact hv_mono hR₂_pos.le (hsub hs).le (lt_of_lt_of_le hR₃_gt hs.1)
      exact h1.mul (hd_cont.mono hsub_u)
    have hmono_int : ∫ s in R₃..r, K₁ * s ^ (μ_exp / (θ + 1)) ≤
        ∫ s in R₃..r, (∫ t in (v R₂)..(v s), g t) ^ (-(1 / (θ + 1))) * deriv v s := by
      refine intervalIntegral.integral_mono_on hr (hcont_pow.intervalIntegrable.const_mul K₁)
        hcont_rhs.intervalIntegrable fun s hs ↦ ?_
      have hs_gt : R₂ < s := lt_of_lt_of_le hR₃_gt hs.1
      have hs_pos := hsub hs
      have hvs_gt : v R₂ < v s := hv_mono hR₂_pos.le hs_pos.le hs_gt
      have hIs_pos : 0 < ∫ u in (v R₂)..(v s), g u :=
        integral_pos_of_continuous_pos_ee hg_cont hg_pos hvs_gt
      have hdv_s := (hpt s hs_pos).2.1
      have hK_prod_nn : 0 ≤ K₀ * R₂ ^ max (τ - q * θ - 1) 0 * s ^ μ_exp :=
        mul_nonneg (mul_nonneg hK₀_pos.le (Real.rpow_nonneg hR₂_pos.le _))
          (Real.rpow_nonneg hs_pos.le _)
      have hpow := Real.rpow_le_rpow (mul_nonneg hK_prod_nn hIs_pos.le) (hlow_pow s hs_gt)
        (show 0 ≤ 1 / (θ + 1) by positivity)
      rw [← Real.rpow_mul hdv_s.le, mul_one_div_cancel (by linarith), Real.rpow_one,
        Real.mul_rpow hK_prod_nn hIs_pos.le,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hs_pos.le, mul_one_div] at hpow
      have hinv : (∫ u in (v R₂)..(v s), g u) ^ (-(1 / (θ + 1))) *
          (∫ u in (v R₂)..(v s), g u) ^ (1 / (θ + 1)) = 1 := by
        rw [← Real.rpow_add hIs_pos, neg_add_cancel, Real.rpow_zero]
      calc K₁ * s ^ (μ_exp / (θ + 1))
          = (∫ u in (v R₂)..(v s), g u) ^ (-(1 / (θ + 1))) *
              (K₁ * s ^ (μ_exp / (θ + 1)) * (∫ u in (v R₂)..(v s), g u) ^ (1 / (θ + 1))) := by
            rw [show (∫ u in (v R₂)..(v s), g u) ^ (-(1 / (θ + 1))) *
              (K₁ * s ^ (μ_exp / (θ + 1)) * (∫ u in (v R₂)..(v s), g u) ^ (1 / (θ + 1))) =
              K₁ * s ^ (μ_exp / (θ + 1)) * ((∫ u in (v R₂)..(v s), g u) ^ (-(1 / (θ + 1))) *
                (∫ u in (v R₂)..(v s), g u) ^ (1 / (θ + 1))) by ring, hinv, mul_one]
        _ ≤ (∫ u in (v R₂)..(v s), g u) ^ (-(1 / (θ + 1))) * deriv v s := by
            gcongr
    rw [intervalIntegral.integral_const_mul, hsubst] at hmono_int
    linarith
  have hβ_pos : 0 < μ_exp / (θ + 1) + 1 := by
    have h1 : τ - θ * (q - 1) > 0 := sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hτ)
    have hμ_gt : -(θ + 1) < μ_exp := by
      dsimp only [μ_exp]
      exact lt_min (by linarith) (by linarith)
    have hdiv : -1 < μ_exp / (θ + 1) := by
      rw [lt_div_iff₀ (show 0 < θ + 1 by linarith)]; linarith
    linarith
  have hdiv_rhs : Tendsto (fun r : ℝ ↦ K₁ * ((r ^ (μ_exp / (θ + 1) + 1) -
      R₃ ^ (μ_exp / (θ + 1) + 1)) / (μ_exp / (θ + 1) + 1))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hK₁_pos
      (((tendsto_rpow_atTop hβ_pos).atTop_add tendsto_const_nhds).atTop_div_const hβ_pos)
  obtain ⟨r, hr_big, hr_ge⟩ :=
    ((tendsto_atTop.mp hdiv_rhs (M + 1)).and (eventually_ge_atTop R₃)).exists
  have hcalc : ∫ s in R₃..r, s ^ (μ_exp / (θ + 1)) =
      (r ^ (μ_exp / (θ + 1) + 1) - R₃ ^ (μ_exp / (θ + 1) + 1)) / (μ_exp / (θ + 1) + 1) :=
    integral_rpow (Or.inl (by linarith))
  have hbd := hlow_int r hr_ge
  rw [hcalc] at hbd
  linarith

/-- Necessity part of Theorem 1.2: when `τ ≥ θ * q + 1`, existence of an entire solution for even
a single initial value `a : ℝ` implies the Keller–Osserman condition (1.2). -/
theorem theorem_1_2_necessity {C q τ θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : θ * q + 1 ≤ τ)
    (hex : ∃ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v) :
    SatisfiesKO θ g := by
  by_contra hnotKO
  obtain ⟨a, v, hsol⟩ := hex
  have hτ_max : max (θ * (q - 1)) 0 < τ := max_lt (by nlinarith) (by nlinarith)
  exact false_of_entire_not_satisfiesKO hg_cont hg_mono hg_pos hq hθ hC hτ_max hsol hnotKO

/-- Theorem 1.2 (`arXiv:2601.05550`, L134–146): for `τ ≥ θ * q + 1`, the Cauchy problem (1.1) has
an entire solution for every initial value `a : ℝ` if and only if the Keller–Osserman condition
(1.2) holds; moreover, every entire solution is unbounded and satisfies the three regularity
regimes (i), (ii), and (iii). -/
theorem theorem_1_2 {C q τ θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C) (hτ : θ * q + 1 ≤ τ) :
    ((∀ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v) ↔ SatisfiesKO θ g) ∧
    (∀ a : ℝ, ∀ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v →
      Tendsto v atTop atTop ∧
      (θ * (q + 1) < τ →
        ContDiffOn ℝ 2 v (Ici 0) ∧ derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 = 0) ∧
      (τ = θ * (q + 1) →
        ContDiffOn ℝ 2 v (Ici 0) ∧
          derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 = C * (g a / τ) ^ (1 / θ)) ∧
      (τ < θ * (q + 1) →
        ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < θ / (θ * (q + 1) - τ) →
          MemW2pLocPos δ (le_of_lt hδ1) v)) := by
  refine ⟨⟨fun hall ↦ theorem_1_2_necessity hg_cont hg_mono hg_pos hq hθ hC hτ ⟨0, hall 0⟩,
      fun hKO a ↦ theorem_1_2_sufficiency hg_cont hg_mono hg_pos hq hθ hC hτ hKO a⟩,
    fun _ _ hsol ↦ entire_cauchy_regularity hg_cont hg_pos hq hθ (by linarith) hsol⟩

/-- Part (a) of Theorem 1.3 (for every initial value `a : ℝ`): when `θ * q < τ < q * θ + 1`, the
weighted Keller–Osserman condition (1.3) for some `ε ∈ (0, τ - θ * q)` implies that for every
`a : ℝ` there exists an entire solution of (1.1), together with regularity regimes (i), (ii), (iii)
and unboundedness. -/
theorem theorem_1_3_a {C q τ θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C)
    (hτ_lo : θ * q < τ) (hτ_hi : τ < q * θ + 1)
    (hKOw : ∃ ε ∈ Ioo 0 (τ - θ * q),
      SatisfiesKOWeighted θ ((1 - ε) / (τ - θ * q - ε)) g) (a : ℝ) :
    ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v ∧
      Tendsto v atTop atTop ∧
      (θ * (q + 1) < τ →
        ContDiffOn ℝ 2 v (Ici 0) ∧ derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 = 0) ∧
      (τ = θ * (q + 1) →
        ContDiffOn ℝ 2 v (Ici 0) ∧
          derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 = C * (g a / τ) ^ (1 / θ)) ∧
      (τ < θ * (q + 1) →
        ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < θ / (θ * (q + 1) - τ) →
          MemW2pLocPos δ (le_of_lt hδ1) v) := by
  have hτ_gt : q * θ < τ := by linarith
  rcases exists_maximal_cauchy_solution hg_cont hg_mono hg_pos hq hθ hC hτ_gt a with
    ⟨v, hsol⟩ | ⟨R, v, hsol, hblow⟩
  · exact ⟨v, hsol, entire_cauchy_regularity hg_cont hg_pos hq hθ hτ_gt hsol⟩
  · exfalso
    obtain ⟨ε, hε, hKO_ε⟩ := hKOw
    set κ : ℝ := (1 - ε) / (τ - θ * q - ε)
    set κ' : ℝ := (1 - ε) / (θ * q + 1 - τ)
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < τ - θ * q := hε.2
    have h1_sub_ε : 0 < 1 - ε := by linarith
    have hden₁ : 0 < τ - θ * q - ε := by linarith
    have hden₂ : 0 < θ * q + 1 - τ := by linarith
    have hκ_gt1 : 1 < κ := (one_lt_div hden₁).mpr (by linarith)
    have hκ'_gt1 : 1 < κ' := (one_lt_div hden₂).mpr (by linarith)
    have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ_gt1
    have hκ'_pos : 0 < κ' := lt_trans zero_lt_one hκ'_gt1
    have hconj : κ'.HolderConjugate κ := by
      rw [Real.holderConjugate_iff]
      refine ⟨hκ'_gt1, ?_⟩
      dsimp only [κ, κ']
      field_simp [h1_sub_ε.ne', hden₁.ne', hden₂.ne']
      ring
    have hexp_mul : (τ - q * θ - 1) * κ' = ε - 1 := by
      dsimp only [κ']
      field_simp [hden₂.ne']
      ring
    have hsol' := hsol
    rw [isCauchySolOn_def] at hsol'
    obtain ⟨hR, hc1, hc2, hv0, _, hpt⟩ := hsol'
    have hv_mono : StrictMonoOn v (Ico 0 R) :=
      strictMonoOn_of_deriv_pos (convex_Ico 0 R) hc1.continuousOn fun x hx ↦ by
        rw [interior_Ico] at hx; exact (hpt x hx).2.1
    have hd_c1 : ContDiffOn ℝ 1 (derivWithin v (Ioo 0 R)) (Ioo 0 R) := by
      have h2 := hc2
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at h2
      exact h2.2.2
    have hd_cont : ContinuousOn (deriv v) (Ioo 0 R) :=
      hd_c1.continuousOn.congr fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).symm
    have hdd_cont : ContinuousOn (deriv (deriv v)) (Ioo 0 R) := by
      have h0 : ContinuousOn (derivWithin (derivWithin v (Ioo 0 R)) (Ioo 0 R)) (Ioo 0 R) :=
        hd_c1.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl
      refine h0.congr fun s hs ↦ ?_
      have hloc : derivWithin v (Ioo 0 R) =ᶠ[𝓝 s] deriv v :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hs, fun u hu ↦ derivWithin_of_isOpen isOpen_Ioo hu⟩
      rw [derivWithin_of_isOpen isOpen_Ioo hs, hloc.deriv_eq]
    set p_exp : ℝ := θ + 1 / κ
    have hp_pos : 0 < p_exp := by positivity
    set K : ℝ := (p_exp / θ) * C ^ θ * (R ^ ε / ε) ^ (1 / κ')
    have hK_pos : 0 < K := by positivity
    have hgk_cont : Continuous (fun u : ℝ ↦ (g u) ^ κ) :=
      (Real.continuous_rpow_const hκ_pos.le).comp hg_cont
    have hgk_pos : ∀ u : ℝ, 0 < (g u) ^ κ := fun u ↦ Real.rpow_pos_of_pos (hg_pos u) κ
    have hkey : ∀ r ∈ Ioo 0 R,
        (deriv v r) ^ p_exp ≤ K * (∫ u in a..(v r), (g u) ^ κ) ^ (1 / κ) := by
      intro r hr
      have hsub_le : ∀ r₀ ∈ Ioo 0 r,
          (deriv v r) ^ p_exp - (deriv v r₀) ^ p_exp ≤
            K * (∫ u in a..(v r), (g u) ^ κ) ^ (1 / κ) := by
        intro r₀ hr₀
        have hsub : Icc r₀ r ⊆ Ioo 0 R :=
          fun s hs ↦ ⟨lt_of_lt_of_le hr₀.1 hs.1, lt_of_le_of_lt hs.2 hr.2⟩
        have hsub_u : uIcc r₀ r ⊆ Ioo 0 R := by rw [uIcc_of_le hr₀.2.le]; exact hsub
        have hderiv_pow : ∀ s ∈ uIcc r₀ r,
            HasDerivAt (fun t ↦ (deriv v t) ^ p_exp)
              (p_exp * deriv (deriv v) s * (deriv v s) ^ (p_exp - 1)) s := by
          intro s hs
          have hs_ioo := hsub_u hs
          have hdv_d : HasDerivAt (deriv v) (deriv (deriv v) s) s := by
            have hloc : derivWithin v (Ioo 0 R) =ᶠ[𝓝 s] deriv v :=
              Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hs_ioo,
                  fun u hu ↦ derivWithin_of_isOpen isOpen_Ioo hu⟩
            exact ((hd_c1.differentiableOn one_ne_zero s hs_ioo).differentiableAt
              (isOpen_Ioo.mem_nhds hs_ioo)).congr_of_eventuallyEq hloc.symm |>.hasDerivAt
          have h1 := hdv_d.rpow_const (p := p_exp) (Or.inl (hpt s hs_ioo).2.1.ne')
          convert h1 using 1; ring
        have hcont_lhs : ContinuousOn
            (fun s ↦ p_exp * deriv (deriv v) s * (deriv v s) ^ (p_exp - 1)) (uIcc r₀ r) := by
          refine (continuousOn_const.mul (hdd_cont.mono hsub_u)).mul ?_
          intro s hs
          have hs_ioo := hsub_u hs
          have hcont_rpow : ContinuousAt (fun x : ℝ ↦ x ^ (p_exp - 1)) (deriv v s) :=
            Real.continuousAt_rpow_const _ (p_exp - 1) (Or.inl (hpt s hs_ioo).2.1.ne')
          exact (hcont_rpow.comp_continuousWithinAt (hd_cont s hs_ioo)).mono hsub_u
        have hftc_lhs : ∫ s in r₀..r, p_exp * deriv (deriv v) s * (deriv v s) ^ (p_exp - 1) =
            (deriv v r) ^ p_exp - (deriv v r₀) ^ p_exp :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_pow hcont_lhs.intervalIntegrable
        let f₁ : ℝ → ℝ := fun s ↦ s ^ (τ - q * θ - 1)
        let f₂ : ℝ → ℝ := fun s ↦ g (v s) * (deriv v s) ^ (1 / κ)
        have hf₁_cont : ContinuousOn f₁ (Icc r₀ r) := fun s hs ↦
          (Real.continuousAt_rpow_const s _ (Or.inl (hsub hs).1.ne')).continuousWithinAt
        have hf₂_cont : ContinuousOn f₂ (Icc r₀ r) := by
          refine (hg_cont.comp_continuousOn
            (hc1.continuousOn.mono (hsub.trans Ioo_subset_Ico_self))).mul ?_
          exact (Real.continuous_rpow_const (by positivity)).comp_continuousOn (hd_cont.mono hsub)
        have hint_prod : IntervalIntegrable (fun s ↦ (p_exp / θ) * C ^ θ * (f₁ s * f₂ s))
            volume r₀ r := by
          have hmul_cont : ContinuousOn (fun s ↦ f₁ s * f₂ s) (uIcc r₀ r) := by
            rw [uIcc_of_le hr₀.2.le]; exact hf₁_cont.mul hf₂_cont
          exact hmul_cont.intervalIntegrable.const_mul _
        have hstep1 : (deriv v r) ^ p_exp - (deriv v r₀) ^ p_exp ≤
            (p_exp / θ) * C ^ θ * ∫ s in r₀..r, f₁ s * f₂ s := by
          rw [← hftc_lhs, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hr₀.2.le
            hcont_lhs.intervalIntegrable hint_prod fun s hs ↦ ?_
          have hs_ioo := hsub hs
          have hdv_s := (hpt s hs_ioo).2.1
          have hode := cauchy_ode_identity hg_cont hg_pos hq hθ hC hτ_gt hsol hs_ioo
          have hq_nn : 0 ≤ (q / s) * (deriv v s) ^ θ :=
            mul_nonneg (div_nonneg hq hs_ioo.1.le) (Real.rpow_nonneg hdv_s.le _)
          have h1 : deriv (deriv v) s * (deriv v s) ^ (θ - 1) ≤
              (C ^ θ / θ) * s ^ (τ - q * θ - 1) * g (v s) := by linarith
          have hpow_mul : (deriv v s) ^ (θ - 1) * (deriv v s) ^ (1 / κ) =
              (deriv v s) ^ (p_exp - 1) := by
            rw [← Real.rpow_add hdv_s]; congr 1; dsimp only [p_exp]; ring
          calc p_exp * deriv (deriv v) s * (deriv v s) ^ (p_exp - 1)
              = p_exp * (deriv (deriv v) s * (deriv v s) ^ (θ - 1)) * (deriv v s) ^ (1 / κ) := by
                rw [← hpow_mul]; ring
            _ ≤ p_exp * ((C ^ θ / θ) * s ^ (τ - q * θ - 1) * g (v s)) * (deriv v s) ^ (1 / κ) := by
                have : 0 ≤ (deriv v s) ^ (1 / κ) := Real.rpow_nonneg hdv_s.le _
                gcongr
            _ = (p_exp / θ) * C ^ θ * (f₁ s * f₂ s) := by dsimp only [f₁, f₂]; ring
        set μ : Measure ℝ := volume.restrict (Ioc r₀ r)
        have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
        have hf₁_lp : MemLp f₁ (ENNReal.ofReal κ') μ := by
          obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁_cont
          exact MemLp.of_bound
            ((hf₁_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M₁
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                exact hM₁ s ⟨hs.1.le, hs.2⟩)
        have hf₂_lp : MemLp f₂ (ENNReal.ofReal κ) μ := by
          obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₂_cont
          exact MemLp.of_bound
            ((hf₂_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M₂
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                exact hM₂ s ⟨hs.1.le, hs.2⟩)
        have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact Real.rpow_nonneg (lt_of_lt_of_le hr₀.1 hs.1.le).le _)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              have hs_ioo := hsub ⟨hs.1.le, hs.2⟩
              exact mul_nonneg (hg_pos _).le (Real.rpow_nonneg (hpt s hs_ioo).2.1.le _))
          hf₁_lp hf₂_lp
        simp only [μ, ← intervalIntegral.integral_of_le hr₀.2.le] at hholder
        have hf₁_pow : ∫ s in r₀..r, f₁ s ^ κ' ≤ R ^ ε / ε := by
          have heq : ∫ s in r₀..r, f₁ s ^ κ' = ∫ s in r₀..r, s ^ (ε - 1) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le hr₀.2.le] at hs
            dsimp only [f₁]
            rw [← Real.rpow_mul (hsub hs).1.le, hexp_mul]
          rw [heq, integral_rpow (Or.inl (by linarith : -1 < ε - 1)), sub_add_cancel]
          have hr_le : r ^ ε ≤ R ^ ε := Real.rpow_le_rpow hr.1.le hr.2.le hε_pos.le
          have hr₀_nn : 0 ≤ r₀ ^ ε := Real.rpow_nonneg hr₀.1.le ε
          exact div_le_div_of_nonneg_right (by linarith) hε_pos.le
        have hf₁_nn : 0 ≤ ∫ s in r₀..r, f₁ s ^ κ' :=
          intervalIntegral.integral_nonneg hr₀.2.le fun s hs ↦
            Real.rpow_nonneg (Real.rpow_nonneg (hsub hs).1.le _) _
        have hfac1 : (∫ s in r₀..r, f₁ s ^ κ') ^ (1 / κ') ≤ (R ^ ε / ε) ^ (1 / κ') :=
          Real.rpow_le_rpow hf₁_nn hf₁_pow (by positivity)
        have hf₂_pow : ∫ s in r₀..r, f₂ s ^ κ ≤ ∫ u in a..(v r), (g u) ^ κ := by
          have heq : ∫ s in r₀..r, f₂ s ^ κ = ∫ s in r₀..r, (g (v s)) ^ κ * deriv v s := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le hr₀.2.le] at hs
            have hdv_s := (hpt s (hsub hs)).2.1
            dsimp only [f₂]
            rw [Real.mul_rpow (hg_pos _).le (Real.rpow_nonneg hdv_s.le _),
              ← Real.rpow_mul hdv_s.le, one_div_mul_cancel hκ_pos.ne', Real.rpow_one]
          have hsubst := intervalIntegral.integral_comp_mul_deriv'
            (a := r₀) (b := r) (f := v) (f' := deriv v) (g := fun u ↦ (g u) ^ κ)
            (fun s hs ↦ ((hc2.differentiableOn (by norm_num) s
              (hsub_u hs)).differentiableAt
              (isOpen_Ioo.mem_nhds (hsub_u hs))).hasDerivAt)
            (hd_cont.mono hsub_u)
            hgk_cont.continuousOn
          dsimp only [Function.comp_def] at hsubst
          rw [heq, hsubst]
          have hvr₀_ge : a ≤ v r₀ := by
            rw [← hv0]; exact (hv_mono ⟨le_rfl, hR⟩ ⟨hr₀.1.le, lt_trans hr₀.2 hr.2⟩ hr₀.1).le
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hgk_cont.intervalIntegrable a (v r₀)) (hgk_cont.intervalIntegrable (v r₀) (v r))
            (μ := volume)
          have hnn : 0 ≤ ∫ u in a..(v r₀), (g u) ^ κ :=
            intervalIntegral.integral_nonneg hvr₀_ge (fun u _ ↦ (hgk_pos u).le)
          linarith
        have hf₂_nn : 0 ≤ ∫ s in r₀..r, f₂ s ^ κ := by
          refine intervalIntegral.integral_nonneg hr₀.2.le fun s hs ↦ ?_
          have hdv_s := (hpt s (hsub hs)).2.1
          exact Real.rpow_nonneg (mul_nonneg (hg_pos _).le (Real.rpow_nonneg hdv_s.le _)) _
        have hfac2 : (∫ s in r₀..r, f₂ s ^ κ) ^ (1 / κ) ≤
            (∫ u in a..(v r), (g u) ^ κ) ^ (1 / κ) :=
          Real.rpow_le_rpow hf₂_nn hf₂_pow (by positivity)
        have hmul_fac : (∫ s in r₀..r, f₁ s ^ κ') ^ (1 / κ') * (∫ s in r₀..r, f₂ s ^ κ) ^ (1 / κ) ≤
            (R ^ ε / ε) ^ (1 / κ') * (∫ u in a..(v r), (g u) ^ κ) ^ (1 / κ) :=
          mul_le_mul hfac1 hfac2 (Real.rpow_nonneg hf₂_nn _) (by positivity)
        calc (deriv v r) ^ p_exp - (deriv v r₀) ^ p_exp
            ≤ (p_exp / θ) * C ^ θ * ∫ s in r₀..r, f₁ s * f₂ s := hstep1
          _ ≤ (p_exp / θ) * C ^ θ *
                ((R ^ ε / ε) ^ (1 / κ') * (∫ u in a..(v r), (g u) ^ κ) ^ (1 / κ)) := by
              have : 0 ≤ (p_exp / θ) * C ^ θ := by positivity
              exact mul_le_mul_of_nonneg_left (le_trans hholder hmul_fac) this
          _ = K * (∫ u in a..(v r), (g u) ^ κ) ^ (1 / κ) := by dsimp only [K]; ring
      have hlim_lhs : Tendsto (fun r₀ ↦ (deriv v r) ^ p_exp - (deriv v r₀) ^ p_exp)
          (𝓝[>] 0) (𝓝 ((deriv v r) ^ p_exp)) := by
        have h0 := ((Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp
          (tendsto_deriv_zero_of_isCauchySolOn hsol))
        rw [Real.zero_rpow hp_pos.ne'] at h0
        simpa [sub_zero] using tendsto_const_nhds.sub h0
      exact le_of_tendsto hlim_lhs (by
        filter_upwards [Ioo_mem_nhdsGT hr.1] with r₀ hr₀
        exact hsub_le r₀ hr₀)
    rw [satisfiesKOWeighted_def] at hKO_ε
    refine false_of_blowup_ko_bound (θ' := κ * θ) (h := fun u ↦ (g u) ^ κ)
      hgk_cont hgk_pos (by positivity) hKO_ε hR (by positivity) hc1 hv0
      (fun r hr ↦ (hpt r hr).2.1) hblow (Cbar := K ^ (1 / p_exp)) ?_
    intro r hr
    have hvr_gt : a < v r := by
      rw [← hv0]; exact hv_mono ⟨le_rfl, hR⟩ (Ioo_subset_Ico_self hr) hr.1
    have hInt_pos : 0 < ∫ u in a..(v r), (g u) ^ κ :=
      integral_pos_of_continuous_pos_ee hgk_cont hgk_pos hvr_gt
    have hdv_pos := (hpt r hr).2.1
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hdv_pos.le _) (hkey r hr)
      (show 0 ≤ 1 / p_exp by positivity)
    rw [← Real.rpow_mul hdv_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow hK_pos.le (Real.rpow_nonneg hInt_pos.le _),
      ← Real.rpow_mul hInt_pos.le] at h1
    have hexp_eq : 1 / κ * (1 / p_exp) = 1 / (κ * θ + 1) := by
      dsimp only [p_exp]; field_simp [hκ_pos.ne', show κ * θ + 1 ≠ 0 by positivity]
    rw [hexp_eq] at h1
    have hinv : (∫ u in a..(v r), (g u) ^ κ) ^ (-(1 / (κ * θ + 1))) *
        (∫ u in a..(v r), (g u) ^ κ) ^ (1 / (κ * θ + 1)) = 1 := by
      rw [← Real.rpow_add hInt_pos, neg_add_cancel, Real.rpow_zero]
    calc (∫ u in a..(v r), (g u) ^ κ) ^ (-(1 / (κ * θ + 1))) * deriv v r
        ≤ (∫ u in a..(v r), (g u) ^ κ) ^ (-(1 / (κ * θ + 1))) *
            (K ^ (1 / p_exp) * (∫ u in a..(v r), (g u) ^ κ) ^ (1 / (κ * θ + 1))) := by gcongr
      _ = K ^ (1 / p_exp) * ((∫ u in a..(v r), (g u) ^ κ) ^ (-(1 / (κ * θ + 1))) *
            (∫ u in a..(v r), (g u) ^ κ) ^ (1 / (κ * θ + 1))) := by ring
      _ = K ^ (1 / p_exp) := by rw [hinv, mul_one]

/-- Part (b) of Theorem 1.3: when `θ * q < τ < q * θ + 1`, existence of an entire solution for
some initial value `a : ℝ` implies the Keller–Osserman condition (1.2). -/
theorem theorem_1_3_b {C q τ θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C)
    (hτ_lo : θ * q < τ) (_hτ_hi : τ < q * θ + 1)
    (hex : ∃ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v) :
    SatisfiesKO θ g := by
  by_contra hnotKO
  obtain ⟨a, v, hsol⟩ := hex
  have hτ_max : max (θ * (q - 1)) 0 < τ := max_lt (by nlinarith) (by nlinarith)
  exact false_of_entire_not_satisfiesKO hg_cont hg_mono hg_pos hq hθ hC hτ_max hsol hnotKO

/-- Theorem 1.3 (`arXiv:2601.05550`, L157–175): combined sufficiency (a) and necessity (b) for
the Cauchy problem (1.1) in the subcritical range `θ * q < τ < q * θ + 1`. -/
theorem theorem_1_3 {C q τ θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hq : 0 ≤ q) (hθ : 0 < θ) (hC : 0 < C)
    (hτ_lo : θ * q < τ) (hτ_hi : τ < q * θ + 1) :
    ((∃ ε ∈ Ioo 0 (τ - θ * q),
        SatisfiesKOWeighted θ ((1 - ε) / (τ - θ * q - ε)) g) →
      ∀ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v ∧
        Tendsto v atTop atTop ∧
        (θ * (q + 1) < τ →
          ContDiffOn ℝ 2 v (Ici 0) ∧ derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 = 0) ∧
        (τ = θ * (q + 1) →
          ContDiffOn ℝ 2 v (Ici 0) ∧
            derivWithin (derivWithin v (Ici 0)) (Ici 0) 0 = C * (g a / τ) ^ (1 / θ)) ∧
        (τ < θ * (q + 1) →
          ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < θ / (θ * (q + 1) - τ) →
            MemW2pLocPos δ (le_of_lt hδ1) v)) ∧
    ((∃ a : ℝ, ∃ v : ℝ → ℝ, IsEntireCauchySol C q τ θ a g v) → SatisfiesKO θ g) :=
  ⟨fun hKOw a ↦ theorem_1_3_a hg_cont hg_mono hg_pos hq hθ hC hτ_lo hτ_hi hKOw a,
    fun hex ↦ theorem_1_3_b hg_cont hg_mono hg_pos hq hθ hC hτ_lo hτ_hi hex⟩

end Papers.arxiv_2601_05550
