/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11311.PerronMethod
public import Papers.arxiv_2609_11311.PerronEnvelopes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Unconditional Perron Bump Regularity for Semicontinuous Envelopes

Unconditional Crandall–Ishii–Lions Perron bump stability for semicontinuous envelopes in
Fejne (`arXiv:2609.11311`, §3–§4) without assuming a priori interior continuity of the Perron
envelopes:
* `isViscositySupersol_lscEnv_of_self_bump`: the lower semicontinuous envelope $v_*$ of any bounded
  upper semicontinuous viscosity subsolution $v$ on $D_\Omega$ maximal under compactly supported
  interior Perron bumps is a viscosity supersolution in $\Omega$.
* `isViscositySubsol_uscEnv_of_self_bump`: dually, the upper semicontinuous envelope $u^*$ of a
  bounded lower semicontinuous viscosity supersolution $u$ maximal under downward interior bumps is
  a viscosity subsolution in $\Omega$.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2609_11311

section UnconditionalPerronBump

variable {n : ℕ}

private lemma exists_bump_subsol_of_strict_ineq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {v vLsc : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hv_bnd : ∀ p ∈ parabolicDomain Ω, |v p| ≤ M)
    (hv_usc : UpperSemicontinuousOn v Ω)
    (hv_sub : IsViscositySubsol α Ω 0 v)
    (hvLsc_bnd : ∀ p ∈ parabolicDomain Ω, |vLsc p| ≤ M)
    (hvLsc_lsc : LowerSemicontinuousOn vLsc (parabolicDomain Ω))
    (hvLsc_le : ∀ p ∈ parabolicDomain Ω, vLsc p ≤ v p)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (hΩ : (x₀, t₀) ∈ Ω)
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I) (hxI : (x₀, t₀) ∈ N ×ˢ I) (hsubΩ : N ×ˢ I ⊆ Ω)
    {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 1 ψ (N ×ˢ I))
    (hψ_eq : ψ (x₀, t₀) = vLsc (x₀, t₀))
    (hψ_lt : ∀ p ∈ N ×ˢ I, p ≠ (x₀, t₀) → ψ p < vLsc p)
    (hbnd_vLsc_NI : BddBelow ((fun y ↦ (patchTestFun vLsc N I ψ (y, t₀) -
      patchTestFun vLsc N I ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}))
    (hstrict_ineq :
      deriv (fun t ↦ ψ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun vLsc N I ψ) x₀ t₀ < 0) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ closure (nbhdCyl x₀ t₀ r) ⊆ N ×ˢ I ∧
      (∀ p ∈ closure (nbhdCyl x₀ t₀ r) \ nbhdCyl x₀ t₀ r, ψ p + δ ≤ v p) ∧
      IsViscositySubsol α Ω 0
        (fun p ↦ @ite _ (p ∈ nbhdCyl x₀ t₀ r) (Classical.propDecidable _)
          (max (v p) (ψ p + δ)) (v p)) := by
  classical
  have ht₀_Ioo : t₀ ∈ Set.Ioo (timeInf Ω) (timeSup Ω) :=
    (subset_spatialProj_prod_Ioo hopen hbdd hΩ).2
  obtain ⟨r_nb, hr_nb, hcb_sub_NI⟩ := exists_closed_nbhdCyl_subset hN hI hxI
  let r₀ := min r_nb (min ((t₀ - timeInf Ω) / 2) ((timeSup Ω - t₀) / 2))
  have hr₀ : 0 < r₀ := lt_min hr_nb (lt_min (half_pos (sub_pos.2 ht₀_Ioo.1))
    (half_pos (sub_pos.2 ht₀_Ioo.2)))
  let R₀ := Metric.ball x₀ r₀
  let I₀ := Set.Ioo (t₀ - r₀) (t₀ + r₀)
  have hcb₀_sub_NI : closure (nbhdCyl x₀ t₀ r₀) ⊆ N ×ˢ I := by
    rw [closure_nbhdCyl_eq x₀ t₀ hr₀]
    exact (Set.prod_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
      (Set.Icc_subset_Icc (by linarith [min_le_left r_nb (min ((t₀ - timeInf Ω) / 2)
        ((timeSup Ω - t₀) / 2))]) (by linarith [min_le_left r_nb (min ((t₀ - timeInf Ω) / 2)
        ((timeSup Ω - t₀) / 2))]))).trans hcb_sub_NI
  have hR₀I₀_sub_NI : R₀ ×ˢ I₀ ⊆ N ×ˢ I := subset_closure.trans hcb₀_sub_NI
  have hR₀I₀_sub_Ω : R₀ ×ˢ I₀ ⊆ Ω := hR₀I₀_sub_NI.trans hsubΩ
  have hIcc₀_sub_Ioo : Set.Icc (t₀ - r₀) (t₀ + r₀) ⊆ Set.Ioo (timeInf Ω) (timeSup Ω) := by
    intro s hs
    have hr1 : r₀ ≤ (t₀ - timeInf Ω) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr2 : r₀ ≤ (timeSup Ω - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hs.1, ht₀_Ioo.1], by linarith [hs.2, ht₀_Ioo.2]⟩
  have hbnd_vLsc_R₀ := bdd_diffQuot_patchTestFun_any hα0 hα1.le
    (hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hvLsc_bnd (x, t) ⟨trivial, ht⟩))
    hr₀ (Set.Ioo_subset_Icc_self ht₀_Ioo) (hψ_cd.mono hcb₀_sub_NI)
  have hlap_mono_0 : nonlocalInfLap α (patchTestFun vLsc N I ψ) x₀ t₀ ≤
      nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) x₀ t₀ := by
    refine nonlocalInfLap_le_of_pointwise_le
      (by rw [patchTestFun_of_mem hxI, patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr₀)])
      (fun y ↦ ?_) hbnd_vLsc_NI hbnd_vLsc_R₀.1
    by_cases hyR₀ : y ∈ R₀
    · have hy_R₀I₀ : (y, t₀) ∈ R₀ ×ˢ I₀ := ⟨hyR₀, (mem_nbhdCyl_self x₀ t₀ hr₀).2⟩
      rw [patchTestFun_of_mem (hR₀I₀_sub_NI hy_R₀I₀), patchTestFun_of_mem hy_R₀I₀]
    · rw [patchTestFun_of_notMem (fun h ↦ hyR₀ h.1)]
      by_cases hyN : y ∈ N
      · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
        by_cases hp0 : (y, t₀) = (x₀, t₀)
        · rw [hp0, hψ_eq]
        · exact (hψ_lt (y, t₀) ⟨hyN, hxI.2⟩ hp0).le
      · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
  let η₀ := -(deriv (fun t ↦ ψ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) x₀ t₀)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
  have hlsc_lap := lowerSemicontinuousOn_nonlocalInfLap_patchTestFun hα0 hα1.le
    (hasSubAlphaGrowth_of_bdd hα0 fun x t ht ↦
      hvLsc_bnd (x, t) ⟨trivial, Set.Ioo_subset_Icc_self (hIcc₀_sub_Ioo ht)⟩)
    (hvLsc_lsc.mono (Set.prod_mono_right
      (Set.Ioo_subset_Icc_self.trans (hIcc₀_sub_Ioo.trans Set.Ioo_subset_Icc_self))))
    Metric.isOpen_ball isOpen_Ioo (Set.prod_mono_left (Set.subset_univ _))
    ((isCompact_closure_nbhdCyl x₀ t₀ hr₀).isBounded.subset subset_closure)
    (hψ_cd.mono hR₀I₀_sub_NI) (hψ_cd.mono hcb₀_sub_NI).continuousOn
  have husc_diff : UpperSemicontinuousOn
      (fun p ↦ deriv (fun t ↦ ψ (p.1, t)) p.2 -
        nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) p.1 p.2) (R₀ ×ˢ I₀) := by
    intro p hp b hb
    have h1 := ((continuousOn_deriv_snd_of_contDiffOn Metric.isOpen_ball isOpen_Ioo
      (hψ_cd.mono hR₀I₀_sub_NI)).continuousAt
      ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hp)).upperSemicontinuousAt
    have h2 := hlsc_lap p hp
    have hlt : deriv (fun t ↦ ψ (p.1, t)) p.2 -
        nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) p.1 p.2 < b := hb
    set δ_usc := (b - (deriv (fun t ↦ ψ (p.1, t)) p.2 -
      nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) p.1 p.2)) / 2
    have hδ_usc : 0 < δ_usc := half_pos (sub_pos.2 hlt)
    have hn1 := (h1 (deriv (fun t ↦ ψ (p.1, t)) p.2 + δ_usc)
      (by linarith)).filter_mono (nhdsWithin_le_nhds (s := R₀ ×ˢ I₀))
    have hn2 := h2 (nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) p.1 p.2 - δ_usc)
      (by linarith)
    refine (hn1.and hn2).mono fun q ⟨hq1, hq2⟩ ↦ ?_
    dsimp [δ_usc] at hq1 hq2
    linarith
  have hnhds_neg := husc_diff (x₀, t₀) (mem_nbhdCyl_self x₀ t₀ hr₀) (-η₀ / 2)
    (by linarith)
  rw [nhdsWithin_eq_nhds.2 ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
    (mem_nbhdCyl_self x₀ t₀ hr₀))] at hnhds_neg
  obtain ⟨r₁, hr₁, hball_neg⟩ := Metric.eventually_nhds_iff.1 hnhds_neg
  let r := min (r₀ / 2) (r₁ / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hr₁)
  let B_r := nbhdCyl x₀ t₀ r
  have hBr_open : IsOpen B_r := Metric.isOpen_ball.prod isOpen_Ioo
  have hcl_Br_sub_R₀I₀ : closure B_r ⊆ R₀ ×ˢ I₀ := by
    dsimp [B_r, R₀, I₀]
    rw [nbhdCyl_def, closure_prod_eq]
    refine Set.prod_mono (Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith [min_le_left (r₀ / 2) (r₁ / 2)]))) ?_
    intro s hs
    rw [closure_Ioo (by linarith)] at hs
    have hr_le : r ≤ r₀ / 2 := min_le_left _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hBr_neg : ∀ p ∈ B_r,
      deriv (fun t ↦ ψ (p.1, t)) p.2 -
        nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) p.1 p.2 < -η₀ / 2 := by
    intro p hp
    refine hball_neg ?_
    have hd1 : dist p.1 x₀ < r := hp.1
    have hd2 : dist p.2 t₀ < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hr_le : r ≤ r₁ / 2 := min_le_right _ _
    exact lt_of_le_of_lt (max_le hd1.le hd2.le) (by linarith)
  let Bdy_r : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closure B_r \ B_r
  have hBdy_comp : IsCompact Bdy_r := (isCompact_closure_nbhdCyl x₀ t₀ hr).diff hBr_open
  have hBdy_ne : Bdy_r.Nonempty := by
    refine ⟨(x₀, t₀ + r), ?_, fun h ↦ lt_irrefl (t₀ + r) h.2.2⟩
    dsimp [B_r]; rw [closure_nbhdCyl_eq x₀ t₀ hr]
    exact ⟨Metric.mem_closedBall_self hr.le, ⟨by linarith, by linarith⟩⟩
  have hvLsc_sub_ψ_lsc : LowerSemicontinuousOn (fun p ↦ vLsc p - ψ p) Bdy_r := by
    have h1 : LowerSemicontinuousOn vLsc Bdy_r := hvLsc_lsc.mono
      (Set.sdiff_subset.trans (hcl_Br_sub_R₀I₀.trans
        (hR₀I₀_sub_Ω.trans (subset_parabolicDomain hopen hbdd))))
    have h2 : ContinuousOn ψ Bdy_r :=
      (hψ_cd.mono (Set.sdiff_subset.trans (hcl_Br_sub_R₀I₀.trans hR₀I₀_sub_NI))).continuousOn
    exact h1.add h2.neg.lowerSemicontinuousOn
  obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
    hvLsc_sub_ψ_lsc.exists_isMinOn hBdy_ne hBdy_comp
  let η_r := vLsc z_min - ψ z_min
  have hη_r : 0 < η_r := sub_pos.2 (hψ_lt z_min
    ((hcl_Br_sub_R₀I₀.trans hR₀I₀_sub_NI) hz_min_mem.1)
    (fun hz0 ↦ hz_min_mem.2 (hz0 ▸ mem_nbhdCyl_self x₀ t₀ hr)))
  let U_bdy : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p ∈ R₀ ×ˢ I₀ | η_r / 2 < vLsc p - ψ p}
  have hU_open : IsOpen U_bdy := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hp_RI, hp_gt⟩
    have hvLsc_sub_lsc_RI : LowerSemicontinuousOn (fun q ↦ vLsc q - ψ q) (R₀ ×ˢ I₀) :=
      (hvLsc_lsc.mono (hR₀I₀_sub_Ω.trans (subset_parabolicDomain hopen hbdd))).add
        (hψ_cd.mono hR₀I₀_sub_NI).continuousOn.neg.lowerSemicontinuousOn
    have h1 := hvLsc_sub_lsc_RI p hp_RI (η_r / 2) hp_gt
    rw [nhdsWithin_eq_nhds.2 ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hp_RI)] at h1
    exact Filter.mem_of_superset
      (Filter.inter_mem ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hp_RI) h1)
      fun q ⟨hq1, hq2⟩ ↦ ⟨hq1, hq2⟩
  have hBdy_sub : Bdy_r ⊆ U_bdy := fun p hp ↦
    ⟨hcl_Br_sub_R₀I₀ hp.1, lt_of_lt_of_le (half_lt_self hη_r) (hz_min_le hp)⟩
  obtain ⟨ρ_th, hρ_th, hthick⟩ := hBdy_comp.exists_thickening_subset_open hU_open hBdy_sub
  let ρ := max (r / 2) (r - ρ_th / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (half_pos hr) (le_max_left _ _)
  have hρ_lt_r : ρ < r := max_lt (half_lt_self hr) (by linarith)
  let B_ρ := nbhdCyl x₀ t₀ ρ
  have hw_eq_v_outside_Bρ : ∀ p ∈ closure B_r \ B_ρ, η_r / 2 < v p - ψ p := by
    rintro p ⟨hp_cl, hp_nBρ⟩
    have hp_slab : p ∈ parabolicDomain Ω :=
      subset_parabolicDomain hopen hbdd (hR₀I₀_sub_Ω (hcl_Br_sub_R₀I₀ hp_cl))
    have hlt_lsc : η_r / 2 < vLsc p - ψ p := by
      have hp_cl_eq : p.1 ∈ Metric.closedBall x₀ r ∧ p.2 ∈ Set.Icc (t₀ - r) (t₀ + r) := by
        dsimp [B_r] at hp_cl
        rwa [closure_nbhdCyl_eq x₀ t₀ hr] at hp_cl
      have hnot_both : ¬ (dist p.1 x₀ < ρ ∧ p.2 ∈ Set.Ioo (t₀ - ρ) (t₀ + ρ)) := hp_nBρ
      by_cases ht_ge : ρ ≤ |p.2 - t₀|
      · let t_bdy := if t₀ ≤ p.2 then t₀ + r else t₀ - r
        let q : EuclideanSpace ℝ (Fin n) × ℝ := (p.1, t_bdy)
        have hq_bdy : q ∈ Bdy_r := by
          refine ⟨?_, ?_⟩
          · dsimp [B_r]; rw [closure_nbhdCyl_eq x₀ t₀ hr]
            refine ⟨hp_cl_eq.1, ?_⟩
            dsimp [q, t_bdy]; split_ifs <;> exact ⟨by linarith, by linarith⟩
          · dsimp [B_r, q, t_bdy]
            rw [nbhdCyl_def]
            intro hq_in
            split_ifs at hq_in <;> linarith [hq_in.2.1, hq_in.2.2]
        have hdist_pq : dist p q < ρ_th := by
          have hx_eq : dist p.1 q.1 = 0 := dist_self p.1
          rw [Prod.dist_eq, hx_eq, max_eq_right dist_nonneg, Real.dist_eq]
          have ht_cc := hp_cl_eq.2
          have h_abs : |p.2 - t_bdy| ≤ r - ρ := by
            dsimp [t_bdy]
            split_ifs with hle
            · have h1 : 0 ≤ p.2 - t₀ := sub_nonneg.2 hle
              rw [abs_of_nonneg h1] at ht_ge
              rw [abs_of_nonpos (by linarith [ht_cc.2])]
              linarith
            · push Not at hle
              have h1 : p.2 - t₀ < 0 := sub_neg.2 hle
              rw [abs_of_neg h1] at ht_ge
              rw [abs_of_nonneg (by linarith [ht_cc.1])]
              linarith
          have h_r_sub : r - ρ ≤ ρ_th / 2 := by
            have : r - ρ_th / 2 ≤ ρ := le_max_right _ _
            linarith
          linarith
        exact (hthick (Metric.mem_thickening_iff.2 ⟨q, hq_bdy, hdist_pq⟩)).2
      · push Not at ht_ge
        rw [abs_lt] at ht_ge
        have hx_ge : ρ ≤ dist p.1 x₀ := by
          by_contra hx_lt
          push Not at hx_lt
          exact hnot_both ⟨hx_lt, by linarith [ht_ge.1], by linarith [ht_ge.2]⟩
        have hx_pos : 0 < ‖p.1 - x₀‖ := by
          rw [dist_eq_norm] at hx_ge; linarith
        let c_sc : ℝ := r / ‖p.1 - x₀‖
        let q : EuclideanSpace ℝ (Fin n) × ℝ := (x₀ + c_sc • (p.1 - x₀), p.2)
        have hq_norm : ‖q.1 - x₀‖ = r := by
          have h1 : q.1 - x₀ = c_sc • (p.1 - x₀) := add_sub_cancel_left _ _
          rw [h1, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hx_pos.le)]
          field_simp [hx_pos.ne']
        have hq_bdy : q ∈ Bdy_r := by
          refine ⟨?_, ?_⟩
          · dsimp [B_r]; rw [closure_nbhdCyl_eq x₀ t₀ hr]
            refine ⟨?_, ⟨by linarith [ht_ge.1, hρ_lt_r], by linarith [ht_ge.2, hρ_lt_r]⟩⟩
            rw [Metric.mem_closedBall, dist_eq_norm, hq_norm]
          · dsimp [B_r]
            rw [nbhdCyl_def]
            intro hq_in
            have h1 := hq_in.1
            rw [Metric.mem_ball, dist_eq_norm, hq_norm] at h1
            exact lt_irrefl r h1
        have hdist_pq : dist p q < ρ_th := by
          have ht_eq : dist p.2 q.2 = 0 := dist_self p.2
          rw [Prod.dist_eq, ht_eq, max_eq_left dist_nonneg, dist_eq_norm]
          have hdiff : p.1 - q.1 = -((c_sc - 1) • (p.1 - x₀)) := by
            dsimp [q]; module
          have hc_ge1 : 1 ≤ c_sc := by
            dsimp [c_sc]; rw [one_le_div hx_pos]
            have h1 := hp_cl_eq.1
            rwa [Metric.mem_closedBall, dist_eq_norm] at h1
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hc_ge1)]
          have hcalc : (c_sc - 1) * ‖p.1 - x₀‖ = r - ‖p.1 - x₀‖ := by
            dsimp [c_sc]; field_simp [hx_pos.ne']
          rw [hcalc]
          rw [dist_eq_norm] at hx_ge
          have h_r_sub : r - ρ ≤ ρ_th / 2 := by
            have : r - ρ_th / 2 ≤ ρ := le_max_right _ _
            linarith
          linarith
        exact (hthick (Metric.mem_thickening_iff.2 ⟨q, hq_bdy, hdist_pq⟩)).2
    linarith [hvLsc_le p hp_slab]
  let δ := min 1 (min ((η₀ / 4) * (r - ρ) ^ α) (η_r / 2))
  have hδ : 0 < δ := lt_min zero_lt_one
    (lt_min (mul_pos (by linarith) (Real.rpow_pos_of_pos (sub_pos.2 hρ_lt_r) α)) (half_pos hη_r))
  let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p ∈ B_r then max (v p) (ψ p + δ) else v p
  obtain ⟨Mψ, hMψ⟩ := (isCompact_closure_nbhdCyl x₀ t₀ hr).exists_bound_of_continuousOn
    (hψ_cd.mono (hcl_Br_sub_R₀I₀.trans hR₀I₀_sub_NI)).continuousOn
  have hw_bnd : ∀ p ∈ parabolicDomain Ω, |w p| ≤ max M (Mψ + 1) := by
    intro p hp
    dsimp [w]
    split_ifs with hp_in
    · have h1 : |v p| ≤ max M (Mψ + 1) := (hv_bnd p hp).trans (le_max_left _ _)
      have h2 : |ψ p + δ| ≤ max M (Mψ + 1) := by
        have ha : |ψ p + δ| ≤ |ψ p| + |δ| := abs_add_le _ _
        have hb : |ψ p| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ p (subset_closure hp_in)
        have hc : |δ| ≤ 1 := by rw [abs_of_pos hδ]; exact min_le_left _ _
        linarith [le_max_right M (Mψ + 1)]
      exact abs_max_le_max_abs_abs.trans (max_le h1 h2)
    · exact (hv_bnd p hp).trans (le_max_left _ _)
  have hw_usc : UpperSemicontinuousOn w Ω := by
    intro p hp b hb
    by_cases hp_in : p ∈ B_r
    · have h1 := (hv_usc p hp) b (by
        dsimp [w] at hb; rw [ite_eq_left hp_in] at hb; exact (max_lt_iff.1 hb).1)
      have h2 : ContinuousAt (fun q ↦ ψ q + δ) p :=
        ((hψ_cd.mono hR₀I₀_sub_NI).continuousOn.continuousAt
          ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
            (hcl_Br_sub_R₀I₀ (subset_closure hp_in)))).add continuousAt_const
      have h3 := h2.upperSemicontinuousAt b (by
        dsimp [w] at hb; rw [ite_eq_left hp_in] at hb; exact (max_lt_iff.1 hb).2)
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      refine Filter.Eventually.mono
        (Filter.inter_mem (hBr_open.mem_nhds hp_in) (Filter.inter_mem h1 h3))
        fun q ⟨hq_in, hqv, hqψ⟩ hqΩ ↦ ?_
      dsimp [w]
      rw [ite_eq_left hq_in]
      exact max_lt (hqv hqΩ) hqψ
    · by_cases hp_cl : p ∈ closure B_r
      · have hp_bdy : p ∈ Bdy_r := ⟨hp_cl, hp_in⟩
        have hvb : v p < b := by dsimp [w] at hb; rwa [ite_eq_right hp_in] at hb
        have hψb : ψ p + δ < b := by
          have h1 := hz_min_le hp_bdy
          have h2 : δ ≤ η_r / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have h3 := hvLsc_le p (subset_parabolicDomain hopen hbdd hp)
          change vLsc z_min - ψ z_min ≤ vLsc p - ψ p at h1
          dsimp only [η_r] at h2
          linarith
        have h1 := hv_usc p hp b hvb
        have h2 : ContinuousAt (fun q ↦ ψ q + δ) p :=
          ((hψ_cd.mono hR₀I₀_sub_NI).continuousOn.continuousAt
            ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds (hcl_Br_sub_R₀I₀ hp_cl))).add
            continuousAt_const
        have h3 := h2.upperSemicontinuousAt b hψb
        rw [eventually_nhdsWithin_iff] at h1 ⊢
        refine Filter.Eventually.mono (Filter.inter_mem h1 h3) fun q ⟨hqv, hqψ⟩ hqΩ ↦ ?_
        dsimp [w]
        split_ifs
        · exact max_lt (hqv hqΩ) hqψ
        · exact hqv hqΩ
      · have h1 := hv_usc p hp b (by
          dsimp [w] at hb; rwa [ite_eq_right hp_in] at hb)
        rw [eventually_nhdsWithin_iff] at h1 ⊢
        refine Filter.Eventually.mono
          (Filter.inter_mem (isClosed_closure.isOpen_compl.mem_nhds hp_cl) h1)
          fun q ⟨hq_ncl, hqv⟩ hqΩ ↦ ?_
        dsimp [w]
        rw [ite_eq_right fun h ↦ False.elim (hq_ncl (subset_closure h))]
        exact hqv hqΩ
  have hw_ge_v : ∀ p, v p ≤ w p := fun p ↦ by
    dsimp [w]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hw_sub : IsViscositySubsol α Ω 0 w := by
    refine ⟨hw_usc,
      hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hw_bnd (x, t) ⟨trivial, ht⟩), ?_⟩
    intro x₁ t₁ hΩ₁ N₁ I₁ hN₁ hI₁ hxI₁ hsubΩ₁ η hη heq_η hle_η hSN₁
    by_cases hcase : (x₁, t₁) ∉ B_r ∨ w (x₁, t₁) = v (x₁, t₁)
    · have hw_eq_v : w (x₁, t₁) = v (x₁, t₁) := by
        rcases hcase with hnot_Br | heq_v
        · dsimp [w]; exact ite_eq_right hnot_Br
        · exact heq_v
      have hSN_v : BddAbove ((fun y ↦ (patchTestFun v N₁ I₁ η (y, t₁) -
          patchTestFun v N₁ I₁ η (x₁, t₁)) / ‖x₁ - y‖ ^ α) '' {y | y ≠ x₁}) := by
        obtain ⟨Mb, hMb⟩ := hSN₁
        refine ⟨Mb, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hMb ⟨y, hy, rfl⟩
        dsimp only at h1
        rw [patchTestFun_of_mem hxI₁, heq_η, hw_eq_v] at h1 ⊢
        refine (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)).trans h1
        by_cases hyN : y ∈ N₁
        · rw [patchTestFun_of_mem ⟨hyN, hxI₁.2⟩, patchTestFun_of_mem ⟨hyN, hxI₁.2⟩]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1),
            patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          exact sub_le_sub_right (hw_ge_v (y, t₁)) _
      have hsub := hv_sub.2.2 x₁ t₁ hΩ₁ N₁ I₁ hN₁ hI₁ hxI₁ hsubΩ₁ η hη
        (heq_η.trans hw_eq_v) (fun p hp ↦ (hw_ge_v p).trans (hle_η p hp)) hSN_v
      have hbnd_v := bdd_diffQuot_of_subsol_touch hα0 hα1 hopen hbdd hv_sub hΩ₁
        hN₁ hI₁ hxI₁ hsubΩ₁ hη (heq_η.trans hw_eq_v) (fun p hp ↦ (hw_ge_v p).trans (hle_η p hp))
      have hbnd_pt_v_below : BddBelow ((fun y ↦ (patchTestFun v N₁ I₁ η (y, t₁) -
          patchTestFun v N₁ I₁ η (x₁, t₁)) / ‖x₁ - y‖ ^ α) '' {y | y ≠ x₁}) := by
        obtain ⟨mb, hmb⟩ := hbnd_v.2
        refine ⟨mb, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        refine (hmb ⟨y, hy, rfl⟩).trans (div_le_div_of_nonneg_right ?_
          (Real.rpow_nonneg (norm_nonneg _) α))
        rw [patchTestFun_of_mem hxI₁, heq_η, hw_eq_v]
        by_cases hyN : y ∈ N₁
        · rw [patchTestFun_of_mem ⟨hyN, hxI₁.2⟩]
          exact sub_le_sub_right ((hw_ge_v (y, t₁)).trans (hle_η (y, t₁) ⟨hyN, hxI₁.2⟩)) _
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      have hlap_mono := nonlocalInfLap_le_of_pointwise_le
        (by rw [patchTestFun_of_mem hxI₁, patchTestFun_of_mem hxI₁]) (fun y ↦ ?_)
        hbnd_pt_v_below hSN₁
      · linarith
      · by_cases hyN : y ∈ N₁
        · rw [patchTestFun_of_mem ⟨hyN, hxI₁.2⟩, patchTestFun_of_mem ⟨hyN, hxI₁.2⟩]
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1),
            patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          exact hw_ge_v (y, t₁)
    · push Not at hcase
      obtain ⟨hp₁_Br, hne_v⟩ := hcase
      have hp₁_Bρ : (x₁, t₁) ∈ B_ρ := by
        by_contra hp₁_nBρ
        have hgap := hw_eq_v_outside_Bρ (x₁, t₁) ⟨subset_closure hp₁_Br, hp₁_nBρ⟩
        have hδ_le : δ ≤ η_r / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hmax_eq : w (x₁, t₁) = v (x₁, t₁) := by
          dsimp [w]; rw [ite_eq_left hp₁_Br]
          exact max_eq_left (by linarith)
        exact hne_v hmax_eq
      have hp₁_R₀I₀ : (x₁, t₁) ∈ R₀ ×ˢ I₀ := hcl_Br_sub_R₀I₀ (subset_closure hp₁_Br)
      have hw_p₁ : w (x₁, t₁) = ψ (x₁, t₁) + δ := by
        dsimp [w] at hne_v ⊢
        rw [ite_eq_left hp₁_Br] at hne_v ⊢
        rcases max_cases (v (x₁, t₁)) (ψ (x₁, t₁) + δ) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · exact False.elim (hne_v hmax)
        · exact hmax
      obtain ⟨r₂, hr₂, hcb₂_sub⟩ := exists_closed_nbhdCyl_subset
        (hN₁.inter Metric.isOpen_ball) (hI₁.inter isOpen_Ioo)
        ⟨⟨hxI₁.1, hp₁_Br.1⟩, ⟨hxI₁.2, hp₁_Br.2⟩⟩
      let N₂ := Metric.ball x₁ r₂
      let I₂ := Set.Ioo (t₁ - r₂) (t₁ + r₂)
      have hcl₂_sub : closure (nbhdCyl x₁ t₁ r₂) ⊆
          (N₁ ∩ Metric.ball x₀ r) ×ˢ (I₁ ∩ Set.Ioo (t₀ - r) (t₀ + r)) := by
        rw [closure_nbhdCyl_eq x₁ t₁ hr₂]; exact hcb₂_sub
      have hN₂I₂_sub : N₂ ×ˢ I₂ ⊆ (N₁ ∩ Metric.ball x₀ r) ×ˢ (I₁ ∩ Set.Ioo (t₀ - r) (t₀ + r)) :=
        subset_closure.trans hcl₂_sub
      have hN₂I₂_sub_NI : N₂ ×ˢ I₂ ⊆ N₁ ×ˢ I₁ :=
        hN₂I₂_sub.trans (Set.prod_mono Set.inter_subset_left Set.inter_subset_left)
      have hN₂I₂_sub_Br : N₂ ×ˢ I₂ ⊆ B_r :=
        hN₂I₂_sub.trans (Set.prod_mono Set.inter_subset_right Set.inter_subset_right)
      have hw_ge_ψ : ∀ p ∈ B_r, ψ p + δ ≤ w p := fun p hp ↦ by
        dsimp [w]; rw [ite_eq_left hp]; exact le_max_right _ _
      have hmin_t : IsLocalMin (fun t ↦ η (x₁, t) - (ψ (x₁, t) + δ)) t₁ := by
        refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (mem_nbhdCyl_self x₁ t₁ hr₂).2)
          fun t ht ↦ ?_
        have hp_N₂I₂ : (x₁, t) ∈ N₂ ×ˢ I₂ := ⟨Metric.mem_ball_self hr₂, ht⟩
        have h1 := hle_η (x₁, t) (hN₂I₂_sub_NI hp_N₂I₂)
        have h2 := hw_ge_ψ (x₁, t) (hN₂I₂_sub_Br hp_N₂I₂)
        have h0 : η (x₁, t₁) - (ψ (x₁, t₁) + δ) = 0 := by linarith [heq_η, hw_p₁]
        linarith
      have hderiv_eq : deriv (fun t ↦ η (x₁, t)) t₁ = deriv (fun t ↦ ψ (x₁, t)) t₁ := by
        have hd1 : DifferentiableAt ℝ (fun t ↦ η (x₁, t)) t₁ :=
          differentiableAt_snd_of_contDiffOn hI₁ hη hxI₁
        have hd_ψ : DifferentiableAt ℝ (fun t ↦ ψ (x₁, t)) t₁ :=
          differentiableAt_snd_of_contDiffOn hI hψ_cd (hR₀I₀_sub_NI hp₁_R₀I₀)
        have hd2 : DifferentiableAt ℝ (fun t ↦ ψ (x₁, t) + δ) t₁ := hd_ψ.add_const δ
        have h0 : deriv (fun t ↦ η (x₁, t) - (ψ (x₁, t) + δ)) t₁ = 0 :=
          IsLocalMin.deriv_eq_zero (f := fun t ↦ η (x₁, t) - (ψ (x₁, t) + δ)) hmin_t
        have hderiv_sub : deriv (fun t ↦ η (x₁, t) - (ψ (x₁, t) + δ)) t₁ =
            deriv (fun t ↦ η (x₁, t)) t₁ - deriv (fun t ↦ ψ (x₁, t) + δ) t₁ :=
          deriv_sub hd1 hd2
        have hderiv_ψ_δ : deriv (fun t ↦ ψ (x₁, t) + δ) t₁ = deriv (fun t ↦ ψ (x₁, t)) t₁ :=
          deriv_add_const δ
        linarith
      have hbnd_w_2 := bdd_diffQuot_patchTestFun_any hα0 hα1.le
        (hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hw_bnd (x, t) ⟨trivial, ht⟩))
        hr₂ (Set.Ioo_subset_Icc_self (subset_spatialProj_prod_Ioo hopen hbdd hΩ₁).2)
        (hη.mono (hcl₂_sub.trans (Set.prod_mono Set.inter_subset_left Set.inter_subset_left)))
      obtain ⟨r₁_loc, hr₁_loc, hcb₁_sub⟩ := exists_closed_nbhdCyl_subset
        Metric.isOpen_ball isOpen_Ioo hp₁_R₀I₀
      let N_loc := Metric.ball x₁ r₁_loc
      let I_loc := Set.Ioo (t₁ - r₁_loc) (t₁ + r₁_loc)
      have hsub_loc : N_loc ×ˢ I_loc ⊆ R₀ ×ˢ I₀ := by
        have h := subset_closure (s := nbhdCyl x₁ t₁ r₁_loc)
        rw [closure_nbhdCyl_eq x₁ t₁ hr₁_loc] at h
        exact h.trans hcb₁_sub
      have ht₁_slab : t₁ ∈ Set.Icc (timeInf Ω) (timeSup Ω) :=
        Set.Ioo_subset_Icc_self (hIcc₀_sub_Ioo (Set.Ioo_subset_Icc_self hp₁_R₀I₀.2))
      have hbnd_vLsc_loc := bdd_diffQuot_patchTestFun_any (x₀ := x₁) (t₀ := t₁) hα0 hα1.le
        (hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hvLsc_bnd (x, t) ⟨trivial, ht⟩))
        hr₁_loc ht₁_slab
        (hψ_cd.mono (by
          rw [closure_nbhdCyl_eq x₁ t₁ hr₁_loc]
          exact hcb₁_sub.trans hR₀I₀_sub_NI))
      obtain ⟨Mψ_R₀, hMψ_R₀⟩ := (isCompact_closure_nbhdCyl x₀ t₀ hr₀).exists_bound_of_continuousOn
        (hψ_cd.mono hcb₀_sub_NI).continuousOn
      have hbnd_vLsc_1_below : BddBelow ((fun y ↦ (patchTestFun vLsc R₀ I₀ ψ (y, t₁) -
          patchTestFun vLsc R₀ I₀ ψ (x₁, t₁)) / ‖x₁ - y‖ ^ α) '' {y | y ≠ x₁}) := by
        obtain ⟨Mb_loc, hMb_loc⟩ := hbnd_vLsc_loc.2
        refine ⟨min Mb_loc (-(max M Mψ_R₀ + |ψ (x₁, t₁)|) / r₁_loc ^ α), ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        by_cases hy_loc : y ∈ N_loc
        · have hy_NI_loc : (y, t₁) ∈ N_loc ×ˢ I_loc := ⟨hy_loc, (mem_nbhdCyl_self x₁ t₁ hr₁_loc).2⟩
          have h1 := hMb_loc ⟨y, hy, rfl⟩
          dsimp only at h1 ⊢
          rw [patchTestFun_of_mem (hsub_loc hy_NI_loc), patchTestFun_of_mem hp₁_R₀I₀]
          rw [patchTestFun_of_mem hy_NI_loc,
            patchTestFun_of_mem (mem_nbhdCyl_self x₁ t₁ hr₁_loc)] at h1
          exact (min_le_left _ _).trans h1
        · refine (min_le_right _ _).trans ?_
          have hdist_ge : r₁_loc ≤ ‖x₁ - y‖ := by
            rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy_loc; exact hy_loc
          have hrpow_pos : 0 < r₁_loc ^ α := Real.rpow_pos_of_pos hr₁_loc α
          have hrpow_ge : r₁_loc ^ α ≤ ‖x₁ - y‖ ^ α := Real.rpow_le_rpow hr₁_loc.le hdist_ge hα0.le
          have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hv_bnd (x₁, t₁) ⟨trivial, ht₁_slab⟩)
          have hnum_ge : -(max M Mψ_R₀ + |ψ (x₁, t₁)|) ≤
              patchTestFun vLsc R₀ I₀ ψ (y, t₁) - patchTestFun vLsc R₀ I₀ ψ (x₁, t₁) := by
            rw [patchTestFun_of_mem hp₁_R₀I₀]
            have hval_le : |patchTestFun vLsc R₀ I₀ ψ (y, t₁)| ≤ max M Mψ_R₀ := by
              by_cases hyR₀ : (y, t₁) ∈ R₀ ×ˢ I₀
              · rw [patchTestFun_of_mem hyR₀]
                exact (Real.norm_eq_abs _ ▸ hMψ_R₀ (y, t₁) (subset_closure hyR₀)).trans
                  (le_max_right _ _)
              · rw [patchTestFun_of_notMem hyR₀]
                exact (hvLsc_bnd (y, t₁) ⟨trivial, ht₁_slab⟩).trans (le_max_left _ _)
            have h1 := (abs_le.1 hval_le).1
            linarith [le_abs_self (ψ (x₁, t₁)), neg_abs_le (ψ (x₁, t₁))]
          calc -(max M Mψ_R₀ + |ψ (x₁, t₁)|) / r₁_loc ^ α
              ≤ -(max M Mψ_R₀ + |ψ (x₁, t₁)|) / ‖x₁ - y‖ ^ α := by
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_ge
            _ ≤ (patchTestFun vLsc R₀ I₀ ψ (y, t₁) - patchTestFun vLsc R₀ I₀ ψ (x₁, t₁)) /
                  ‖x₁ - y‖ ^ α :=
                div_le_div_of_nonneg_right hnum_ge (Real.rpow_nonneg (norm_nonneg _) α)
      have hlap_vLsc_le_w2 :
          nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) x₁ t₁ ≤
            nonlocalInfLap α (patchTestFun w N₂ I₂ η) x₁ t₁ + 2 * (η₀ / 4) := by
        refine nonlocalInfLap_le_of_quot_add_le (by linarith) (fun y _ ↦ ?_)
          hbnd_vLsc_1_below hbnd_w_2.1
        have h0_vLsc : patchTestFun vLsc R₀ I₀ ψ (x₁, t₁) = ψ (x₁, t₁) :=
          patchTestFun_of_mem hp₁_R₀I₀
        have h0_w2 : patchTestFun w N₂ I₂ η (x₁, t₁) = ψ (x₁, t₁) + δ := by
          rw [patchTestFun_of_mem (mem_nbhdCyl_self x₁ t₁ hr₂), heq_η, hw_p₁]
        rw [h0_vLsc, h0_w2]
        by_cases hy_Br : (y, t₁) ∈ B_r
        · have hy_R₀I₀ : (y, t₁) ∈ R₀ ×ˢ I₀ := hcl_Br_sub_R₀I₀ (subset_closure hy_Br)
          rw [patchTestFun_of_mem hy_R₀I₀]
          have hψ_le_w : ψ (y, t₁) + δ ≤ patchTestFun w N₂ I₂ η (y, t₁) := by
            by_cases hyN₂ : y ∈ N₂
            · have hy_N₂I₂ : (y, t₁) ∈ N₂ ×ˢ I₂ := ⟨hyN₂, (mem_nbhdCyl_self x₁ t₁ hr₂).2⟩
              rw [patchTestFun_of_mem hy_N₂I₂]
              exact (hw_ge_ψ (y, t₁) (hN₂I₂_sub_Br hy_N₂I₂)).trans
                (hle_η (y, t₁) (hN₂I₂_sub_NI hy_N₂I₂))
            · have hy_nN₂I₂ : (y, t₁) ∉ N₂ ×ˢ I₂ := fun h ↦ hyN₂ h.1
              rw [patchTestFun_of_notMem hy_nN₂I₂]
              exact hw_ge_ψ (y, t₁) hy_Br
          have h0 : η₀ / 4 ≥ 0 := by linarith
          calc (ψ (y, t₁) - ψ (x₁, t₁)) / ‖x₁ - y‖ ^ α
              ≤ (patchTestFun w N₂ I₂ η (y, t₁) - (ψ (x₁, t₁) + δ)) / ‖x₁ - y‖ ^ α :=
                div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) α)
            _ ≤ (patchTestFun w N₂ I₂ η (y, t₁) - (ψ (x₁, t₁) + δ)) / ‖x₁ - y‖ ^ α + η₀ / 4 :=
                le_add_of_nonneg_right h0
        · have hy_nR : y ∉ Metric.ball x₀ r := fun hyR ↦ hy_Br ⟨hyR, hp₁_Br.2⟩
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy_nR
          have hx₁_lt : ‖x₁ - x₀‖ < ρ := by
            have h1 := hp₁_Bρ.1
            rwa [Metric.mem_ball, dist_eq_norm] at h1
          have hdist_ge : r - ρ ≤ ‖x₁ - y‖ := by
            have htri : ‖y - x₀‖ ≤ ‖y - x₁‖ + ‖x₁ - x₀‖ := by
              simpa using norm_add_le (y - x₁) (x₁ - x₀)
            rw [norm_sub_rev y x₁] at htri
            linarith
          have hrpow_ge : (r - ρ) ^ α ≤ ‖x₁ - y‖ ^ α :=
            Real.rpow_le_rpow (sub_pos.2 hρ_lt_r).le hdist_ge hα0.le
          have hδ_le_η : δ ≤ (η₀ / 4) * (r - ρ) ^ α := (min_le_right _ _).trans (min_le_left _ _)
          have hδ_div : δ / ‖x₁ - y‖ ^ α ≤ η₀ / 4 :=
            (div_le_div_of_nonneg_left hδ.le
              (Real.rpow_pos_of_pos (sub_pos.2 hρ_lt_r) α) hrpow_ge).trans
              ((div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.2 hρ_lt_r) α)).2 hδ_le_η)
          have hnum_le : patchTestFun vLsc R₀ I₀ ψ (y, t₁) ≤ patchTestFun w N₂ I₂ η (y, t₁) := by
            have hleft : patchTestFun vLsc R₀ I₀ ψ (y, t₁) ≤ w (y, t₁) := by
              by_cases hyR₀ : y ∈ R₀
              · have hy_R₀I₀ : (y, t₁) ∈ R₀ ×ˢ I₀ := ⟨hyR₀, hp₁_R₀I₀.2⟩
                rw [patchTestFun_of_mem hy_R₀I₀]
                have ht₁_slab : t₁ ∈ Set.Icc (timeInf Ω) (timeSup Ω) :=
                  Set.Ioo_subset_Icc_self (hIcc₀_sub_Ioo (Set.Ioo_subset_Icc_self hp₁_R₀I₀.2))
                by_cases hp0 : (y, t₁) = (x₀, t₀)
                · rw [hp0, hψ_eq]
                  exact (hvLsc_le (x₀, t₀) (subset_parabolicDomain hopen hbdd hΩ)).trans
                    (hw_ge_v (x₀, t₀))
                · exact (((hψ_lt (y, t₁) (hR₀I₀_sub_NI hy_R₀I₀) hp0).le).trans
                    (hvLsc_le (y, t₁) ⟨trivial, ht₁_slab⟩)).trans (hw_ge_v (y, t₁))
              · have hy_nR₀I₀ : (y, t₁) ∉ R₀ ×ˢ I₀ := fun h ↦ hyR₀ h.1
                rw [patchTestFun_of_notMem hy_nR₀I₀]
                have ht₁_slab : t₁ ∈ Set.Icc (timeInf Ω) (timeSup Ω) :=
                  Set.Ioo_subset_Icc_self (hIcc₀_sub_Ioo (Set.Ioo_subset_Icc_self hp₁_R₀I₀.2))
                exact (hvLsc_le (y, t₁) ⟨trivial, ht₁_slab⟩).trans (hw_ge_v (y, t₁))
            by_cases hyN₂ : y ∈ N₂
            · have hy_N₂I₂ : (y, t₁) ∈ N₂ ×ˢ I₂ := ⟨hyN₂, (mem_nbhdCyl_self x₁ t₁ hr₂).2⟩
              rw [patchTestFun_of_mem hy_N₂I₂]
              exact hleft.trans (hle_η (y, t₁) (hN₂I₂_sub_NI hy_N₂I₂))
            · have hy_nN₂I₂ : (y, t₁) ∉ N₂ ×ˢ I₂ := fun h ↦ hyN₂ h.1
              rw [patchTestFun_of_notMem hy_nN₂I₂]
              exact hleft
          have hq1 : (patchTestFun vLsc R₀ I₀ ψ (y, t₁) - ψ (x₁, t₁)) / ‖x₁ - y‖ ^ α ≤
              (patchTestFun w N₂ I₂ η (y, t₁) - ψ (x₁, t₁)) / ‖x₁ - y‖ ^ α :=
            div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) α)
          have hsplit : (patchTestFun w N₂ I₂ η (y, t₁) - ψ (x₁, t₁)) / ‖x₁ - y‖ ^ α =
              (patchTestFun w N₂ I₂ η (y, t₁) - (ψ (x₁, t₁) + δ)) / ‖x₁ - y‖ ^ α +
                δ / ‖x₁ - y‖ ^ α := by ring
          linarith
      have hlap_w2_le_w1' :
          nonlocalInfLap α (patchTestFun w N₂ I₂ η) x₁ t₁ ≤
            nonlocalInfLap α (patchTestFun w N₁ I₁ η) x₁ t₁ :=
        nonlocalInfLap_patchTestFun_mono_domain hN₂I₂_sub_NI
          (mem_nbhdCyl_self x₁ t₁ hr₂) hle_η hbnd_w_2.2 hSN₁
      have hp₁_ineq' :
          deriv (fun t ↦ ψ (x₁, t)) t₁ -
            nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) x₁ t₁ < -η₀ / 2 :=
        hBr_neg (x₁, t₁) hp₁_Br
      calc deriv (fun t ↦ η (x₁, t)) t₁ - nonlocalInfLap α (patchTestFun w N₁ I₁ η) x₁ t₁
          = deriv (fun t ↦ ψ (x₁, t)) t₁ - nonlocalInfLap α (patchTestFun w N₁ I₁ η) x₁ t₁ := by
            rw [hderiv_eq]
        _ ≤ deriv (fun t ↦ ψ (x₁, t)) t₁ - nonlocalInfLap α (patchTestFun w N₂ I₂ η) x₁ t₁ := by
            linarith [hlap_w2_le_w1']
        _ ≤ deriv (fun t ↦ ψ (x₁, t)) t₁ -
            nonlocalInfLap α (patchTestFun vLsc R₀ I₀ ψ) x₁ t₁ + 2 * (η₀ / 4) := by
            linarith [hlap_vLsc_le_w2]
        _ ≤ 0 := by linarith [hp₁_ineq']
  refine ⟨r, δ, hr, hδ, hcl_Br_sub_R₀I₀.trans hR₀I₀_sub_NI, ?_, hw_sub⟩
  intro p hp
  have h1 := hz_min_le hp
  have h2 : δ ≤ η_r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 := hvLsc_le p (subset_parabolicDomain hopen hbdd (hR₀I₀_sub_Ω (hcl_Br_sub_R₀I₀ hp.1)))
  change vLsc z_min - ψ z_min ≤ vLsc p - ψ p at h1
  dsimp only [η_r] at h2
  linarith

/-- Unconditional Perron bump criterion: the lower semicontinuous envelope $v_*$ of a bounded
upper semicontinuous viscosity subsolution $v$ on $D_\Omega$ maximal under interior Perron bumps
is a viscosity supersolution in $\Omega$. -/
theorem isViscositySupersol_lscEnv_of_self_bump {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hv_bnd : ∀ p ∈ parabolicDomain Ω, |v p| ≤ M)
    (hv_usc : UpperSemicontinuousOn v Ω)
    (hv_sub : IsViscositySubsol α Ω 0 v)
    (hv_bump : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ),
      0 < r → closure (nbhdCyl x₀ t₀ r) ⊆ Ω →
      ∀ (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        ContDiffOn ℝ 1 ψ (closure (nbhdCyl x₀ t₀ r)) →
      ∀ δ : ℝ, 0 < δ →
        (∀ p ∈ closure (nbhdCyl x₀ t₀ r) \ nbhdCyl x₀ t₀ r, ψ p + δ ≤ v p) →
        IsViscositySubsol α Ω 0
          (fun p ↦ @ite _ (p ∈ nbhdCyl x₀ t₀ r) (Classical.propDecidable _)
            (max (v p) (ψ p + δ)) (v p)) →
        ∀ p ∈ nbhdCyl x₀ t₀ r, ψ p + δ ≤ v p) :
    IsViscositySupersol α Ω 0 (lscEnv Ω v) := by
  classical
  let vLsc := lscEnv Ω v
  have hvLsc_bnd : ∀ p ∈ parabolicDomain Ω, |vLsc p| ≤ M :=
    fun p hp ↦ PDE.abs_lscEnvelopeOn_le hv_bnd hp
  have hvLsc_lsc : LowerSemicontinuousOn vLsc (parabolicDomain Ω) :=
    PDE.lowerSemicontinuousOn_lscEnvelopeOn hv_bnd
  rw [isViscositySupersol_def, neg_zero, isViscositySubsol_iff_strict hα0 hα1.le hopen hbdd 0 _]
  refine ⟨(hvLsc_lsc.mono (subset_parabolicDomain hopen hbdd)).neg,
    hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ by
      simp only [Pi.neg_apply, abs_neg]; exact hvLsc_bnd (x, t) ⟨trivial, ht⟩),
    ?_⟩
  intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hstrict hSN_φ
  by_contra! hnot
  let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ -φ p
  have hψ_cd : ContDiffOn ℝ 1 ψ (N ×ˢ I) := ContDiffOn.neg hφ
  have hψ_eq : ψ (x₀, t₀) = vLsc (x₀, t₀) := by dsimp [ψ, vLsc]; rw [heq]; simp
  have hψ_lt : ∀ p ∈ N ×ˢ I, p ≠ (x₀, t₀) → ψ p < vLsc p := fun p hp hp0 ↦ by
    have h1 := hstrict p hp hp0
    dsimp [ψ, Pi.neg_apply] at h1 ⊢
    linarith
  have hderiv_ψ : deriv (fun t ↦ ψ (x₀, t)) t₀ = -deriv (fun t ↦ φ (x₀, t)) t₀ := by
    have hd : HasDerivAt (fun t ↦ φ (x₀, t)) (deriv (fun t ↦ φ (x₀, t)) t₀) t₀ :=
      (differentiableAt_snd_of_contDiffOn hI hφ hxI).hasDerivAt
    exact hd.neg.deriv
  have hpatch_neg : patchTestFun (-vLsc) N I φ = -(patchTestFun vLsc N I ψ) := by
    ext p; simp [patchTestFun_def, ψ]; split_ifs <;> simp
  have hlap_ψ : nonlocalInfLap α (patchTestFun vLsc N I ψ) x₀ t₀ =
      -nonlocalInfLap α (patchTestFun (-vLsc) N I φ) x₀ t₀ := by
    rw [hpatch_neg, nonlocalInfLap_neg, neg_neg]
  have hstrict_ineq :
      deriv (fun t ↦ ψ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun vLsc N I ψ) x₀ t₀ < 0 := by
    linarith
  have hbnd_vLsc_NI_below : BddBelow ((fun y ↦ (patchTestFun vLsc N I ψ (y, t₀) -
      patchTestFun vLsc N I ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
    obtain ⟨Mb, hMb⟩ := hSN_φ
    refine ⟨-Mb, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hMb ⟨y, hy, rfl⟩
    dsimp only at h1
    rw [hpatch_neg] at h1
    have h2 : ((-patchTestFun vLsc N I ψ) (y, t₀) - (-patchTestFun vLsc N I ψ) (x₀, t₀)) /
        ‖x₀ - y‖ ^ α = -((patchTestFun vLsc N I ψ (y, t₀) -
        patchTestFun vLsc N I ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) := by
      simp only [Pi.neg_apply]; ring
    linarith
  obtain ⟨r, δ, hr, hδ, hcb_NI, hbdy, hw_sub⟩ :=
    exists_bump_subsol_of_strict_ineq hα0 hα1 hopen hbdd
      hv_bnd hv_usc hv_sub hvLsc_bnd hvLsc_lsc (fun _ hp ↦ PDE.lscEnvelopeOn_le hv_bnd hp)
      hΩ hN hI hxI hsubΩ hψ_cd hψ_eq hψ_lt hbnd_vLsc_NI_below hstrict_ineq
  have hbump_all := hv_bump x₀ t₀ r hr (hcb_NI.trans hsubΩ) (ψ := ψ)
    (hψ_cd.mono hcb_NI) δ hδ hbdy hw_sub
  obtain ⟨qk, _, hqk_lim, hvk_lim⟩ :=
    PDE.exists_seq_tendsto_lscEnvelopeOn hv_bnd (subset_parabolicDomain hopen hbdd hΩ)
  have hev_in : ∀ᶠ k in atTop, qk k ∈ nbhdCyl x₀ t₀ r :=
    hqk_lim.eventually ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
      (mem_nbhdCyl_self x₀ t₀ hr))
  have hψ_qk_lim : Tendsto (fun k ↦ ψ (qk k)) atTop (𝓝 (vLsc (x₀, t₀))) := by
    rw [← hψ_eq]
    exact (hψ_cd.continuousOn.continuousAt ((hN.prod hI).mem_nhds hxI)).tendsto.comp hqk_lim
  have hdiff_lim : Tendsto (fun k ↦ v (qk k) - ψ (qk k)) atTop (𝓝 0) := by
    have hdiff := hvk_lim.sub hψ_qk_lim
    dsimp [vLsc] at hdiff
    rwa [lscEnv_def, sub_self] at hdiff
  have hev_lt : ∀ᶠ k in atTop, v (qk k) - ψ (qk k) < δ :=
    (Metric.tendsto_nhds.1 hdiff_lim δ hδ).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero] at hk
      exact (abs_lt.1 hk).2
  obtain ⟨k, hk_in, hk_lt⟩ := (hev_in.and hev_lt).exists
  have hle := hbump_all (qk k) hk_in
  linarith

/-- Dual unconditional Perron bump criterion: the upper semicontinuous envelope $u^*$ of a bounded
lower semicontinuous viscosity supersolution $u$ on $D_\Omega$ maximal under downward interior
Perron bumps is a viscosity subsolution in $\Omega$. -/
theorem isViscositySubsol_uscEnv_of_self_bump {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hu_bnd : ∀ p ∈ parabolicDomain Ω, |u p| ≤ M)
    (hu_lsc : LowerSemicontinuousOn u Ω)
    (hu_sup : IsViscositySupersol α Ω 0 u)
    (hu_bump : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ),
      0 < r → closure (nbhdCyl x₀ t₀ r) ⊆ Ω →
      ∀ (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        ContDiffOn ℝ 1 φ (closure (nbhdCyl x₀ t₀ r)) →
      ∀ δ : ℝ, 0 < δ →
        (∀ p ∈ closure (nbhdCyl x₀ t₀ r) \ nbhdCyl x₀ t₀ r, u p ≤ φ p - δ) →
        IsViscositySupersol α Ω 0
          (fun p ↦ @ite _ (p ∈ nbhdCyl x₀ t₀ r) (Classical.propDecidable _)
            (min (u p) (φ p - δ)) (u p)) →
        ∀ p ∈ nbhdCyl x₀ t₀ r, u p ≤ φ p - δ) :
    IsViscositySubsol α Ω 0 (uscEnv Ω u) := by
  classical
  have hneg_sup : IsViscositySupersol α Ω 0 (lscEnv Ω (-u)) := by
    refine isViscositySupersol_lscEnv_of_self_bump hα0 hα1 hopen hbdd
      (fun p hp ↦ by simpa using hu_bnd p hp) hu_lsc.neg
      (by rw [isViscositySupersol_def, neg_zero] at hu_sup; exact hu_sup) ?_
    intro x₀ t₀ r hr hcb ψ hψ δ hδ hbdy hw_sub p hp_in
    let w' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun q ↦ if q ∈ nbhdCyl x₀ t₀ r then min (u q) ((-ψ) q - δ) else u q
    have hw'_eq : -w' = fun q ↦ if q ∈ nbhdCyl x₀ t₀ r then max ((-u) q) (ψ q + δ) else (-u) q := by
      ext q
      dsimp [w', Pi.neg_apply]
      split_ifs with hp
      · rcases le_total (u q) (-ψ q - δ) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      · rfl
    have hw'_sup : IsViscositySupersol α Ω 0 w' := by
      rw [isViscositySupersol_def, neg_zero, hw'_eq]
      exact hw_sub
    have h1 := hu_bump x₀ t₀ r hr hcb (-ψ) hψ.neg δ hδ
      (fun q hq ↦ by
        have h2 := hbdy q hq
        dsimp only [Pi.neg_apply] at h2 ⊢
        linarith)
      hw'_sup p hp_in
    dsimp only [Pi.neg_apply] at h1 ⊢
    linarith
  have heq_neg : uscEnv Ω u = -lscEnv Ω (-u) := by
    ext p
    have h1 := uscEnv_neg Ω (-u) p
    rw [neg_neg] at h1
    rw [h1]
    simp
  rw [heq_neg, ← neg_zero, ← isViscositySupersol_def]
  exact hneg_sup

/-- For $f \in \mathcal{L}_g^{\mathrm{usc}}$ and $g \in C(D_\Omega \setminus \Omega)$, the boundary
modification `bdyModifyLower Ω f g` is upper semicontinuous on $\mathbb{R}^n \times [T_0, T)$. -/
theorem upperSemicontinuousOn_Ico_of_bdyModifyLower {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hf : f ∈ perronLowerClassIco α Ω g) :
    UpperSemicontinuousOn (bdyModifyLower Ω f g)
      (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)) := by
  rw [mem_perronLowerClassIco_iff] at hf
  obtain ⟨⟨Mf, hMf⟩, _, hf_usc, hf_bdy, _⟩ := hf
  intro p₀ hp₀ b hb
  by_cases hp₀Ω : p₀ ∈ Ω
  · have hb' : f p₀ < b := by rwa [bdyModifyLower_of_mem hp₀Ω] at hb
    have h1 := hf_usc p₀ hp₀Ω b hb'
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    refine Filter.Eventually.mono (Filter.inter_mem (hopen.mem_nhds hp₀Ω) h1)
      fun q ⟨hqΩ, hqb⟩ _ ↦ ?_
    dsimp only; rw [bdyModifyLower_of_mem hqΩ]; exact hqb hqΩ
  · have hp₀_parab : p₀ ∈ parabolicDomain Ω := ⟨trivial, Set.Ico_subset_Icc_self hp₀.2⟩
    have hfb : g p₀ < b := by rwa [bdyModifyLower_of_notMem hp₀Ω] at hb
    have hev_g : ∀ᶠ q in 𝓝[parabolicDomain Ω \ Ω] p₀, g q < b :=
      (hg_cont p₀ ⟨hp₀_parab, hp₀Ω⟩).eventually (Iio_mem_nhds hfb)
    by_cases hp₀_cl : p₀ ∈ closure Ω
    · have hp₀_red : p₀ ∈ reducedBoundary Ω :=
        ⟨⟨hp₀_cl, by rwa [hopen.interior_eq]⟩, trivial, hp₀.2⟩
      have hlt_b : Filter.limsup f (𝓝[Ω] p₀) < b := lt_of_le_of_lt (hf_bdy p₀ hp₀_red) hfb
      have hev_Ω : ∀ᶠ q in 𝓝[Ω] p₀, f q < b :=
        Filter.eventually_lt_of_limsup_lt hlt_b
          ⟨|Mf| + 1, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hqΩ ↦ by
            have h2 := abs_le.1 (hMf q (subset_parabolicDomain hopen hbdd hqΩ))
            linarith [le_abs_self Mf])⟩
      rw [eventually_nhdsWithin_iff] at hev_Ω hev_g ⊢
      refine (hev_Ω.and hev_g).mono fun q ⟨hqΩ, hqg⟩ hq_ico ↦ ?_
      dsimp only
      by_cases hq_in : q ∈ Ω
      · rw [bdyModifyLower_of_mem hq_in]; exact hqΩ hq_in
      · rw [bdyModifyLower_of_notMem hq_in]
        exact hqg ⟨⟨trivial, Set.Ico_subset_Icc_self hq_ico.2⟩, hq_in⟩
    · rw [eventually_nhdsWithin_iff] at hev_g ⊢
      refine Filter.Eventually.mono
        (Filter.inter_mem (isClosed_closure.isOpen_compl.mem_nhds hp₀_cl) hev_g)
        fun q ⟨hq_ncl, hqg⟩ hq_ico ↦ ?_
      have hq_in : q ∉ Ω := fun h ↦ hq_ncl (subset_closure h)
      dsimp only; rw [bdyModifyLower_of_notMem hq_in]
      exact hqg ⟨⟨trivial, Set.Ico_subset_Icc_self hq_ico.2⟩, hq_in⟩

/-- For $v \in \mathcal{U}_g^{\mathrm{lsc}}$ and $g \in C(D_\Omega \setminus \Omega)$, the boundary
modification `bdyModifyUpper Ω v g` is lower semicontinuous on $\mathbb{R}^n \times [T_0, T)$. -/
theorem lowerSemicontinuousOn_Ico_of_bdyModifyUpper {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hv : v ∈ perronUpperClassIco α Ω g) :
    LowerSemicontinuousOn (bdyModifyUpper Ω v g)
      (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)) := by
  rw [mem_perronUpperClassIco_iff] at hv
  obtain ⟨⟨Mv, hMv⟩, hsup_v, hv_lsc, hv_bdy, hv_compl⟩ := hv
  have hneg : -v ∈ perronLowerClassIco α Ω (-g) := by
    rw [mem_perronLowerClassIco_iff]
    refine ⟨⟨Mv, fun p hp ↦ by simpa using hMv p hp⟩, ?_, hv_lsc.neg,
      fun ξ₀ hξ₀ ↦ ?_, fun p hp ↦ neg_le_neg (hv_compl p hp)⟩
    · rw [isViscositySupersol_def, neg_zero] at hsup_v; exact hsup_v
    · rw [Filter.limsup_eq]
      refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      have hlt_b : -b < Filter.liminf v (𝓝[Ω] ξ₀) := by
        have h1 := hv_bdy ξ₀ hξ₀; dsimp [Pi.neg_apply] at hb; linarith
      have hev_v : ∀ᶠ q in 𝓝[Ω] ξ₀, -b < v q := by
        rw [Filter.liminf_eq] at hlt_b
        obtain ⟨a, ha, hab⟩ := (lt_csSup_iff ⟨|Mv| + 1, by
          rintro x hx
          have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1.1
          obtain ⟨q, hqx, hqΩ⟩ := (hx.and self_mem_nhdsWithin).exists
          have h2 := abs_le.1 (hMv q (subset_parabolicDomain hopen hbdd hqΩ))
          linarith [le_abs_self Mv]⟩
          ⟨-(|Mv| + 1), eventually_nhdsWithin_of_forall fun q hqΩ ↦ by
            have h2 := abs_le.1 (hMv q (subset_parabolicDomain hopen hbdd hqΩ))
            linarith [le_abs_self Mv]⟩).1 hlt_b
        exact ha.mono fun q hq ↦ lt_of_lt_of_le hab hq
      refine csInf_le ⟨-(|Mv| + 1), ?_⟩
        (hev_v.mono fun q hq ↦ by dsimp [Pi.neg_apply]; linarith)
      rintro a ha
      have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1.1
      obtain ⟨q, hqa, hqΩ⟩ := (ha.and self_mem_nhdsWithin).exists
      have h2 := abs_le.1 (hMv q (subset_parabolicDomain hopen hbdd hqΩ))
      dsimp [Pi.neg_apply] at hqa; linarith [le_abs_self Mv]
  have husc := upperSemicontinuousOn_Ico_of_bdyModifyLower hopen hbdd hg_cont.neg hneg
  have heq_neg : -bdyModifyUpper Ω v g = bdyModifyLower Ω (-v) (-g) := by
    ext p; simp only [Pi.neg_apply]
    by_cases hp : p ∈ Ω
    · rw [bdyModifyUpper_of_mem hp, bdyModifyLower_of_mem hp]; rfl
    · rw [bdyModifyUpper_of_notMem hp, bdyModifyLower_of_notMem hp]; rfl
  intro p hp a ha
  have h1 := husc p hp (-a) (by dsimp [Pi.neg_apply] at ha ⊢; rw [← heq_neg]; simp; linarith)
  refine h1.mono fun q hq ↦ ?_
  rw [← heq_neg] at hq; simp only [Pi.neg_apply, neg_lt_neg_iff] at hq; exact hq

/-- Two bounded functions agreeing on $\mathbb{R}^n \times (T_0, T)$ share the viscosity
subsolution property in $\Omega$. -/
theorem isViscositySubsol_of_eq_Ioo {α : ℝ} (hα0 : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hu_bnd : ∀ p ∈ parabolicDomain Ω, |u p| ≤ M)
    (heq_Ioo : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo (timeInf Ω) (timeSup Ω),
      u (x, t) = v (x, t))
    (hsub_v : IsViscositySubsol α Ω 0 v) :
    IsViscositySubsol α Ω 0 u := by
  have heq_Ω : ∀ p ∈ Ω, u p = v p := fun p hp ↦
    heq_Ioo p.1 p.2 (subset_spatialProj_prod_Ioo hopen hbdd hp).2
  refine ⟨upperSemicontinuousOn_congr hsub_v.1 heq_Ω,
    hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hu_bnd (x, t) ⟨trivial, ht⟩), ?_⟩
  intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
  have ht₀_Ioo : t₀ ∈ Set.Ioo (timeInf Ω) (timeSup Ω) :=
    (subset_spatialProj_prod_Ioo hopen hbdd hΩ).2
  have hpt : ∀ y, patchTestFun v N I φ (y, t₀) = patchTestFun u N I φ (y, t₀) := by
    intro y; by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      exact (heq_Ioo y t₀ ht₀_Ioo).symm
  have hSN0 : BddAbove ((fun y ↦ (patchTestFun v N I φ (y, t₀) -
      patchTestFun v N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
    simpa only [hpt] using hSN
  have hsub0 := hsub_v.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ
    (heq.trans (heq_Ioo x₀ t₀ ht₀_Ioo))
    (fun p hp ↦ by rw [← heq_Ω p (hsubΩ hp)]; exact hle p hp) hSN0
  have hlap : nonlocalInfLap α (patchTestFun v N I φ) x₀ t₀ =
      nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ := by
    rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
      nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]; simp only [hpt]
  linarith

/-- Two bounded functions agreeing on $\mathbb{R}^n \times (T_0, T)$ share the viscosity
supersolution property in $\Omega$. -/
theorem isViscositySupersol_of_eq_Ioo {α : ℝ} (hα0 : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hu_bnd : ∀ p ∈ parabolicDomain Ω, |u p| ≤ M)
    (heq_Ioo : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo (timeInf Ω) (timeSup Ω),
      u (x, t) = v (x, t))
    (hsup_v : IsViscositySupersol α Ω 0 v) :
    IsViscositySupersol α Ω 0 u := by
  rw [isViscositySupersol_def, neg_zero] at hsup_v ⊢
  exact isViscositySubsol_of_eq_Ioo hα0 hopen hbdd
    (fun p hp ↦ by simpa using hu_bnd p hp)
    (fun x t ht ↦ by simp only [Pi.neg_apply, heq_Ioo x t ht])
    hsup_v

/-- If $w$ is bounded on $D_\Omega$, equals $g$ on $D_\Omega \setminus \Omega$, and converges
to $g(\xi_0)$ from $\Omega$ at every reduced boundary point $\xi_0 \in \partial_p \Omega$, then both
`uscEnv Ω w` and `lscEnv Ω w` equal $g$ at every point of $(D_\Omega \setminus \Omega) \cap
\{t < T\}$. -/
theorem uscEnv_eq_and_lscEnv_eq_of_tendsto_bdy
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω)
    {w g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hw_bnd : ∀ p ∈ parabolicDomain Ω, |w p| ≤ M)
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hw_compl : ∀ p ∈ parabolicDomain Ω \ Ω, w p = g p)
    (hw_bdy : ∀ ξ₀ ∈ reducedBoundary Ω, Tendsto w (𝓝[Ω] ξ₀) (𝓝 (g ξ₀)))
    {p₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hp₀ : p₀ ∈ parabolicDomain Ω \ Ω)
    (hp₀T : p₀.2 < timeSup Ω) :
    uscEnv Ω w p₀ = g p₀ ∧ lscEnv Ω w p₀ = g p₀ := by
  have hlim : Tendsto w (𝓝[parabolicDomain Ω] p₀) (𝓝 (g p₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h2 := Metric.tendsto_nhds.1 (hg_cont p₀ hp₀) ε hε
    rw [eventually_nhdsWithin_iff] at h2 ⊢
    by_cases hp₀_cl : p₀ ∈ closure Ω
    · have hp₀_red : p₀ ∈ reducedBoundary Ω :=
        ⟨⟨hp₀_cl, by rw [hopen.interior_eq]; exact hp₀.2⟩, trivial, hp₀.1.2.1, hp₀T⟩
      have h1 := Metric.tendsto_nhds.1 (hw_bdy p₀ hp₀_red) ε hε
      rw [eventually_nhdsWithin_iff] at h1
      refine (h1.and h2).mono fun q ⟨hq1, hq2⟩ hq_slab ↦ ?_
      by_cases hqΩ : q ∈ Ω
      · exact hq1 hqΩ
      · rw [hw_compl q ⟨hq_slab, hqΩ⟩]; exact hq2 ⟨hq_slab, hqΩ⟩
    · refine Filter.Eventually.mono
        (Filter.inter_mem (isClosed_closure.isOpen_compl.mem_nhds hp₀_cl) h2)
        fun q ⟨hq_ncl, hq2⟩ hq_slab ↦ ?_
      have hqΩ : q ∉ Ω := fun h ↦ hq_ncl (subset_closure h)
      rw [hw_compl q ⟨hq_slab, hqΩ⟩]; exact hq2 ⟨hq_slab, hqΩ⟩
  have hdiff : ∀ ε > 0, uscEnv Ω w p₀ - lscEnv Ω w p₀ ≤ 2 * ε := by
    intro ε hε
    have hev := eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hlim ε hε)
    rw [Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨r, hr, hball⟩ := hev
    have : (𝓝[parabolicDomain Ω] p₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hp₀.1)
    have husc_le : uscEnv Ω w p₀ ≤ g p₀ + ε := by
      rw [uscEnv_def, PDE.uscEnvelopeOn_def]
      refine Filter.limsup_le_of_le
        (Filter.IsBoundedUnder.isCoboundedUnder_le
          ⟨-M, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hq ↦
            (abs_le.1 (hw_bnd q hq)).1)⟩)
        (eventually_nhdsWithin_iff.2 (Filter.Eventually.mono (Metric.ball_mem_nhds p₀ hr)
          fun q hq_b hq_s ↦ ?_))
      have h1 := abs_lt.1 (by simpa [Real.dist_eq] using hball q hq_b hq_s)
      linarith
    have hlsc_ge : g p₀ - ε ≤ lscEnv Ω w p₀ := by
      rw [lscEnv_def, PDE.lscEnvelopeOn_def]
      refine Filter.le_liminf_of_le
        (Filter.IsBoundedUnder.isCoboundedUnder_ge
          ⟨M, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hq ↦
            (abs_le.1 (hw_bnd q hq)).2)⟩)
        (eventually_nhdsWithin_iff.2 (Filter.Eventually.mono (Metric.ball_mem_nhds p₀ hr)
          fun q hq_b hq_s ↦ ?_))
      have h1 := abs_lt.1 (by simpa [Real.dist_eq] using hball q hq_b hq_s)
      linarith
    linarith
  have hle_usc : g p₀ ≤ uscEnv Ω w p₀ := by
    rw [← hw_compl p₀ hp₀]; exact PDE.le_uscEnvelopeOn hw_bnd hp₀.1
  have hlsc_le : lscEnv Ω w p₀ ≤ g p₀ := by
    rw [← hw_compl p₀ hp₀]; exact PDE.lscEnvelopeOn_le hw_bnd hp₀.1
  have husc_le_lsc : uscEnv Ω w p₀ ≤ lscEnv Ω w p₀ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [hdiff (ε / 2) (half_pos hε)]
  exact ⟨le_antisymm (husc_le_lsc.trans hlsc_le) hle_usc,
    le_antisymm hlsc_le (hle_usc.trans husc_le_lsc)⟩

/-- Boundary modification preserves the viscosity subsolution property on $\Omega$ for any bounded
subsolution $u$ satisfying $u \le g$ on $D_\Omega \setminus \Omega$. -/
theorem isViscositySubsol_bdyModifyLower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {Mu Mg : ℝ}
    (hsub : IsViscositySubsol α Ω 0 u)
    (hbnd_u : ∀ p ∈ parabolicDomain Ω, |u p| ≤ Mu)
    (hbnd_g : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ Mg)
    (hcompl : ∀ p ∈ parabolicDomain Ω \ Ω, u p ≤ g p) :
    IsViscositySubsol α Ω 0 (bdyModifyLower Ω u g) := by
  have hle_u : ∀ p ∈ parabolicDomain Ω, u p ≤ bdyModifyLower Ω u g p := by
    intro p hp; by_cases hpΩ : p ∈ Ω
    · rw [bdyModifyLower_of_mem hpΩ]
    · rw [bdyModifyLower_of_notMem hpΩ]; exact hcompl p ⟨hp, hpΩ⟩
  have hbnd_tilde : ∀ p ∈ parabolicDomain Ω, |bdyModifyLower Ω u g p| ≤ max Mu Mg := by
    intro p hp; by_cases hpΩ : p ∈ Ω
    · rw [bdyModifyLower_of_mem hpΩ]; exact (hbnd_u p hp).trans (le_max_left _ _)
    · rw [bdyModifyLower_of_notMem hpΩ]; exact (hbnd_g p ⟨hp, hpΩ⟩).trans (le_max_right _ _)
  have husc_tilde : UpperSemicontinuousOn (bdyModifyLower Ω u g) Ω := by
    intro p₀ hp₀ b hb
    have hb' : u p₀ < b := by rwa [bdyModifyLower_of_mem hp₀] at hb
    have h1 := hsub.1 p₀ hp₀ b hb'
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    refine Filter.Eventually.mono (Filter.inter_mem (hopen.mem_nhds hp₀) h1)
      fun q ⟨hqΩ, hqb⟩ _ ↦ ?_
    dsimp only; rw [bdyModifyLower_of_mem hqΩ]; exact hqb hqΩ
  rw [isViscositySubsol_iff_strict hα0 hα1.le hopen hbdd 0 _]
  refine ⟨husc_tilde,
    hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hbnd_tilde (x, t) ⟨trivial, ht⟩), ?_⟩
  intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
  have heq0 : φ (x₀, t₀) = u (x₀, t₀) := heq.trans (bdyModifyLower_of_mem hΩ)
  have hle0 : ∀ p ∈ N ×ˢ I, u p ≤ φ p := by
    intro p hp
    by_cases hp0 : p = (x₀, t₀)
    · rw [hp0, ← heq0]
    · have h1 := hle p hp hp0
      rw [bdyModifyLower_of_mem (hsubΩ hp)] at h1
      exact h1.le
  have hSN0 : BddAbove ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
      patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
    obtain ⟨Mb, hMb⟩ := hSN
    refine ⟨Mb, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hMb ⟨y, hy, rfl⟩
    dsimp only at h1
    rw [patchTestFun_of_mem hxI] at h1 ⊢
    refine (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)).trans h1
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      have ht_slab : (y, t₀) ∈ parabolicDomain Ω :=
        ⟨trivial, (subset_parabolicDomain hopen hbdd hΩ).2⟩
      linarith [hle_u (y, t₀) ht_slab]
  have hsub0 := hsub.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq0 hle0 hSN0
  have hbnd0 := bdd_diffQuot_of_subsol_touch hα0 hα1 hopen hbdd hsub hΩ hN hI hxI hsubΩ
    hφ heq0 hle0
  have hbnd0' : BddBelow ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
      patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
    obtain ⟨L0, hL0⟩ := hbnd0.2
    refine ⟨L0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (hL0 ⟨y, hy, rfl⟩).trans ?_
    rw [patchTestFun_of_mem hxI, heq0]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
      linarith [hle0 (y, t₀) ⟨hyN, hxI.2⟩]
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
  have hlap_mono : nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ ≤
      nonlocalInfLap α (patchTestFun (bdyModifyLower Ω u g) N I φ) x₀ t₀ := by
    refine nonlocalInfLap_le_of_pointwise_le
      (by rw [patchTestFun_of_mem hxI, patchTestFun_of_mem hxI]) (fun y ↦ ?_) hbnd0' hSN
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      have ht_slab : (y, t₀) ∈ parabolicDomain Ω :=
        ⟨trivial, (subset_parabolicDomain hopen hbdd hΩ).2⟩
      exact hle_u (y, t₀) ht_slab
  linarith

/-- Boundary modification preserves the viscosity supersolution property on $\Omega$ for any bounded
supersolution $v$ satisfying $g \le v$ on $D_\Omega \setminus \Omega$. -/
theorem isViscositySupersol_bdyModifyUpper {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {v g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {Mv Mg : ℝ}
    (hsup : IsViscositySupersol α Ω 0 v)
    (hbnd_v : ∀ p ∈ parabolicDomain Ω, |v p| ≤ Mv)
    (hbnd_g : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ Mg)
    (hcompl : ∀ p ∈ parabolicDomain Ω \ Ω, g p ≤ v p) :
    IsViscositySupersol α Ω 0 (bdyModifyUpper Ω v g) := by
  rw [isViscositySupersol_def, neg_zero] at hsup ⊢
  have hsub := isViscositySubsol_bdyModifyLower hα0 hα1 hopen hbdd hsup
    (fun p hp ↦ by simpa using hbnd_v p hp)
    (fun p hp ↦ by simpa using hbnd_g p hp)
    (fun p hp ↦ neg_le_neg (hcompl p hp))
  have heq : -bdyModifyUpper Ω v g = bdyModifyLower Ω (-v) (-g) := by
    ext p; by_cases hpΩ : p ∈ Ω
    · simp only [Pi.neg_apply]; rw [bdyModifyUpper_of_mem hpΩ, bdyModifyLower_of_mem hpΩ]; rfl
    · simp only [Pi.neg_apply]; rw [bdyModifyUpper_of_notMem hpΩ, bdyModifyLower_of_notMem hpΩ]; rfl
  rwa [heq]

/-- Continuity on `Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)` from continuity on
`Ω ∪ reducedBoundary Ω`, continuity of boundary data `g` on `parabolicDomain Ω \ Ω`, and
agreement `u = g` on `parabolicDomain Ω \ Ω`. -/
theorem continuousOn_Ico_of_union_reducedBoundary
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hu_un : ContinuousOn u (Ω ∪ reducedBoundary Ω))
    (hu_compl : ∀ p ∈ parabolicDomain Ω \ Ω, u p = g p) :
    ContinuousOn u (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)) := by
  intro p₀ hp₀
  by_cases hp₀Ω : p₀ ∈ Ω
  · exact (hu_un.continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds hp₀Ω) Set.subset_union_left)).continuousWithinAt
  · have hp₀_parab : p₀ ∈ parabolicDomain Ω := ⟨trivial, Set.Ico_subset_Icc_self hp₀.2⟩
    have hval0 : u p₀ = g p₀ := hu_compl p₀ ⟨hp₀_parab, hp₀Ω⟩
    by_cases hp₀_cl : p₀ ∈ closure Ω
    · have hp₀_red : p₀ ∈ reducedBoundary Ω :=
        ⟨⟨hp₀_cl, by rwa [hopen.interior_eq]⟩, trivial, hp₀.2⟩
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.1 (hu_un p₀ (Or.inr hp₀_red)) ε hε
      have h2 := Metric.tendsto_nhds.1 (hg_cont p₀ ⟨hp₀_parab, hp₀Ω⟩) ε hε
      rw [eventually_nhdsWithin_iff] at h1 h2 ⊢
      refine (h1.and h2).mono fun p ⟨h1p, h2p⟩ hp_ico ↦ ?_
      by_cases hpΩ : p ∈ Ω
      · exact h1p (Or.inl hpΩ)
      · have hp_parab : p ∈ parabolicDomain Ω := ⟨trivial, Set.Ico_subset_Icc_self hp_ico.2⟩
        rw [hu_compl p ⟨hp_parab, hpΩ⟩, hval0]
        exact h2p ⟨hp_parab, hpΩ⟩
    · rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have h2 := Metric.tendsto_nhds.1 (hg_cont p₀ ⟨hp₀_parab, hp₀Ω⟩) ε hε
      rw [eventually_nhdsWithin_iff] at h2 ⊢
      refine Filter.Eventually.mono
        (Filter.inter_mem (isClosed_closure.isOpen_compl.mem_nhds hp₀_cl) h2)
        fun p ⟨hp_ncl, h2p⟩ hp_ico ↦ ?_
      have hpΩ : p ∉ Ω := fun h ↦ hp_ncl (subset_closure h)
      have hp_parab : p ∈ parabolicDomain Ω := ⟨trivial, Set.Ico_subset_Icc_self hp_ico.2⟩
      rw [hu_compl p ⟨hp_parab, hpΩ⟩, hval0]
      exact h2p ⟨hp_parab, hpΩ⟩

/-- Top-slice barrier penalization: adding `ε / (t - T)` (truncated below by `-B - 1`) preserves
the viscosity subsolution property in `Ω` while pushing values below `-B - 1` at `t = T`. -/
theorem isViscositySubsol_trunc_add_inv_sub_top {α B ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub : IsViscositySubsol α Ω 0 u)
    (hBu : ∀ p ∈ parabolicDomain Ω, |u p| ≤ B) (hε : 0 < ε) :
    IsViscositySubsol α Ω 0
      (fun p ↦ if p.2 = timeSup Ω then -B - 1
        else max (-B - 1) (u p + ε / (p.2 - timeSup Ω))) := by
  set T := timeSup Ω
  let u_ε : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p.2 = T then -B - 1 else max (-B - 1) (u p + ε / (p.2 - T))
  have hu_ε_bnd : ∀ p ∈ parabolicDomain Ω, |u_ε p| ≤ B + 1 := by
    intro p hp
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBu p hp)
    dsimp [u_ε]
    split_ifs with hpT
    · rw [abs_le]; constructor <;> linarith
    · have ht_lt : p.2 < T := lt_of_le_of_ne hp.2.2 hpT
      have hdiv : ε / (p.2 - T) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 ht_lt.le)
      have h1 := abs_le.1 (hBu p hp)
      rw [abs_le]
      constructor
      · exact le_trans (by linarith) (le_max_left (-B - 1) _)
      · exact max_le (by linarith) (by linarith)
  refine ⟨?_, hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hu_ε_bnd (x, t) ⟨trivial, ht⟩), ?_⟩
  · intro p₀ hp₀ b hb
    have ht₀_lt : p₀.2 < T := (subset_spatialProj_prod_Ioo hopen hbdd hp₀).2.2
    have hopen_lt : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < T} :=
      isOpen_lt continuous_snd continuous_const
    have h1 := hsub.1 p₀ hp₀ (b - ε / (p₀.2 - T)) (by
      dsimp [u_ε] at hb
      rw [ite_eq_right ht₀_lt.ne] at hb
      linarith [le_max_right (-B - 1) (u p₀ + ε / (p₀.2 - T))])
    have hcont_div : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ε / (p.2 - T)) p₀ :=
      continuousAt_const.div (continuous_snd.continuousAt.sub continuousAt_const)
        (sub_ne_zero.2 ht₀_lt.ne)
    have h2 : ∀ᶠ p in 𝓝 p₀, ε / (p.2 - T) < ε / (p₀.2 - T) + (b -
        max (-B - 1) (u p₀ + ε / (p₀.2 - T))) / 2 :=
      hcont_div.eventually (Iio_mem_nhds (by
        dsimp [u_ε] at hb; rw [ite_eq_right ht₀_lt.ne] at hb; linarith))
    have h1' := hsub.1 p₀ hp₀ (max (-B - 1) (u p₀ + ε / (p₀.2 - T)) - ε / (p₀.2 - T) +
      (b - max (-B - 1) (u p₀ + ε / (p₀.2 - T))) / 2) (by
        dsimp [u_ε] at hb
        rw [ite_eq_right ht₀_lt.ne] at hb
        have hle : u p₀ ≤ max (-B - 1) (u p₀ + ε / (p₀.2 - T)) - ε / (p₀.2 - T) := by
          linarith [le_max_right (-B - 1) (u p₀ + ε / (p₀.2 - T))]
        linarith)
    rw [eventually_nhdsWithin_iff] at h1' ⊢
    refine Filter.Eventually.mono
      (Filter.inter_mem (hopen_lt.mem_nhds ht₀_lt) (Filter.inter_mem h1' h2))
      fun p ⟨hp_lt, hup, hdivp⟩ hpΩ ↦ ?_
    dsimp [u_ε] at hb ⊢
    rw [ite_eq_right ht₀_lt.ne] at hb
    rw [ite_eq_right (ne_of_lt hp_lt)]
    have hup' := hup hpΩ
    have hdivp' : ε / (p.2 - T) < ε / (p₀.2 - T) + (b -
        max (-B - 1) (u p₀ + ε / (p₀.2 - T))) / 2 := hdivp
    dsimp only at hup'
    exact max_lt (by linarith [le_max_left (-B - 1) (u p₀ + ε / (p₀.2 - T))]) (by linarith)
  · intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
    have ht₀_lt : t₀ < T := (subset_spatialProj_prod_Ioo hopen hbdd hΩ).2.2
    have heq0 : u_ε (x₀, t₀) = max (-B - 1) (u (x₀, t₀) + ε / (t₀ - T)) := by
      dsimp [u_ε]; exact ite_eq_right ht₀_lt.ne
    rcases max_cases (-B - 1) (u (x₀, t₀) + ε / (t₀ - T)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · have hmin_t : IsLocalMin (fun t ↦ φ (x₀, t)) t₀ := by
        refine Filter.eventually_of_mem (hI.mem_nhds hxI.2) fun t ht ↦ ?_
        have hxIt : (x₀, t) ∈ N ×ˢ I := ⟨hxI.1, ht⟩
        have hp_lt : t < T := (subset_spatialProj_prod_Ioo hopen hbdd (hsubΩ hxIt)).2.2
        have h1 : -B - 1 ≤ u_ε (x₀, t) := by
          dsimp [u_ε]; rw [ite_eq_right hp_lt.ne]; exact le_max_left _ _
        have h2 := hle (x₀, t) hxIt
        linarith [heq, heq0, hmax]
      have hderiv0 : deriv (fun t ↦ φ (x₀, t)) t₀ = 0 :=
        IsLocalMin.deriv_eq_zero (f := fun t ↦ φ (x₀, t)) hmin_t
      have hlap_nonneg : 0 ≤ nonlocalInfLap α (patchTestFun u_ε N I φ) x₀ t₀ := by
        rw [nonlocalInfLap_def]
        have hquot_nonneg : ∀ y,
            0 ≤ (patchTestFun u_ε N I φ (y, t₀) - patchTestFun u_ε N I φ (x₀, t₀)) /
              ‖x₀ - y‖ ^ α := by
          intro y
          rw [patchTestFun_of_mem hxI, heq]
          dsimp only
          rw [ite_eq_right ht₀_lt.ne, hmax]
          refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) α)
          by_cases hyN : y ∈ N
          · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
            have h1 := hle (y, t₀) ⟨hyN, hxI.2⟩
            have h2 : -B - 1 ≤ u_ε (y, t₀) := by
              dsimp [u_ε]; rw [ite_eq_right ht₀_lt.ne]; exact le_max_left _ _
            linarith
          · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
            have h2 : -B - 1 ≤ u_ε (y, t₀) := by
              dsimp [u_ε]; rw [ite_eq_right ht₀_lt.ne]; exact le_max_left _ _
            linarith
        have hpos_nonneg : 0 ≤ nonlocalInfLapPos α (patchTestFun u_ε N I φ) x₀ t₀ := by
          by_cases hn : n = 0
          · subst hn
            rw [nonlocalInfLapPos_def]
            have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x₀} = ∅ := by
              ext y; simp [Subsingleton.elim y x₀]
            rw [hemp, Set.image_empty, Real.sSup_empty]
          · obtain ⟨y₀, hy₀⟩ := nonempty_ne_point (Nat.pos_of_ne_zero hn) x₀
            rw [nonlocalInfLapPos_def]
            exact (hquot_nonneg y₀).trans (le_csSup hSN ⟨y₀, hy₀, rfl⟩)
        have hneg_nonneg : 0 ≤ nonlocalInfLapNeg α (patchTestFun u_ε N I φ) x₀ t₀ := by
          by_cases hn : n = 0
          · subst hn
            rw [nonlocalInfLapNeg_def]
            have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x₀} = ∅ := by
              ext y; simp [Subsingleton.elim y x₀]
            rw [hemp, Set.image_empty, Real.sInf_empty]
          · obtain ⟨y₀, hy₀⟩ := nonempty_ne_point (Nat.pos_of_ne_zero hn) x₀
            rw [nonlocalInfLapNeg_def]
            refine Real.sInf_nonneg ?_
            rintro _ ⟨y, _, rfl⟩
            exact hquot_nonneg y
        linarith [hpos_nonneg, hneg_nonneg]
      rw [hderiv0, zero_sub]
      exact neg_nonpos.2 hlap_nonneg
    · let I' := I ∩ Set.Iio T
      have hI' : IsOpen I' := hI.inter isOpen_Iio
      have hxI' : (x₀, t₀) ∈ N ×ˢ I' := ⟨hxI.1, hxI.2, ht₀_lt⟩
      let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ φ p - ε / (p.2 - T)
      have hψ_cd : ContDiffOn ℝ 1 ψ (N ×ˢ I') := by
        intro p hp
        have hsub_ne : p.2 - T ≠ 0 := sub_ne_zero.2 hp.2.2.ne
        exact ContDiffWithinAt.sub
          ((hφ p ⟨hp.1, hp.2.1⟩).mono (Set.prod_mono Subset.rfl Set.inter_subset_left))
          ((contDiffWithinAt_const (c := ε)).div
            (contDiff_snd.contDiffWithinAt.sub (contDiffWithinAt_const (c := T))) hsub_ne)
      have hψ_eq : ψ (x₀, t₀) = u (x₀, t₀) := by
        dsimp [ψ]
        rw [heq]
        dsimp [u_ε]
        rw [ite_eq_right ht₀_lt.ne, hmax]
        ring
      have hψ_le : ∀ p ∈ N ×ˢ I', u p ≤ ψ p := by
        intro p hp
        have h1 := hle p ⟨hp.1, hp.2.1⟩
        have h2 : u p + ε / (p.2 - T) ≤ u_ε p := by
          dsimp [u_ε]; rw [ite_eq_right hp.2.2.ne]; exact le_max_right _ _
        dsimp [ψ]; linarith
      have hSN_ψ : BddAbove ((fun y ↦ (patchTestFun u N I' ψ (y, t₀) -
          patchTestFun u N I' ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
        obtain ⟨Mb, hMb⟩ := hSN
        refine ⟨Mb, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hMb ⟨y, hy, rfl⟩
        dsimp only at h1
        rw [patchTestFun_of_mem hxI', hψ_eq]
        rw [patchTestFun_of_mem hxI, heq] at h1
        dsimp [u_ε] at h1
        rw [ite_eq_right ht₀_lt.ne, hmax] at h1
        refine (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)).trans h1
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI'.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
          dsimp [ψ]; ring_nf; exact le_rfl
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
          have h2 : u (y, t₀) + ε / (t₀ - T) ≤ u_ε (y, t₀) := by
            dsimp [u_ε]; rw [ite_eq_right ht₀_lt.ne]; exact le_max_right _ _
          linarith
      have hsub_u := hsub.2.2 x₀ t₀ hΩ N I' hN hI' hxI'
        (Set.prod_mono Subset.rfl Set.inter_subset_left |>.trans hsubΩ) ψ hψ_cd hψ_eq hψ_le hSN_ψ
      have hderiv_ψ : deriv (fun t ↦ ψ (x₀, t)) t₀ =
          deriv (fun t ↦ φ (x₀, t)) t₀ + ε / (t₀ - T) ^ 2 := by
        have hd_φ : DifferentiableAt ℝ (fun t ↦ φ (x₀, t)) t₀ :=
          differentiableAt_snd_of_contDiffOn hI hφ hxI
        have hd_sub : HasDerivAt (fun t : ℝ ↦ t - T) 1 t₀ :=
          (hasDerivAt_id t₀).sub_const T
        have hd_inv : HasDerivAt (fun t : ℝ ↦ ε / (t - T)) (-ε / (t₀ - T) ^ 2) t₀ := by
          have h := (hd_sub.inv (sub_ne_zero.2 ht₀_lt.ne)).const_mul ε
          convert h using 1
          · ext t; simp [div_eq_mul_inv]
          · ring
        have htot : HasDerivAt (fun t ↦ ψ (x₀, t))
            (deriv (fun t ↦ φ (x₀, t)) t₀ - -ε / (t₀ - T) ^ 2) t₀ :=
          hd_φ.hasDerivAt.sub hd_inv
        rw [htot.deriv]; ring
      have hbnd_pt_u_below : BddBelow ((fun y ↦ (patchTestFun u N I' ψ (y, t₀) -
          patchTestFun u N I' ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
        obtain ⟨r_b, hr_b, hcb_b⟩ := exists_closed_nbhdCyl_subset hN hI' hxI'
        have hbnd_loc := bdd_diffQuot_patchTestFun_any hα0 hα1
          (hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hBu (x, t) ⟨trivial, ht⟩))
          hr_b (Set.Ioo_subset_Icc_self (subset_spatialProj_prod_Ioo hopen hbdd hΩ).2)
          (hψ_cd.mono (by rw [closure_nbhdCyl_eq x₀ t₀ hr_b]; exact hcb_b))
        obtain ⟨Lb, hLb⟩ := hbnd_loc.2
        refine ⟨Lb, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        refine (hLb ⟨y, hy, rfl⟩).trans (div_le_div_of_nonneg_right ?_
          (Real.rpow_nonneg (norm_nonneg _) α))
        rw [patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr_b), patchTestFun_of_mem hxI']
        by_cases hy_b : y ∈ Metric.ball x₀ r_b
        · have hy_NI' : (y, t₀) ∈ N ×ˢ I' := by
            apply hcb_b
            rw [← closure_nbhdCyl_eq x₀ t₀ hr_b]
            exact subset_closure ⟨hy_b, (mem_nbhdCyl_self x₀ t₀ hr_b).2⟩
          rw [patchTestFun_of_mem ⟨hy_b, (mem_nbhdCyl_self x₀ t₀ hr_b).2⟩,
            patchTestFun_of_mem hy_NI']
        · rw [patchTestFun_of_notMem (fun h ↦ hy_b h.1)]
          by_cases hyN : y ∈ N
          · rw [patchTestFun_of_mem ⟨hyN, hxI'.2⟩]
            exact sub_le_sub_right (hψ_le (y, t₀) ⟨hyN, hxI'.2⟩) _
          · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      have hlap_mono : nonlocalInfLap α (patchTestFun u N I' ψ) x₀ t₀ ≤
          nonlocalInfLap α (patchTestFun u_ε N I φ) x₀ t₀ := by
        have hq_le : ∀ y ≠ x₀,
            (patchTestFun u N I' ψ (y, t₀) - patchTestFun u N I' ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α ≤
              (patchTestFun u_ε N I φ (y, t₀) - patchTestFun u_ε N I φ (x₀, t₀)) /
                ‖x₀ - y‖ ^ α + 0 := by
          intro y _
          rw [patchTestFun_of_mem hxI', hψ_eq, patchTestFun_of_mem hxI, heq]
          dsimp [u_ε]
          rw [ite_eq_right ht₀_lt.ne, hmax, add_zero]
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)
          by_cases hyN : y ∈ N
          · rw [patchTestFun_of_mem ⟨hyN, hxI'.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
            dsimp [ψ]; ring_nf; exact le_rfl
          · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
            have h2 : u (y, t₀) + ε / (t₀ - T) ≤ u_ε (y, t₀) := by
              dsimp [u_ε]; rw [ite_eq_right ht₀_lt.ne]; exact le_max_right _ _
            linarith
        simpa using nonlocalInfLap_le_of_quot_add_le (c := 0) le_rfl hq_le hbnd_pt_u_below hSN
      have hinv_pos : 0 < ε / (t₀ - T) ^ 2 :=
        div_pos hε (sq_pos_of_ne_zero (sub_ne_zero.2 ht₀_lt.ne))
      linarith

end UnconditionalPerronBump

end Papers.arxiv_2609_11311
