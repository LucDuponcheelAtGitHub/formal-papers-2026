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
public import Papers.arxiv_2609_11311.PerronSelfBump

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Viscosity Supersolution and Subsolution Properties of Perron Envelopes

Formalization of Lemma 3.4 of Fejne (`arXiv:2609.11311`):
* `isViscositySupersol_lowerPerronSol`: repaired supersolution statement showing that continuity of
  $\underline{H}_g$ on $\Omega \cup \partial_p \Omega$ alone implies $\underline{H}_g$ is a
  viscosity supersolution of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$.
* `isViscositySubsol_upperPerronSol`: dual repaired subsolution statement showing that continuity
  of $\overline{H}_g$ on $\Omega \cup \partial_p \Omega$ alone implies $\overline{H}_g$ is a
  viscosity subsolution in $\Omega$.
* `not_isViscositySupersol_lowerPerronSol`, `not_isViscositySubsol_upperPerronSol`: explicit
  counterexamples on a punctured cylinder in $\mathbb{R}^1 \times \mathbb{R}$ refuting the literal
  unconditional statement of Lemma 3.4 on general bounded open domains.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_11311

section PerronEnvelopeViscosity

variable {n : ℕ}

private lemma continuousOn_bump_in_open
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω)
    {u ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r δ : ℝ}
    (_hr : 0 < r) (_hcb : closure (nbhdCyl x₀ t₀ r) ⊆ Ω)
    (hu_cont : ContinuousOn u Ω)
    (hψ_cont : ContinuousOn ψ (closure (nbhdCyl x₀ t₀ r)))
    (hbdy : ∀ p ∈ closure (nbhdCyl x₀ t₀ r) \ nbhdCyl x₀ t₀ r, ψ p + δ ≤ u p) :
    ContinuousOn
      (fun p ↦ @ite _ (p ∈ nbhdCyl x₀ t₀ r) (Classical.propDecidable _)
        (max (u p) (ψ p + δ)) (u p)) Ω := by
  classical
  let Q := nbhdCyl x₀ t₀ r
  let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p ∈ Q then max (u p) (ψ p + δ) else u p
  intro q₀ hq₀
  by_cases hq₀Q : q₀ ∈ Q
  · have hmax_cont : ContinuousAt (fun p ↦ max (u p) (ψ p + δ)) q₀ :=
      (hu_cont.continuousAt (hopen.mem_nhds hq₀)).max
        ((hψ_cont.continuousAt (Filter.mem_of_superset ((isOpen_nbhdCyl x₀ t₀ r).mem_nhds hq₀Q)
          subset_closure)).add continuousAt_const)
    have hev : (fun p ↦ max (u p) (ψ p + δ)) =ᶠ[𝓝 q₀] w :=
      Filter.eventually_of_mem ((isOpen_nbhdCyl x₀ t₀ r).mem_nhds hq₀Q) fun p hp ↦ by
        dsimp [w]; exact (ite_eq_left hp).symm
    exact (hmax_cont.congr hev).continuousWithinAt
  · by_cases hq₀_cl : q₀ ∈ closure Q
    · have hψ_le_u : ψ q₀ + δ ≤ u q₀ := hbdy q₀ ⟨hq₀_cl, hq₀Q⟩
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      rw [ite_eq_right hq₀Q]
      intro ε hε
      have hu_nhds := Metric.tendsto_nhds.1 (hu_cont q₀ hq₀) ε hε
      have hψ_nhds := Metric.tendsto_nhds.1 (hψ_cont q₀ hq₀_cl) ε hε
      rw [eventually_nhdsWithin_iff] at hu_nhds hψ_nhds ⊢
      refine (hu_nhds.and hψ_nhds).mono fun p ⟨hup, hψp⟩ hpΩ ↦ ?_
      have hu_abs := abs_lt.1 (by simpa [Real.dist_eq] using hup hpΩ)
      split_ifs with hpQ
      · have hψ_abs := abs_lt.1 (by simpa [Real.dist_eq] using hψp (subset_closure hpQ))
        rw [Real.dist_eq, abs_lt]
        refine ⟨by linarith [le_max_left (u p) (ψ p + δ)], ?_⟩
        rw [sub_lt_iff_lt_add, max_lt_iff]
        exact ⟨by linarith, by linarith⟩
      · exact hup hpΩ
    · have hu_at : ContinuousAt u q₀ := hu_cont.continuousAt (hopen.mem_nhds hq₀)
      have hev : u =ᶠ[𝓝 q₀] w :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hq₀_cl) fun p hp ↦ by
          dsimp [w]; exact (ite_eq_right (fun h ↦ hp (subset_closure h))).symm
      exact (hu_at.congr hev).continuousWithinAt

/-- Lemma 3.4 (repaired supersolution part): If $\underline{H}_g$ is
continuous on $\Omega \cup \partial_p \Omega$, then $\underline{H}_g$ is a viscosity supersolution
of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$. -/
theorem isViscositySupersol_lowerPerronSol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hv_cont : ContinuousOn (lowerPerronSol α Ω g) (Ω ∪ reducedBoundary Ω)) :
    IsViscositySupersol α Ω 0 (lowerPerronSol α Ω g) := by
  classical
  let u := lowerPerronSol α Ω g
  set T₀ := timeInf Ω
  set T := timeSup Ω
  have hM_nonneg : 0 ≤ M_g := by
    obtain ⟨x₀, t₀⟩ := hne.some
    have hx₀_T₀ : (x₀, T₀) ∈ parabolicDomain Ω \ Ω := by
      refine ⟨⟨trivial, left_mem_Icc.2 (timeInf_lt_timeSup hne hopen hbdd).le⟩, fun h ↦ ?_⟩
      exact (subset_spatialProj_prod_Ioo hopen hbdd h).2.1.ne rfl
    exact (abs_nonneg _).trans (hg_bdd (x₀, T₀) hx₀_T₀)
  have hu_compl : ∀ p ∈ parabolicDomain Ω \ Ω, u p = g p := fun p hp ↦
    lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  have hu_bnd : ∀ p ∈ parabolicDomain Ω, |u p| ≤ M_g := fun p hp ↦
    abs_lowerPerronSol_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  have hu_ico : ContinuousOn u (Set.univ ×ˢ Set.Ico T₀ T) :=
    continuousOn_Ico_of_union_reducedBoundary hopen hg_cont hv_cont hu_compl
  have hu_in : ContinuousOn u Ω :=
    hu_ico.mono fun p hp ↦ ⟨trivial, Set.Ioo_subset_Ico_self
      (subset_spatialProj_prod_Ioo hopen hbdd hp).2⟩
  have hu_Ioo : ContinuousOn u (Set.univ ×ˢ Set.Ioo T₀ T) :=
    hu_ico.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Ico_self)
  have hu_sub : IsViscositySubsol α Ω 0 u := by
    let A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
      {f ∈ perronLowerClass α Ω g | ∀ p ∈ parabolicDomain Ω, -M_g ≤ f p}
    have hconst_mem : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ -M_g) ∈ A :=
      ⟨const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd, fun _ _ ↦ le_rfl⟩
    have hA_ne : A.Nonempty := ⟨_, hconst_mem⟩
    have hA_bnd : ∀ f ∈ A, ∀ p ∈ parabolicDomain Ω, |f p| ≤ M_g := by
      intro f hf p hp
      refine abs_le.2 ⟨hf.2 p hp, ?_⟩
      exact mem_perronLowerClass_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hf.1 hp
    have hA_gr : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
        ∀ f ∈ A, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc T₀ T,
          |f (x, t)| ≤ C * (1 + ‖x‖ ^ β) :=
      ⟨M_g + 1, by linarith, 0, le_rfl, hα0, fun f hf x t ht ↦ by
        have h1 := hA_bnd f hf (x, t) ⟨trivial, ht⟩
        rw [Real.rpow_zero]
        linarith⟩
    have hsub_usc : IsViscositySubsol α Ω 0 (uscEnv Ω (pointwiseSupFun A)) :=
      isViscositySubsol_uscEnv_sSup hα0 hα1.le hopen hbdd hA_ne hA_gr
        (fun f hf ↦ (mem_perronLowerClass_iff.1 hf.1).2.1)
    have hpt_eq : ∀ p ∈ parabolicDomain Ω, pointwiseSupFun A p = u p := by
      intro p hp
      rw [pointwiseSupFun_def]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨-M_g, _, hconst_mem, rfl⟩ ?_
        rintro _ ⟨f, hf, rfl⟩
        dsimp [u]; rw [lowerPerronSol_def, pointwiseSupFun_def]
        exact le_csSup ⟨M_g, by
          rintro _ ⟨f', hf', rfl⟩
          exact mem_perronLowerClass_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hf' hp⟩
          ⟨f, hf.1, rfl⟩
      · dsimp [u]; rw [lowerPerronSol_def, pointwiseSupFun_def]
        refine csSup_le ⟨-M_g, _, const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd, rfl⟩ ?_
        rintro _ ⟨f, hf, rfl⟩
        let f' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ max (f q) (-M_g)
        obtain ⟨⟨Mf, hMf⟩, hf_sub, hf_cont, hf_bdy, hf_compl⟩ := mem_perronLowerClass_iff.1 hf
        have hf'_mem : f' ∈ A := by
          refine ⟨mem_perronLowerClass_iff.2 ⟨⟨max |Mf| M_g, fun q hq ↦ ?_⟩, ?_,
            hf_cont.sup continuousOn_const, fun ξ₀ hξ₀ ↦ ?_,
            fun q hq ↦ max_le (hf_compl q hq) (by linarith [(abs_le.1 (hg_bdd q hq)).1])⟩,
            fun _ _ ↦ le_max_right _ _⟩
          · have h1 := abs_le.1 (hMf q hq)
            rw [abs_le]
            exact ⟨le_max_of_le_right (neg_le_neg (le_max_right _ _)),
              max_le (h1.2.trans ((le_abs_self Mf).trans (le_max_left _ _)))
                (by linarith [le_max_right (|Mf|) M_g])⟩
          · exact isViscositySubsol_sup_of_le_one hα0 hα1.le hopen hbdd hf_sub
              (isViscositySubsol_const hα0 Ω (-M_g))
          · rw [Filter.limsup_eq]
            refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
            have hlt_b : Filter.limsup f (𝓝[Ω] ξ₀) < b := (hf_bdy ξ₀ hξ₀).trans_lt hb
            have hev_f : ∀ᶠ q in 𝓝[Ω] ξ₀, f q < b :=
              Filter.eventually_lt_of_limsup_lt hlt_b
                ⟨|Mf| + 1, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hqΩ ↦ by
                  have h2 := abs_le.1 (hMf q (subset_parabolicDomain hopen hbdd hqΩ))
                  linarith [le_abs_self Mf])⟩
            have hnegM_lt : -M_g < b := by
              have hξ₀_compl := frontier_subset_parabolicDomain_diff hopen hbdd hξ₀
              linarith [(abs_le.1 (hg_bdd ξ₀ hξ₀_compl)).1]
            refine csInf_le ⟨-(max |Mf| M_g + 1), ?_⟩
              (hev_f.mono fun q hq ↦ (max_lt hq hnegM_lt).le)
            rintro a ha
            have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1
            obtain ⟨q, hqa, hqΩ⟩ := (ha.and self_mem_nhdsWithin).exists
            have h1 := abs_le.1 (hMf q (subset_parabolicDomain hopen hbdd hqΩ))
            exact le_trans (neg_le_neg (by linarith [le_abs_self Mf, le_max_left (|Mf|) M_g]))
              (le_trans (le_trans h1.1 (le_max_left _ _)) hqa)
        exact (le_max_left _ _).trans
          (le_csSup ⟨M_g, by rintro _ ⟨q, hq, rfl⟩; exact (abs_le.1 (hA_bnd q hq p hp)).2⟩
            ⟨f', hf'_mem, rfl⟩)
    have heq_Ioo : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo T₀ T,
        u (x, t) = uscEnv Ω (pointwiseSupFun A) (x, t) := by
      intro x t ht
      have henv : uscEnv Ω (pointwiseSupFun A) (x, t) = uscEnv Ω u (x, t) := by
        rw [uscEnv_def, uscEnv_def, PDE.uscEnvelopeOn_def, PDE.uscEnvelopeOn_def]
        exact Filter.limsup_congr (eventually_nhdsWithin_of_forall hpt_eq)
      rw [henv]
      have hsub_open : Set.univ ×ˢ Set.Ioo T₀ T ⊆ parabolicDomain Ω :=
        Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
      have hnhds : 𝓝[parabolicDomain Ω] (x, t) = 𝓝 (x, t) :=
        nhdsWithin_eq_nhds.2 (Filter.mem_of_superset
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩) hsub_open)
      have hcont_at : ContinuousAt u (x, t) :=
        hu_Ioo.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩)
      rw [uscEnv_def, PDE.uscEnvelopeOn_def, hnhds, hcont_at.tendsto.limsup_eq]
    exact isViscositySubsol_of_eq_Ioo hα0 hopen hbdd hu_bnd heq_Ioo hsub_usc
  have hsup_lsc : IsViscositySupersol α Ω 0 (lscEnv Ω u) := by
    refine isViscositySupersol_lscEnv_of_self_bump hα0 hα1 hopen hbdd hu_bnd
      hu_in.upperSemicontinuousOn hu_sub ?_
    intro x₀ t₀ r hr hcb ψ hψ δ hδ hbdy hw_sub p hp_in
    let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun q ↦ @ite _ (q ∈ nbhdCyl x₀ t₀ r) (Classical.propDecidable _) (max (u q) (ψ q + δ)) (u q)
    change IsViscositySubsol α Ω 0 w at hw_sub
    change ψ p + δ ≤ u p
    have hw_cont : ContinuousOn w Ω :=
      continuousOn_bump_in_open hopen hr hcb hu_in hψ.continuousOn hbdy
    obtain ⟨Mψ, hMψ⟩ := (isCompact_closure_nbhdCyl x₀ t₀ hr).exists_bound_of_continuousOn
      hψ.continuousOn
    let B : ℝ := max M_g (Mψ + δ)
    have hBw : ∀ q ∈ parabolicDomain Ω, |w q| ≤ B := by
      intro q hq
      dsimp [w]
      split_ifs with hq_cyl
      · have huq := abs_le.1 (hu_bnd q hq)
        have hψq : |ψ q| ≤ Mψ := by
          simpa [Real.norm_eq_abs] using hMψ q (subset_closure hq_cyl)
        have hψq' := abs_le.1 hψq
        rw [abs_le]
        exact ⟨le_max_of_le_left (by linarith [le_max_left M_g (Mψ + δ)]),
          max_le (huq.2.trans (le_max_left _ _)) (by linarith [le_max_right M_g (Mψ + δ)])⟩
      · exact (hu_bnd q hq).trans (le_max_left _ _)
    have hp_Ω : p ∈ Ω := hcb (subset_closure hp_in)
    have hp_lt_T : p.2 < T := (subset_spatialProj_prod_Ioo hopen hbdd hp_Ω).2.2
    suffices hle : w p ≤ u p by
      have h1 : max (u p) (ψ p + δ) ≤ u p := by simpa [w, hp_in] using hle
      exact (le_max_right _ _).trans h1
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let ε : ℝ := η * (T - p.2)
    have hε : 0 < ε := mul_pos hη (sub_pos.2 hp_lt_T)
    let w_ε : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun q ↦ if q.2 = T then -B - 1 else max (-B - 1) (w q + ε / (q.2 - T))
    have hw_ε_sub : IsViscositySubsol α Ω 0 w_ε :=
      isViscositySubsol_trunc_add_inv_sub_top hα0 hα1.le hopen hbdd hw_sub hBw hε
    let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := bdyModifyLower Ω w_ε g
    have hf_mem : f ∈ perronLowerClass α Ω g := by
      have hw_ε_bnd : ∀ q ∈ parabolicDomain Ω, |w_ε q| ≤ B + 1 := by
        intro q hq
        have hB0 : 0 ≤ B := hM_nonneg.trans (le_max_left _ _)
        dsimp [w_ε]
        split_ifs with hqT
        · rw [abs_le]; constructor <;> linarith
        · have ht_lt : q.2 < T := lt_of_le_of_ne hq.2.2 hqT
          have hdiv : ε / (q.2 - T) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 ht_lt.le)
          have h1 := abs_le.1 (hBw q hq)
          rw [abs_le]
          exact ⟨le_trans (by linarith) (le_max_left (-B - 1) _),
            max_le (by linarith) (by linarith)⟩
      have hw_ε_compl : ∀ q ∈ parabolicDomain Ω \ Ω, w_ε q ≤ g q := by
        intro q hq
        have hgq := (abs_le.1 (hg_bdd q hq)).1
        have hMg_le_B : M_g ≤ B := le_max_left _ _
        dsimp [w_ε]
        split_ifs with hqT
        · linarith
        · have hq_nQ : q ∉ nbhdCyl x₀ t₀ r := fun h ↦ hq.2 (hcb (subset_closure h))
          have hwq_eq : w q = g q := by dsimp [w]; rw [ite_eq_right hq_nQ, hu_compl q hq]
          have ht_lt : q.2 < T := lt_of_le_of_ne hq.1.2.2 hqT
          have hdiv : ε / (q.2 - T) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 ht_lt.le)
          exact max_le (by linarith) (by linarith)
      have hB1_nonneg : 0 ≤ B + 1 := by linarith [hM_nonneg.trans (le_max_left M_g (Mψ + δ))]
      refine mem_perronLowerClass_iff.2 ⟨⟨B + 1 + M_g, fun q hq ↦ ?_⟩,
        isViscositySubsol_bdyModifyLower hα0 hα1 hopen hbdd hw_ε_sub hw_ε_bnd hg_bdd hw_ε_compl,
        ?_, fun ζ hζ ↦ ?_, fun q hq ↦ (bdyModifyLower_of_notMem hq.2).le⟩
      · dsimp [f]
        by_cases hqΩ : q ∈ Ω
        · rw [bdyModifyLower_of_mem hqΩ]
          exact (hw_ε_bnd q hq).trans (by linarith [hM_nonneg])
        · rw [bdyModifyLower_of_notMem hqΩ]
          exact (hg_bdd q ⟨hq, hqΩ⟩).trans (by linarith)
      · refine ContinuousOn.congr (f := w_ε) ?_
          (fun q hq ↦ by dsimp [f]; exact bdyModifyLower_of_mem hq)
        have hweq : ∀ q ∈ Ω, w_ε q = max (-B - 1) (w q + ε / (q.2 - T)) := fun q hq ↦ by
          dsimp [w_ε]
          exact ite_eq_right (subset_spatialProj_prod_Ioo hopen hbdd hq).2.2.ne
        refine ContinuousOn.congr ?_ (fun q hq ↦ hweq q hq)
        have hdiv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ ε / (q.2 - T)) Ω :=
          continuousOn_const.div (continuous_snd.continuousOn.sub continuousOn_const)
            fun q hq ↦ sub_ne_zero.2 (subset_spatialProj_prod_Ioo hopen hbdd hq).2.2.ne
        exact continuousOn_const.sup (hw_cont.add hdiv_cont)
      · have hζ_compl := frontier_subset_parabolicDomain_diff hopen hbdd hζ
        have hζ_T : ζ.2 ≤ T := hζ_compl.1.2.2
        have hne_bot : (𝓝[Ω] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
        by_cases hζT : ζ.2 = T
        · let δ_t : ℝ := ε / (2 * B + 2)
          have hB0 : 0 ≤ B := hM_nonneg.trans (le_max_left _ _)
          have hδ_t : 0 < δ_t := div_pos hε (by linarith)
          have hev_t : ∀ᶠ q in 𝓝[Ω] ζ, T - δ_t < q.2 ∧ q.2 < T := by
            have h1 : ∀ᶠ q in 𝓝[Ω] ζ, T - δ_t < q.2 :=
              nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds
                (by dsimp; linarith))
            have h2 : ∀ᶠ q in 𝓝[Ω] ζ, q.2 < T :=
              eventually_nhdsWithin_of_forall fun q hq ↦
                (subset_spatialProj_prod_Ioo hopen hbdd hq).2.2
            exact h1.and h2
          have hev_f : ∀ᶠ q in 𝓝[Ω] ζ, f q ≤ -B - 1 := by
            refine (hev_t.and self_mem_nhdsWithin).mono fun q ⟨⟨hq_gt, hq_lt⟩, hqΩ⟩ ↦ ?_
            dsimp [f]
            rw [bdyModifyLower_of_mem hqΩ]
            dsimp [w_ε]
            rw [ite_eq_right hq_lt.ne]
            have hqt_neg : q.2 - T < 0 := sub_neg.2 hq_lt
            have hmul : q.2 - T > -δ_t := by linarith
            have hdiv_lt : ε / (q.2 - T) < -(2 * B + 2) := by
              rw [div_lt_iff_of_neg hqt_neg]
              have hcalc : -(2 * B + 2) * (q.2 - T) < -(2 * B + 2) * (-δ_t) := by nlinarith
              have hcalc2 : -(2 * B + 2) * (-δ_t) = ε := by
                dsimp [δ_t]; field_simp [(by linarith : (2 * B + 2) ≠ 0)]
              linarith
            have hwq_le := (abs_le.1 (hBw q (subset_parabolicDomain hopen hbdd hqΩ))).2
            exact max_le le_rfl (by linarith)
          have hle_lim : Filter.limsup f (𝓝[Ω] ζ) ≤ -B - 1 :=
            Filter.limsup_le_of_le (Filter.IsBoundedUnder.isCoboundedUnder_le
              ⟨-(B + 2), Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hqΩ ↦ by
                dsimp [f]; rw [bdyModifyLower_of_mem hqΩ]
                have h1 := abs_le.1 (hw_ε_bnd q (subset_parabolicDomain hopen hbdd hqΩ))
                linarith)⟩) hev_f
          have hgζ := (abs_le.1 (hg_bdd ζ hζ_compl)).1
          have hMg_le_B : M_g ≤ B := le_max_left _ _
          linarith
        · have hζ_lt_T : ζ.2 < T := lt_of_le_of_ne hζ_T hζT
          have hζ_red : ζ ∈ reducedBoundary Ω := ⟨hζ, trivial, hζ_compl.1.2.1, hζ_lt_T⟩
          have hu_lim_ζ : Tendsto u (𝓝[Ω] ζ) (𝓝 (g ζ)) := by
            have h1 := (hv_cont ζ (Or.inr hζ_red)).tendsto
            rw [show lowerPerronSol α Ω g ζ = g ζ from hu_compl ζ hζ_compl] at h1
            exact h1.mono_left (nhdsWithin_mono ζ Set.subset_union_left)
          have hdiv_lim : Tendsto (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ ε / (q.2 - T))
              (𝓝[Ω] ζ) (𝓝 (ε / (ζ.2 - T))) :=
            (continuousAt_const.div (continuous_snd.continuousAt.sub continuousAt_const)
              (sub_ne_zero.2 hζ_lt_T.ne)).tendsto.mono_left nhdsWithin_le_nhds
          have hw_eq_u : w =ᶠ[𝓝[Ω] ζ] u := by
            have hζ_ncl : ζ ∉ closure (nbhdCyl x₀ t₀ r) := fun h ↦
              hζ.2 (by rw [hopen.interior_eq]; exact hcb h)
            refine nhdsWithin_le_nhds (Filter.eventually_of_mem
              (isClosed_closure.isOpen_compl.mem_nhds hζ_ncl) fun q hq ↦ ?_)
            dsimp [w]
            exact ite_eq_right (fun h ↦ hq (subset_closure h))
          have hf_eq_wε : f =ᶠ[𝓝[Ω] ζ] fun q ↦ max (-B - 1) (w q + ε / (q.2 - T)) :=
            eventually_nhdsWithin_of_forall fun q hqΩ ↦ by
              dsimp [f]
              rw [bdyModifyLower_of_mem hqΩ]
              dsimp [w_ε]
              exact ite_eq_right (subset_spatialProj_prod_Ioo hopen hbdd hqΩ).2.2.ne
          have hf_lim : Tendsto f (𝓝[Ω] ζ) (𝓝 (max (-B - 1) (g ζ + ε / (ζ.2 - T)))) :=
            ((tendsto_const_nhds (x := -B - 1)).max (hu_lim_ζ.add hdiv_lim)).congr'
              (Filter.EventuallyEq.symm (hf_eq_wε.trans (hw_eq_u.mono fun q hq ↦ by
                dsimp only; rw [hq])))
          rw [hf_lim.limsup_eq]
          have hgζ := (abs_le.1 (hg_bdd ζ hζ_compl)).1
          have hMg_le_B : M_g ≤ B := le_max_left _ _
          have hdiv_nonpos : ε / (ζ.2 - T) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 hζ_lt_T.le)
          exact max_le (by linarith) (by linarith)
    have hf_le_u : f p ≤ u p := by
      dsimp [u]
      rw [lowerPerronSol_def, pointwiseSupFun_def]
      exact le_csSup ⟨M_g, by
        rintro _ ⟨f', hf', rfl⟩
        exact mem_perronLowerClass_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hf'
          (subset_parabolicDomain hopen hbdd hp_Ω)⟩ ⟨f, hf_mem, rfl⟩
    have hfp_eq : f p = w_ε p := bdyModifyLower_of_mem hp_Ω
    have hwp_le : w p + ε / (p.2 - T) ≤ w_ε p := by
      dsimp [w_ε]
      rw [ite_eq_right hp_lt_T.ne]
      exact le_max_right _ _
    have hdiv_eq : ε / (p.2 - T) = -η := by
      dsimp [ε]
      field_simp [(sub_ne_zero.2 hp_lt_T.ne)]
      ring
    linarith
  refine isViscositySupersol_of_eq_Ioo hα0 hopen hbdd hu_bnd (fun x t ht ↦ ?_) hsup_lsc
  have hsub_open : Set.univ ×ˢ Set.Ioo T₀ T ⊆ parabolicDomain Ω :=
    Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
  have hnhds : 𝓝[parabolicDomain Ω] (x, t) = 𝓝 (x, t) :=
    nhdsWithin_eq_nhds.2 (Filter.mem_of_superset
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩) hsub_open)
  have hcont_at : ContinuousAt u (x, t) :=
    hu_Ioo.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩)
  rw [lscEnv_def, PDE.lscEnvelopeOn_def, hnhds, hcont_at.tendsto.liminf_eq]

/-- Lemma 3.4 (repaired subsolution part): If $\overline{H}_g$ is
continuous on $\Omega \cup \partial_p \Omega$, then $\overline{H}_g$ is a viscosity subsolution
of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$. -/
theorem isViscositySubsol_upperPerronSol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hv_cont : ContinuousOn (upperPerronSol α Ω g) (Ω ∪ reducedBoundary Ω)) :
    IsViscositySubsol α Ω 0 (upperPerronSol α Ω g) := by
  have hneg_g_bdd : ∀ q ∈ parabolicDomain Ω \ Ω, |(-g) q| ≤ M_g := fun q hq ↦ by
    simpa using hg_bdd q hq
  have hv_neg_cont : ContinuousOn (lowerPerronSol α Ω (-g)) (Ω ∪ reducedBoundary Ω) := by
    refine hv_cont.neg.congr fun p hp ↦ ?_
    have hp_parab : p ∈ parabolicDomain Ω := by
      rcases hp with hpΩ | hp_red
      · exact subset_parabolicDomain hopen hbdd hpΩ
      · exact (frontier_subset_parabolicDomain_diff hopen hbdd hp_red.1).1
    have h1 := neg_upperPerronSol_eq_lowerPerronSol_neg
      hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp_parab
    simp only [Pi.neg_apply]
    linarith
  have hsup_neg := isViscositySupersol_lowerPerronSol hα0 hα1 hne hopen hbdd
    hg_cont.neg hneg_g_bdd hg_lim.neg hv_neg_cont
  rw [isViscositySupersol_def, neg_zero] at hsup_neg
  have heq_on_slab : ∀ p ∈ parabolicDomain Ω,
      upperPerronSol α Ω g p = (-lowerPerronSol α Ω (-g)) p := fun p hp ↦ by
    have h1 := neg_upperPerronSol_eq_lowerPerronSol_neg
      hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
    simp only [Pi.neg_apply]
    linarith
  refine ⟨upperSemicontinuousOn_congr hsup_neg.1
      (fun p hp ↦ heq_on_slab p (subset_parabolicDomain hopen hbdd hp)),
    hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦
      abs_upperPerronSol_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
        (p := (x, t)) ⟨trivial, ht⟩),
    ?_⟩
  intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
  have h0_eq : (-lowerPerronSol α Ω (-g)) (x₀, t₀) = upperPerronSol α Ω g (x₀, t₀) :=
    (heq_on_slab (x₀, t₀) (subset_parabolicDomain hopen hbdd hΩ)).symm
  have hle0 : ∀ p ∈ N ×ˢ I, (-lowerPerronSol α Ω (-g)) p ≤ φ p := fun p hp ↦ by
    rw [← heq_on_slab p (subset_parabolicDomain hopen hbdd (hsubΩ hp))]
    exact hle p hp
  have hSN0 : BddAbove ((fun y ↦ (patchTestFun (-lowerPerronSol α Ω (-g)) N I φ (y, t₀) -
      patchTestFun (-lowerPerronSol α Ω (-g)) N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
    obtain ⟨Mb, hMb⟩ := hSN
    refine ⟨Mb, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hMb ⟨y, hy, rfl⟩
    dsimp only at h1 ⊢
    rw [patchTestFun_of_mem hxI, heq, ← h0_eq] at h1 ⊢
    have ht₀_slab := (subset_parabolicDomain hopen hbdd hΩ).2
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩] at h1
      rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
      exact h1
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1),
        heq_on_slab (y, t₀) ⟨trivial, ht₀_slab⟩] at h1
      rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      exact h1
  have hsub0 := hsup_neg.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ (heq.trans h0_eq.symm) hle0 hSN0
  have hlap_eq : nonlocalInfLap α (patchTestFun (-lowerPerronSol α Ω (-g)) N I φ) x₀ t₀ =
      nonlocalInfLap α (patchTestFun (upperPerronSol α Ω g) N I φ) x₀ t₀ := by
    have ht₀_slab := (subset_parabolicDomain hopen hbdd hΩ).2
    have hpt_eq : ∀ y : EuclideanSpace ℝ (Fin n),
        patchTestFun (-lowerPerronSol α Ω (-g)) N I φ (y, t₀) =
          patchTestFun (upperPerronSol α Ω g) N I φ (y, t₀) := by
      intro y
      by_cases hyN : y ∈ N
      · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
      · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
        exact (heq_on_slab (y, t₀) ⟨trivial, ht₀_slab⟩).symm
    rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
      nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
    simp only [hpt_eq]
  linarith

section Counterexamples

private lemma counterexample_lowerPerronSol_nonpos_slice :
    let α : ℝ := 1 / 2
    let p₀ : EuclideanSpace ℝ (Fin 1) × ℝ := (0, 1)
    let Ω : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 2) \ {p₀}
    let g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p ↦ if p = p₀ then 1 else 0
    ∀ u ∈ perronLowerClass α Ω g,
      ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 1, u p ≤ 0 := by
  classical
  intro α p₀ Ω g u hu p hp
  set Ω₁ : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hopen : IsOpen Ω := (Metric.isOpen_ball.prod isOpen_Ioo).sdiff isClosed_singleton
  have hbdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball.prod (Metric.isBounded_Ioo 0 2)).subset Set.sdiff_subset
  have hΩ₁_open : IsOpen Ω₁ := Metric.isOpen_ball.prod isOpen_Ioo
  have hΩ₁_sub_Ω : Ω₁ ⊆ Ω := fun q hq ↦
    ⟨⟨hq.1, hq.2.1, hq.2.2.trans one_lt_two⟩, fun h ↦ (by rw [h] at hq; linarith [hq.2.2])⟩
  have h_time_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (timeInf Ω) (timeSup Ω) := by
    intro t ht
    have hinf_le : timeInf Ω ≤ 0 := by
      rw [timeInf_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t' := min (1 / 2 : ℝ) ε
      have ht'_mem : ((0 : EuclideanSpace ℝ (Fin 1)), t') ∈ Ω := by
        refine ⟨⟨by simp, lt_min (by norm_num) hε,
          (min_le_left _ _).trans_lt (by norm_num)⟩, fun h ↦ ?_⟩
        have h1 := congr_arg Prod.snd h; dsimp at h1
        have : t' ≤ 1 / 2 := min_le_left _ _
        linarith
      have hbdd_snd : BddBelow (Prod.snd '' Ω) :=
        ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hq.1.2.1.le⟩
      have hle := csInf_le hbdd_snd ⟨((0 : EuclideanSpace ℝ (Fin 1)), t'), ht'_mem, rfl⟩
      exact hle.trans (by linarith [min_le_right (1 / 2 : ℝ) ε])
    have h2_le_sup : 2 ≤ timeSup Ω := by
      rw [timeSup_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t' := max 1 (2 - min ε (1 / 2))
      have ht'_mem : ((0 : EuclideanSpace ℝ (Fin 1)), t') ∈ Ω := by
        refine ⟨⟨by simp, ?_, ?_⟩, fun h ↦ ?_⟩
        · dsimp [t']; linarith [le_max_left 1 (2 - min ε (1 / 2))]
        · dsimp [t']
          exact max_lt one_lt_two (by linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)])
        · have h1 := congr_arg Prod.snd h; dsimp at h1
          have : 3 / 2 ≤ t' := le_max_of_le_right (by linarith [min_le_right ε (1 / 2)])
          linarith
      have hbdd_snd : BddAbove (Prod.snd '' Ω) :=
        ⟨2, by rintro _ ⟨q, hq, rfl⟩; exact hq.1.2.2.le⟩
      have hle := le_csSup hbdd_snd ⟨((0 : EuclideanSpace ℝ (Fin 1)), t'), ht'_mem, rfl⟩
      have h2 := le_max_right (1 : ℝ) (2 - min ε (1 / 2))
      have h3 := min_le_left ε (1 / 2)
      linarith
    exact ⟨hinf_le.trans ht.1, ht.2.trans (by linarith)⟩
  obtain ⟨⟨M₀, hM₀⟩, hu_sub, hu_cont, hu_bdy, hu_compl⟩ := mem_perronLowerClass_iff.1 hu
  let M := max |M₀| 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  by_contra! hpos
  let ε : ℝ := u p / 4
  have hε : 0 < ε := by positivity
  let δ : ℝ := min (u p * (1 - p.2) / 4) 1
  have hδ : 0 < δ := lt_min (div_pos (mul_pos hpos (sub_pos.2 hp.2.2)) (by norm_num)) one_pos
  let η : ℝ := min ((1 - p.2) / 2) (δ / (2 * M + 2))
  have hη : 0 < η := lt_min (half_pos (sub_pos.2 hp.2.2)) (div_pos hδ (by positivity))
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by linarith [hp.2.1])
  have hp_lt_eta : p.2 < 1 - η := by
    have : η ≤ (1 - p.2) / 2 := min_le_left _ _
    linarith [hp.2.2]
  let K : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Icc (0 : ℝ) (1 - η)
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hp_K : p ∈ K :=
    ⟨Metric.mem_closedBall.2 (Metric.mem_ball.1 hp.1).le, hp.2.1.le, hp_lt_eta.le⟩
  let w_bdy : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun q ↦ if q ∈ Ω₁ then u q else 0
  have hw_bdy_usc : UpperSemicontinuousOn w_bdy K := by
    intro ζ hζ b hb
    by_cases hζ₁ : ζ ∈ Ω₁
    · dsimp [w_bdy] at hb
      rw [ite_eq_left hζ₁] at hb
      have h1 := (hu_cont.continuousAt (hopen.mem_nhds (hΩ₁_sub_Ω hζ₁))).tendsto.eventually
        (gt_mem_nhds hb)
      refine nhdsWithin_le_nhds ((h1.and (hΩ₁_open.mem_nhds hζ₁)).mono fun q ⟨hq_lt, hq₁⟩ ↦ ?_)
      dsimp [w_bdy]
      split_ifs with hq
      · exact hq_lt
      · exact False.elim (hq ⟨hq₁.1, hq₁.2⟩)
    · dsimp [w_bdy] at hb
      rw [ite_eq_right hζ₁] at hb
      have hζ_lt_1 : ζ.2 < 1 := by linarith [hζ.2.2]
      have hζ_cl : ζ ∈ closure Ω := by
        have hζ_cl1 : ζ ∈ closure Ω₁ := by
          have hcl_eq : closure Ω₁ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ
              Set.Icc (0 : ℝ) 1 := by
            rw [closure_prod_eq, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero,
              closure_Ioo zero_ne_one]
          rw [hcl_eq]
          exact ⟨hζ.1, hζ.2.1, hζ_lt_1.le⟩
        exact closure_mono hΩ₁_sub_Ω hζ_cl1
      have hζ_nΩ : ζ ∉ Ω := fun h ↦ hζ₁ ⟨h.1.1, h.1.2.1, hζ_lt_1⟩
      have hζ_fr : ζ ∈ frontier Ω := ⟨hζ_cl, by rwa [hopen.interior_eq]⟩
      have hζ_ne : ζ ≠ p₀ := fun h ↦ by rw [h] at hζ_lt_1; linarith
      have hgζ : g ζ = 0 := ite_eq_right hζ_ne
      have hlim_lt : Filter.limsup u (𝓝[Ω] ζ) < b := by linarith [hu_bdy ζ hζ_fr]
      have hev_Ω := Filter.eventually_lt_of_limsup_lt hlim_lt
        ⟨M, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hqΩ ↦
          (abs_le.1 (hM₀ q (subset_parabolicDomain hopen hbdd hqΩ))).2.trans (le_abs_self _ |>.trans
            (le_max_left _ _)))⟩
      rw [eventually_nhdsWithin_iff] at hev_Ω
      refine nhdsWithin_le_nhds (hev_Ω.mono fun q hq ↦ ?_)
      dsimp [w_bdy]
      split_ifs with hq₁
      · exact hq (hΩ₁_sub_Ω hq₁)
      · exact hb
  let obj : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
    fun q ↦ w_bdy q - ε * q.2 - δ / (1 - q.2)
  have hobj_usc : UpperSemicontinuousOn obj K := by
    have hcont_tail : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        -ε * q.2 - δ / (1 - q.2)) K :=
      (continuousOn_const.mul continuous_snd.continuousOn).sub
        (continuousOn_const.div (continuousOn_const.sub continuous_snd.continuousOn)
          fun q hq ↦ sub_ne_zero.2 (by linarith [hq.2.2]))
    have heq_obj : obj = fun q ↦ w_bdy q + (-ε * q.2 - δ / (1 - q.2)) := by
      ext q; dsimp [obj]; ring
    rw [heq_obj]
    exact hw_bdy_usc.add hcont_tail.upperSemicontinuousOn
  obtain ⟨q_star, hq_starK, hq_max⟩ := hobj_usc.exists_isMaxOn ⟨p, hp_K⟩ hK_comp
  have hp_val : u p / 2 ≤ obj p := by
    dsimp [obj, w_bdy]
    rw [ite_eq_left hp]
    have h1 : ε * p.2 ≤ u p / 4 := by
      dsimp [ε]
      nlinarith [hp.2.2]
    have h2 : δ / (1 - p.2) ≤ u p / 4 := by
      rw [div_le_iff₀ (sub_pos.2 hp.2.2)]
      have h3 := min_le_left (u p * (1 - p.2) / 4) 1
      dsimp [δ]; linarith
    linarith
  have hq_star_pos : 0 < obj q_star :=
    (by positivity : (0 : ℝ) < u p / 2).trans_le (hp_val.trans (hq_max hp_K))
  have hq_star_Ω₁ : q_star ∈ Ω₁ := by
    by_contra hnot
    dsimp [obj, w_bdy] at hq_star_pos
    rw [ite_eq_right hnot] at hq_star_pos
    have h1 : 0 ≤ ε * q_star.2 := mul_nonneg hε.le hq_starK.2.1
    have h2 : 0 ≤ δ / (1 - q_star.2) := div_nonneg hδ.le (by linarith [hq_starK.2.2])
    linarith
  have hq_star_lt : q_star.2 < 1 - η := by
    by_contra hnot
    have hq_eq : q_star.2 = 1 - η := le_antisymm hq_starK.2.2 (not_lt.1 hnot)
    have hdiv_ge : 2 * M + 2 ≤ δ / (1 - q_star.2) := by
      rw [hq_eq, sub_sub_cancel, le_div_iff₀ hη]
      have : η ≤ δ / (2 * M + 2) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have huq : w_bdy q_star ≤ M := by
      dsimp [w_bdy]; rw [ite_eq_left hq_star_Ω₁]
      exact (abs_le.1 (hM₀ q_star
        (subset_parabolicDomain hopen hbdd (hΩ₁_sub_Ω hq_star_Ω₁)))).2.trans
        ((le_abs_self _).trans (le_max_left _ _))
    have h1 : 0 ≤ ε * q_star.2 := mul_nonneg hε.le hq_starK.2.1
    dsimp [obj] at hq_star_pos
    linarith
  let N := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
  let I := Set.Ioo (0 : ℝ) (1 - η)
  have hN : IsOpen N := Metric.isOpen_ball
  have hI : IsOpen I := isOpen_Ioo
  have hq_NI : q_star ∈ N ×ˢ I := ⟨hq_star_Ω₁.1, hq_star_Ω₁.2.1, hq_star_lt⟩
  have hNI_sub_Ω : N ×ˢ I ⊆ Ω := fun q hq ↦
    hΩ₁_sub_Ω ⟨hq.1, hq.2.1, hq.2.2.trans (by linarith)⟩
  let φ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun q ↦
    u q_star + ε * (q.2 - q_star.2) + δ / (1 - q.2) - δ / (1 - q_star.2)
  have hφ_cd : ContDiffOn ℝ 1 φ (N ×ˢ I) := by
    have h1 : ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        u q_star + ε * (q.2 - q_star.2)) (N ×ˢ I) :=
      (contDiffOn_const.add (contDiffOn_const.mul (contDiff_snd.sub contDiff_const).contDiffOn))
    have h2 : ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ δ / (1 - q.2)) (N ×ˢ I) :=
      contDiffOn_const.div (contDiff_const.sub contDiff_snd).contDiffOn
        fun q hq ↦ sub_ne_zero.2 (by linarith [hq.2.2])
    exact (h1.add h2).sub contDiffOn_const
  have hφ_eq : φ q_star = u q_star := by dsimp [φ]; ring
  have hφ_ge : ∀ q ∈ N ×ˢ I, u q ≤ φ q := by
    intro q hq
    have hqK : q ∈ K := ⟨Metric.mem_closedBall.2 (Metric.mem_ball.1 hq.1).le, hq.2.1.le, hq.2.2.le⟩
    have hqΩ₁ : q ∈ Ω₁ := ⟨hq.1, hq.2.1, hq.2.2.trans (by linarith)⟩
    have hm := hq_max hqK
    dsimp [obj, w_bdy] at hm
    rw [ite_eq_left hqΩ₁, ite_eq_left hq_star_Ω₁] at hm
    dsimp [φ]; linarith
  have hu_star_pos : 0 < u q_star := by
    dsimp [obj, w_bdy] at hq_star_pos
    rw [ite_eq_left hq_star_Ω₁] at hq_star_pos
    have h1 : 0 ≤ ε * q_star.2 := mul_nonneg hε.le hq_starK.2.1
    have h2 : 0 ≤ δ / (1 - q_star.2) := div_nonneg hδ.le (by linarith [hq_starK.2.2])
    linarith
  have hquot_nonpos : ∀ y ≠ q_star.1,
      (patchTestFun u N I φ (y, q_star.2) - patchTestFun u N I φ q_star) /
        ‖q_star.1 - y‖ ^ α ≤ 0 := by
    intro y _
    rw [patchTestFun_of_mem hq_NI, hφ_eq]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) α)
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hq_NI.2⟩]
      dsimp [φ]; ring_nf; exact le_rfl
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      have hy_not_Ω : (y, q_star.2) ∉ Ω := fun h ↦ hyN h.1.1
      have hy_parab : (y, q_star.2) ∈ parabolicDomain Ω :=
        ⟨trivial, h_time_sub ⟨hq_starK.2.1, hq_star_lt.le.trans (by linarith)⟩⟩
      have hy_ne : (y, q_star.2) ≠ p₀ := fun h ↦ by
        have := congr_arg Prod.snd h; dsimp at this; linarith [hq_star_Ω₁.2.2]
      have hug := hu_compl (y, q_star.2) ⟨hy_parab, hy_not_Ω⟩
      have hg0 : g (y, q_star.2) = 0 := ite_eq_right hy_ne
      linarith
  have hSN : BddAbove ((fun y ↦ (patchTestFun u N I φ (y, q_star.2) -
      patchTestFun u N I φ q_star) / ‖q_star.1 - y‖ ^ α) '' {y | y ≠ q_star.1}) :=
    ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hquot_nonpos y hy⟩
  have hvisc := hu_sub.2.2 q_star.1 q_star.2 (hΩ₁_sub_Ω hq_star_Ω₁) N I hN hI hq_NI hNI_sub_Ω
    φ hφ_cd hφ_eq hφ_ge hSN
  have hderiv : deriv (fun t ↦ φ (q_star.1, t)) q_star.2 =
      ε + δ / (1 - q_star.2) ^ 2 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ u q_star + ε * (t - q_star.2))
        (0 + ε * (1 - 0)) q_star.2 :=
      (hasDerivAt_const q_star.2 (u q_star)).add
        (((hasDerivAt_id q_star.2).sub (hasDerivAt_const q_star.2 q_star.2)).const_mul ε)
    have hd2 : HasDerivAt (fun t : ℝ ↦ δ / (1 - t)) (δ / (1 - q_star.2) ^ 2) q_star.2 := by
      have hne0 : (1 : ℝ) - q_star.2 ≠ 0 := by linarith [hq_star_lt, hη]
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) q_star.2 :=
        (hasDerivAt_const q_star.2 (1 : ℝ)).sub (hasDerivAt_id q_star.2)
      exact ((hasDerivAt_const q_star.2 δ).div hsub hne0).congr_deriv (by ring)
    have htot : HasDerivAt (fun t ↦ φ (q_star.1, t))
        ((0 + ε * (1 - 0)) + δ / (1 - q_star.2) ^ 2 - 0) q_star.2 :=
      (hd1.add hd2).sub (hasDerivAt_const q_star.2 (δ / (1 - q_star.2)))
    rw [htot.deriv]
    ring
  have hlap_nonpos : nonlocalInfLap α (patchTestFun u N I φ) q_star.1 q_star.2 ≤ 0 := by
    obtain ⟨y₀, hy₀⟩ := nonempty_ne_point (n := 1) Nat.one_pos q_star.1
    rw [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def]
    have hpos : sSup ((fun y ↦ (patchTestFun u N I φ (y, q_star.2) -
        patchTestFun u N I φ q_star) / ‖q_star.1 - y‖ ^ α) '' {y | y ≠ q_star.1}) ≤ 0 := by
      refine csSup_le ⟨(patchTestFun u N I φ (y₀, q_star.2) -
        patchTestFun u N I φ q_star) / ‖q_star.1 - y₀‖ ^ α, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hquot_nonpos y hy
    have hneg : sInf ((fun y ↦ (patchTestFun u N I φ (y, q_star.2) -
        patchTestFun u N I φ q_star) / ‖q_star.1 - y‖ ^ α) '' {y | y ≠ q_star.1}) ≤ 0 := by
      by_cases hbl : BddBelow ((fun y ↦ (patchTestFun u N I φ (y, q_star.2) -
          patchTestFun u N I φ q_star) / ‖q_star.1 - y‖ ^ α) '' {y | y ≠ q_star.1})
      · exact (csInf_le hbl ⟨y₀, hy₀, rfl⟩).trans (hquot_nonpos y₀ hy₀)
      · rw [Real.sInf_of_not_bddBelow hbl]
    linarith
  have hinv_nonneg : 0 ≤ δ / (1 - q_star.2) ^ 2 := by positivity
  linarith

/-- Counterexample refuting the literal statement of Lemma 3.4 (supersolution part) on general
bounded open sets $\Omega \subset \mathbb{R}^n \times \mathbb{R}$:
there exist $\alpha \in (0, 1)$, a nonempty bounded open set $\Omega \subset \mathbb{R}^1 \times
\mathbb{R}$, and continuous bounded boundary data $g$ with spatial limit $0$ at infinity such that
$\underline{H}_g$ fails to be a viscosity supersolution in $\Omega$. -/
theorem not_isViscositySupersol_lowerPerronSol :
    ∃ (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 1) × ℝ))
      (g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) (M_g L : ℝ),
      0 < α ∧ α < 1 ∧ Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ContinuousOn g (parabolicDomain Ω \ Ω) ∧
      (∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g) ∧
      Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L) ∧
      ¬ IsViscositySupersol α Ω 0 (lowerPerronSol α Ω g) := by
  classical
  let α : ℝ := 1 / 2
  let p₀ : EuclideanSpace ℝ (Fin 1) × ℝ := (0, 1)
  let Ω : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 2) \ {p₀}
  let g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p ↦ if p = p₀ then 1 else 0
  have hne : Ω.Nonempty := ⟨(0, 1 / 2), ⟨by simp, by norm_num, by norm_num⟩, fun h ↦ by
    have := congr_arg Prod.snd h; norm_num at this⟩
  have hopen : IsOpen Ω := (Metric.isOpen_ball.prod isOpen_Ioo).sdiff isClosed_singleton
  have hbdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball.prod (Metric.isBounded_Ioo 0 2)).subset Set.sdiff_subset
  have hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω) := by
    intro q hq
    by_cases hqp₀ : q = p₀
    · subst hqp₀
      have hopen_ball : IsOpen (Metric.ball p₀ 1) := Metric.isOpen_ball
      have hev_eq : g =ᶠ[𝓝[parabolicDomain Ω \ Ω] p₀] fun _ ↦ 1 := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        refine Filter.Eventually.mono (hopen_ball.mem_nhds (Metric.mem_ball_self one_pos))
          fun p hp hpn ↦ ?_
        have hp_prod : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 2 := by
          dsimp [p₀] at hp
          rw [Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, abs_lt] at hp
          exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hp.1,
            by linarith [hp.2], by linarith [hp.2]⟩
        have hpeq : p = p₀ := by
          by_contra hpne
          exact hpn.2 ⟨hp_prod, hpne⟩
        dsimp [g]; rw [ite_eq_left hpeq]
      rw [ContinuousWithinAt, show g p₀ = 1 from ite_eq_left rfl]
      exact tendsto_const_nhds.congr' hev_eq.symm
    · have hev_eq : g =ᶠ[𝓝[parabolicDomain Ω \ Ω] q] fun _ ↦ 0 := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        refine Filter.Eventually.mono (isClosed_singleton.isOpen_compl.mem_nhds hqp₀)
          fun p hp _ ↦ ?_
        dsimp [g]; exact ite_eq_right hp
      rw [ContinuousWithinAt, show g q = 0 from ite_eq_right hqp₀]
      exact tendsto_const_nhds.congr' hev_eq.symm
  have hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ 1 := fun p _ ↦ by
    dsimp [g]; split_ifs <;> norm_num
  have hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 0) := by
    rw [atSpatialInf_def]
    refine tendsto_const_nhds.congr' (Filter.eventually_prod_iff.2
      ⟨fun x ↦ 1 ≤ ‖x‖, Filter.eventually_comap.2
        ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun _ hr _ hx ↦ hx ▸ hr),
      fun _ ↦ True, Filter.univ_mem, fun {x} hx {t} _ ↦ ?_⟩)
    dsimp [g]
    refine (ite_eq_right fun h ↦ ?_).symm
    have h1 := congr_arg Prod.fst h
    dsimp [p₀] at h1
    rw [h1, norm_zero] at hx
    linarith
  refine ⟨α, Ω, g, 1, 0, by norm_num, by norm_num, hne, hopen, hbdd, hg_cont, hg_bdd, hg_lim, ?_⟩
  intro hsup
  let v := lowerPerronSol α Ω g
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) ∈ perronLowerClass α Ω g := by
    refine mem_perronLowerClass_iff.2 ⟨⟨0, fun _ _ ↦ by norm_num⟩,
      isViscositySubsol_const (by norm_num) Ω 0, continuousOn_const, fun ζ hζ ↦ ?_, fun p _ ↦ ?_⟩
    · have : (𝓝[Ω] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hζ)
      change limsup (fun _ ↦ (0 : ℝ)) (𝓝[Ω] ζ) ≤ g ζ
      rw [Filter.limsup_const]
      dsimp [g]; split_ifs <;> norm_num
    · dsimp [g]; split_ifs <;> norm_num
  have hv_nonneg : ∀ p ∈ parabolicDomain Ω, 0 ≤ v p := fun p hp ↦ by
    dsimp [v]; rw [lowerPerronSol_def, pointwiseSupFun_def]
    exact le_csSup ⟨1, by
      rintro _ ⟨u, hu, rfl⟩
      exact mem_perronLowerClass_le (α := α) (by norm_num) (by norm_num) hne hopen hbdd
        hg_cont hg_bdd hg_lim hu hp⟩ ⟨0, hzero_mem, rfl⟩
  have h12_mem : ((0 : EuclideanSpace ℝ (Fin 1)), (1 / 2 : ℝ)) ∈ Ω :=
    ⟨⟨by simp, by norm_num, by norm_num⟩, fun h ↦ by
      have := congr_arg Prod.snd h; norm_num at this⟩
  have h32_mem : ((0 : EuclideanSpace ℝ (Fin 1)), (3 / 2 : ℝ)) ∈ Ω :=
    ⟨⟨by simp, by norm_num, by norm_num⟩, fun h ↦ by
      have := congr_arg Prod.snd h; norm_num at this⟩
  have h1_slab : (1 : ℝ) ∈ Set.Icc (timeInf Ω) (timeSup Ω) := by
    have h1 := (subset_parabolicDomain hopen hbdd h12_mem).2
    have h2 := (subset_parabolicDomain hopen hbdd h32_mem).2
    exact ⟨h1.1.trans (by norm_num), (by norm_num : (1 : ℝ) ≤ 3 / 2).trans h2.2⟩
  have hv_p₀ : v p₀ = 1 := by
    have hp₀_compl : p₀ ∈ parabolicDomain Ω \ Ω :=
      ⟨⟨trivial, h1_slab⟩, fun h ↦ h.2 rfl⟩
    exact (lowerPerronSol_eq_on_compl (α := α) (by norm_num) (by norm_num) hne hopen hbdd
      hg_cont hg_bdd hg_lim hp₀_compl).trans (ite_eq_left rfl)
  have hv_one_zero : ∀ y : EuclideanSpace ℝ (Fin 1), y ≠ 0 → v (y, 1) = 0 := by
    intro y hy0
    have hy_slab : (y, (1 : ℝ)) ∈ parabolicDomain Ω := ⟨trivial, h1_slab⟩
    refine le_antisymm ?_ (hv_nonneg (y, 1) hy_slab)
    by_cases hyB : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
    · have hy_Ω : (y, (1 : ℝ)) ∈ Ω :=
        ⟨⟨hyB, by norm_num, by norm_num⟩, fun h ↦ hy0 (congr_arg Prod.fst h)⟩
      dsimp [v]; rw [lowerPerronSol_def, pointwiseSupFun_def]
      refine csSup_le ⟨0, 0, hzero_mem, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_cont := (mem_perronLowerClass_iff.1 hu).2.2.1
      have hseq : Tendsto (fun k : ℕ ↦ (y, 1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (y, (1 : ℝ))) := by
        refine tendsto_const_nhds.prodMk_nhds ?_
        have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ)
              tendsto_natCast_atTop_atTop))
        simpa using hsub
      have hu_lim : Tendsto (fun k : ℕ ↦ u (y, 1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (u (y, 1))) :=
        (hu_cont.continuousAt (hopen.mem_nhds hy_Ω)).tendsto.comp hseq
      refine le_of_tendsto hu_lim (Eventually.of_forall fun k ↦ ?_)
      refine counterexample_lowerPerronSol_nonpos_slice u hu
        (y, 1 - 1 / ((k : ℝ) + 2)) ⟨hyB, ?_, ?_⟩
      · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith
      · have : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith
    · have hy_nΩ : (y, (1 : ℝ)) ∉ Ω := fun h ↦ hyB h.1.1
      have heq := lowerPerronSol_eq_on_compl (α := α) (by norm_num) (by norm_num) hne hopen hbdd
        hg_cont hg_bdd hg_lim ⟨hy_slab, hy_nΩ⟩
      have hne_p₀ : (y, (1 : ℝ)) ≠ p₀ := fun h ↦ hy0 (congr_arg Prod.fst h)
      exact (heq.trans (ite_eq_right hne_p₀)).le
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let N : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball x₀ (1 / 4)
  let I : Set ℝ := Set.Ioo (1 / 2) (3 / 2)
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by simp [x₀]
  have hx₀_ne0 : x₀ ≠ 0 := fun h ↦ by
    have := congr_arg norm h; rw [hx₀_norm, norm_zero] at this; norm_num at this
  have hNI_sub : N ×ˢ I ⊆ Ω := by
    rintro ⟨y, s⟩ ⟨hyN, hsI⟩
    have hxy : ‖y - x₀‖ < 1 / 4 := by
      dsimp [N] at hyN
      rw [Metric.mem_ball, dist_eq_norm] at hyN
      exact hyN
    have hy_norm_lt : ‖y‖ < 1 := by
      have h1 := norm_add_le x₀ (y - x₀)
      rw [add_sub_cancel] at h1
      linarith
    have hy_ne0 : y ≠ 0 := by
      intro h; rw [h, zero_sub, norm_neg, hx₀_norm] at hxy; norm_num at hxy
    exact ⟨⟨by rw [Metric.mem_ball, dist_zero_right]; exact hy_norm_lt,
      by linarith [hsI.1], by linarith [hsI.2]⟩, fun h ↦ hy_ne0 (congr_arg Prod.fst h)⟩
  have hΩ₀ : (x₀, (1 : ℝ)) ∈ Ω :=
    hNI_sub ⟨Metric.mem_ball_self (by norm_num), by norm_num, by norm_num⟩
  have hxI₀ : (x₀, (1 : ℝ)) ∈ N ×ˢ I :=
    ⟨Metric.mem_ball_self (by norm_num), by norm_num, by norm_num⟩
  have hquot_nonpos : ∀ y : EuclideanSpace ℝ (Fin 1),
      (patchTestFun (-v) N I (fun _ ↦ 0) (y, 1) -
        patchTestFun (-v) N I (fun _ ↦ 0) (x₀, 1)) / ‖x₀ - y‖ ^ α ≤ 0 := by
    intro y
    rw [patchTestFun_of_mem hxI₀]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) α)
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI₀.2⟩]; norm_num
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      simp only [Pi.neg_apply, sub_zero, neg_nonpos]
      exact hv_nonneg (y, 1) ⟨trivial, h1_slab⟩
  have hSN : BddAbove ((fun y ↦ (patchTestFun (-v) N I (fun _ ↦ 0) (y, 1) -
      patchTestFun (-v) N I (fun _ ↦ 0) (x₀, 1)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hquot_nonpos y⟩
  have h0_eq : (fun _ : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (0 : ℝ)) (x₀, 1) = (-v) (x₀, 1) := by
    simp only [Pi.neg_apply]; rw [hv_one_zero x₀ hx₀_ne0, neg_zero]
  have hle0 : ∀ p ∈ N ×ˢ I, (-v) p ≤ (fun _ ↦ (0 : ℝ)) p := fun p hp ↦ by
    simp only [Pi.neg_apply, neg_nonpos]
    exact hv_nonneg p (subset_parabolicDomain hopen hbdd (hNI_sub hp))
  rw [isViscositySupersol_def, neg_zero] at hsup
  have hvisc := hsup.2.2 x₀ 1 hΩ₀ N I Metric.isOpen_ball isOpen_Ioo hxI₀ hNI_sub
    (fun _ ↦ 0) contDiffOn_const h0_eq hle0 hSN
  have h0_notN : (0 : EuclideanSpace ℝ (Fin 1)) ∉ N := by
    rw [Metric.mem_ball, dist_zero_left, hx₀_norm]; norm_num
  have h0_ne_x₀ : (0 : EuclideanSpace ℝ (Fin 1)) ≠ x₀ := hx₀_ne0.symm
  have hneg_lt : nonlocalInfLapNeg α (patchTestFun (-v) N I (fun _ ↦ 0)) x₀ 1 < 0 := by
    rw [nonlocalInfLapNeg_def]
    have hq0 : (patchTestFun (-v) N I (fun _ ↦ 0) (0, 1) -
        patchTestFun (-v) N I (fun _ ↦ 0) (x₀, 1)) / ‖x₀ - 0‖ ^ α < 0 := by
      rw [patchTestFun_of_notMem (fun h ↦ h0_notN h.1), patchTestFun_of_mem hxI₀, sub_zero]
      simp only [Pi.neg_apply]
      change (-v p₀) / ‖x₀ - 0‖ ^ α < 0
      rw [hv_p₀]
      exact div_neg_of_neg_of_pos (by norm_num)
        (Real.rpow_pos_of_pos (norm_sub_pos_iff.2 hx₀_ne0) α)
    have hbl : BddBelow ((fun y ↦ (patchTestFun (-v) N I (fun _ ↦ 0) (y, 1) -
        patchTestFun (-v) N I (fun _ ↦ 0) (x₀, 1)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      refine ⟨-1 / ‖x₀ - 0‖ ^ α, ?_⟩
      rintro _ ⟨y, _, rfl⟩
      dsimp only
      by_cases hyN : y ∈ N
      · rw [patchTestFun_of_mem ⟨hyN, hxI₀.2⟩, patchTestFun_of_mem hxI₀]
        simp only [sub_self, zero_div]
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) α)
      · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_mem hxI₀, sub_zero]
        by_cases hy0 : y = 0
        · subst hy0
          simp only [Pi.neg_apply]
          rw [sub_zero, sub_zero, show ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) = p₀ from rfl,
            hv_p₀]
        · simp only [Pi.neg_apply]
          rw [hv_one_zero y hy0, neg_zero, sub_zero, zero_div]
          exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) α)
    exact (csInf_le hbl ⟨0, h0_ne_x₀, rfl⟩).trans_lt hq0
  have hpos_le : nonlocalInfLapPos α (patchTestFun (-v) N I (fun _ ↦ 0)) x₀ 1 ≤ 0 := by
    rw [nonlocalInfLapPos_def]
    refine csSup_le ⟨(patchTestFun (-v) N I (fun _ ↦ 0) (0, 1) -
      patchTestFun (-v) N I (fun _ ↦ 0) (x₀, 1)) / ‖x₀ - 0‖ ^ α, 0, h0_ne_x₀, rfl⟩ ?_
    rintro _ ⟨y, _, rfl⟩
    exact hquot_nonpos y
  have hderiv0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := deriv_const 1 0
  rw [hderiv0, nonlocalInfLap_def] at hvisc
  linarith

/-- Dual counterexample refuting the literal statement of Lemma 3.4 (subsolution part) on general
bounded open sets $\Omega \subset \mathbb{R}^n \times \mathbb{R}$. -/
theorem not_isViscositySubsol_upperPerronSol :
    ∃ (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 1) × ℝ))
      (g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) (M_g L : ℝ),
      0 < α ∧ α < 1 ∧ Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ContinuousOn g (parabolicDomain Ω \ Ω) ∧
      (∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g) ∧
      Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L) ∧
      ¬ IsViscositySubsol α Ω 0 (upperPerronSol α Ω g) := by
  obtain ⟨α, Ω, g, M_g, L, hα0, hα1, hne, hopen, hbdd, hg_cont, hg_bdd, hg_lim, hnot_sup⟩ :=
    not_isViscositySupersol_lowerPerronSol
  have hneg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |(-g) p| ≤ M_g := fun p hp ↦ by
    simpa using hg_bdd p hp
  refine ⟨α, Ω, -g, M_g, -L, hα0, hα1, hne, hopen, hbdd, hg_cont.neg, hneg_bdd, hg_lim.neg, ?_⟩
  intro hsub_upp
  apply hnot_sup
  rw [isViscositySupersol_def, neg_zero]
  let u := upperPerronSol α Ω (-g)
  have heq : ∀ p ∈ parabolicDomain Ω, (-lowerPerronSol α Ω g) p = u p := fun p hp ↦ by
    have h1 := neg_upperPerronSol_eq_lowerPerronSol_neg
      hα0 hα1 hne hopen hbdd hg_cont.neg hneg_bdd hg_lim.neg hp
    rw [neg_neg] at h1
    dsimp [u, Pi.neg_apply]
    linarith
  refine ⟨upperSemicontinuousOn_congr hsub_upp.1
      (fun p hp ↦ heq p (subset_parabolicDomain hopen hbdd hp)),
    hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ by
      simp only [Pi.neg_apply, abs_neg]
      exact abs_lowerPerronSol_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
        (p := (x, t)) ⟨trivial, ht⟩),
    ?_⟩
  intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq0 hle0 hSN0
  have ht₀_slab := (subset_parabolicDomain hopen hbdd hΩ).2
  have h0' : φ (x₀, t₀) = u (x₀, t₀) :=
    heq0.trans (heq (x₀, t₀) (subset_parabolicDomain hopen hbdd hΩ))
  have hle' : ∀ p ∈ N ×ˢ I, u p ≤ φ p := fun p hp ↦ by
    rw [← heq p (subset_parabolicDomain hopen hbdd (hsubΩ hp))]
    exact hle0 p hp
  have hpatch_eq : ∀ y, patchTestFun u N I φ (y, t₀) =
      patchTestFun (-lowerPerronSol α Ω g) N I φ (y, t₀) := fun y ↦ by
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      exact (heq (y, t₀) ⟨trivial, ht₀_slab⟩).symm
  have hSN' : BddAbove ((fun y ↦ (patchTestFun u N I φ (y, t₀) -
      patchTestFun u N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
    simpa only [hpatch_eq] using hSN0
  have hsub' := hsub_upp.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ h0' hle' hSN'
  have hlap_eq : nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ =
      nonlocalInfLap α (patchTestFun (-lowerPerronSol α Ω g) N I φ) x₀ t₀ := by
    simp only [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def, hpatch_eq]
  linarith

end Counterexamples

end PerronEnvelopeViscosity

end Papers.arxiv_2609_11311
