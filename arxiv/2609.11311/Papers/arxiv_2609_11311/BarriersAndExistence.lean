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

public import Papers.arxiv_2609_11311.PerronRegularity
public import Papers.arxiv_2609_11311.PerronSelfBump
public import Papers.arxiv_2609_11311.RegularBoundary

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Perron Existence and Uniqueness via Regularity and Barriers

Formalization of Section 4.1 (Theorem 4.4) of Fejne (`arXiv:2609.11311`):
* `existence_uniqueness_viscositySol`: unconditional Perron existence and uniqueness of viscosity
  solutions when barriers exist along $\partial_p \Omega$ (Theorem 4.4).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_11311

section BarriersAndExistence

variable {n : ℕ}

private lemma upperSemicontinuousOn_trunc_add_inv {T₀ T B ε : ℝ}
    (hB : 0 < B) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hBu : ∀ p ∈ Set.univ ×ˢ Set.Icc T₀ T, |u p| ≤ B)
    (hu_usc : UpperSemicontinuousOn u (Set.univ ×ˢ Set.Ico T₀ T)) :
    UpperSemicontinuousOn
      (fun p ↦ if p.2 = T then -B - 1 else max (-B - 1) (u p + ε / (p.2 - T)))
      (Set.univ ×ˢ Set.Icc T₀ T) := by
  intro p hp b hb
  by_cases hpT : p.2 = T
  · dsimp only at hb
    rw [ite_eq_left hpT] at hb
    let δ_t := ε / (2 * B + 2)
    have hδ_t : 0 < δ_t := div_pos hε (by linarith)
    have hopen_strip : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | T - δ_t < q.2} :=
      isOpen_lt continuous_const continuous_snd
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (hopen_strip.mem_nhds (by dsimp; linarith)) fun q hq hq_parab ↦ ?_
    dsimp only
    split_ifs with hqT
    · exact hb
    · have hqt_lt : q.2 < T := lt_of_le_of_ne hq_parab.2.2 hqT
      have hqt_neg : q.2 - T < 0 := sub_neg.2 hqt_lt
      have hdiv_lt : ε / (q.2 - T) < -(2 * B + 2) := by
        rw [div_lt_iff_of_neg hqt_neg]
        have h1 : ε = δ_t * (2 * B + 2) := by dsimp [δ_t]; field_simp
        have h2 : T - q.2 < δ_t := by
          have hq' : T - δ_t < q.2 := hq
          linarith
        nlinarith
      have hq_le : u q + ε / (q.2 - T) ≤ -B - 1 := by
        have := (abs_le.1 (hBu q hq_parab)).2
        linarith
      rw [max_eq_left hq_le]
      exact hb
  · have hp_lt : p.2 < T := lt_of_le_of_ne hp.2.2 hpT
    have hp_ico : p ∈ Set.univ ×ˢ Set.Ico T₀ T := ⟨trivial, hp.2.1, hp_lt⟩
    have hopen_lt : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | q.2 < T} :=
      isOpen_lt continuous_snd continuous_const
    have hcont_div : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ ε / (q.2 - T))
        (Set.univ ×ˢ Set.Ico T₀ T) :=
      continuousOn_const.div (continuous_snd.continuousOn.sub continuousOn_const)
        (fun _ hq ↦ sub_ne_zero.2 hq.2.2.ne)
    have hsum_usc : UpperSemicontinuousOn
        (fun q ↦ u q + ε / (q.2 - T)) (Set.univ ×ˢ Set.Ico T₀ T) :=
      hu_usc.add hcont_div.upperSemicontinuousOn
    have hmax_usc := (continuousOn_const (c := -B - 1)).upperSemicontinuousOn.sup hsum_usc
    have h1 := hmax_usc p hp_ico b (by
      dsimp only at hb; rw [ite_eq_right hpT] at hb; exact hb)
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    refine Filter.Eventually.mono (Filter.inter_mem (hopen_lt.mem_nhds hp_lt) h1)
      fun q ⟨hq_lt, hq1⟩ hq_parab ↦ ?_
    dsimp only
    rw [ite_eq_right hq_lt.ne]
    exact hq1 ⟨trivial, hq_parab.2.1, hq_lt⟩

/-- Comparison principle requiring semicontinuity only on $[T_0, T)$ (excluding $t = T$). -/
theorem comparisonPrinciple_of_Ico {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub : IsViscositySubsol α Ω 0 u) (hsup : IsViscositySupersol α Ω 0 v)
    (hbdd_uv : ∃ M : ℝ, ∀ p ∈ parabolicDomain Ω, |u p| ≤ M ∧ |v p| ≤ M)
    (hcompl : ∀ p ∈ parabolicDomain Ω \ Ω, u p ≤ v p)
    (hu_usc : UpperSemicontinuousOn u (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)))
    (hv_lsc : LowerSemicontinuousOn v (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)))
    (hinf : Filter.limsup u (atSpatialInf (timeInf Ω) (timeSup Ω)) ≤
      Filter.liminf v (atSpatialInf (timeInf Ω) (timeSup Ω))) :
    ∀ p ∈ Ω, u p ≤ v p := by
  intro p₀ hp₀
  obtain ⟨B₀, hB₀⟩ := hbdd_uv
  let B := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hBu : ∀ p ∈ parabolicDomain Ω, |u p| ≤ B := fun p hp ↦ (hB₀ p hp).1.trans (le_max_left _ _)
  have hBv : ∀ p ∈ parabolicDomain Ω, |v p| ≤ B := fun p hp ↦ (hB₀ p hp).2.trans (le_max_left _ _)
  set T₀ := timeInf Ω
  set T := timeSup Ω
  have ht₀_lt : p₀.2 < T := (subset_spatialProj_prod_Ioo hopen hbdd hp₀).2.2
  have hT_dist_pos : 0 < T - p₀.2 := sub_pos.2 ht₀_lt
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let ε := min ((η / 2) * (T - p₀.2)) ((T - p₀.2) / 2)
  have hε : 0 < ε := lt_min (mul_pos (half_pos hη) hT_dist_pos) (half_pos hT_dist_pos)
  let u_ε : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p.2 = T then -B - 1 else max (-B - 1) (u p + ε / (p.2 - T))
  let v_ε : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p.2 = T then B + 1 else min (B + 1) (v p - ε / (p.2 - T))
  have hv_ε_eq : v_ε = fun p ↦ -(if p.2 = T then -B - 1
      else max (-B - 1) ((-v) p + ε / (p.2 - T))) := by
    ext p
    dsimp [v_ε, Pi.neg_apply]
    split_ifs
    · ring
    · rcases le_total (-B - 1) (-v p + ε / (p.2 - T)) with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]
        ring
      · rw [max_eq_left h, min_eq_left (by linarith)]
        ring
  have hsub_ε : IsViscositySubsol α Ω 0 u_ε :=
    isViscositySubsol_trunc_add_inv_sub_top hα0 hα1.le hopen hbdd hsub hBu hε
  have hsup_ε : IsViscositySupersol α Ω 0 v_ε := by
    rw [isViscositySupersol_def, neg_zero, hv_ε_eq]
    have hneg_neg : -(fun p ↦ -if p.2 = T then -B - 1
        else max (-B - 1) ((-v) p + ε / (p.2 - T))) =
        fun p ↦ if p.2 = T then -B - 1 else max (-B - 1) ((-v) p + ε / (p.2 - T)) := by
      ext p; simp
    rw [hneg_neg]
    refine isViscositySubsol_trunc_add_inv_sub_top hα0 hα1.le hopen hbdd ?_
      (fun p hp ↦ by simpa using hBv p hp) hε
    rw [isViscositySupersol_def, neg_zero] at hsup
    exact hsup
  have hu_ε_usc : UpperSemicontinuousOn u_ε (parabolicDomain Ω) :=
    upperSemicontinuousOn_trunc_add_inv hB_pos hε hBu hu_usc
  have hv_ε_lsc : LowerSemicontinuousOn v_ε (parabolicDomain Ω) := by
    have hneg_usc := upperSemicontinuousOn_trunc_add_inv hB_pos hε
      (fun p hp ↦ by simpa using hBv p hp) hv_lsc.neg
    intro p hp a ha
    have h1 := hneg_usc p hp (-a) (by rw [hv_ε_eq] at ha; dsimp only at ha; linarith)
    refine h1.mono fun q hq ↦ ?_
    rw [hv_ε_eq]; dsimp only; linarith
  have hu_le_u : ∀ p ∈ parabolicDomain Ω, u_ε p ≤ u p := by
    intro p hp
    dsimp [u_ε]
    split_ifs with hpT
    · linarith [(abs_le.1 (hBu p hp)).1]
    · have ht_lt : p.2 < T := lt_of_le_of_ne hp.2.2 hpT
      have hdiv : ε / (p.2 - T) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 ht_lt.le)
      exact max_le (by linarith [(abs_le.1 (hBu p hp)).1]) (by linarith)
  have hv_le_v : ∀ p ∈ parabolicDomain Ω, v p ≤ v_ε p := by
    intro p hp
    dsimp [v_ε]
    split_ifs with hpT
    · linarith [(abs_le.1 (hBv p hp)).2]
    · have ht_lt : p.2 < T := lt_of_le_of_ne hp.2.2 hpT
      have hdiv : ε / (p.2 - T) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 ht_lt.le)
      exact le_min (by linarith [(abs_le.1 (hBv p hp)).2]) (by linarith)
  have hcomp := comparisonPrinciple hα0 hα1 hne hopen hbdd hsub_ε hsup_ε
    (⟨B + 1, fun p hp ↦ ⟨by
      have h1 := hu_le_u p hp
      have h2 : -B - 1 ≤ u_ε p := by
        dsimp [u_ε]; split_ifs
        · exact le_rfl
        · exact le_max_left _ _
      rw [abs_le]; constructor <;> linarith [(abs_le.1 (hBu p hp)).2], by
      have h1 := hv_le_v p hp
      have h2 : v_ε p ≤ B + 1 := by
        dsimp [v_ε]; split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      rw [abs_le]; constructor <;> linarith [(abs_le.1 (hBv p hp)).1]⟩⟩)
    (fun p hp ↦ (hu_le_u p hp.1).trans ((hcompl p hp).trans (hv_le_v p hp.1)))
    hu_ε_usc hv_ε_lsc
    (by
      by_cases hn : n = 0
      · subst hn
        have hbot : atSpatialInf (n := 0) T₀ T = ⊥ := by
          rw [atSpatialInf_def, Filter.prod_eq_bot]
          left
          rw [← Filter.empty_mem_iff_bot, Filter.mem_comap]
          refine ⟨Set.Ioi 0, Filter.Ioi_mem_atTop 0, ?_⟩
          intro x hx
          simp [Subsingleton.elim x 0] at hx
        rw [hbot, Filter.limsup_eq, Filter.liminf_eq]
        simp
      · have : (atSpatialInf T₀ T).NeBot :=
          atSpatialInf_neBot (timeInf_lt_timeSup hne hopen hbdd).le (Nat.pos_of_ne_zero hn)
        have hmem : ∀ᶠ p in atSpatialInf T₀ T, p ∈ parabolicDomain Ω := by
          rw [atSpatialInf_def, Filter.eventually_prod_iff]
          exact ⟨fun _ ↦ True, Filter.Eventually.of_forall fun _ ↦ trivial,
            fun t ↦ t ∈ Set.Icc T₀ T, Filter.mem_principal_self _, fun _ _ ht ↦ ⟨trivial, ht⟩⟩
        have hu_ε_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (atSpatialInf T₀ T) u_ε :=
          ⟨-B - 1, Filter.eventually_map.2 (hmem.mono fun p hp ↦ by
            dsimp [u_ε]
            by_cases hpT : p.2 = T
            · rw [ite_eq_left hpT]
            · rw [ite_eq_right hpT]; exact le_max_left (-B - 1) _)⟩
        have hv_ε_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (atSpatialInf T₀ T) v_ε :=
          ⟨B + 1, Filter.eventually_map.2 (hmem.mono fun p hp ↦ by
            dsimp [v_ε]
            by_cases hpT : p.2 = T
            · rw [ite_eq_left hpT]
            · rw [ite_eq_right hpT]; exact min_le_left (B + 1) _)⟩
        have h1 : Filter.limsup u_ε (atSpatialInf T₀ T) ≤ Filter.limsup u (atSpatialInf T₀ T) :=
          Filter.limsup_le_limsup (hmem.mono fun p hp ↦ hu_le_u p hp)
            hu_ε_bdd_below.isCoboundedUnder_le
            ⟨B, Filter.eventually_map.2 (hmem.mono fun p hp ↦ (abs_le.1 (hBu p hp)).2)⟩
        have h2 : Filter.liminf v (atSpatialInf T₀ T) ≤ Filter.liminf v_ε (atSpatialInf T₀ T) :=
          Filter.liminf_le_liminf (hmem.mono fun p hp ↦ hv_le_v p hp)
            ⟨-B, Filter.eventually_map.2 (hmem.mono fun p hp ↦ (abs_le.1 (hBv p hp)).1)⟩
            hv_ε_bdd_above.isCoboundedUnder_ge
        linarith)
    p₀ hp₀
  have hp₀_slab := subset_parabolicDomain hopen hbdd hp₀
  have hu₀ : u p₀ + ε / (p₀.2 - T) ≤ u_ε p₀ := by
    dsimp [u_ε]; rw [ite_eq_right ht₀_lt.ne]; exact le_max_right _ _
  have hv₀ : v_ε p₀ ≤ v p₀ - ε / (p₀.2 - T) := by
    dsimp [v_ε]; rw [ite_eq_right ht₀_lt.ne]; exact min_le_right _ _
  have hdiv_bound : -(η / 2) ≤ ε / (p₀.2 - T) := by
    rw [le_div_iff_of_neg (sub_neg.2 ht₀_lt)]
    have h1 : ε ≤ (η / 2) * (T - p₀.2) := min_le_left _ _
    nlinarith
  linarith

private lemma limsup_le_liminf_of_tendsto_atSpatialInf {T₀ T L : ℝ} (hT : T₀ ≤ T)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : Tendsto u (atSpatialInf T₀ T) (𝓝 L))
    (hv : Tendsto v (atSpatialInf T₀ T) (𝓝 L)) :
    Filter.limsup u (atSpatialInf T₀ T) ≤ Filter.liminf v (atSpatialInf T₀ T) := by
  by_cases hn : n = 0
  · subst hn
    have hbot : atSpatialInf (n := 0) T₀ T = ⊥ := by
      rw [atSpatialInf_def, Filter.prod_eq_bot]
      left
      rw [← Filter.empty_mem_iff_bot, Filter.mem_comap]
      refine ⟨Set.Ioi 0, Filter.Ioi_mem_atTop 0, ?_⟩
      intro x hx
      simp [Subsingleton.elim x 0] at hx
    rw [hbot, Filter.limsup_eq, Filter.liminf_eq]
    simp
  · have hne_bot : (atSpatialInf (n := n) T₀ T).NeBot :=
      atSpatialInf_neBot hT (Nat.pos_of_ne_zero hn)
    rw [hu.limsup_eq, hv.liminf_eq]

private lemma mem_perronLowerClassIco_le_mem_perronUpperClassIco {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g f v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hf : f ∈ perronLowerClassIco α Ω g) (hv : v ∈ perronUpperClassIco α Ω g) :
    ∀ p ∈ parabolicDomain Ω, f p ≤ v p := by
  rw [mem_perronLowerClassIco_iff] at hf
  rw [mem_perronUpperClassIco_iff] at hv
  obtain ⟨⟨Mf, hMf⟩, hsub_f, _, _, hf_compl⟩ := hf
  obtain ⟨⟨Mv, hMv⟩, hsup_v, _, _, hv_compl⟩ := hv
  have hT_le : timeInf Ω ≤ timeSup Ω := (timeInf_lt_timeSup hne hopen hbdd).le
  let fMod := bdyModifyLower Ω f g
  let vMod := bdyModifyUpper Ω v g
  have hfMod_compl : ∀ p ∈ parabolicDomain Ω \ Ω, fMod p = g p :=
    fun _ hp ↦ bdyModifyLower_of_notMem hp.2
  have hvMod_compl : ∀ p ∈ parabolicDomain Ω \ Ω, vMod p = g p :=
    fun _ hp ↦ bdyModifyUpper_of_notMem hp.2
  have hcomp := comparisonPrinciple_of_Ico hα0 hα1 hne hopen hbdd
    (isViscositySubsol_bdyModifyLower hα0 hα1 hopen hbdd hsub_f hMf hg_bdd hf_compl)
    (isViscositySupersol_bdyModifyUpper hα0 hα1 hopen hbdd hsup_v hMv hg_bdd hv_compl)
    ⟨max (max Mf Mv) M_g, fun p hp ↦ ⟨by
      by_cases hpΩ : p ∈ Ω
      · rw [bdyModifyLower_of_mem hpΩ]
        exact (hMf p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [bdyModifyLower_of_notMem hpΩ]; exact (hg_bdd p ⟨hp, hpΩ⟩).trans (le_max_right _ _), by
      by_cases hpΩ : p ∈ Ω
      · rw [bdyModifyUpper_of_mem hpΩ]
        exact (hMv p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [bdyModifyUpper_of_notMem hpΩ]; exact (hg_bdd p ⟨hp, hpΩ⟩).trans (le_max_right _ _)⟩⟩
    (fun p hp ↦ ((hfMod_compl p hp).trans (hvMod_compl p hp).symm).le)
    (upperSemicontinuousOn_Ico_of_bdyModifyLower hopen hbdd hg_cont
      (mem_perronLowerClassIco_iff.2 ⟨⟨Mf, hMf⟩, hsub_f, ‹_›, ‹_›, hf_compl⟩))
    (lowerSemicontinuousOn_Ico_of_bdyModifyUpper hopen hbdd hg_cont
      (mem_perronUpperClassIco_iff.2 ⟨⟨Mv, hMv⟩, hsup_v, ‹_›, ‹_›, hv_compl⟩))
    (limsup_le_liminf_of_tendsto_atSpatialInf hT_le
      (tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hfMod_compl)
      (tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hvMod_compl))
  intro p hp
  by_cases hpΩ : p ∈ Ω
  · have h1 := hcomp p hpΩ
    rwa [bdyModifyLower_of_mem hpΩ, bdyModifyUpper_of_mem hpΩ] at h1
  · exact (hf_compl p ⟨hp, hpΩ⟩).trans (hv_compl p ⟨hp, hpΩ⟩)

private lemma exists_upperClassEq_Ico_witness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bddM : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M)
    {ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ} {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hbar : IsBarrier α Ω ξ₀ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v_mod : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      v_mod ∈ perronUpperClassEq α Ω g ∧
        ∀ᶠ q in 𝓝[parabolicDomain Ω] ξ₀, v_mod q < g ξ₀ + ε := by
  obtain ⟨v_bar, hv_bar, hv_cont, hv_eq⟩ := exists_upperClass_barrier_witness hα0 hα1.le hopen hbdd
    hg_cont hg_bddM hbar (half_pos hε)
  let v_mod := bdyModifyUpper Ω v_bar g
  have hv_mod_eq := bdyModifyUpper_mem_perronUpperClassEq hα0 hα1 hopen hbdd hg_bddM hv_bar
  have hv_mod_compl : ∀ p ∈ parabolicDomain Ω \ Ω, v_mod p = g p :=
    (mem_perronUpperClassEq_iff.1 hv_mod_eq.1).2
  have hξ₀_compl := frontier_subset_parabolicDomain_diff hopen hbdd hbar.1
  have h1 := hv_cont.eventually (Iio_mem_nhds (by linarith : v_bar ξ₀ < g ξ₀ + ε))
  have h2 := (hg_cont ξ₀ hξ₀_compl).eventually (Iio_mem_nhds (by linarith : g ξ₀ < g ξ₀ + ε))
  rw [eventually_nhdsWithin_iff] at h1 h2
  refine ⟨v_mod, hv_mod_eq.1,
    eventually_nhdsWithin_iff.2 ((h1.and h2).mono fun q ⟨h1q, h2q⟩ hq_slab ↦ ?_)⟩
  by_cases hqΩ : q ∈ Ω
  · dsimp [v_mod]; rw [bdyModifyUpper_of_mem hqΩ]; exact h1q (Or.inl hqΩ)
  · rw [hv_mod_compl q ⟨hq_slab, hqΩ⟩]; exact h2q ⟨hq_slab, hqΩ⟩

private lemma continuousOn_union_reducedBoundary_of_tendsto
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hu_in : ContinuousOn u Ω)
    (hu_compl : ∀ p ∈ parabolicDomain Ω \ Ω, u p = g p)
    (hu_bdy : ∀ ξ₀ ∈ reducedBoundary Ω, Tendsto u (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) :
    ContinuousOn u (Ω ∪ reducedBoundary Ω) := by
  intro p₀ hp₀; by_cases hp₀Ω : p₀ ∈ Ω
  · exact (hu_in.continuousAt (hopen.mem_nhds hp₀Ω)).continuousWithinAt
  · have hp₀_red : p₀ ∈ reducedBoundary Ω := hp₀.resolve_left hp₀Ω
    have hp₀_compl := frontier_subset_parabolicDomain_diff hopen hbdd hp₀_red.1
    rw [ContinuousWithinAt, hu_compl p₀ hp₀_compl, Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.1 (hu_bdy p₀ hp₀_red) ε hε
    have h2 := Metric.tendsto_nhds.1 (hg_cont p₀ hp₀_compl) ε hε
    rw [eventually_nhdsWithin_iff] at h1 h2 ⊢
    refine (h1.and h2).mono fun p ⟨h1p, h2p⟩ hp_un ↦ ?_
    by_cases hpΩ : p ∈ Ω
    · exact h1p hpΩ
    · have hp_red : p ∈ reducedBoundary Ω := hp_un.resolve_left hpΩ
      have hp_compl := frontier_subset_parabolicDomain_diff hopen hbdd hp_red.1
      rw [hu_compl p hp_compl]; exact h2p hp_compl

private lemma lowerSemicontinuousOn_Ico_of_tendsto
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hu_lsc : LowerSemicontinuousOn u Ω)
    (hu_compl : ∀ p ∈ parabolicDomain Ω \ Ω, u p = g p)
    (hu_bdy : ∀ ξ₀ ∈ reducedBoundary Ω, Tendsto u (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) :
    LowerSemicontinuousOn u (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)) := by
  intro p₀ hp₀ a ha
  by_cases hp₀Ω : p₀ ∈ Ω
  · have h1 := hu_lsc p₀ hp₀Ω a ha
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    exact Filter.Eventually.mono (Filter.inter_mem (hopen.mem_nhds hp₀Ω) h1)
      fun q ⟨hqΩ, hqa⟩ _ ↦ hqa hqΩ
  · have hp₀_parab : p₀ ∈ parabolicDomain Ω := ⟨trivial, Set.Ico_subset_Icc_self hp₀.2⟩
    have hga : a < g p₀ := by rwa [hu_compl p₀ ⟨hp₀_parab, hp₀Ω⟩] at ha
    have hev_g : ∀ᶠ q in 𝓝[parabolicDomain Ω \ Ω] p₀, a < g q :=
      (hg_cont p₀ ⟨hp₀_parab, hp₀Ω⟩).eventually (Ioi_mem_nhds hga)
    by_cases hp₀_cl : p₀ ∈ closure Ω
    · have hp₀_red : p₀ ∈ reducedBoundary Ω :=
        ⟨⟨hp₀_cl, by rwa [hopen.interior_eq]⟩, trivial, hp₀.2⟩
      have hev_Ω : ∀ᶠ q in 𝓝[Ω] p₀, a < u q :=
        (hu_bdy p₀ hp₀_red).eventually (Ioi_mem_nhds hga)
      rw [eventually_nhdsWithin_iff] at hev_Ω hev_g ⊢
      refine (hev_Ω.and hev_g).mono fun q ⟨hqΩ, hqg⟩ hq_ico ↦ ?_
      by_cases hq_in : q ∈ Ω
      · exact hqΩ hq_in
      · have hq_compl : q ∈ parabolicDomain Ω \ Ω :=
          ⟨⟨trivial, Set.Ico_subset_Icc_self hq_ico.2⟩, hq_in⟩
        dsimp only; rw [hu_compl q hq_compl]; exact hqg hq_compl
    · rw [eventually_nhdsWithin_iff] at hev_g ⊢
      refine Filter.Eventually.mono
        (Filter.inter_mem (isClosed_closure.isOpen_compl.mem_nhds hp₀_cl) hev_g)
        fun q ⟨hq_ncl, hqg⟩ hq_ico ↦ ?_
      have hq_in : q ∉ Ω := fun h ↦ hq_ncl (subset_closure h)
      have hq_compl : q ∈ parabolicDomain Ω \ Ω :=
        ⟨⟨trivial, Set.Ico_subset_Icc_self hq_ico.2⟩, hq_in⟩
      dsimp only; rw [hu_compl q hq_compl]; exact hqg hq_compl

private lemma perronLowerIco_self_bump_supersol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hM_nonneg : 0 ≤ M)
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bddM : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hbar : ∀ ξ₀ ∈ reducedBoundary Ω, ∃ ψ, IsBarrier α Ω ξ₀ ψ) :
    let uStar : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p ↦ @ite _ (p ∈ Ω) (Classical.propDecidable _)
        (uscEnv Ω (lowerPerronSolIco α Ω g) p) (g p)
    (∀ p ∈ parabolicDomain Ω, |uStar p| ≤ M) ∧
      (∀ p ∈ parabolicDomain Ω, uStar p = lowerPerronSolIco α Ω g p) ∧
      (∀ ξ₀ ∈ reducedBoundary Ω, Tendsto uStar (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) ∧
      IsViscositySupersol α Ω 0 (lscEnv Ω uStar) := by
  classical
  intro uStar
  have hconst_low_ico : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ -M) ∈
      perronLowerClassIco α Ω g :=
    perronLowerClass_subset_perronLowerClassIco
      (const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bddM)
  have hconst_upp_ico : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ M) ∈
      perronUpperClassIco α Ω g :=
    perronUpperClass_subset_perronUpperClassIco
      (const_mem_perronUpperClass hα0 hopen hbdd hg_bddM)
  have hlow_ico_leM : ∀ f ∈ perronLowerClassIco α Ω g, ∀ p ∈ parabolicDomain Ω, f p ≤ M :=
    fun f hf p hp ↦ mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
      hg_cont hg_bddM hg_lim hf hconst_upp_ico p hp
  have hupp_ico_geM : ∀ v ∈ perronUpperClassIco α Ω g, ∀ p ∈ parabolicDomain Ω, -M ≤ v p :=
    fun v hv p hp ↦ mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
      hg_cont hg_bddM hg_lim hconst_low_ico hv p hp
  let u₀ := lowerPerronSolIco α Ω g
  let w₀ := upperPerronSolIco α Ω g
  have hu₀_bnd : ∀ p ∈ parabolicDomain Ω, |u₀ p| ≤ M := by
    intro p hp; rw [abs_le]; refine ⟨?_, ?_⟩
    · dsimp [u₀]; rw [lowerPerronSolIco_def, pointwiseSupFun_def]
      exact le_csSup ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact hlow_ico_leM f hf p hp⟩
        ⟨_, hconst_low_ico, rfl⟩
    · dsimp [u₀]; rw [lowerPerronSolIco_def, pointwiseSupFun_def]
      refine csSup_le ⟨-M, _, hconst_low_ico, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩; exact hlow_ico_leM f hf p hp
  have hu₀_le_w₀ : ∀ p ∈ parabolicDomain Ω, u₀ p ≤ w₀ p := by
    intro p hp
    dsimp [u₀, w₀]; rw [lowerPerronSolIco_def, upperPerronSolIco_def,
      pointwiseSupFun_def, pointwiseInfFun_def]
    refine csSup_le ⟨-M, _, hconst_low_ico, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    refine le_csInf ⟨M, _, hconst_upp_ico, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
      hg_cont hg_bddM hg_lim hf hv p hp
  have hu₀_bdy : ∀ ξ₀ ∈ reducedBoundary Ω, Tendsto u₀ (𝓝[Ω] ξ₀) (𝓝 (g ξ₀)) := by
    intro ξ₀ hξ₀
    obtain ⟨ψ, hψ⟩ := hbar ξ₀ hξ₀
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨f_bar, hf_bar, hf_cont, hf_eq⟩ := exists_lowerClass_barrier_witness hα0 hα1.le hopen
      hbdd hg_cont hg_bddM hψ (half_pos hε)
    obtain ⟨v_mod, hv_mod, hv_nhds⟩ := exists_upperClassEq_Ico_witness hα0 hα1 hopen hbdd
      hg_cont hg_bddM hψ (half_pos hε)
    have h1 := hf_cont.eventually (Ioi_mem_nhds (by linarith : g ξ₀ - ε < f_bar ξ₀))
    rw [eventually_nhdsWithin_iff] at h1 hv_nhds ⊢
    refine (h1.and hv_nhds).mono fun p ⟨hp1, hp2⟩ hpΩ ↦ ?_
    have hp_slab := subset_parabolicDomain hopen hbdd hpΩ
    have hlo : f_bar p ≤ u₀ p := by
      dsimp [u₀]; rw [lowerPerronSolIco_def, pointwiseSupFun_def]
      exact le_csSup ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact hlow_ico_leM f hf p hp_slab⟩
        ⟨f_bar, perronLowerClass_subset_perronLowerClassIco hf_bar, rfl⟩
    have hhi : u₀ p ≤ v_mod p := (hu₀_le_w₀ p hp_slab).trans (by
      dsimp [w₀]; rw [upperPerronSolIco_def, pointwiseInfFun_def]
      exact csInf_le ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact hupp_ico_geM v hv p hp_slab⟩
        ⟨v_mod, perronUpperClass_subset_perronUpperClassIco (mem_perronUpperClassEq_iff.1 hv_mod).1,
          rfl⟩)
    have hfp := hp1 (Or.inl hpΩ)
    have hvp := hp2 hp_slab
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  have hsub_usc_u₀ : IsViscositySubsol α Ω 0 (uscEnv Ω u₀) := by
    let A_low : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
      {f ∈ perronLowerClassIco α Ω g | ∀ p ∈ parabolicDomain Ω, -M ≤ f p}
    have hA_ne : A_low.Nonempty := ⟨fun _ ↦ -M, hconst_low_ico, fun _ _ ↦ le_rfl⟩
    have hA_gr : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
        ∀ f ∈ A_low, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc (timeInf Ω) (timeSup Ω),
          |f (x, t)| ≤ C * (1 + ‖x‖ ^ β) :=
      ⟨M + 1, by linarith, 0, le_rfl, hα0, fun f hf x t ht ↦ by
        have h1 := abs_le.2 ⟨hf.2 (x, t) ⟨trivial, ht⟩, hlow_ico_leM f hf.1 (x, t) ⟨trivial, ht⟩⟩
        rw [Real.rpow_zero]
        linarith⟩
    have heq_sup : ∀ p ∈ parabolicDomain Ω, pointwiseSupFun A_low p = u₀ p := by
      intro p hp; rw [pointwiseSupFun_def]
      dsimp [u₀]; rw [lowerPerronSolIco_def, pointwiseSupFun_def]
      refine le_antisymm (csSup_le_csSup
        ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact hlow_ico_leM f hf p hp⟩
        ⟨hA_ne.some p, hA_ne.some, hA_ne.some_mem, rfl⟩ (Set.image_mono fun _ h ↦ h.1)) ?_
      refine csSup_le ⟨-M, _, hconst_low_ico, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      let f' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ max (f q) (-M)
      obtain ⟨⟨Mf, hMf⟩, hsub_f, hf_usc, hf_bdy, hf_compl⟩ := mem_perronLowerClassIco_iff.1 hf
      have hf'_mem : f' ∈ A_low := by
        refine ⟨mem_perronLowerClassIco_iff.2 ⟨⟨max Mf M, fun q hq ↦ abs_max_le_max_abs_abs.trans
            (max_le ((hMf q hq).trans (le_max_left _ _))
              (by simp [abs_of_nonneg hM_nonneg]))⟩,
          isViscositySubsol_sup hα0 hα1 hopen hbdd hsub_f (isViscositySubsol_const hα0 Ω (-M)),
          hf_usc.sup upperSemicontinuousOn_const, fun ξ₀ hξ₀ ↦ ?_,
          fun q hq ↦ max_le (hf_compl q hq) (by linarith [(abs_le.1 (hg_bddM q hq)).1])⟩,
          fun _ _ ↦ le_max_right _ _⟩
        rw [Filter.limsup_eq]
        refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
        have hlt_b : Filter.limsup f (𝓝[Ω] ξ₀) < b := (hf_bdy ξ₀ hξ₀).trans_lt hb
        have hev_f : ∀ᶠ q in 𝓝[Ω] ξ₀, f q < b :=
          Filter.eventually_lt_of_limsup_lt hlt_b
            ⟨|Mf| + 1, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hqΩ ↦ by
              have h2 := abs_le.1 (hMf q (subset_parabolicDomain hopen hbdd hqΩ))
              linarith [le_abs_self Mf])⟩
        have hnegM_lt : -M < b := by
          have hξ₀_compl := frontier_subset_parabolicDomain_diff hopen hbdd hξ₀.1
          linarith [(abs_le.1 (hg_bddM ξ₀ hξ₀_compl)).1]
        refine csInf_le ⟨-(max (|Mf|) M + 1), ?_⟩
          (hev_f.mono fun q hq ↦ (max_lt hq hnegM_lt).le)
        rintro a ha
        have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1.1
        obtain ⟨q, hqa, hqΩ⟩ := (ha.and self_mem_nhdsWithin).exists
        have hq_slab := subset_parabolicDomain hopen hbdd hqΩ
        have h1 := abs_le.1 (hMf q hq_slab)
        have h2 := le_max_left (f q) (-M)
        linarith [le_abs_self Mf, le_max_left (|Mf|) M]
      exact (le_max_left _ _).trans
        (le_csSup ⟨M, by rintro _ ⟨q, hq, rfl⟩; exact hlow_ico_leM q hq.1 p hp⟩
          ⟨f', hf'_mem, rfl⟩)
    have henv_eq : uscEnv Ω (pointwiseSupFun A_low) = uscEnv Ω u₀ := by
      ext p; rw [uscEnv_def, uscEnv_def, PDE.uscEnvelopeOn_def, PDE.uscEnvelopeOn_def]
      exact Filter.limsup_congr (eventually_nhdsWithin_of_forall heq_sup)
    rw [← henv_eq]
    exact isViscositySubsol_uscEnv_sSup hα0 hα1.le hopen hbdd hA_ne hA_gr
      (fun f hf ↦ (mem_perronLowerClassIco_iff.1 hf.1).2.1)
  have huStar_bnd : ∀ p ∈ parabolicDomain Ω, |uStar p| ≤ M := by
    intro p hp; dsimp [uStar]; split_ifs
    · exact PDE.abs_uscEnvelopeOn_le hu₀_bnd hp
    · exact hg_bddM p ⟨hp, ‹_›⟩
  have huStar_eq_Ioo : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo (timeInf Ω) (timeSup Ω),
      uStar (x, t) = uscEnv Ω u₀ (x, t) := by
    intro x t ht; dsimp [uStar]; split_ifs with hpΩ
    · rfl
    · exact (uscEnv_eq_and_lscEnv_eq_of_tendsto_bdy hopen hu₀_bnd hg_cont
        (fun p hp ↦ lowerPerronSolIco_eq_on_compl hα0 hα1 hopen hbdd hg_bddM hp)
        hu₀_bdy ⟨⟨trivial, Set.Ioo_subset_Icc_self ht⟩, hpΩ⟩ ht.2).1.symm
  have huStar_sub : IsViscositySubsol α Ω 0 uStar :=
    isViscositySubsol_of_eq_Ioo hα0 hopen hbdd huStar_bnd huStar_eq_Ioo hsub_usc_u₀
  have huStar_usc_in : UpperSemicontinuousOn uStar Ω := by
    intro p₀ hp₀ a ha
    have ha' : uscEnv Ω u₀ p₀ < a := by
      have h1 : uStar p₀ = uscEnv Ω u₀ p₀ := by dsimp [uStar]; exact ite_eq_left hp₀
      linarith
    have h1 := (PDE.upperSemicontinuousOn_uscEnvelopeOn hu₀_bnd)
      p₀ (subset_parabolicDomain hopen hbdd hp₀) a ha'
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    refine Filter.Eventually.mono (Filter.inter_mem (hopen.mem_nhds hp₀) h1)
      fun q ⟨hqΩ, hqa⟩ _ ↦ ?_
    dsimp only; rw [show uStar q = uscEnv Ω u₀ q by dsimp [uStar]; exact ite_eq_left hqΩ]
    exact hqa (subset_parabolicDomain hopen hbdd hqΩ)
  have huStar_mem : uStar ∈ perronLowerClassIco α Ω g := by
    refine mem_perronLowerClassIco_iff.2 ⟨⟨M, huStar_bnd⟩, huStar_sub, huStar_usc_in,
      fun ξ₀ hξ₀ ↦ ?_, fun p hp ↦ (ite_eq_right hp.2).le⟩
    rw [Filter.limsup_eq]
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨v_mod, hv_mod, hv_nhds⟩ := exists_upperClassEq_Ico_witness hα0 hα1 hopen hbdd
      hg_cont hg_bddM (hbar ξ₀ hξ₀).choose_spec (half_pos (sub_pos.2 hb))
    rw [eventually_nhdsWithin_iff] at hv_nhds
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hv_nhds
    have hu₀_le_vmod : ∀ q ∈ parabolicDomain Ω, u₀ q ≤ v_mod q := by
      intro q hq; dsimp [u₀]; rw [lowerPerronSolIco_def, pointwiseSupFun_def]
      refine csSup_le ⟨-M, _, hconst_low_ico, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      exact mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
        hg_cont hg_bddM hg_lim hf
        (perronUpperClass_subset_perronUpperClassIco (mem_perronUpperClassEq_iff.1 hv_mod).1) q hq
    refine csInf_le ⟨-(M + 1), ?_⟩
      (eventually_nhdsWithin_iff.2 (Filter.Eventually.mono (Metric.ball_mem_nhds ξ₀ (half_pos hr))
        fun p hp hpΩ ↦ ?_))
    · rintro a ha
      have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1.1
      obtain ⟨q, hqa, hqΩ⟩ := (ha.and self_mem_nhdsWithin).exists
      have h1 := abs_le.1 (huStar_bnd q (subset_parabolicDomain hopen hbdd hqΩ))
      linarith
    · have hp_slab := subset_parabolicDomain hopen hbdd hpΩ
      dsimp [uStar]; rw [ite_eq_left hpΩ]
      have hle_sup : sSup (u₀ '' (Metric.ball p (r / 2) ∩ parabolicDomain Ω)) ≤
          g ξ₀ + (b - g ξ₀) / 2 := by
        refine csSup_le ⟨u₀ p, p, ⟨Metric.mem_ball_self (half_pos hr), hp_slab⟩, rfl⟩ ?_
        rintro _ ⟨q, ⟨hq_ball, hq_slab⟩, rfl⟩
        have hq_dist : dist q ξ₀ < r := by
          have h1 := Metric.mem_ball.1 hq_ball
          have h2 := Metric.mem_ball.1 hp
          exact lt_of_le_of_lt (dist_triangle q p ξ₀) (by linarith)
        exact (hu₀_le_vmod q hq_slab).trans (hball hq_dist hq_slab).le
      have : (𝓝[parabolicDomain Ω] p).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hp_slab)
      have h_usc_u₀ : uscEnv Ω u₀ p ≤
          sSup (u₀ '' (Metric.ball p (r / 2) ∩ parabolicDomain Ω)) := by
        rw [uscEnv_def, PDE.uscEnvelopeOn_def]
        refine Filter.limsup_le_of_le
          (Filter.IsBoundedUnder.isCoboundedUnder_le (l := 𝓝[parabolicDomain Ω] p)
            ⟨-M, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hq ↦
              (abs_le.1 (hu₀_bnd q hq)).1)⟩)
          (eventually_nhdsWithin_iff.2
            (Filter.Eventually.mono (Metric.ball_mem_nhds p (half_pos hr))
              fun q hq hq_slab ↦ le_csSup
                ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact (abs_le.1 (hu₀_bnd w hw.2)).2⟩
                ⟨q, ⟨hq, hq_slab⟩, rfl⟩))
      linarith
  have huStar_eq_u₀ : ∀ p ∈ parabolicDomain Ω, uStar p = u₀ p := by
    intro p hp; refine le_antisymm ?_ ?_
    · dsimp [u₀]; rw [lowerPerronSolIco_def, pointwiseSupFun_def]
      exact le_csSup ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact hlow_ico_leM f hf p hp⟩
        ⟨uStar, huStar_mem, rfl⟩
    · dsimp [uStar]; split_ifs with hpΩ
      · exact PDE.le_uscEnvelopeOn hu₀_bnd hp
      · exact (lowerPerronSolIco_eq_on_compl hα0 hα1 hopen hbdd hg_bddM ⟨hp, hpΩ⟩).le
  have huStar_prop := mem_perronLowerClassIco_iff.1 huStar_mem
  refine ⟨huStar_bnd, huStar_eq_u₀,
    fun ξ₀ hξ₀ ↦ (hu₀_bdy ξ₀ hξ₀).congr' (eventually_nhdsWithin_of_forall fun p hpΩ ↦
      (huStar_eq_u₀ p (subset_parabolicDomain hopen hbdd hpΩ)).symm), ?_⟩
  refine isViscositySupersol_lscEnv_of_self_bump hα0 hα1 hopen hbdd huStar_bnd
    huStar_prop.2.2.1 huStar_prop.2.1 ?_
  intro x₀ t₀ r hr hcb ψ hψ δ hδ hbdy hw_sub p hp_in
  let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun q ↦ if q ∈ nbhdCyl x₀ t₀ r then max (uStar q) (ψ q + δ) else uStar q
  have hw_out_cb : ∀ q ∉ closure (nbhdCyl x₀ t₀ r), w q = uStar q := fun q hq ↦
    ite_eq_right (fun h ↦ hq (subset_closure h))
  obtain ⟨Mψ, hMψ⟩ := (isCompact_closure_nbhdCyl x₀ t₀ hr).bddAbove_image
    (hψ.continuousOn.norm)
  have hw_bnd : ∀ q ∈ parabolicDomain Ω, |w q| ≤ max M (|Mψ| + δ) := by
    intro q hq; dsimp [w]; split_ifs with hq_in
    · rw [abs_le]
      have h1 := abs_le.1 (huStar_bnd q hq)
      have h2 : |ψ q| ≤ Mψ := by
        simpa only [Real.norm_eq_abs] using hMψ ⟨q, subset_closure hq_in, rfl⟩
      have h2' := abs_le.1 h2
      constructor
      · exact le_trans (by linarith [le_abs_self Mψ, le_max_left M (|Mψ| + δ)])
          (le_max_of_le_left h1.1)
      · exact max_le (h1.2.trans (le_max_left _ _))
          (by linarith [le_abs_self Mψ, le_max_right M (|Mψ| + δ)])
    · exact (huStar_bnd q hq).trans (le_max_left _ _)
  have hw_mem : w ∈ perronLowerClassIco α Ω g := by
    refine mem_perronLowerClassIco_iff.2
      ⟨⟨max M (|Mψ| + δ), hw_bnd⟩, hw_sub, hw_sub.1, fun ξ₀ hξ₀ ↦ ?_, fun q hq ↦ ?_⟩
    · have hξ₀_ncb : ξ₀ ∉ closure (nbhdCyl x₀ t₀ r) := by
        intro h
        have hmem : ξ₀ ∈ interior Ω := by rw [hopen.interior_eq]; exact hcb h
        exact hξ₀.1.2 hmem
      have hev_eq : w =ᶠ[𝓝[Ω] ξ₀] uStar :=
        eventually_nhdsWithin_of_eventually_nhds
          (Filter.Eventually.mono
            ((isCompact_closure_nbhdCyl x₀ t₀ hr).isClosed.isOpen_compl.mem_nhds hξ₀_ncb)
            hw_out_cb)
      rw [Filter.limsup_congr hev_eq]
      exact huStar_prop.2.2.2.1 ξ₀ hξ₀
    · rw [hw_out_cb q (fun h ↦ hq.2 (hcb h))]
      exact huStar_prop.2.2.2.2 q hq
  have hw_le_u₀ : w p ≤ u₀ p := by
    dsimp [u₀]; rw [lowerPerronSolIco_def, pointwiseSupFun_def]
    exact le_csSup ⟨M, (by
      rintro _ ⟨f, hf, rfl⟩
      exact hlow_ico_leM f hf p
        (subset_parabolicDomain hopen hbdd (hcb (subset_closure hp_in))))⟩ ⟨w, hw_mem, rfl⟩
  have hval_w : w p = max (uStar p) (ψ p + δ) := ite_eq_left hp_in
  rw [← huStar_eq_u₀ p (subset_parabolicDomain hopen hbdd (hcb (subset_closure hp_in))),
    hval_w] at hw_le_u₀
  exact (le_max_right _ _).trans hw_le_u₀

private lemma limsup_neg_le_of_le_liminf {α : Type*} {F : Filter α}
    {v : α → ℝ} {c : ℝ} (hb : c ≤ Filter.liminf v F) :
    Filter.limsup (fun q ↦ -v q) F ≤ -c := by
  rw [Filter.limsup_eq]
  rw [Filter.liminf_eq] at hb
  have h := Real.sInf_neg {a : ℝ | ∀ᶠ q in F, a ≤ v q}
  have heq_set : {a : ℝ | ∀ᶠ q in F, -v q ≤ a} = -{a : ℝ | ∀ᶠ q in F, a ≤ v q} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_neg, neg_le]
  rw [heq_set, h]
  exact neg_le_neg hb

private lemma le_liminf_neg_of_limsup_le {α : Type*} {F : Filter α}
    {u : α → ℝ} {c : ℝ} (hb : Filter.limsup u F ≤ c) :
    -c ≤ Filter.liminf (fun q ↦ -u q) F := by
  rw [Filter.liminf_eq]
  rw [Filter.limsup_eq] at hb
  have h := Real.sSup_neg {a : ℝ | ∀ᶠ q in F, u q ≤ a}
  have heq_set : {a : ℝ | ∀ᶠ q in F, a ≤ -u q} = -{a : ℝ | ∀ᶠ q in F, u q ≤ a} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_neg, le_neg]
  rw [heq_set, h]
  exact neg_le_neg hb

private lemma perronLowerIco_self_bump_sol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hbar : ∀ ξ₀ ∈ reducedBoundary Ω, ∃ ψ, IsBarrier α Ω ξ₀ ψ) :
    let u := lowerPerronSol α Ω g
    (∃ Mu : ℝ, ∀ p ∈ parabolicDomain Ω, |u p| ≤ Mu) ∧
      IsViscositySol α Ω 0 u ∧
      (∀ p ∈ parabolicDomain Ω \ Ω, u p = g p) ∧
      (∀ ξ₀ ∈ reducedBoundary Ω, Tendsto u (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) := by
  intro u
  have hT_lt : timeInf Ω < timeSup Ω := timeInf_lt_timeSup hne hopen hbdd
  have hT_le : timeInf Ω ≤ timeSup Ω := hT_lt.le
  let M := max M_g 0
  have hM_nonneg : 0 ≤ M := le_max_right M_g 0
  have hg_bddM : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M :=
    fun p hp ↦ (hg_bdd p hp).trans (le_max_left M_g 0)
  have hneg_g_bddM : ∀ p ∈ parabolicDomain Ω \ Ω, |(-g) p| ≤ M := fun p hp ↦ by
    simpa using hg_bddM p hp
  have hconst_low_ico : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ -M) ∈
      perronLowerClassIco α Ω g :=
    perronLowerClass_subset_perronLowerClassIco
      (const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bddM)
  have hconst_upp_ico : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ M) ∈
      perronUpperClassIco α Ω g :=
    perronUpperClass_subset_perronUpperClassIco
      (const_mem_perronUpperClass hα0 hopen hbdd hg_bddM)
  have hlow_ico_leM : ∀ f ∈ perronLowerClassIco α Ω g, ∀ p ∈ parabolicDomain Ω, f p ≤ M :=
    fun f hf p hp ↦ mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
      hg_cont hg_bddM hg_lim hf hconst_upp_ico p hp
  have hupp_ico_geM : ∀ v ∈ perronUpperClassIco α Ω g, ∀ p ∈ parabolicDomain Ω, -M ≤ v p :=
    fun v hv p hp ↦ mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
      hg_cont hg_bddM hg_lim hconst_low_ico hv p hp
  let u₀ := lowerPerronSolIco α Ω g
  let w₀ := upperPerronSolIco α Ω g
  obtain ⟨huStar_bnd, huStar_eq_u₀, huStar_bdy, hsup_lsc_uStar⟩ :=
    perronLowerIco_self_bump_supersol hα0 hα1 hne hopen hbdd hM_nonneg hg_cont hg_bddM hg_lim hbar
  obtain ⟨huStar_neg_bnd, huStar_neg_eq_u₀_neg, huStar_neg_bdy, hsup_lsc_uStar_neg⟩ :=
    perronLowerIco_self_bump_supersol hα0 hα1 hne hopen hbdd hM_nonneg hg_cont.neg hneg_g_bddM
      hg_lim.neg hbar
  classical
  let uStar : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p ∈ Ω then uscEnv Ω (lowerPerronSolIco α Ω g) p else g p
  let uStar_neg : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p ∈ Ω then uscEnv Ω (lowerPerronSolIco α Ω (-g)) p else (-g) p
  let uHat : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ if p ∈ Ω then lscEnv Ω uStar p else g p
  let wHat : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ if p ∈ Ω then -lscEnv Ω uStar_neg p else g p
  have hw₀_neg : ∀ p ∈ parabolicDomain Ω, -w₀ p = lowerPerronSolIco α Ω (-g) p := by
    intro p hp
    dsimp [w₀]; rw [upperPerronSolIco_def, lowerPerronSolIco_def,
      pointwiseInfFun_def, pointwiseSupFun_def]
    have hconst_low_neg : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ -M) ∈
        perronLowerClassIco α Ω (-g) :=
      perronLowerClass_subset_perronLowerClassIco
        (const_neg_mem_perronLowerClass hα0 hopen hbdd hneg_g_bddM)
    have hconst_upp_neg : (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ M) ∈
        perronUpperClassIco α Ω (-g) :=
      perronUpperClass_subset_perronUpperClassIco
        (const_mem_perronUpperClass hα0 hopen hbdd hneg_g_bddM)
    have hbdd_u : BddAbove ((fun u ↦ u p) '' perronLowerClassIco α Ω (-g)) :=
      ⟨M, by
        rintro _ ⟨f, hf, rfl⟩
        exact mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
          hg_cont.neg hneg_g_bddM hg_lim.neg hf hconst_upp_neg p hp⟩
    refine le_antisymm ?_ ?_
    · rw [neg_le]; refine le_csInf ⟨M, _, hconst_upp_ico, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩; rw [neg_le]
      have hneg_v : -v ∈ perronLowerClassIco α Ω (-g) := by
        obtain ⟨⟨Mv, hMv⟩, hv_sup, hv_lsc, hv_bdy, hv_compl⟩ := mem_perronUpperClassIco_iff.1 hv
        rw [isViscositySupersol_def, neg_zero] at hv_sup
        exact mem_perronLowerClassIco_iff.2 ⟨⟨Mv, fun q hq ↦ by simpa using hMv q hq⟩, hv_sup,
          hv_lsc.neg, fun ξ₀ hξ₀ ↦ limsup_neg_le_of_le_liminf (hv_bdy ξ₀ hξ₀),
          fun q hq ↦ neg_le_neg (hv_compl q hq)⟩
      exact le_csSup hbdd_u ⟨-v, hneg_v, rfl⟩
    · refine csSup_le ⟨-M, _, hconst_low_neg, rfl⟩ ?_; rintro _ ⟨f, hf, rfl⟩; rw [le_neg]
      have hneg_f : -f ∈ perronUpperClassIco α Ω g := by
        obtain ⟨⟨Mf, hMf⟩, hf_sub, hf_usc, hf_bdy, hf_compl⟩ := mem_perronLowerClassIco_iff.1 hf
        refine mem_perronUpperClassIco_iff.2 ⟨⟨Mf, fun q hq ↦ by simpa using hMf q hq⟩, ?_,
          hf_usc.neg,
          fun ξ₀ hξ₀ ↦ by
            have h := le_liminf_neg_of_limsup_le (hf_bdy ξ₀ hξ₀)
            simp only [Pi.neg_apply, neg_neg] at h; exact h,
          fun q hq ↦ by simpa using neg_le_neg (hf_compl q hq)⟩
        rw [isViscositySupersol_def, neg_zero, neg_neg]; exact hf_sub
      exact csInf_le ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact hupp_ico_geM v hv p hp⟩
        ⟨-f, hneg_f, rfl⟩
  have hu₀_le_w₀ : ∀ p ∈ parabolicDomain Ω, u₀ p ≤ w₀ p := by
    intro p hp
    dsimp [u₀, w₀]; rw [lowerPerronSolIco_def, upperPerronSolIco_def,
      pointwiseSupFun_def, pointwiseInfFun_def]
    refine csSup_le ⟨-M, _, hconst_low_ico, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    refine le_csInf ⟨M, _, hconst_upp_ico, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
      hg_cont hg_bddM hg_lim hf hv p hp
  have huHat_bnd : ∀ p ∈ parabolicDomain Ω, |uHat p| ≤ M := by
    intro p hp; dsimp [uHat]; split_ifs
    · exact PDE.abs_lscEnvelopeOn_le huStar_bnd hp
    · exact hg_bddM p ⟨hp, ‹_›⟩
  have hwHat_bnd : ∀ p ∈ parabolicDomain Ω, |wHat p| ≤ M := by
    intro p hp; dsimp [wHat]; split_ifs
    · rw [abs_neg]; exact PDE.abs_lscEnvelopeOn_le huStar_neg_bnd hp
    · exact hg_bddM p ⟨hp, ‹_›⟩
  have huHat_eq_Ioo : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo (timeInf Ω) (timeSup Ω),
      uHat (x, t) = lscEnv Ω uStar (x, t) := by
    intro x t ht; dsimp [uHat]; split_ifs with hpΩ
    · rfl
    · exact (uscEnv_eq_and_lscEnv_eq_of_tendsto_bdy hopen huStar_bnd hg_cont
        (fun _ hp ↦ ite_eq_right hp.2) huStar_bdy
        ⟨⟨trivial, Set.Ioo_subset_Icc_self ht⟩, hpΩ⟩ ht.2).2.symm
  have hwHat_eq_Ioo : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo (timeInf Ω) (timeSup Ω),
      wHat (x, t) = (-lscEnv Ω uStar_neg) (x, t) := by
    intro x t ht; dsimp [wHat, Pi.neg_apply]; split_ifs with hpΩ
    · rfl
    · have h1 := (uscEnv_eq_and_lscEnv_eq_of_tendsto_bdy hopen huStar_neg_bnd hg_cont.neg
        (fun _ hp ↦ ite_eq_right hp.2) huStar_neg_bdy
        ⟨⟨trivial, Set.Ioo_subset_Icc_self ht⟩, hpΩ⟩ ht.2).2
      have h1' : lscEnv Ω uStar_neg (x, t) = -g (x, t) := h1
      rw [h1', neg_neg]
  have huHat_sup : IsViscositySupersol α Ω 0 uHat :=
    isViscositySupersol_of_eq_Ioo hα0 hopen hbdd huHat_bnd huHat_eq_Ioo hsup_lsc_uStar
  have hwHat_sub : IsViscositySubsol α Ω 0 wHat := by
    rw [isViscositySupersol_def, neg_zero] at hsup_lsc_uStar_neg
    exact isViscositySubsol_of_eq_Ioo hα0 hopen hbdd hwHat_bnd hwHat_eq_Ioo hsup_lsc_uStar_neg
  have huHat_le_wHat : ∀ p ∈ parabolicDomain Ω, uHat p ≤ wHat p := by
    intro p hp; by_cases hpΩ : p ∈ Ω
    · dsimp [uHat, wHat]; rw [ite_eq_left hpΩ, ite_eq_left hpΩ]
      have h1 : lscEnv Ω uStar p ≤ uStar p := PDE.lscEnvelopeOn_le huStar_bnd hp
      have h2 : uStar p = u₀ p := huStar_eq_u₀ p hp
      have h3 : u₀ p ≤ w₀ p := hu₀_le_w₀ p hp
      have h4 : -w₀ p = uStar_neg p := (hw₀_neg p hp).trans (huStar_neg_eq_u₀_neg p hp).symm
      have h5 : lscEnv Ω uStar_neg p ≤ uStar_neg p := PDE.lscEnvelopeOn_le huStar_neg_bnd hp
      linarith
    · dsimp [uHat, wHat]; rw [ite_eq_right hpΩ, ite_eq_right hpΩ]
  have huHat_bdy_lim : ∀ ξ₀ ∈ reducedBoundary Ω, Tendsto uHat (𝓝[Ω] ξ₀) (𝓝 (g ξ₀)) := by
    intro ξ₀ hξ₀; obtain ⟨ψ, hψ⟩ := hbar ξ₀ hξ₀; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨f_bar, hf_bar, hf_cont, hf_eq⟩ := exists_lowerClass_barrier_witness hα0 hα1.le hopen
      hbdd hg_cont hg_bddM hψ (half_pos hε)
    obtain ⟨v_mod, hv_mod, hv_nhds⟩ := exists_upperClassEq_Ico_witness hα0 hα1 hopen hbdd
      hg_cont hg_bddM hψ (half_pos hε)
    have hf_le_uStar : ∀ p ∈ parabolicDomain Ω, f_bar p ≤ uStar p := fun p hp ↦ by
      rw [show uStar p = u₀ p from huStar_eq_u₀ p hp]; dsimp [u₀]
      rw [lowerPerronSolIco_def, pointwiseSupFun_def]
      exact le_csSup ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact hlow_ico_leM f hf p hp⟩
        ⟨f_bar, perronLowerClass_subset_perronLowerClassIco hf_bar, rfl⟩
    have hf_le_uHat : ∀ p ∈ Ω, f_bar p ≤ uHat p := fun p hp ↦ by
      have hp_slab := subset_parabolicDomain hopen hbdd hp
      dsimp [uHat]; rw [ite_eq_left hp]; refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have h1 := eventually_nhdsWithin_iff.1 ((mem_perronLowerClass_iff.1
        hf_bar).2.2.1.lowerSemicontinuousOn p hp (f_bar p - η) (by linarith))
      have : (𝓝[parabolicDomain Ω] p).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hp_slab)
      have hle_env : f_bar p - η ≤ lscEnv Ω uStar p := by
        rw [lscEnv_def, PDE.lscEnvelopeOn_def]
        exact Filter.le_liminf_of_le (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨M,
          Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hq ↦
            (abs_le.1 (huStar_bnd q hq)).2)⟩)
          (eventually_nhdsWithin_iff.2 (Filter.Eventually.mono
            (Filter.inter_mem (hopen.mem_nhds hp) h1) fun q ⟨hqΩ, hqf⟩ hq_slab ↦
              (hqf hqΩ).le.trans (hf_le_uStar q hq_slab)))
      linarith
    have h1 := hf_cont.eventually (Ioi_mem_nhds (by linarith : g ξ₀ - ε < f_bar ξ₀))
    rw [eventually_nhdsWithin_iff] at h1 hv_nhds ⊢
    refine (h1.and hv_nhds).mono fun p ⟨hp1, hp2⟩ hpΩ ↦ ?_
    have hp_slab := subset_parabolicDomain hopen hbdd hpΩ
    have hhi : uHat p ≤ v_mod p := by
      dsimp [uHat]; rw [ite_eq_left hpΩ]
      refine (PDE.lscEnvelopeOn_le huStar_bnd hp_slab).trans ?_
      exact (le_of_eq (huStar_eq_u₀ p hp_slab)).trans ((hu₀_le_w₀ p hp_slab).trans (by
        dsimp [w₀]; rw [upperPerronSolIco_def, pointwiseInfFun_def]
        exact csInf_le ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact hupp_ico_geM v hv p hp_slab⟩
          ⟨v_mod, perronUpperClass_subset_perronUpperClassIco
            (mem_perronUpperClassEq_iff.1 hv_mod).1, rfl⟩))
    have hfp := hp1 (Or.inl hpΩ); have hvp := hp2 hp_slab
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hf_le_uHat p hpΩ]
  have hwHat_bdy_lim : ∀ ξ₀ ∈ reducedBoundary Ω, Tendsto wHat (𝓝[Ω] ξ₀) (𝓝 (g ξ₀)) := by
    intro ξ₀ hξ₀; obtain ⟨ψ, hψ⟩ := hbar ξ₀ hξ₀; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨f_bar, hf_bar, hf_cont, hf_eq⟩ := exists_lowerClass_barrier_witness hα0 hα1.le hopen
      hbdd hg_cont.neg hneg_g_bddM hψ (half_pos hε)
    have hf_le_uStar_neg : ∀ p ∈ parabolicDomain Ω, f_bar p ≤ uStar_neg p := fun p hp ↦ by
      rw [show uStar_neg p = lowerPerronSolIco α Ω (-g) p from huStar_neg_eq_u₀_neg p hp,
        lowerPerronSolIco_def, pointwiseSupFun_def]
      have hconst_upp_neg := perronUpperClass_subset_perronUpperClassIco
        (const_mem_perronUpperClass hα0 hopen hbdd hneg_g_bddM)
      exact le_csSup ⟨M, by
        rintro _ ⟨f, hf, rfl⟩
        exact mem_perronLowerClassIco_le_mem_perronUpperClassIco hα0 hα1 hne hopen hbdd
          hg_cont.neg hneg_g_bddM hg_lim.neg hf hconst_upp_neg p hp⟩
        ⟨f_bar, perronLowerClass_subset_perronLowerClassIco hf_bar, rfl⟩
    have h1 := hf_cont.eventually (Ioi_mem_nhds (by linarith : (-g) ξ₀ - ε < f_bar ξ₀))
    have hlow := Metric.tendsto_nhds.1 (huHat_bdy_lim ξ₀ hξ₀) ε hε
    rw [eventually_nhdsWithin_iff] at h1 hlow ⊢
    refine (h1.and hlow).mono fun p ⟨hp1, hplow⟩ hpΩ ↦ ?_
    have hp_slab := subset_parabolicDomain hopen hbdd hpΩ
    have hle_neg : f_bar p ≤ lscEnv Ω uStar_neg p := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have h2 := (mem_perronLowerClass_iff.1 hf_bar).2.2.1.lowerSemicontinuousOn
        p hpΩ (f_bar p - η) (by linarith)
      rw [eventually_nhdsWithin_iff] at h2
      have : (𝓝[parabolicDomain Ω] p).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hp_slab)
      have hle_env : f_bar p - η ≤ lscEnv Ω uStar_neg p := by
        rw [lscEnv_def, PDE.lscEnvelopeOn_def]
        refine Filter.le_liminf_of_le
          (Filter.IsBoundedUnder.isCoboundedUnder_ge
            ⟨M, Filter.eventually_map.2 (eventually_nhdsWithin_of_forall fun q hq ↦
              (abs_le.1 (huStar_neg_bnd q hq)).2)⟩)
          (eventually_nhdsWithin_iff.2 (Filter.Eventually.mono
            (Filter.inter_mem (hopen.mem_nhds hpΩ) h2) fun q ⟨hqΩ, hqf⟩ hq_slab ↦
              (hqf hqΩ).le.trans (hf_le_uStar_neg q hq_slab)))
      linarith
    have hfp := hp1 (Or.inl hpΩ)
    have hlow' := abs_sub_lt_iff.1 (by simpa [Real.dist_eq] using hplow hpΩ)
    have hle_uw := huHat_le_wHat p hp_slab
    dsimp [wHat, Pi.neg_apply] at hfp hle_uw ⊢; rw [ite_eq_left hpΩ] at hle_uw ⊢
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  have huHat_lsc_in : LowerSemicontinuousOn uHat Ω := by
    intro p₀ hp₀ a ha
    have ha' : lscEnv Ω uStar p₀ > a := by
      have h1 : uHat p₀ = lscEnv Ω uStar p₀ := by dsimp [uHat]; exact ite_eq_left hp₀
      linarith
    have h1 := (PDE.lowerSemicontinuousOn_lscEnvelopeOn huStar_bnd)
      p₀ (subset_parabolicDomain hopen hbdd hp₀) a ha'
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    refine Filter.Eventually.mono (Filter.inter_mem (hopen.mem_nhds hp₀) h1)
      fun q ⟨hqΩ, hqa⟩ _ ↦ ?_
    dsimp only; rw [show uHat q = lscEnv Ω uStar q by dsimp [uHat]; exact ite_eq_left hqΩ]
    exact hqa (subset_parabolicDomain hopen hbdd hqΩ)
  have hneg_wHat_lsc_in : LowerSemicontinuousOn (-wHat) Ω := by
    intro p₀ hp₀ a ha
    have ha' : lscEnv Ω uStar_neg p₀ > a := by
      have h1 : (-wHat) p₀ = lscEnv Ω uStar_neg p₀ := by
        dsimp [wHat, Pi.neg_apply]; rw [ite_eq_left hp₀, neg_neg]
      linarith
    have h1 := (PDE.lowerSemicontinuousOn_lscEnvelopeOn huStar_neg_bnd)
      p₀ (subset_parabolicDomain hopen hbdd hp₀) a ha'
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    refine Filter.Eventually.mono (Filter.inter_mem (hopen.mem_nhds hp₀) h1)
      fun q ⟨hqΩ, hqa⟩ _ ↦ ?_
    dsimp only
    rw [show (-wHat) q = lscEnv Ω uStar_neg q by
      dsimp [wHat, Pi.neg_apply]; rw [ite_eq_left hqΩ, neg_neg]]
    exact hqa (subset_parabolicDomain hopen hbdd hqΩ)
  have huHat_lsc_ico :
      LowerSemicontinuousOn uHat (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)) :=
    lowerSemicontinuousOn_Ico_of_tendsto hopen hg_cont huHat_lsc_in
      (fun _ hp ↦ by dsimp [uHat]; exact ite_eq_right hp.2) huHat_bdy_lim
  have hwHat_usc_ico :
      UpperSemicontinuousOn wHat (Set.univ ×ˢ Set.Ico (timeInf Ω) (timeSup Ω)) := by
    have hlsc := lowerSemicontinuousOn_Ico_of_tendsto hopen hg_cont.neg hneg_wHat_lsc_in
      (fun _ hp ↦ by dsimp [wHat, Pi.neg_apply]; rw [ite_eq_right hp.2])
      (fun ξ₀ hξ₀ ↦ (hwHat_bdy_lim ξ₀ hξ₀).neg)
    simpa [neg_neg] using hlsc.neg
  have hwHat_le_uHat_in : ∀ p ∈ Ω, wHat p ≤ uHat p :=
    comparisonPrinciple_of_Ico hα0 hα1 hne hopen hbdd hwHat_sub huHat_sup
      ⟨M, fun p hp ↦ ⟨hwHat_bnd p hp, huHat_bnd p hp⟩⟩
      (fun p hp ↦ by dsimp [wHat, uHat]; rw [ite_eq_right hp.2, ite_eq_right hp.2])
      hwHat_usc_ico huHat_lsc_ico
      (limsup_le_liminf_of_tendsto_atSpatialInf hT_le
        (tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim
          (fun _ hp ↦ by dsimp [wHat]; exact ite_eq_right hp.2))
        (tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim
          (fun _ hp ↦ by dsimp [uHat]; exact ite_eq_right hp.2)))
  have huHat_eq_wHat : ∀ p ∈ parabolicDomain Ω, uHat p = wHat p := fun p hp ↦ by
    by_cases hpΩ : p ∈ Ω
    · exact le_antisymm (huHat_le_wHat p hp) (hwHat_le_uHat_in p hpΩ)
    · dsimp [uHat, wHat]; rw [ite_eq_right hpΩ, ite_eq_right hpΩ]
  have huHat_sol : IsViscositySol α Ω 0 uHat :=
    ⟨isViscositySubsol_of_eq_Ioo hα0 hopen hbdd huHat_bnd
      (fun x t ht ↦ huHat_eq_wHat (x, t) ⟨trivial, Set.Ioo_subset_Icc_self ht⟩) hwHat_sub,
      huHat_sup⟩
  have huHat_cont_in : ContinuousOn uHat Ω := by
    intro q hq; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    have h1 := huHat_sol.1.1 q hq (uHat q + ε) (by linarith)
    have h2 := huHat_sol.2.1 q hq (-uHat q + ε) (by dsimp [Pi.neg_apply]; linarith)
    refine (h1.and h2).mono fun r ⟨hr1, hr2⟩ ↦ ?_
    dsimp only [Pi.neg_apply] at hr2; rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have huHat_eq_u₀ : ∀ p ∈ parabolicDomain Ω, uHat p = u₀ p := by
    intro p hp; by_cases hpΩ : p ∈ Ω
    · refine le_antisymm ?_ ?_
      · dsimp [uHat, u₀]; rw [ite_eq_left hpΩ, ← huStar_eq_u₀ p hp]
        exact PDE.lscEnvelopeOn_le huStar_bnd hp
      · rw [huHat_eq_wHat p hp]; dsimp [wHat]; rw [ite_eq_left hpΩ]
        have h1 : u₀ p ≤ w₀ p := hu₀_le_w₀ p hp
        have h2 : -w₀ p = uStar_neg p := (hw₀_neg p hp).trans (huStar_neg_eq_u₀_neg p hp).symm
        have h3 : lscEnv Ω uStar_neg p ≤ uStar_neg p := PDE.lscEnvelopeOn_le huStar_neg_bnd hp
        linarith
    · dsimp [uHat, u₀]; rw [ite_eq_right hpΩ,
        lowerPerronSolIco_eq_on_compl hα0 hα1 hopen hbdd hg_bddM ⟨hp, hpΩ⟩]
  have huHat_eq_low : ∀ p ∈ parabolicDomain Ω, uHat p = u p := by
    intro p hp; by_cases hpΩ : p ∈ Ω
    · refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun η hη ↦ ?_
        set T := timeSup Ω
        have hp_lt : p.2 < T := (subset_spatialProj_prod_Ioo hopen hbdd hpΩ).2.2
        let ε := (η / 2) * (T - p.2)
        have hε : 0 < ε := mul_pos (half_pos hη) (sub_pos.2 hp_lt)
        let f_trunc : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
          fun q ↦ if q.2 = T then -M - 1 else max (-M - 1) (uHat q + ε / (q.2 - T))
        have hf_sub := isViscositySubsol_trunc_add_inv_sub_top hα0 hα1.le hopen hbdd
          huHat_sol.1 huHat_bnd hε
        have hf_cont_in : ContinuousOn f_trunc Ω := by
          intro q hq
          have hqt : q.2 < T := (subset_spatialProj_prod_Ioo hopen hbdd hq).2.2
          have hopen_lt : IsOpen {z : EuclideanSpace ℝ (Fin n) × ℝ | z.2 < T} :=
            isOpen_lt continuous_snd continuous_const
          have hcont_fn : ContinuousOn (fun z ↦ max (-M - 1) (uHat z + ε / (z.2 - T))) Ω :=
            continuousOn_const.sup (huHat_cont_in.add (continuousOn_const.div
              (continuous_snd.continuousOn.sub continuousOn_const)
              (fun z hz ↦ sub_ne_zero.2
                ((subset_spatialProj_prod_Ioo hopen hbdd hz).2.2.ne))))
          exact ((hcont_fn.continuousAt (hopen.mem_nhds hq)).congr
            (Filter.Eventually.mono (hopen_lt.mem_nhds hqt) fun z hz ↦
              (ite_eq_right hz.ne).symm)).continuousWithinAt
        have hf_bnd : ∀ q ∈ parabolicDomain Ω, |f_trunc q| ≤ M + 1 := by
          intro q hq; dsimp [f_trunc]; split_ifs with hqT
          · rw [abs_le]; constructor <;> linarith
          · have hqt : q.2 < T := lt_of_le_of_ne hq.2.2 hqT
            have hdiv : ε / (q.2 - T) ≤ 0 :=
              div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 hqt.le)
            rw [abs_le]; constructor
            · have hneg : -(M + 1) ≤ -M - 1 := by linarith
              exact hneg.trans (le_max_left (-M - 1) _)
            · exact max_le (by linarith) (by linarith [(abs_le.1 (huHat_bnd q hq)).2])
        have hf_trunc_compl : ∀ q ∈ parabolicDomain Ω \ Ω, f_trunc q ≤ g q := by
          intro q hq; dsimp [f_trunc]; split_ifs with hqT
          · linarith [(abs_le.1 (hg_bddM q hq)).1]
          · have hqt : q.2 < T := lt_of_le_of_ne hq.1.2.2 hqT
            have hdiv : ε / (q.2 - T) ≤ 0 :=
              div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 hqt.le)
            have huq : uHat q = g q := by dsimp [uHat]; exact ite_eq_right hq.2
            exact max_le (by linarith [(abs_le.1 (hg_bddM q hq)).1]) (by linarith)
        let f_mod := bdyModifyLower Ω f_trunc g
        have hf_mod_mem : f_mod ∈ perronLowerClass α Ω g := by
          refine mem_perronLowerClass_iff.2 ⟨⟨M + 1, fun q hq ↦ by
            dsimp [f_mod]; by_cases hqΩ : q ∈ Ω
            · rw [bdyModifyLower_of_mem hqΩ]; exact hf_bnd q hq
            · rw [bdyModifyLower_of_notMem hqΩ]; exact (hg_bddM q ⟨hq, hqΩ⟩).trans (by linarith)⟩,
            isViscositySubsol_bdyModifyLower hα0 hα1 hopen hbdd hf_sub hf_bnd hg_bddM
              hf_trunc_compl,
            hf_cont_in.congr (fun _ hq ↦ by dsimp [f_mod]; exact bdyModifyLower_of_mem hq),
            fun ξ₀ hξ₀ ↦ ?_, fun _ hq ↦ (bdyModifyLower_of_notMem hq.2).le⟩
          have hev_eq : f_mod =ᶠ[𝓝[Ω] ξ₀] f_trunc :=
            eventually_nhdsWithin_of_forall fun _ hqΩ ↦ bdyModifyLower_of_mem hqΩ
          rw [Filter.limsup_congr hev_eq, Filter.limsup_eq]
          refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
          have hξ₀_compl := frontier_subset_parabolicDomain_diff hopen hbdd hξ₀
          by_cases hξ₀T : ξ₀.2 = T
          · let δ_t := ε / (2 * M + 2)
            have hδ_t : 0 < δ_t := div_pos hε (by linarith)
            have hopen_strip : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | T - δ_t < q.2} :=
              isOpen_lt continuous_const continuous_snd
            refine csInf_le ⟨-(M + 2), ?_⟩
              (eventually_nhdsWithin_iff.2 (Filter.Eventually.mono
                (hopen_strip.mem_nhds (by dsimp; linarith [hξ₀T])) fun q hq hqΩ ↦ ?_))
            · rintro a ha
              have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1
              obtain ⟨q, hqa, hqΩ⟩ := (ha.and self_mem_nhdsWithin).exists
              have h1 := abs_le.1 (hf_bnd q (subset_parabolicDomain hopen hbdd hqΩ))
              linarith
            · have hqt_lt : q.2 < T := (subset_spatialProj_prod_Ioo hopen hbdd hqΩ).2.2
              have hdiv_lt : ε / (q.2 - T) < -(2 * M + 2) := by
                rw [div_lt_iff_of_neg (sub_neg.2 hqt_lt)]
                have h1 : ε = δ_t * (2 * M + 2) := by dsimp [δ_t]; field_simp
                have h2 : T - q.2 < δ_t := by have hq' : T - δ_t < q.2 := hq; linarith
                nlinarith
              have hq_le : uHat q + ε / (q.2 - T) ≤ -M - 1 := by
                have := (abs_le.1 (huHat_bnd q (subset_parabolicDomain hopen hbdd hqΩ))).2
                linarith
              dsimp [f_trunc]; rw [ite_eq_right hqt_lt.ne, max_eq_left hq_le]
              linarith [(abs_le.1 (hg_bddM ξ₀ hξ₀_compl)).1]
          · have hξ₀_red : ξ₀ ∈ reducedBoundary Ω :=
              ⟨hξ₀, trivial, hξ₀_compl.1.2.1, lt_of_le_of_ne hξ₀_compl.1.2.2 hξ₀T⟩
            have hlim := Metric.tendsto_nhds.1 (huHat_bdy_lim ξ₀ hξ₀_red) (b - g ξ₀) (sub_pos.2 hb)
            refine csInf_le ⟨-(M + 2), ?_⟩
              (eventually_nhdsWithin_iff.2 ((eventually_nhdsWithin_iff.1 hlim).mono
                fun q hq hqΩ ↦ ?_))
            · rintro a ha
              have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀.1
              obtain ⟨q, hqa, hqΩ⟩ := (ha.and self_mem_nhdsWithin).exists
              have h1 := abs_le.1 (hf_bnd q (subset_parabolicDomain hopen hbdd hqΩ))
              linarith
            · have hqt_lt : q.2 < T := (subset_spatialProj_prod_Ioo hopen hbdd hqΩ).2.2
              have hdiv : ε / (q.2 - T) ≤ 0 :=
                div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 hqt_lt.le)
              have h1 := abs_lt.1 (by simpa [Real.dist_eq] using hq hqΩ)
              dsimp [f_trunc]; rw [ite_eq_right hqt_lt.ne]
              exact (max_le (by linarith [(abs_le.1 (hg_bddM ξ₀ hξ₀_compl)).1])
                (by linarith)).trans (le_refl b)
        have hle_u : f_mod p ≤ u p := by
          dsimp [u]; rw [lowerPerronSol_def, pointwiseSupFun_def]
          exact le_csSup ⟨M_g, by
            rintro _ ⟨f, hf, rfl⟩
            exact mem_perronLowerClass_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hf hp⟩
            ⟨f_mod, hf_mod_mem, rfl⟩
        have hf_p : uHat p - η / 2 ≤ f_mod p := by
          dsimp [f_mod]; rw [bdyModifyLower_of_mem hpΩ]; dsimp [f_trunc]; rw [ite_eq_right hp_lt.ne]
          have hdiv : ε / (p.2 - T) = -(η / 2) := by
            dsimp [ε]; field_simp [sub_ne_zero.2 hp_lt.ne]; ring
          exact (by linarith : uHat p - η / 2 ≤ uHat p + ε / (p.2 - T)).trans (le_max_right _ _)
        linarith
      · rw [huHat_eq_u₀ p hp]
        exact lowerPerronSol_le_lowerPerronSolIco hα0 hopen hbdd hg_bddM
          ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact hlow_ico_leM f hf p hp⟩
    · dsimp [uHat, u]; rw [ite_eq_right hpΩ,
        lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim ⟨hp, hpΩ⟩]
  have hu_bnd : ∀ p ∈ parabolicDomain Ω, |u p| ≤ M := fun p hp ↦ by
    rw [← huHat_eq_low p hp]; exact huHat_bnd p hp
  have heq_Ioo : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo (timeInf Ω) (timeSup Ω),
      u (x, t) = uHat (x, t) := fun x t ht ↦
    (huHat_eq_low (x, t) ⟨trivial, Set.Ioo_subset_Icc_self ht⟩).symm
  refine ⟨⟨M, hu_bnd⟩,
    ⟨isViscositySubsol_of_eq_Ioo hα0 hopen hbdd hu_bnd heq_Ioo huHat_sol.1,
      isViscositySupersol_of_eq_Ioo hα0 hopen hbdd hu_bnd heq_Ioo huHat_sol.2⟩,
    fun p hp ↦ lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp,
    fun ξ₀ hξ₀ ↦ (huHat_bdy_lim ξ₀ hξ₀).congr' (eventually_nhdsWithin_of_forall fun p hpΩ ↦
      huHat_eq_low p (subset_parabolicDomain hopen hbdd hpΩ))⟩

/-- Theorem 4.4: Let $0 < \alpha < 1$ and let
$g : D_\Omega \setminus \Omega \to \mathbb{R}$ be continuous, bounded, and have a limit at
spatial infinity. If there exists a barrier for every reduced boundary point
$\xi_0 \in \partial_p \Omega$, then $u := \underline{H}_g = \overline{H}_g$ on $D_\Omega$ is the
unique viscosity solution of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$ with
$u = g$ on $D_\Omega \setminus \Omega$ and
$\lim_{\xi \in \Omega, \xi \to \xi_0} u(\xi) = g(\xi_0)$ for all $\xi_0 \in \partial_p \Omega$. -/
theorem existence_uniqueness_viscositySol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hbar : ∀ ξ₀ ∈ reducedBoundary Ω, ∃ ψ, IsBarrier α Ω ξ₀ ψ) :
    let u := lowerPerronSol α Ω g
    (∀ p ∈ parabolicDomain Ω, lowerPerronSol α Ω g p = upperPerronSol α Ω g p) ∧
      IsViscositySol α Ω 0 u ∧
      (∀ p ∈ parabolicDomain Ω \ Ω, u p = g p) ∧
      (∀ ξ₀ ∈ reducedBoundary Ω, Tendsto u (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) ∧
      (∀ w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        IsViscositySol α Ω 0 w →
        (∃ Mw : ℝ, ∀ p ∈ parabolicDomain Ω, |w p| ≤ Mw) →
        (∀ p ∈ parabolicDomain Ω \ Ω, w p = g p) →
        (∀ ξ₀ ∈ reducedBoundary Ω, Tendsto w (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) →
        ∀ p ∈ parabolicDomain Ω, w p = u p) := by
  intro u
  have hT_le : timeInf Ω ≤ timeSup Ω := (timeInf_lt_timeSup hne hopen hbdd).le
  obtain ⟨⟨Mu, hMu⟩, hu_sol, hu_compl, hu_bdy⟩ :=
    perronLowerIco_self_bump_sol hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hbar
  have huniq : ∀ w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsViscositySol α Ω 0 w →
      (∃ Mw : ℝ, ∀ p ∈ parabolicDomain Ω, |w p| ≤ Mw) →
      (∀ p ∈ parabolicDomain Ω \ Ω, w p = g p) →
      (∀ ξ₀ ∈ reducedBoundary Ω, Tendsto w (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) →
      ∀ p ∈ parabolicDomain Ω, w p = u p := by
    intro w hw_sol ⟨Mw, hMw⟩ hw_compl hw_bdy
    have hcont_in : ∀ {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
        IsViscositySol α Ω 0 v → ContinuousOn v Ω := by
      intro v hv_sol q hq; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
      have h1 := hv_sol.1.1 q hq (v q + ε) (by linarith)
      have h2 := hv_sol.2.1 q hq (-v q + ε) (by dsimp [Pi.neg_apply]; linarith)
      refine (h1.and h2).mono fun r ⟨hr1, hr2⟩ ↦ ?_
      dsimp only [Pi.neg_apply] at hr2; rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hw_ico := continuousOn_Ico_of_union_reducedBoundary hopen hg_cont
      (continuousOn_union_reducedBoundary_of_tendsto hopen hbdd hg_cont
        (hcont_in hw_sol) hw_compl hw_bdy) hw_compl
    have hu_ico := continuousOn_Ico_of_union_reducedBoundary hopen hg_cont
      (continuousOn_union_reducedBoundary_of_tendsto hopen hbdd hg_cont
        (hcont_in hu_sol) hu_compl hu_bdy) hu_compl
    have hw_le_u : ∀ p ∈ Ω, w p ≤ u p :=
      comparisonPrinciple_of_Ico hα0 hα1 hne hopen hbdd hw_sol.1 hu_sol.2
        ⟨max Mw Mu, fun p hp ↦ ⟨(hMw p hp).trans (le_max_left _ _),
          (hMu p hp).trans (le_max_right _ _)⟩⟩
        (fun p hp ↦ by dsimp [u]; rw [hw_compl p hp, hu_compl p hp])
        hw_ico.upperSemicontinuousOn hu_ico.lowerSemicontinuousOn
        (limsup_le_liminf_of_tendsto_atSpatialInf hT_le
          (tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hw_compl)
          (tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hu_compl))
    have hu_le_w : ∀ p ∈ Ω, u p ≤ w p :=
      comparisonPrinciple_of_Ico hα0 hα1 hne hopen hbdd hu_sol.1 hw_sol.2
        ⟨max Mw Mu, fun p hp ↦ ⟨(hMu p hp).trans (le_max_right _ _),
          (hMw p hp).trans (le_max_left _ _)⟩⟩
        (fun p hp ↦ by dsimp [u]; rw [hu_compl p hp, hw_compl p hp])
        hu_ico.upperSemicontinuousOn hw_ico.lowerSemicontinuousOn
        (limsup_le_liminf_of_tendsto_atSpatialInf hT_le
          (tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hu_compl)
          (tendsto_atSpatialInf_of_eq_on_compl hbdd hg_lim hw_compl))
    intro p hp; by_cases hpΩ : p ∈ Ω
    · exact le_antisymm (hw_le_u p hpΩ) (hu_le_w p hpΩ)
    · dsimp [u]; rw [hw_compl p ⟨hp, hpΩ⟩, hu_compl p ⟨hp, hpΩ⟩]
  obtain ⟨⟨Mv, hMv⟩, hv_sol, hv_compl, hv_bdy⟩ :=
    perronLowerIco_self_bump_sol hα0 hα1 hne hopen hbdd hg_cont.neg
      (fun p hp ↦ by simpa using hg_bdd p hp) hg_lim.neg hbar
  let v := -lowerPerronSol α Ω (-g)
  have hv_sol' : IsViscositySol α Ω 0 v :=
    ⟨by have h := hv_sol.2; rw [isViscositySupersol_def, neg_zero] at h; exact h,
     by rw [isViscositySupersol_def, neg_zero]; dsimp [v]; rw [neg_neg]; exact hv_sol.1⟩
  have hv_eq_u := huniq v hv_sol'
    ⟨Mv, fun p hp ↦ by dsimp [v, Pi.neg_apply]; rw [abs_neg]; exact hMv p hp⟩
    (fun p hp ↦ by dsimp [v, Pi.neg_apply]; rw [hv_compl p hp]; simp)
    (fun ξ₀ hξ₀ ↦ by
      have h1 := (hv_bdy ξ₀ hξ₀).neg; simp only [Pi.neg_apply, neg_neg] at h1; exact h1)
  refine ⟨fun p hp ↦ ?_, hu_sol, hu_compl, hu_bdy, huniq⟩
  have h1 := hv_eq_u p hp
  have h2 := neg_upperPerronSol_eq_lowerPerronSol_neg
    hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  dsimp [v, u, Pi.neg_apply] at h1; linarith

end BarriersAndExistence

end Papers.arxiv_2609_11311
