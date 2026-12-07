module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchwarzFunction
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import PaperLib.Analysis.Complex.SymmetricJordanMap
import Mathlib.Analysis.Normed.Module.Connected
import Papers.arxiv_2608_12844.ComponentApproach
import Papers.arxiv_2608_12844.JordanSeparation
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.Inverse.BoundaryCluster
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.Path

/-!
# Component Geometry and Boundary Separation for Symmetric Intersections

This module formalizes the planar component separation properties from Section 3 of
Paata Ivanisvili, *"The Hayman--Wu constant is $\pi^2$"* (`arXiv:2608.12844`).

For a bounded analytic Jordan domain `Ω ⊆ ℂ`, put `Ω* = conj '' Ω`, `U = Ω ∩ Ω*`, and let
`V = connectedComponentIn U (x₀ : ℂ)` be the component of `U` containing a real point
`(x₀ : ℂ) ∈ Ω`:

1. **Conjugation symmetry and simple connectivity**: `V` is conjugation-invariant
   (`mapsTo_conj_connectedComponentIn_inter_conj`), simply connected
   (`isSimplyConnected_component_inter_conj`), and equal to `Ω` when `Ω = Ω*`
   (`component_inter_conj_eq_self_of_eq_conj`).
2. **Jordan-domain and real-slice identification**: `V` is itself a conjugation-symmetric
   `TauCeti.IsJordanDomain` whose real slice `{x : ℝ | (x : ℂ) ∈ V}` equals the real-slice
   component `connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀`
   (`component_isJordanDomain_and_real_slice`).
3. **Boundary separation of distinct components**: distinct real-slice components `V₁ ≠ V₂` of `U`
   have frontiers meeting in at most one point, necessarily on `ℝ`
   (`frontier_inter_subset_real_and_subsingleton`).

## Main declarations

* `Papers.«arxiv-2608.12844».mapsTo_conj_connectedComponentIn_inter_conj`
* `Papers.«arxiv-2608.12844».isSimplyConnected_component_inter_conj`
* `Papers.«arxiv-2608.12844».component_inter_conj_eq_self_of_eq_conj`
* `Papers.«arxiv-2608.12844».component_isJordanDomain_and_real_slice`
* `Papers.«arxiv-2608.12844».frontier_inter_subset_real_and_subsingleton`

## Source correspondence

Corresponds to Section 3 (around `\eqref{eq:classical-separation}`) of
`S-V3.tex`:
* `V_k` is a symmetric Jordan domain with `V_k ∩ ℝ = L_k`:
  `component_isJordanDomain_and_real_slice`.
* `\eqref{eq:classical-separation}` (`∂V_j ∩ ∂V_k ⊆ ℝ` and `#(∂V_j ∩ ∂V_k) ≤ 1`):
  `frontier_inter_subset_real_and_subsingleton`.

-/

public section

namespace Papers.arxiv_2608_12844

open Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Basic properties of real-slice components of `Ω ∩ conj '' Ω` -/

/-- The connected component of a real point `(x₀ : ℂ) ∈ Ω` in `Ω ∩ conj '' Ω` is preserved under
complex conjugation. -/
theorem mapsTo_conj_connectedComponentIn_inter_conj {Ω : Set ℂ} {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ Ω) :
    MapsTo (starRingEnd ℂ) (connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ))
      (connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ)) := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  let U : Set ℂ := Ω ∩ Ωc
  let V : Set ℂ := connectedComponentIn U (x₀ : ℂ)
  have hx₀U : (x₀ : ℂ) ∈ U := ⟨hx₀, (x₀ : ℂ), hx₀, Complex.conj_ofReal x₀⟩
  have hU_conj : MapsTo (starRingEnd ℂ) U U := fun z ⟨hzΩ, w, hwΩ, hwz⟩ =>
    ⟨by rw [← hwz, starRingEnd_self_apply]; exact hwΩ, z, hzΩ, rfl⟩
  have hV_conj_conn : IsPreconnected (starRingEnd ℂ '' V) :=
    isPreconnected_connectedComponentIn.image (starRingEnd ℂ) Complex.continuous_conj.continuousOn
  have hx₀_img : (x₀ : ℂ) ∈ starRingEnd ℂ '' V :=
    ⟨(x₀ : ℂ), mem_connectedComponentIn hx₀U, Complex.conj_ofReal x₀⟩
  have hsub : starRingEnd ℂ '' V ⊆ V := hV_conj_conn.subset_connectedComponentIn hx₀_img
    (fun _ ⟨z, hz, hz_eq⟩ => hz_eq ▸ hU_conj (connectedComponentIn_subset U _ hz))
  exact fun _ hz => hsub (mem_image_of_mem _ hz)

/-- For any Jordan domain `Ω` and real point `(x₀ : ℂ) ∈ Ω`, the connected component of `(x₀ : ℂ)`
in `Ω ∩ conj '' Ω` is simply connected. -/
theorem isSimplyConnected_component_inter_conj {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ Ω) :
    IsSimplyConnected (connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ)) := by
  have hΩc := Complex.isJordanDomain_conj hΩ
  have hx₀U : (x₀ : ℂ) ∈ Ω ∩ starRingEnd ℂ '' Ω :=
    ⟨hx₀, (x₀ : ℂ), hx₀, Complex.conj_ofReal x₀⟩
  exact Complex.isSimplyConnected_connectedComponentIn_inter hΩ.isOpen hΩ.isSimplyConnected
    hΩc.isOpen hΩc.isSimplyConnected hx₀U

/-- When `Ω = conj '' Ω`, the component of `(x₀ : ℂ) ∈ Ω` in `Ω ∩ conj '' Ω` equals `Ω`. -/
theorem component_inter_conj_eq_self_of_eq_conj {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (heq : Ω = starRingEnd ℂ '' Ω) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ Ω) :
    connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ) = Ω := by
  have hinter : Ω ∩ starRingEnd ℂ '' Ω = Ω := by rw [← heq, inter_self]
  rw [hinter]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    (hΩ.isConnected.isPreconnected.subset_connectedComponentIn hx₀ subset_rfl)

/-! ### Jordan-domain property and real-slice identification -/

/-- Every Jordan domain `Ω` equals `interior (closure Ω)` (is regular open). -/
private lemma isJordanDomain_interior_closure {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω) :
    interior (closure Ω) = Ω := by
  refine Subset.antisymm (fun z hz => by_contra fun hzΩ => ?_)
    hΩ.isOpen.subset_interior_closure
  have hcl : closure Ω = TauCeti.filledHull (frontier Ω) := by
    conv_lhs => rw [hΩ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
      hΩ.isOpen hΩ.isBounded]
    exact hΩ.isJordanCurve_frontier.closure_filledHull_sdiff
  rw [hcl, hΩ.isJordanCurve_frontier.interior_filledHull] at hz
  exact hz.2 (hΩ.isOpen.frontier_eq.ge ⟨hcl ▸ hz.1, hzΩ⟩)

/-- For a bounded analytic Jordan domain `Ω` and real point `(x₀ : ℂ) ∈ Ω`, the connected component
`V` of `(x₀ : ℂ)` in `Ω ∩ conj '' Ω` is a conjugation-invariant `TauCeti.IsJordanDomain` whose real
slice equals `connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀`. -/
theorem component_isJordanDomain_and_real_slice {Ω : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ Ω) :
    let V := connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ)
    let L := connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀
    TauCeti.IsJordanDomain V ∧
      Set.MapsTo (starRingEnd ℂ) V V ∧
      {x : ℝ | (x : ℂ) ∈ V} = L ∧
      V ∩ Set.range Complex.ofReal = Complex.ofReal '' L := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  let U : Set ℂ := Ω ∩ Ωc
  let V : Set ℂ := connectedComponentIn U (x₀ : ℂ)
  let L : Set ℝ := connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀
  have hΩc : TauCeti.IsJordanDomain Ωc := Complex.isJordanDomain_conj hΩ
  have hx₀U : (x₀ : ℂ) ∈ U := ⟨hx₀, (x₀ : ℂ), hx₀, Complex.conj_ofReal x₀⟩
  have hV_sub : V ⊆ U := connectedComponentIn_subset U (x₀ : ℂ)
  have hVs : MapsTo (starRingEnd ℂ) V V := mapsTo_conj_connectedComponentIn_inter_conj hx₀
  have hV_jordan : TauCeti.IsJordanDomain V := by
    by_cases hsymm : Ω = Ωc
    · change TauCeti.IsJordanDomain (connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₀ : ℂ))
      rw [component_inter_conj_eq_self_of_eq_conj hΩ hsymm hx₀]; exact hΩ
    have hS_fin : (frontier Ω ∩ frontier Ωc).Finite :=
      finite_frontier_inter_conj_of_ne hΩ hΩ_an hsymm
    have hUo : IsOpen U := hΩ.isOpen.inter hΩc.isOpen
    have hVo : IsOpen V := hUo.connectedComponentIn
    have hVc : IsConnected V := ⟨⟨(x₀ : ℂ), mem_connectedComponentIn hx₀U⟩,
      isPreconnected_connectedComponentIn⟩
    have hVsc : IsSimplyConnected V := isSimplyConnected_component_inter_conj hΩ hx₀
    have hVb : Bornology.IsBounded V := hΩ.isBounded.subset (hV_sub.trans inter_subset_left)
    have hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ U → (V ∩ A).Nonempty → A ⊆ V :=
      fun A hAc hAU ⟨y, hyV, hyA⟩ => by
        rw [show V = connectedComponentIn U y from connectedComponentIn_eq hyV]
        exact hAc.isPreconnected.subset_connectedComponentIn hyA hAU
    have hV_fr_disj : Disjoint (frontier V) U := disjoint_left.mpr fun z hzfr hzU => by
      obtain ⟨w, hwC, hwV⟩ := mem_closure_iff.mp hzfr.1 _ hUo.connectedComponentIn
        (mem_connectedComponentIn hzU)
      exact (hVo.frontier_eq.subset hzfr).2
        (hV_comp (isConnected_connectedComponentIn_iff.mpr hzU) (connectedComponentIn_subset U z)
          ⟨w, hwV, hwC⟩ (mem_connectedComponentIn hzU))
    have hfr_c : frontier Ωc = starRingEnd ℂ '' frontier Ω := by
      convert (Complex.conjCLE.toHomeomorph.image_frontier Ω).symm using 2 <;> rfl
    have hΩc_an : Complex.IsRegularAnalyticCurve (frontier Ωc) :=
      hfr_c ▸ isRegularAnalyticCurve_conj hΩ_an
    have hΩcc : starRingEnd ℂ '' Ωc = Ω := by ext w; simp [Ωc]
    have hloc_sp : LocallyConnectedSpace (frontier V) :=
      locallyConnectedSpace_frontier_component hΩ hΩ_an hS_fin hV_sub hV_fr_disj hV_comp
    obtain ⟨g, hg_cont, hg_diff, hg_bij⟩ :=
      TauCeti.exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier
        hVo hVsc hVb
    have hg_inj_cl : InjOn g (Metric.closedBall (0 : ℂ) 1) := by
      refine TauCeti.injOn_closedBall_of_isPreconnected_image_approach hg_diff
        hg_bij.injOn hg_cont (fun _ _ => rfl) fun p hpfr => ?_
      rw [hg_bij.image_eq] at hpfr ⊢
      rcases frontier_component_subset_frontier_union_conj hΩ hV_sub hV_fr_disj hpfr with
        hpΩ | hpΩc
      · by_cases hpΩc : p ∈ frontier Ωc
        · exact isPreconnectedApproachAt_at_intersection hΩ hΩ_an hS_fin hVc hV_sub hV_comp hpfr
            hpΩ hpΩc
        · rw [TauCeti.isPreconnectedApproachAt_def]; intro N hN
          obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp hN
          obtain ⟨_, _, W', hW'o, hpW', hW'ε, hW'V, _, _⟩ :=
            local_nbhd_at_nonintersection hΩ hΩ_an hV_sub hV_comp hpfr hpΩ hpΩc ε hε
          exact ⟨W', hW'o.mem_nhds hpW', hW'ε.trans hεN,
            by rw [inter_comm]; exact hW'V.isPreconnected⟩
      · by_cases hpΩ : p ∈ frontier Ω
        · exact isPreconnectedApproachAt_at_intersection hΩ hΩ_an hS_fin hVc hV_sub hV_comp hpfr
            hpΩ hpΩc
        · rw [TauCeti.isPreconnectedApproachAt_def]; intro N hN
          obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp hN
          obtain ⟨_, _, W', hW'o, hpW', hW'ε, hW'V, _, _⟩ :=
            local_nbhd_at_nonintersection hΩc hΩc_an (by rw [hΩcc, inter_comm]; exact hV_sub)
              (fun A hAc hAU hAne =>
                hV_comp hAc (by rw [hΩcc, inter_comm] at hAU; exact hAU) hAne)
              hpfr hpΩc (by rw [← hΩcc] at hpΩ; exact hpΩ) ε hε
          exact ⟨W', hW'o.mem_nhds hpW', hW'ε.trans hεN,
            by rw [inter_comm]; exact hW'V.isPreconnected⟩
    have hg_fr : g '' Metric.sphere (0 : ℂ) 1 = frontier V := by
      have h := TauCeti.image_frontier_eq_frontier_image Metric.isOpen_ball Metric.isBounded_ball
        hg_diff hg_bij.injOn (by simpa [closure_ball (0 : ℂ) one_ne_zero] using hg_cont)
        (fun _ _ => rfl)
      simpa [frontier_ball (0 : ℂ) one_ne_zero, hg_bij.image_eq] using h
    have hV_J : TauCeti.IsJordanCurve (frontier V) := by
      rw [← hg_fr, ← frontier_ball (0 : ℂ) one_ne_zero]
      refine (TauCeti.isJordanDomain_ball (0 : ℂ) zero_lt_one).isJordanCurve_frontier.image ?_ ?_
      · rw [frontier_ball (0 : ℂ) one_ne_zero]; exact hg_cont.mono Metric.sphere_subset_closedBall
      · rw [frontier_ball (0 : ℂ) one_ne_zero]; exact hg_inj_cl.mono Metric.sphere_subset_closedBall
    exact ⟨hVo, hVc, hVb, hV_J⟩
  have hreal_eq : {x : ℝ | (x : ℂ) ∈ V} = L := by
    refine Subset.antisymm ?_ ?_
    · exact (Complex.isConnected_inter_real_of_isJordanDomain_conj_symm hV_jordan
        hVs).isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hx₀U)
        fun x hx => (hV_sub hx).1
    · intro x hxL
      have himg_conn : IsPreconnected (Complex.ofReal '' L) :=
        isPreconnected_connectedComponentIn.image Complex.ofReal
          Complex.continuous_ofReal.continuousOn
      have hx₀_img : (x₀ : ℂ) ∈ Complex.ofReal '' L := ⟨x₀, mem_connectedComponentIn hx₀, rfl⟩
      have himg_U : Complex.ofReal '' L ⊆ U := by
        rintro _ ⟨y, hyL, rfl⟩
        have hyΩ : (y : ℂ) ∈ Ω := connectedComponentIn_subset {x : ℝ | (x : ℂ) ∈ Ω} x₀ hyL
        exact ⟨hyΩ, (y : ℂ), hyΩ, Complex.conj_ofReal y⟩
      exact himg_conn.subset_connectedComponentIn hx₀_img himg_U ⟨x, hxL, rfl⟩
  have hinter_eq : V ∩ Set.range Complex.ofReal = Complex.ofReal '' L := by
    ext z; constructor
    · rintro ⟨hzV, ⟨x, rfl⟩⟩; exact ⟨x, hreal_eq.subset hzV, rfl⟩
    · rintro ⟨x, hxL, rfl⟩; exact ⟨hreal_eq.ge hxL, ⟨x, rfl⟩⟩
  exact ⟨hV_jordan, hVs, hreal_eq, hinter_eq⟩

/-! ### Classical boundary separation (`\eqref{eq:classical-separation}`) -/

/-- Distinct real-slice components `V₁ ≠ V₂` of `Ω ∩ conj '' Ω` have frontiers intersecting in at
most one point, necessarily lying on `ℝ` (`\eqref{eq:classical-separation}`). -/
theorem frontier_inter_subset_real_and_subsingleton {Ω : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {x₁ x₂ : ℝ} (hx₁ : (x₁ : ℂ) ∈ Ω) (hx₂ : (x₂ : ℂ) ∈ Ω)
    (hne : connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₁ : ℂ) ≠
      connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₂ : ℂ)) :
    let V₁ := connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₁ : ℂ)
    let V₂ := connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (x₂ : ℂ)
    frontier V₁ ∩ frontier V₂ ⊆ Set.range Complex.ofReal ∧
      (frontier V₁ ∩ frontier V₂).Subsingleton := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  let U : Set ℂ := Ω ∩ Ωc
  let V₁ : Set ℂ := connectedComponentIn U (x₁ : ℂ)
  let V₂ : Set ℂ := connectedComponentIn U (x₂ : ℂ)
  have hΩc : TauCeti.IsJordanDomain Ωc := Complex.isJordanDomain_conj hΩ
  have hV₁_data := component_isJordanDomain_and_real_slice hΩ hΩ_an hx₁
  have hV₂_data := component_isJordanDomain_and_real_slice hΩ hΩ_an hx₂
  have hV₁ : TauCeti.IsJordanDomain V₁ := hV₁_data.1
  have hV₂ : TauCeti.IsJordanDomain V₂ := hV₂_data.1
  have hV₁s : MapsTo (starRingEnd ℂ) V₁ V₁ := hV₁_data.2.1
  have hV₂s : MapsTo (starRingEnd ℂ) V₂ V₂ := hV₂_data.2.1
  have hdisj : Disjoint V₁ V₂ := disjoint_left.mpr fun z hz₁ hz₂ => by
    have h1 : V₁ = connectedComponentIn U z := connectedComponentIn_eq hz₁
    have h2 : V₂ = connectedComponentIn U z := connectedComponentIn_eq hz₂
    exact hne (h1.trans h2.symm)
  have hsub : (frontier V₁ ∩ frontier V₂).Subsingleton := by
    intro p hp q hq; by_contra hpq
    obtain ⟨γ₁, hγ₁_inj, hγ₁_int⟩ := exists_injective_path_of_frontier_pair hV₁ hp.1 hq.1 hpq
    obtain ⟨γ₂, hγ₂_inj, hγ₂_int⟩ := exists_injective_path_of_frontier_pair hV₂ hp.2 hq.2 hpq
    have hmeet : range γ₁ ∩ range γ₂ = {p, q} := by
      refine Subset.antisymm ?_ ?_
      · rintro z ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
        by_cases ht₁0 : t₁ = 0; · exact Or.inl (ht₁0 ▸ γ₁.source)
        by_cases ht₁1 : t₁ = 1; · exact Or.inr (ht₁1 ▸ γ₁.target)
        have h1 : γ₁ t₁ ∈ V₁ := hγ₁_int t₁ ht₁0 ht₁1
        by_cases ht₂0 : t₂ = 0; · exact Or.inl (ht₂.symm.trans (ht₂0 ▸ γ₂.source))
        by_cases ht₂1 : t₂ = 1; · exact Or.inr (ht₂.symm.trans (ht₂1 ▸ γ₂.target))
        exact absurd (ht₂ ▸ hγ₂_int t₂ ht₂0 ht₂1) (hdisj.notMem_of_mem_left h1)
      · rintro z (rfl | rfl)
        exacts [⟨⟨0, γ₁.source⟩, ⟨0, γ₂.source⟩⟩, ⟨⟨1, γ₁.target⟩, ⟨1, γ₂.target⟩⟩]
    let Γ : Set ℂ := range γ₁ ∪ range γ₂
    have hΓ : TauCeti.IsJordanCurve Γ :=
      TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hγ₁_inj hγ₂_inj hmeet
    let D : Set ℂ := TauCeti.filledHull Γ \ Γ
    have hDo : IsOpen D := hΓ.isJordanDomain_filledHull_sdiff.isOpen
    have hD_fr : frontier D = Γ := hΓ.frontier_filledHull_sdiff
    have hD_ne : D.Nonempty := hΓ.nonempty_filledHull_sdiff
    have hD_conn : IsConnected D := hΓ.isConnected_filledHull_sdiff
    have hγ₁_cl : range γ₁ ⊆ closure V₁ := by
      rintro _ ⟨t, rfl⟩
      by_cases ht0 : t = 0; · exact (ht0 ▸ γ₁.source).symm ▸ hp.1.1
      by_cases ht1 : t = 1; · exact (ht1 ▸ γ₁.target).symm ▸ hq.1.1
      exact subset_closure (hγ₁_int t ht0 ht1)
    have hγ₂_cl : range γ₂ ⊆ closure V₂ := by
      rintro _ ⟨t, rfl⟩
      by_cases ht0 : t = 0; · exact (ht0 ▸ γ₂.source).symm ▸ hp.2.1
      by_cases ht1 : t = 1; · exact (ht1 ▸ γ₂.target).symm ▸ hq.2.1
      exact subset_closure (hγ₂_int t ht0 ht1)
    have hΓ_clΩ : Γ ⊆ closure Ω := union_subset
      (hγ₁_cl.trans (closure_mono ((connectedComponentIn_subset U _).trans inter_subset_left)))
      (hγ₂_cl.trans (closure_mono ((connectedComponentIn_subset U _).trans inter_subset_left)))
    have hΓ_clΩc : Γ ⊆ closure Ωc := union_subset
      (hγ₁_cl.trans (closure_mono ((connectedComponentIn_subset U _).trans inter_subset_right)))
      (hγ₂_cl.trans (closure_mono ((connectedComponentIn_subset U _).trans inter_subset_right)))
    have hD_sub_Ω : D ⊆ Ω := by
      have hclΩ : closure Ω = TauCeti.filledHull (frontier Ω) := by
        conv_lhs => rw [hΩ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
          hΩ.isOpen hΩ.isBounded]
        exact hΩ.isJordanCurve_frontier.closure_filledHull_sdiff
      have hD_cl : D ⊆ closure Ω := sdiff_subset.trans
        (hclΩ ▸ filledHull_subset_filledHull_of_subset (hclΩ ▸ hΓ_clΩ)
          hΩ.isJordanCurve_frontier.isCompact.isBounded)
      exact (isJordanDomain_interior_closure hΩ) ▸ interior_maximal hD_cl hDo
    have hD_sub_Ωc : D ⊆ Ωc := by
      have hclΩc : closure Ωc = TauCeti.filledHull (frontier Ωc) := by
        conv_lhs => rw [hΩc.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
          hΩc.isOpen hΩc.isBounded]
        exact hΩc.isJordanCurve_frontier.closure_filledHull_sdiff
      have hD_cl : D ⊆ closure Ωc := sdiff_subset.trans
        (hclΩc ▸ filledHull_subset_filledHull_of_subset (hclΩc ▸ hΓ_clΩc)
          hΩc.isJordanCurve_frontier.isCompact.isBounded)
      exact (isJordanDomain_interior_closure hΩc) ▸ interior_maximal hD_cl hDo
    have hD_sub_U : D ⊆ U := subset_inter hD_sub_Ω hD_sub_Ωc
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhalf0 : half ≠ 0 := by simp [half, Subtype.ext_iff]
    have hhalf1 : half ≠ 1 := by simp [half, Subtype.ext_iff]
    have hm₁_V₁ : γ₁ half ∈ V₁ := hγ₁_int half hhalf0 hhalf1
    have hm₂_V₂ : γ₂ half ∈ V₂ := hγ₂_int half hhalf0 hhalf1
    have hm₁_cl : γ₁ half ∈ closure D :=
      frontier_subset_closure (hD_fr ▸ Or.inl ⟨half, rfl⟩)
    have hm₂_cl : γ₂ half ∈ closure D :=
      frontier_subset_closure (hD_fr ▸ Or.inr ⟨half, rfl⟩)
    obtain ⟨w₁, hw₁D, hw₁V₁⟩ := mem_closure_iff.mp hm₁_cl V₁ hV₁.isOpen hm₁_V₁
    obtain ⟨w₂, hw₂D, hw₂V₂⟩ := mem_closure_iff.mp hm₂_cl V₂ hV₂.isOpen hm₂_V₂
    have hD_sub_V₁ : D ⊆ V₁ := by
      rw [show V₁ = connectedComponentIn U w₁ from connectedComponentIn_eq hw₁D]
      exact hD_conn.isPreconnected.subset_connectedComponentIn hw₁V₁ hD_sub_U
    have hD_sub_V₂ : D ⊆ V₂ := by
      rw [show V₂ = connectedComponentIn U w₂ from connectedComponentIn_eq hw₂D]
      exact hD_conn.isPreconnected.subset_connectedComponentIn hw₂V₂ hD_sub_U
    obtain ⟨d, hdD⟩ := hD_ne
    exact hdisj.notMem_of_mem_left (hD_sub_V₁ hdD) (hD_sub_V₂ hdD)
  refine ⟨fun p hp => ?_, hsub⟩
  have hconj_map : ∀ {W : Set ℂ}, MapsTo (starRingEnd ℂ) W W →
      p ∈ frontier W → starRingEnd ℂ p ∈ frontier W := fun {W} hWs hpW => by
    have hinv : starRingEnd ℂ '' W = W := Subset.antisymm hWs.image_subset
      fun z hz => ⟨starRingEnd ℂ z, hWs hz, starRingEnd_self_apply z⟩
    have hfr : frontier W = starRingEnd ℂ '' frontier W := by
      have h := Complex.conjCLE.toHomeomorph.image_frontier W
      change starRingEnd ℂ '' frontier W = frontier (starRingEnd ℂ '' W) at h
      rw [hinv] at h; exact h.symm
    rw [hfr]; exact ⟨p, hpW, rfl⟩
  have hp_conj : starRingEnd ℂ p ∈ frontier V₁ ∩ frontier V₂ :=
    ⟨hconj_map hV₁s hp.1, hconj_map hV₂s hp.2⟩
  have hpeq : starRingEnd ℂ p = p := hsub hp_conj hp
  have him : p.im = 0 := by
    have := congrArg Complex.im hpeq
    simp only [Complex.conj_im] at this
    linarith
  exact ⟨p.re, Complex.ext rfl him.symm⟩

/-- Non-vacuity witness: `component_isJordanDomain_and_real_slice` holds on `ball 0 1`, whose
real slice is `Ioo (-1) 1`. -/
theorem component_isJordanDomain_ball_witness :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let V := connectedComponentIn (Ω ∩ starRingEnd ℂ '' Ω) (0 : ℂ)
    TauCeti.IsJordanDomain V ∧ {x : ℝ | (x : ℂ) ∈ V} = Set.Ioo (-1 : ℝ) 1 := by
  have hΩ : TauCeti.IsJordanDomain (Metric.ball (0 : ℂ) 1) :=
    TauCeti.isJordanDomain_ball 0 zero_lt_one
  have h_an : Complex.IsRegularAnalyticCurve (frontier (Metric.ball (0 : ℂ) 1)) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero, ← image_id (Metric.sphere (0 : ℂ) 1)]
    exact Complex.isRegularAnalyticCurve_of_circle_image isOpen_univ (subset_univ _)
      differentiableOn_id (fun _ _ _ _ h => h) fun ζ _ => by simp
  have h0 : ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have h := component_isJordanDomain_and_real_slice hΩ h_an h0
  refine ⟨h.1, ?_⟩
  have hslice_eq := h.2.2.1
  rw [Complex.ofReal_zero] at hslice_eq
  rw [hslice_eq]
  have hslice : {x : ℝ | (x : ℂ) ∈ Metric.ball (0 : ℂ) 1} = Set.Ioo (-1 : ℝ) 1 := by
    ext x; simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  rw [hslice]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    ((isConnected_Ioo (by norm_num : (-1 : ℝ) < 1)).isPreconnected.subset_connectedComponentIn
      (by simp) subset_rfl)

end Papers.arxiv_2608_12844
