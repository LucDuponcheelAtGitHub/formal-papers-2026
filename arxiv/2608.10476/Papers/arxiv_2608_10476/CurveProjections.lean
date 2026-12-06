module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2608_10476.Defs
public import Papers.arxiv_2608_10476.DifferentialGeometry
public import Papers.arxiv_2608_10476.FedererProjection

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Disjointed
import Mathlib.Topology.Bases
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Generalized Curve Projections, Exceptional Sets, and Good-Witness Neighbourhoods

This module establishes the finite-witness, exceptional-set, and topological good-witness
neighbourhood theorems for generalized curve projections (`arXiv:2608.10476v1`).

## Main declarations

- `curvedFedererProjectionOn`, `curvedFedererProjection`: compactly localized Federer projection
  inequality away from the critical locus (`thm:curvedfed-genexample`).
- `dCurvesProjectionOn`, `dCurvesProjection`: positive-measure projection corollary on the regular
  locus (`cor:dcurves-genexample`).
- `goodWitness_of_isAdmissibleOn`, `goodWitness_of_isAdmissible`,
  `hasGoodWitnessProperty_of_isAdmissible`: finite good witnesses through the critical hypersurface
  for admissible families (`thm:dcurvesrefined-genexample`).
- `badParameters_disjoint_admissibleTuplesOn`, `badParameters_disjoint_admissibleTuples`,
  `badParameters_subset_affineSubspace`: exceptional-parameter avoidance and `d - 2` affine
  dimension bound (`prop:parameterizedexceptionalset-genexample`).
- `localGoodParameterNeighbourhood`, `localGoodParameterNeighbourhoodOn`: local good-witness
  parameter neighbourhoods from openness of admissible tuples
  (`thm:localgoodparameterneighbourhood-genexample`).

## Source correspondence

- `main.tex:181–190, 815–910` (`thm:dcurvesrefined-genexample`): `goodWitness_of_isAdmissibleOn`,
  `goodWitness_of_isAdmissible`, `hasGoodWitnessProperty_of_isAdmissible`.
- `main.tex:662–750` (`thm:curvedfed-genexample`, `eq:curvedfedererinequality-genexample`,
  `eq:pointwisecountcorrespondence-genexample`): `curvedFedererProjectionOn`,
  `curvedFedererProjection`.
- `main.tex:754–808` (`cor:dcurves-genexample`, `eq:rectifiableavoidssingular-genexample`):
  `dCurvesProjectionOn`, `dCurvesProjection`.
- `main.tex:1021–1080` (`prop:parameterizedexceptionalset-genexample`,
  `eq:badparametersavoidadmissibletuples-genexample`):
  `badParameters_disjoint_admissibleTuplesOn`, `badParameters_disjoint_admissibleTuples`,
  `badParameters_subset_affineSubspace`.
- `main.tex:1084–1098` (`thm:localgoodparameterneighbourhood-genexample`):
  `localGoodParameterNeighbourhood`, `localGoodParameterNeighbourhoodOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold NNReal Topology

/-! ### Localized Federer projection inequality away from critical points -/

section CurvedFederer

private lemma ker_eq_bot_of_notMem_criticalSetOn {d : ℕ} {Ω : Set (Euc d)}
    {φ : Fin d → Euc d → ℝ} {p : Euc d} (hp : p ∈ Ω) (hnot : p ∉ criticalSetOn Ω φ) :
    LinearMap.ker (fderiv ℝ (canonicalEncoding φ) p).toLinearMap = ⊥ := by
  by_cases hd : 1 ≤ d
  · rw [mem_criticalSetOn_iff, not_and, not_le] at hnot
    have hlt := hnot hp
    have hsum :=
      LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (canonicalEncoding φ) p).toLinearMap
    rw [finrank_euclideanSpace_fin] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)
  · have : Subsingleton (Euc d) := by
      rw [show d = 0 by omega]
      infer_instance
    exact Submodule.eq_bot_of_subsingleton

private lemma isOpen_sdiff_criticalSetOn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) Ω) :
    IsOpen (Ω \ criticalSetOn Ω φ) := by
  by_cases hd : 1 ≤ d
  · have hH : ContDiffOn ℝ 1 (canonicalEncoding φ) Ω := canonicalEncoding_contDiffOn hφ
    have hdet : ContinuousOn (jacobianDet φ) Ω :=
      (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := Euc d) (r := 1)).continuous.comp_continuousOn
        (hH.continuousOn_fderiv_of_isOpen hΩ le_rfl)
    have heq : Ω \ criticalSetOn Ω φ = Ω ∩ (jacobianDet φ) ⁻¹' {t | t ≠ 0} := by
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_ofPred_eq, ne_eq]
      exact and_congr_right fun hx => not_congr (by
        simpa [hx] using mem_criticalSetOn_iff_jacobianDet_eq_zero hd (Ω := Ω) (φ := φ) (x := x))
    rw [heq]
    exact hdet.isOpen_inter_preimage hΩ isOpen_ne
  · have : Subsingleton (Euc d) := by
      rw [show d = 0 by omega]
      infer_instance
    have heq : Ω \ criticalSetOn Ω φ = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_criticalSetOn_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hx, hnot⟩
      exact hnot ⟨hx,
        (Submodule.finrank_eq_zero.mpr Submodule.eq_bot_of_subsingleton).le.trans (Nat.zero_le _)⟩
    rw [heq]
    exact isOpen_empty

private lemma measurableSet_criticalSetOn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) Ω) :
    MeasurableSet (criticalSetOn Ω φ) := by
  have hsub : criticalSetOn Ω φ = Ω \ (Ω \ criticalSetOn Ω φ) := by
    ext x
    simp only [Set.mem_sdiff, mem_criticalSetOn_iff]
    exact ⟨fun ⟨hx, hr⟩ => ⟨hx, fun h => h.2 ⟨hx, hr⟩⟩,
      fun ⟨hx, h⟩ => by_contra fun hnot => h ⟨hx, hnot⟩⟩
  rw [hsub]
  exact hΩ.measurableSet.diff (isOpen_sdiff_criticalSetOn hΩ hφ).measurableSet

private lemma exists_compact_covering_of_isOpen {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U) :
    ∃ K : ℕ → Set (Euc d), (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧ (⋃ n, K n) = U := by
  let K : ℕ → Set (Euc d) := fun n =>
    Metric.closedBall (0 : Euc d) n ∩ (⋃ y ∈ Uᶜ, Metric.ball y (((n + 1 : ℕ) : ℝ)⁻¹))ᶜ
  refine ⟨K, fun n => ?_, fun n x hx => ?_, Subset.antisymm (iUnion_subset fun n x hx => ?_) ?_⟩
  · exact (isCompact_closedBall (0 : Euc d) n).inter_right
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball).isClosed_compl
  · by_contra hxU
    exact hx.2 (mem_biUnion hxU (Metric.mem_ball_self (by positivity)))
  · by_contra hxU
    exact hx.2 (mem_biUnion hxU (Metric.mem_ball_self (by positivity)))
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    let N := max m k
    refine mem_iUnion.mpr ⟨N, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hm.trans (Nat.cast_le.mpr (le_max_left m k))
    · intro hmem
      obtain ⟨y, hyUc, hyball⟩ := mem_iUnion₂.mp hmem
      have hlt : dist y x < δ := by
        refine lt_trans (Metric.mem_ball'.mp hyball) ?_
        calc (((N + 1 : ℕ) : ℝ)⁻¹) = 1 / ((N : ℝ) + 1) := by push_cast; ring
          _ ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right m k)
          _ < δ := hk
      exact hyUc (hball (Metric.mem_ball.mpr hlt))

private lemma exists_bilipschitz_open_local_cover {d : ℕ} {Ω K : Set (Euc d)}
    (hΩ : IsOpen Ω) {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hdisj : Disjoint K (criticalSetOn Ω φ)) :
    ∃ (N : ℕ) (V : Fin N → Set (Euc d)) (W : Fin N → Set (Euc d))
      (K₁ K₂ : Fin N → ℝ≥0) (gInv : Fin N → Euc d → Euc d),
      (∀ m, IsOpen (V m)) ∧ (∀ m, V m ⊆ Ω) ∧ (K ⊆ ⋃ m, V m) ∧
      (∀ m, IsOpen (W m)) ∧
      (∀ m, BiLipschitzOnWith (K₁ m) (K₂ m) (canonicalEncoding φ) (V m)) ∧
      (∀ m, InjOn (canonicalEncoding φ) (V m)) ∧
      (∀ m, canonicalEncoding φ '' V m = W m) ∧
      (∀ m, ContinuousOn (gInv m) (W m)) ∧
      (∀ m, MapsTo (gInv m) (W m) (V m)) ∧
      (∀ m, LipschitzOnWith (K₁ m) (gInv m) (W m)) ∧
      (∀ m, ∀ x ∈ V m, gInv m (canonicalEncoding φ x) = x) ∧
      (∀ m, ∀ y ∈ W m, canonicalEncoding φ (gInv m y) = y) := by
  classical
  have hloc : ∀ p : K, ∃ (Vp Wp : Set (Euc d)) (k₁ k₂ : ℝ≥0) (gi : Euc d → Euc d),
      IsOpen Vp ∧ p.1 ∈ Vp ∧ Vp ⊆ Ω ∧ IsOpen Wp ∧
      BiLipschitzOnWith k₁ k₂ (canonicalEncoding φ) Vp ∧
      InjOn (canonicalEncoding φ) Vp ∧ canonicalEncoding φ '' Vp = Wp ∧
      ContinuousOn gi Wp ∧ MapsTo gi Wp Vp ∧ LipschitzOnWith k₁ gi Wp ∧
      (∀ x ∈ Vp, gi (canonicalEncoding φ x) = x) ∧
      (∀ y ∈ Wp, canonicalEncoding φ (gi y) = y) := fun p => by
    have hnot : p.1 ∉ criticalSetOn Ω φ := hdisj.notMem_of_mem_left p.2
    have hker := ker_eq_bot_of_notMem_criticalSetOn (hKΩ p.2) hnot
    obtain ⟨U, hU, hpU, hUΩ, -, -, hImgOpen, hInj, k₁, k₂, hBi, gi, hgi_cd, hgi_maps, hgi_l,
        hgi_r⟩ :=
      exists_open_bilipschitzOnWith_of_fderiv_inj rfl hΩ (canonicalEncoding_contDiffOn hφ)
        (hKΩ p.2) hker zero_lt_one
    have hgi_lip : LipschitzOnWith k₁ gi (canonicalEncoding φ '' U) := by
      intro y₁ hy₁ y₂ hy₂
      have hx₁ : gi y₁ ∈ U := hgi_maps hy₁
      have hx₂ : gi y₂ ∈ U := hgi_maps hy₂
      have h1 := hBi.1 hx₁ hx₂
      rwa [hgi_r y₁ hy₁, hgi_r y₂ hy₂] at h1
    exact ⟨U, canonicalEncoding φ '' U, k₁, k₂, gi, hU, hpU, hUΩ, hImgOpen, hBi, hInj, rfl,
      hgi_cd.continuousOn, hgi_maps, hgi_lip, hgi_l, hgi_r⟩
  choose Vp Wp k₁p k₂p gip hVp_op hpVp hVpΩ hWp_op hBip hInjp hEqp hgip_cont hgip_maps
    hgip_lip hgip_l hgip_r using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K => Vp p) hVp_op
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpVp ⟨x, hx⟩⟩
  let e := t.equivFin
  refine ⟨t.card, fun m => Vp (e.symm m), fun m => Wp (e.symm m),
    fun m => k₁p (e.symm m), fun m => k₂p (e.symm m), fun m => gip (e.symm m),
    fun m => hVp_op _, fun m => hVpΩ _, fun x hx => ?_, fun m => hWp_op _, fun m => hBip _,
    fun m => hInjp _, fun m => hEqp _, fun m => hgip_cont _, fun m => hgip_maps _,
    fun m => hgip_lip _, fun m => hgip_l _, fun m => hgip_r _⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨e ⟨p, hp⟩, by simpa using hxp⟩

private lemma measurableSet_preimage_open_continuousOn {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {W : Set F} (hW : IsOpen W) {g : F → E} (hg : ContinuousOn g W) {s : Set E}
    (hs : MeasurableSet s) : MeasurableSet (W ∩ g ⁻¹' s) := by
  have hsub : Measurable (fun y : W => g y) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable
  have hmeas_sub : MeasurableSet ((fun y : W => g y) ⁻¹' s) := hs.preimage hsub
  have heq : W ∩ g ⁻¹' s = Subtype.val '' ((fun y : W => g y) ⁻¹' s) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨hyW, hy⟩ => ⟨hyW, hy⟩, fun ⟨hyW, hy⟩ => ⟨hyW, hy⟩⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hW.measurableSet).measurableSet_image.mpr hmeas_sub

private lemma hausdorffMeasure_zero_image_injOn {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSingletonClass X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSingletonClass Y] {f : X → Y} {s : Set X} (hf : InjOn f s) :
    μH[0] (f '' s) = μH[0] s := by
  classical
  rw [TauCeti.hausdorffMeasure_zero_eq_count, TauCeti.hausdorffMeasure_zero_eq_count]
  by_cases hs : s.Finite
  · rw [Measure.count_apply_finite _ (hs.image f), Measure.count_apply_finite _ hs]
    have hcard : (hs.image f).toFinset = hs.toFinset.image f := by
      ext y
      simp
    rw [hcard, Finset.card_image_of_injOn (fun x₁ hx₁ x₂ hx₂ =>
      hf (hs.mem_toFinset.mp hx₁) (hs.mem_toFinset.mp hx₂))]
  · have hinf : (f '' s).Infinite := fun h => hs (h.of_finite_image hf)
    rw [Measure.count_apply_infinite hs, Measure.count_apply_infinite hinf]

private lemma curvedFederer_patch_ineq {d : ℕ} {φ : Fin d → Euc d → ℝ}
    {V W : Set (Euc d)} {K₁ K₂ : ℝ≥0} {gInv : Euc d → Euc d}
    (hW : IsOpen W) (hBi : BiLipschitzOnWith K₁ K₂ (canonicalEncoding φ) V)
    (hInj : InjOn (canonicalEncoding φ) V) (hImg : canonicalEncoding φ '' V = W)
    (hgInv_cont : ContinuousOn gInv W) (hgInv_lip : LipschitzOnWith K₁ gInv W)
    (hgInv_l : ∀ x ∈ V, gInv (canonicalEncoding φ x) = x)
    (hgInv_r : ∀ y ∈ W, canonicalEncoding φ (gInv y) = y)
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hEV : E ⊆ V) :
    μH[1] E ≤ (K₁ : ℝ≥0∞) *
        ∑ j : Fin d, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ E) ∂μH[1] ∧
      ∀ j : Fin d, AEMeasurable (fun t : ℝ => μH[0] (φ j ⁻¹' {t} ∩ E)) μH[1] := by
  let H := canonicalEncoding φ
  let A : Set (Euc d) := H '' E
  have hAW : A ⊆ W := hImg ▸ image_mono hEV
  have hAeq : A = W ∩ gInv ⁻¹' E := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hxE, rfl⟩
      exact ⟨hImg ▸ ⟨x, hEV hxE, rfl⟩, by simpa [H, hgInv_l x (hEV hxE)] using hxE⟩
    · rintro y ⟨hyW, hyE⟩
      exact ⟨gInv y, hyE, hgInv_r y hyW⟩
  have hAm : MeasurableSet A := hAeq ▸ measurableSet_preimage_open_continuousOn hW hgInv_cont hEm
  have hAr : TauCeti.CountablyRectifiable 1 A := hEr.image (hBi.2.mono hEV)
  have hgInvA : gInv '' A = E := by
    ext x
    constructor
    · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      rwa [hgInv_l x' (hEV hx')]
    · intro hxE
      exact ⟨H x, ⟨x, hxE, rfl⟩, hgInv_l x (hEV hxE)⟩
  have hmeas_E : μH[1] E ≤ (K₁ : ℝ≥0∞) * μH[1] A := by
    calc μH[1] E = μH[1] (gInv '' A) := by rw [hgInvA]
      _ ≤ ((K₁ : ℝ≥0∞) ^ (1 : ℝ)) * μH[1] A :=
        (hgInv_lip.mono hAW).hausdorffMeasure_image_le zero_le_one
      _ = (K₁ : ℝ≥0∞) * μH[1] A := by rw [ENNReal.rpow_one]
  have hfed := (federerProjection (EuclideanSpace.basisFun (Fin d) ℝ) hAm hAr).2
  have hpt (j : Fin d) (t : ℝ) :
      μH[0] (orthoCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j ⁻¹' {t} ∩ A) =
        μH[0] (φ j ⁻¹' {t} ∩ E) := by
    have himg : H '' (φ j ⁻¹' {t} ∩ E) =
        orthoCoordProj (EuclideanSpace.basisFun (Fin d) ℝ) j ⁻¹' {t} ∩ A := by
      ext y
      simp only [H, A, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff,
        orthoCoordProj_basisFun]
      constructor
      · rintro ⟨x, ⟨hxt, hxE⟩, rfl⟩
        exact ⟨by simpa [canonicalEncoding_apply] using hxt, x, hxE, rfl⟩
      · rintro ⟨hyt, x, hxE, rfl⟩
        exact ⟨x, ⟨by simpa [canonicalEncoding_apply] using hyt, hxE⟩, rfl⟩
    rw [← himg]
    exact hausdorffMeasure_zero_image_injOn (hInj.mono (inter_subset_right.trans hEV))
  refine ⟨?_, fun j => ?_⟩
  · calc μH[1] E ≤ (K₁ : ℝ≥0∞) * μH[1] A := hmeas_E
      _ ≤ (K₁ : ℝ≥0∞) * ∑ j : Fin d,
            projMultiplicity (EuclideanSpace.basisFun (Fin d) ℝ) A j := mul_right_mono hfed
      _ = (K₁ : ℝ≥0∞) * ∑ j : Fin d, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ E) ∂μH[1] := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [projMultiplicity_eq_lintegral]
        exact lintegral_congr (hpt j)
  · simpa only [← hpt j] using aemeasurable_fiber_orthoCoordProj_basisFun hAm hAr j

/-- **A Variant of Federer's Theorem for Curve Projections (`thm:curvedfed-genexample`)**:
open-domain version on `Ω ⊆ Euc d`. If `K ⊆ Ω` is compact and disjoint from `criticalSetOn Ω φ`,
and `E ⊆ K` is Borel `1`-rectifiable, then there exists `C > 0` such that
`μH[1] E ≤ C * ∑ j, ∫⁻ t, μH[0] (φ j ⁻¹' {t} ∩ E) ∂μH[1]`. -/
theorem curvedFedererProjectionOn {d : ℕ} {Ω K : Set (Euc d)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) Ω) (hdisj : Disjoint K (criticalSetOn Ω φ))
    {E : Set (Euc d)} (hEK : E ⊆ K) (hEm : MeasurableSet E)
    (hEr : TauCeti.CountablyRectifiable 1 E) :
    ∃ C : ℝ≥0, 0 < C ∧
      μH[1] E ≤ (C : ℝ≥0∞) * ∑ j : Fin d, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ E) ∂μH[1] := by
  classical
  obtain ⟨N, V, W, K₁, K₂, gInv, hVop, hVΩ, hKcov, hWop, hBi, hInj, hImg, hgCont, hgMaps,
    hgLip, hgl, hgr⟩ := exists_bilipschitz_open_local_cover hΩ hφ hK hKΩ hdisj
  let C : ℝ≥0 := max 1 (Finset.univ.sup fun m : Fin N => K₁ m)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  let P : Fin N → Set (Euc d) := disjointed fun m => E ∩ V m
  have hPdisj : Pairwise fun m n => Disjoint (P m) (P n) := disjoint_disjointed _
  have hPm (m : Fin N) : MeasurableSet (P m) :=
    disjointedRec (fun _ k ht => ht.diff (hEm.inter (hVop k).measurableSet))
      (hEm.inter (hVop m).measurableSet)
  have hPV (m : Fin N) : P m ⊆ V m := (disjointed_subset _ m).trans inter_subset_right
  have hPE (m : Fin N) : P m ⊆ E := (disjointed_subset _ m).trans inter_subset_left
  have hPr (m : Fin N) : TauCeti.CountablyRectifiable 1 (P m) := hEr.mono (hPE m)
  have hEeq : E = ⋃ m : Fin N, P m := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun m => inter_subset_left)
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hKcov (hEK hx))
    exact mem_iUnion.mpr ⟨m, hx, hm⟩
  have hpatch (m : Fin N) :=
    curvedFederer_patch_ineq (hWop m) (hBi m) (hInj m) (hImg m) (hgCont m) (hgLip m) (hgl m)
      (hgr m) (hPm m) (hPr m) (hPV m)
  have hsum_meas : μH[1] E = ∑ m : Fin N, μH[1] (P m) := by
    rw [hEeq, measure_iUnion hPdisj hPm, tsum_fintype]
  have hfib_sum (j : Fin d) (t : ℝ) :
      μH[0] (φ j ⁻¹' {t} ∩ E) = ∑ m : Fin N, μH[0] (φ j ⁻¹' {t} ∩ P m) := by
    have hU : φ j ⁻¹' {t} ∩ E = ⋃ m : Fin N, (φ j ⁻¹' {t} ∩ P m) := by
      rw [hEeq, inter_iUnion]
    have hdisj_t : Pairwise fun m n => Disjoint (φ j ⁻¹' {t} ∩ P m) (φ j ⁻¹' {t} ∩ P n) :=
      fun m n hmn => (hPdisj hmn).mono inter_subset_right inter_subset_right
    have hm_t (m : Fin N) : MeasurableSet (φ j ⁻¹' {t} ∩ P m) := by
      have heq : φ j ⁻¹' {t} ∩ P m = (Ω ∩ φ j ⁻¹' {t}) ∩ P m := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun ⟨ht, hx⟩ => ⟨⟨hVΩ m (hPV m hx), ht⟩, hx⟩, fun ⟨⟨_, ht⟩, hx⟩ => ⟨ht, hx⟩⟩
      rw [heq]
      exact (measurableSet_preimage_open_continuousOn hΩ (hφ j).continuousOn
        (measurableSet_singleton t)).inter (hPm m)
    rw [hU, measure_iUnion hdisj_t hm_t, tsum_fintype]
  have hKm_le (m : Fin N) : (K₁ m : ℝ≥0∞) ≤ (C : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr ((Finset.le_sup (f := K₁) (Finset.mem_univ m)).trans (le_max_right _ _))
  calc μH[1] E = ∑ m : Fin N, μH[1] (P m) := hsum_meas
    _ ≤ ∑ m : Fin N, (K₁ m : ℝ≥0∞) *
          ∑ j : Fin d, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ P m) ∂μH[1] :=
      Finset.sum_le_sum fun m _ => (hpatch m).1
    _ ≤ ∑ m : Fin N, (C : ℝ≥0∞) *
          ∑ j : Fin d, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ P m) ∂μH[1] :=
      Finset.sum_le_sum fun m _ => mul_left_mono (hKm_le m)
    _ = (C : ℝ≥0∞) * ∑ m : Fin N,
          ∑ j : Fin d, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ P m) ∂μH[1] := by
      rw [Finset.mul_sum]
    _ = (C : ℝ≥0∞) * ∑ j : Fin d,
          ∑ m : Fin N, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ P m) ∂μH[1] := by
      congr 1
      exact Finset.sum_comm
    _ = (C : ℝ≥0∞) * ∑ j : Fin d, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ E) ∂μH[1] := by
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← lintegral_finsetSum' Finset.univ fun m _ => (hpatch m).2 j]
      exact lintegral_congr fun t => (hfib_sum j t).symm

/-- **A Variant of Federer's Theorem for Curve Projections (`thm:curvedfed-genexample`)**:
global version on `Euc d`. -/
theorem curvedFedererProjection {d : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiff ℝ 1 (φ j))
    (hdisj : Disjoint K (criticalSet φ)) {E : Set (Euc d)} (hEK : E ⊆ K)
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) :
    ∃ C : ℝ≥0, 0 < C ∧
      μH[1] E ≤ (C : ℝ≥0∞) * ∑ j : Fin d, ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ E) ∂μH[1] :=
  curvedFedererProjectionOn isOpen_univ hK (subset_univ K) (fun j => (hφ j).contDiffOn)
    hdisj hEK hEm hEr

/-- **$d$-Curve Projections (`cor:dcurves-genexample`)**, open-domain form: if `E ⊆ Ω` is Borel
`1`-rectifiable and `0 < μH[1] (E \ criticalSetOn Ω φ)`, then some `φ j '' E` has positive `μH[1]`
measure. -/
theorem dCurvesProjectionOn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) Ω)
    {E : Set (Euc d)} (hEΩ : E ⊆ Ω) (hEm : MeasurableSet E)
    (hEr : TauCeti.CountablyRectifiable 1 E) (hpos : 0 < μH[1] (E \ criticalSetOn Ω φ)) :
    ∃ j : Fin d, 0 < μH[1] (φ j '' E) := by
  let U := Ω \ criticalSetOn Ω φ
  have hU_open : IsOpen U := isOpen_sdiff_criticalSetOn hΩ hφ
  obtain ⟨K, hKcomp, hKU, hKcov⟩ := exists_compact_covering_of_isOpen hU_open
  have hUeq : E \ criticalSetOn Ω φ = ⋃ n, (E ∩ K n) := by
    rw [← inter_iUnion, hKcov]
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff]
    exact ⟨fun ⟨hxE, hxc⟩ => ⟨hxE, hEΩ hxE, hxc⟩, fun ⟨hxE, _, hxc⟩ => ⟨hxE, hxc⟩⟩
  have hex : ∃ n : ℕ, 0 < μH[1] (E ∩ K n) := by
    by_contra h0
    push Not at h0
    have hzero : μH[1] (E \ criticalSetOn Ω φ) = 0 := by
      rw [hUeq]
      exact measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h0 n)
    exact hpos.ne' hzero
  obtain ⟨n, hn⟩ := hex
  have hdisj : Disjoint (K n) (criticalSetOn Ω φ) :=
    disjoint_left.mpr fun _ hxK => (hKU n hxK).2
  obtain ⟨C, -, hle⟩ := curvedFedererProjectionOn hΩ (hKcomp n)
    ((hKU n).trans sdiff_subset) hφ hdisj inter_subset_right
    (hEm.inter (hKcomp n).isClosed.measurableSet) (hEr.mono inter_subset_left)
  by_contra hall
  push Not at hall
  have hint_zero (j : Fin d) : ∫⁻ t : ℝ, μH[0] (φ j ⁻¹' {t} ∩ (E ∩ K n)) ∂μH[1] = 0 := by
    have hsupp : Function.support (fun t : ℝ => μH[0] (φ j ⁻¹' {t} ∩ (E ∩ K n))) ⊆ φ j '' E := by
      intro t ht
      by_contra htE
      apply ht
      have hem : φ j ⁻¹' {t} ∩ (E ∩ K n) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro hxt hxE _
        exact htE ⟨x, hxE, hxt⟩
      dsimp only
      rw [hem, measure_empty]
    rw [← setLIntegral_eq_of_support_subset hsupp]
    exact setLIntegral_measure_zero _ _ (nonpos_iff_eq_zero.mp (hall j))
  simp only [hint_zero, Finset.sum_const_zero, mul_zero, nonpos_iff_eq_zero] at hle
  exact hn.ne' hle

/-- **$d$-Curve Projections (`cor:dcurves-genexample`)**, global form. -/
theorem dCurvesProjection {d : ℕ} {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiff ℝ 1 (φ j))
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hpos : 0 < μH[1] (E \ criticalSet φ)) :
    ∃ j : Fin d, 0 < μH[1] (φ j '' E) :=
  dCurvesProjectionOn isOpen_univ (fun j => (hφ j).contDiffOn) (subset_univ E) hEm hEr hpos

end CurvedFederer

/-! ### Finite witnesses through the critical set for admissible families -/

section RefinedDCurves

/-- **Finite Witnesses Through the Critical Set (`thm:dcurvesrefined-genexample`)**, open-domain
form: if `φ` is `C^1` and admissible on open `Ω ⊆ Euc d`, then every Borel `1`-rectifiable set
`E ⊆ Ω` with `0 < μH[1] E` has a good witness `φ j` (`0 < μH[1] (φ j '' E)`). -/
theorem goodWitness_of_isAdmissibleOn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) Ω) (hadm : IsAdmissibleOn Ω φ)
    {E : Set (Euc d)} (hEΩ : E ⊆ Ω) (hEm : MeasurableSet E)
    (hEr : TauCeti.CountablyRectifiable 1 E) (hpos : 0 < μH[1] E) :
    ∃ j : Fin d, 0 < μH[1] (φ j '' E) := by
  classical
  by_cases hreg : 0 < μH[1] (E \ criticalSetOn Ω φ)
  · exact dCurvesProjectionOn hΩ hφ hEΩ hEm hEr hreg
  have hreg0 : μH[1] (E \ criticalSetOn Ω φ) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hreg)
  let E₀ : Set (Euc d) := E ∩ criticalSetOn Ω φ
  have hE₀_pos : 0 < μH[1] E₀ := by
    by_contra h0
    have h0' : μH[1] E₀ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hsub : E ⊆ (E \ criticalSetOn Ω φ) ∪ E₀ := fun x hx =>
      if hxc : x ∈ criticalSetOn Ω φ then Or.inr ⟨hx, hxc⟩ else Or.inl ⟨hx, hxc⟩
    exact hpos.not_ge ((measure_mono hsub).trans (by rw [measure_union_null hreg0 h0']))
  obtain ⟨M, ⟨hMΩ, hMsub, hcritM⟩, htan⟩ := hadm
  have hloc_open : ∀ ι : Fin (d - 1) → Fin d, ∃ V : Set (Euc d), IsOpen V ∧
      {p ∈ M ∩ Ω | Function.Bijective
        ((fderiv ℝ (subEncoding φ ι) p).toLinearMap.domRestrict (tangentSubspace M p))} =
      M ∩ Ω ∩ V := fun ι => isOpen_restrictedRank_full hMsub hΩ hφ ι
  choose V hVop hVeq using hloc_open
  have hE₀_cov : E₀ ⊆ ⋃ ι : Fin (d - 1) → Fin d, (E₀ ∩ V ι) := by
    intro p hp
    have hpM : p ∈ M := hcritM hp.2
    have hpΩ : p ∈ Ω := hMΩ hpM
    have hrk := htan p hpM
    obtain ⟨ι, -, hbij⟩ := ((restrictedRankEquivalences hMsub hpM hΩ hpΩ hφ).out 1 3).mp hrk
    have hp_mem : p ∈ M ∩ Ω ∩ V ι := by
      rw [← hVeq ι]
      exact ⟨⟨hpM, hpΩ⟩, hbij⟩
    exact mem_iUnion.mpr ⟨ι, hp, hp_mem.2⟩
  have hι_pos : ∃ ι : Fin (d - 1) → Fin d, 0 < μH[1] (E₀ ∩ V ι) := by
    by_contra h0
    push Not at h0
    have hzero : μH[1] E₀ = 0 :=
      measure_mono_null hE₀_cov (measure_iUnion_null fun ι => nonpos_iff_eq_zero.mp (h0 ι))
    exact hE₀_pos.ne' hzero
  obtain ⟨ι, hιpos⟩ := hι_pos
  have hbij_on : ∀ p ∈ M ∩ V ι, Function.Bijective
      ((fderiv ℝ (subEncoding φ ι) p).toLinearMap.domRestrict (tangentSubspace M p)) := by
    intro p ⟨hpM, hpV⟩
    have hp_mem : p ∈ M ∩ Ω ∩ V ι := ⟨⟨hpM, hMΩ hpM⟩, hpV⟩
    rw [← hVeq ι] at hp_mem
    exact hp_mem.2
  have hN : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc (d - 1)) 1 (d - 1)
      (Set.univ : Set (Euc (d - 1))) := by
    simpa only [finrank_euclideanSpace_fin] using
      Manifold.isEmbeddedSubmanifold_univ 𝓘(ℝ, Euc (d - 1)) 1
  have hsubloc : ∀ p : ↥(M ∩ V ι), ∃ (Up : Set (Euc d)) (Vp : Set (Euc (d - 1)))
      (k₁ k₂ : ℝ≥0) (gi : Euc (d - 1) → Euc d),
      IsOpen Up ∧ p.1 ∈ Up ∧ IsOpen Vp ∧ subEncoding φ ι '' (M ∩ Up) = Vp ∧
      BiLipschitzOnWith k₁ k₂ (subEncoding φ ι) (M ∩ Up) ∧
      ContDiffOn ℝ 1 gi Vp ∧
      (∀ x ∈ M ∩ Up, gi (subEncoding φ ι x) = x) ∧
      (∀ y ∈ Vp, subEncoding φ ι (gi y) = y) := fun p => by
    obtain ⟨U, W, hU, hpU, -, -, hW, -, -, hImg, -, ⟨k₁, k₂, hBi⟩, gi, hgi_cd, hgil, hgir⟩ :=
      embeddedSubmanifoldDiffeo_bilipschitz hMsub hN p.2.1 hΩ (hMΩ p.2.1)
        (subEncoding_contDiffOn ι hφ) (fun _ _ => mem_univ _)
        (LinearMap.ker_eq_bot.mpr (hbij_on p.1 p.2).injective) zero_lt_one
    rw [univ_inter] at hImg
    exact ⟨U, W, k₁, k₂, gi, hU, hpU, hW, hImg, hBi, hgi_cd, hgil,
      fun y hy => hgir y ⟨mem_univ _, hy⟩⟩
  choose U W k₁ k₂ gi hUop hpU hWop hImg hBi hgi_cd hgil hgir using hsubloc
  obtain ⟨T, hTcount, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable U hUop
  have hEV_cov : E₀ ∩ V ι ⊆ ⋃ p ∈ T, (E₀ ∩ V ι ∩ U p) := by
    intro x ⟨hxE₀, hxV⟩
    have hxU : x ∈ ⋃ p : ↥(M ∩ V ι), U p :=
      mem_iUnion.mpr ⟨⟨x, hcritM hxE₀.2, hxV⟩, hpU ⟨x, hcritM hxE₀.2, hxV⟩⟩
    rw [← hTcov] at hxU
    obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.mp hxU
    exact mem_iUnion₂.mpr ⟨p, hpT, ⟨hxE₀, hxV⟩, hxp⟩
  have hp₀ : ∃ p ∈ T, 0 < μH[1] (E₀ ∩ V ι ∩ U p) := by
    by_contra h0
    push Not at h0
    have hzero : μH[1] (E₀ ∩ V ι) = 0 :=
      measure_mono_null hEV_cov
        ((measure_biUnion_null_iff hTcount).mpr fun p hp => nonpos_iff_eq_zero.mp (h0 p hp))
    exact hιpos.ne' hzero
  obtain ⟨p₀, -, hFpos⟩ := hp₀
  let F : Set (Euc d) := E₀ ∩ V ι ∩ U p₀
  have hFMU : F ⊆ M ∩ U p₀ := fun x ⟨⟨⟨_, hx_c⟩, _⟩, hxU⟩ => ⟨hcritM hx_c, hxU⟩
  have hFm : MeasurableSet F :=
    ((hEm.inter (measurableSet_criticalSetOn hΩ hφ)).inter (hVop ι).measurableSet).inter
      (hUop p₀).measurableSet
  have hFr : TauCeti.CountablyRectifiable 1 F :=
    hEr.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
  let A : Set (Euc (d - 1)) := subEncoding φ ι '' F
  have hAW : A ⊆ W p₀ := hImg p₀ ▸ image_mono hFMU
  have hAeq : A = W p₀ ∩ gi p₀ ⁻¹' F := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hxF, rfl⟩
      exact ⟨hImg p₀ ▸ ⟨x, hFMU hxF, rfl⟩, by simpa [hgil p₀ x (hFMU hxF)] using hxF⟩
    · rintro y ⟨hyW, hyF⟩
      exact ⟨gi p₀ y, hyF, hgir p₀ y hyW⟩
  have hAm : MeasurableSet A :=
    hAeq ▸ measurableSet_preimage_open_continuousOn (hWop p₀) (hgi_cd p₀).continuousOn hFm
  have hAr : TauCeti.CountablyRectifiable 1 A := hFr.image ((hBi p₀).2.mono hFMU)
  have hgiA : gi p₀ '' A = F := by
    ext x
    constructor
    · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      rwa [hgil p₀ x' (hFMU hx')]
    · intro hxF
      exact ⟨subEncoding φ ι x, ⟨x, hxF, rfl⟩, hgil p₀ x (hFMU hxF)⟩
  have hgi_lip : LipschitzOnWith (k₁ p₀) (gi p₀) A := by
    intro y₁ hy₁ y₂ hy₂
    have hx₁ : gi p₀ y₁ ∈ M ∩ U p₀ := hFMU (hgiA ▸ ⟨y₁, hy₁, rfl⟩)
    have hx₂ : gi p₀ y₂ ∈ M ∩ U p₀ := hFMU (hgiA ▸ ⟨y₂, hy₂, rfl⟩)
    have h1 := (hBi p₀).1 hx₁ hx₂
    rwa [hgir p₀ y₁ (hAW hy₁), hgir p₀ y₂ (hAW hy₂)] at h1
  have hApos : 0 < μH[1] A := by
    by_contra hA0
    have hA0' : μH[1] A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hA0)
    have hle : μH[1] F ≤ ((k₁ p₀ : ℝ≥0∞) ^ (1 : ℝ)) * μH[1] A := by
      rw [← hgiA]
      exact hgi_lip.hausdorffMeasure_image_le zero_le_one
    rw [hA0', mul_zero] at hle
    exact hFpos.not_ge hle
  obtain ⟨ℓ, hℓpos⟩ :=
    exists_pos_measure_proj_of_rectifiable (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) hAm hAr hApos
  refine ⟨ι ℓ, hℓpos.trans_le (measure_mono ?_)⟩
  rintro _ ⟨_, ⟨x, hxF, rfl⟩, rfl⟩
  refine ⟨x, hxF.1.1.1, ?_⟩
  simp [subEncoding_apply]

/-- **Finite Witnesses Through the Critical Set (`thm:dcurvesrefined-genexample`)**, global form.
-/
theorem goodWitness_of_isAdmissible {d : ℕ} {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiff ℝ 1 (φ j)) (hadm : IsAdmissible φ) {E : Set (Euc d)}
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) (hpos : 0 < μH[1] E) :
    ∃ j : Fin d, 0 < μH[1] (φ j '' E) :=
  goodWitness_of_isAdmissibleOn isOpen_univ (fun j => (hφ j).contDiffOn) hadm
    (subset_univ E) hEm hEr hpos

/-- Any admissible `C^1` family in `Euc d` has the good witness property for rectifiable `1`-sets
(`thm:dcurvesrefined-genexample`). -/
theorem hasGoodWitnessProperty_of_isAdmissible {d : ℕ} {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiff ℝ 1 (φ j)) (hadm : IsAdmissible φ) :
    HasGoodWitnessProperty φ := fun _ hE =>
  goodWitness_of_isAdmissible hφ hadm hE.1 hE.2.1 hE.2.2.1

end RefinedDCurves

/-! ### Exceptional sets and good-witness parameter neighbourhoods -/

section ParameterizedExceptionalAndLocal

/-- **Exceptional Sets for Parameterized Families (`prop:parameterizedexceptionalset-genexample`,
Part 1)** on open domain `Ω`: no tuple of bad parameters for `E` can lie in `admissibleTuplesOn Ω`.
-/
theorem badParameters_disjoint_admissibleTuplesOn {P : Type*} {d : ℕ}
    {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (φ : P → Euc d → ℝ) (A : Set P)
    (hφ : ∀ α ∈ A, ContDiffOn ℝ 1 (φ α) Ω) {E : Set (Euc d)} (hEΩ : E ⊆ Ω)
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) (hpos : 0 < μH[1] E) :
    Disjoint {α : Fin d → P | ∀ j, α j ∈ badParameters φ A E} (admissibleTuplesOn Ω φ A) := by
  rw [Set.disjoint_left]
  intro α hbad hadm
  rw [mem_admissibleTuplesOn_iff] at hadm
  obtain ⟨j, hj⟩ := goodWitness_of_isAdmissibleOn hΩ (fun i => hφ (α i) (hadm.1 i))
    hadm.2 hEΩ hEm hEr hpos
  exact hj.ne' (hbad j).2

/-- **Exceptional Sets for Parameterized Families (`prop:parameterizedexceptionalset-genexample`,
Part 1)**, global form: `\mathcal{B}_E^d ∩ \mathfrak{G} = ∅`. -/
theorem badParameters_disjoint_admissibleTuples {P : Type*} {d : ℕ}
    (φ : P → Euc d → ℝ) (A : Set P) (hφ : ∀ α ∈ A, ContDiff ℝ 1 (φ α))
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hpos : 0 < μH[1] E) :
    Disjoint {α : Fin d → P | ∀ j, α j ∈ badParameters φ A E} (admissibleTuples φ A) :=
  badParameters_disjoint_admissibleTuplesOn isOpen_univ φ A
    (fun α hα => (hφ α hα).contDiffOn) (subset_univ E) hEm hEr hpos

/-- **Exceptional Sets for Parameterized Families (`prop:parameterizedexceptionalset-genexample`,
Part 2)**: if `2 ≤ d`, `A ⊆ Euc m`, and every affinely independent `d`-tuple in `A` is
admissible, then `badParameters φ A E` is contained in a nonempty affine subspace `V_E ⊆ Euc m`
with `Module.finrank ℝ V_E.direction + 2 ≤ d` (i.e., `dim V_E ≤ d - 2`). -/
theorem badParameters_subset_affineSubspace {d m : ℕ} (hd : 2 ≤ d)
    (φ : Euc m → Euc d → ℝ) (A : Set (Euc m)) (hφ : ∀ α ∈ A, ContDiff ℝ 1 (φ α))
    (hadm : ∀ α : Fin d → Euc m, (∀ j, α j ∈ A) → AffineIndependent ℝ α →
      IsAdmissible (fun j => φ (α j)))
    {E : Set (Euc d)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hpos : 0 < μH[1] E) :
    ∃ V : AffineSubspace ℝ (Euc m),
      (V : Set (Euc m)).Nonempty ∧
      badParameters φ A E ⊆ (V : Set (Euc m)) ∧
      Module.finrank ℝ V.direction + 2 ≤ d := by
  classical
  let B := badParameters φ A E
  rcases B.eq_empty_or_nonempty with hB_empty | hB_ne
  · refine ⟨affineSpan ℝ {(0 : Euc m)}, ⟨0, mem_affineSpan ℝ (mem_singleton 0)⟩,
      by simp [B, hB_empty], ?_⟩
    rw [direction_affineSpan, vectorSpan_singleton, finrank_bot, zero_add]
    exact hd
  refine ⟨affineSpan ℝ B, hB_ne.mono (subset_affineSpan ℝ B), subset_affineSpan ℝ B, ?_⟩
  by_contra hgt
  have hle : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ B).direction := by omega
  obtain ⟨t, htB, htspan, ht_ind⟩ := exists_affineIndependent ℝ (Euc m) B
  have hfin_t : t.Finite := by
    have : FiniteDimensional ℝ (vectorSpan ℝ (Set.range ((↑) : t → Euc m))) := inferInstance
    exact (finiteDimensional_iff_setFinite ℝ ht_ind).mp this
  let _ : Fintype t := hfin_t.fintype
  have ht_ne : Nonempty t := by
    by_contra hnt
    have hte : t = ∅ := not_nonempty_iff_eq_empty'.mp hnt
    have hbot : (affineSpan ℝ t : Set (Euc m)) = ∅ := by simp [hte]
    have hne' : (affineSpan ℝ B : Set (Euc m)).Nonempty := hB_ne.mono (subset_affineSpan ℝ B)
    rw [← htspan, hbot] at hne'
    exact Set.not_nonempty_empty hne'
  have hrank : Module.finrank ℝ (affineSpan ℝ B).direction + 1 = Fintype.card t := by
    have h1 := ht_ind.finrank_vectorSpan_add_one
    rw [Subtype.range_coe] at h1
    rwa [← htspan, direction_affineSpan]
  have hcard : d ≤ Fintype.card t := by omega
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  let ι : Fin d ↪ t := ⟨fun j => e ⟨j.1, lt_of_lt_of_le j.2 hcard⟩, fun j₁ j₂ h =>
    Fin.ext (by simpa [Fin.ext_iff] using e.injective h)⟩
  let α : Fin d → Euc m := fun j => (ι j).1
  have hα_ind : AffineIndependent ℝ α := ht_ind.comp_embedding ι
  have hαB : ∀ j, α j ∈ B := fun j => htB (ι j).2
  have hαA : ∀ j, α j ∈ A := fun j => (hαB j).1
  have hα_adm : α ∈ admissibleTuples φ A := mem_admissibleTuples_iff.mpr ⟨hαA, hadm α hαA hα_ind⟩
  have hdisj := badParameters_disjoint_admissibleTuples φ A hφ hEm hEr hpos
  exact Set.disjoint_left.mp hdisj hαB hα_adm

/-- **Local Abundance of Good Parameters (`thm:localgoodparameterneighbourhood-genexample`)**:
open-domain form. If `admissibleTuplesOn Ω φ A` is open in `Fin d → P`, then every
`α₀ ∈ admissibleTuplesOn Ω φ A` admits open neighbourhoods `U j` (`α₀ j ∈ U j`) such that for
every positive-length Borel `1`-rectifiable `E ⊆ Ω`, some `U j` avoids `badParameters φ A E`. -/
theorem localGoodParameterNeighbourhoodOn {P : Type*} [TopologicalSpace P] {d : ℕ}
    {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (φ : P → Euc d → ℝ) (A : Set P)
    (hφ : ∀ α ∈ A, ContDiffOn ℝ 1 (φ α) Ω) (hopen : IsOpen (admissibleTuplesOn Ω φ A))
    {α₀ : Fin d → P} (hα₀ : α₀ ∈ admissibleTuplesOn Ω φ A) :
    ∃ U : Fin d → Set P, (∀ j, IsOpen (U j)) ∧ (∀ j, α₀ j ∈ U j) ∧
      (∀ j, U j ⊆ A) ∧
      ∀ E : Set (Euc d), E ⊆ Ω → MeasurableSet E → TauCeti.CountablyRectifiable 1 E →
        0 < μH[1] E → ∃ j : Fin d, Disjoint (U j) (badParameters φ A E) := by
  obtain ⟨U, hUo, hUsub⟩ := isOpen_pi_iff'.mp hopen α₀ hα₀
  have hUA (j : Fin d) : U j ⊆ A := fun x hx => by
    let β : Fin d → P := Function.update α₀ j x
    have hβ : β ∈ Set.pi Set.univ U := fun k _ => by
      by_cases hk : k = j
      · subst hk; simpa [β] using hx
      · simpa [β, hk] using (hUo k).2
    have hmem := (mem_admissibleTuplesOn_iff.mp (hUsub hβ)).1 j
    simpa [β] using hmem
  refine ⟨U, fun j => (hUo j).1, fun j => (hUo j).2, hUA, fun E hEΩ hEm hEr hEpos => ?_⟩
  by_contra hmeet
  push Not at hmeet
  have hex (j : Fin d) : ∃ β, β ∈ U j ∧ β ∈ badParameters φ A E :=
    Set.not_disjoint_iff.mp (hmeet j)
  choose β hβU hβB using hex
  have hβadm : β ∈ admissibleTuplesOn Ω φ A := hUsub fun j _ => hβU j
  exact Set.disjoint_left.mp
    (badParameters_disjoint_admissibleTuplesOn hΩ φ A hφ hEΩ hEm hEr hEpos) hβB hβadm

/-- **Local Abundance of Good Parameters (`thm:localgoodparameterneighbourhood-genexample`)**:
global form matching `Ω = Set.univ`, `A = Set.univ`. -/
theorem localGoodParameterNeighbourhood {P : Type*} [TopologicalSpace P] {d : ℕ}
    (φ : P → Euc d → ℝ) (hφ : ∀ α, ContDiff ℝ 1 (φ α))
    (hopen : IsOpen (admissibleTuples φ Set.univ)) {α₀ : Fin d → P}
    (hα₀ : α₀ ∈ admissibleTuples φ Set.univ) :
    ∃ U : Fin d → Set P, (∀ j, IsOpen (U j)) ∧ (∀ j, α₀ j ∈ U j) ∧
      ∀ E : Set (Euc d), MeasurableSet E → TauCeti.CountablyRectifiable 1 E → 0 < μH[1] E →
        ∃ j : Fin d, Disjoint (U j) (badParameters φ Set.univ E) := by
  obtain ⟨U, hUo, hUm, -, hgood⟩ := localGoodParameterNeighbourhoodOn isOpen_univ φ Set.univ
    (fun α _ => (hφ α).contDiffOn) hopen hα₀
  exact ⟨U, hUo, hUm, fun E hEm hEr hEpos => hgood E (subset_univ E) hEm hEr hEpos⟩

end ParameterizedExceptionalAndLocal

end Papers.arxiv_2608_10476
