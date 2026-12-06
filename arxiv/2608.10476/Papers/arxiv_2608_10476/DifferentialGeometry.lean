module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_10476.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Separation.Basic
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differential Geometry of Generalized Curve Projections

Manifold and submanifold inverse function theorems (`prop:manifoldinversefunction-diffgeo`),
tangential-immersion equivalences (`prop:restrictedrankequivalences-diffgeo`), regular level sets
and kernel transversality (`subsec:hypersurfacetransversality-diffgeo`,
`prop:kerneltransversality-diffgeo`), and fold non-degeneracy
(`lem:foldimpliestangentialimmersion-genexample`) for `arXiv:2608.10476v1`.

## Main declarations

- `manifoldInverseFunction`, `manifoldInverseFunction_of_injective`,
  `exists_open_bilipschitzOnWith_of_contDiffOn`, `exists_open_bilipschitzOnWith_of_fderiv_inj`,
  `embeddedSubmanifoldDiffeo_bilipschitz`, `embeddedSubmanifoldInverseFunction_bilipschitz`,
  `restrictedRankEquivalences`, `isOpen_restrictedRank_full`,
  `exists_bilipschitz_subEncoding_of_bijective`, `regularLevelSet_submanifold_on`,
  `regularLevelSet_submanifold`, `kernelTransversalityCriterion_at`,
  `kernelTransversalityCriterion`, `IsFoldNondegenerateOn.tangentSubspace_criticalSetOn`,
  `IsFoldNondegenerateOn.isCriticalHypersurfaceOn`,
  `IsFoldNondegenerateOn.isTangentialImmersionOn`, `IsFoldNondegenerateOn.isAdmissibleOn`

## Source correspondence

- `main.tex:1109–1145` (`lem:foldimpliestangentialimmersion-genexample`)
- `main.tex:3772–3917` (`prop:manifoldinversefunction-diffgeo`,
  `prop:restrictedrankequivalences-diffgeo`, `subsec:hypersurfacetransversality-diffgeo`,
  `eq:regularleveltangent-diffgeo`, `prop:kerneltransversality-diffgeo`)

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2608_10476

open Set Filter
open scoped ContDiff Manifold NNReal Topology

/-! ### Manifold and Euclidean Inverse Function Theorems -/

section InverseFunction

private lemma exists_partialDiffeomorph_of_isLocalDiffeomorphAt
    {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    {f : M → N} {s : Set M} {p : M} (hs : IsOpen s) (hp : p ∈ s)
    (hloc : IsLocalDiffeomorphAt I J 1 f p) :
    ∃ Φ : PartialDiffeomorph I J M N 1,
      p ∈ Φ.source ∧ Φ.source ⊆ s ∧ Set.EqOn f Φ Φ.source := by
  refine ⟨hloc.localInverse.symm.restrOpen s hs,
    by rw [PartialDiffeomorph.restrOpen_source]; exact ⟨hloc.localInverse_mem_target, hp⟩,
    by rw [PartialDiffeomorph.restrOpen_source]; exact inter_subset_right, fun x hx => ?_⟩
  rw [PartialDiffeomorph.restrOpen_source] at hx; rw [PartialDiffeomorph.coe_restrOpen]
  exact (congrArg f (hloc.localInverse.toPartialEquiv.right_inv hx.1).symm).trans
    (hloc.localInverse_right_inv (hloc.localInverse.toPartialEquiv.map_target hx.1))

/-- **Manifold Inverse Function Theorem (`prop:manifoldinversefunction-diffgeo`)**: a `C^1` map
between boundaryless manifolds whose differential at `p ∈ s` is an equivalence restricts to a
`C^1` partial diffeomorphism on an open neighborhood of `p` in `s`. -/
theorem manifoldInverseFunction
    {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    {f : M → N} {s : Set M} {p : M} (hs : IsOpen s) (hf : ContMDiffOn I J 1 f s) (hp : p ∈ s)
    (e : TangentSpace I p ≃L[ℝ] TangentSpace J (f p))
    (he : (e : TangentSpace I p →L[ℝ] TangentSpace J (f p)) = mfderiv I J f p) :
    ∃ Φ : PartialDiffeomorph I J M N 1,
      p ∈ Φ.source ∧ Φ.source ⊆ s ∧ Set.EqOn f Φ Φ.source :=
  exists_partialDiffeomorph_of_isLocalDiffeomorphAt hs hp
    (TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hf hs hp BoundarylessManifold.isInteriorPoint
      le_rfl he)

/-- Injective-differential form of `manifoldInverseFunction` for equal finite dimension. -/
theorem manifoldInverseFunction_of_injective
    {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : M → N} {s : Set M} {p : M}
    (hs : IsOpen s) (hf : ContMDiffOn I J 1 f s) (hp : p ∈ s)
    (hinj : Function.Injective (mfderiv I J f p)) :
    ∃ Φ : PartialDiffeomorph I J M N 1,
      p ∈ Φ.source ∧ Φ.source ⊆ s ∧ Set.EqOn f Φ Φ.source :=
  exists_partialDiffeomorph_of_isLocalDiffeomorphAt hs hp
    (TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hf hs hp
      BoundarylessManifold.isInteriorPoint le_rfl hinj hdim)

private lemma hasFDerivAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {s : Set E} {x : E}
    (hg : ContDiffOn ℝ 1 g s) (hs : IsOpen s) (hx : x ∈ s) : HasFDerivAt g (fderiv ℝ g x) x :=
  ((hg.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hx)).hasFDerivAt

private theorem exists_lipschitzOnWith_ball_of_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {s : Set E} {a : E} (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (ha : a ∈ s) :
    ∃ δ > 0, ∃ K : ℝ≥0, Metric.ball a δ ⊆ s ∧ LipschitzOnWith K g (Metric.ball a δ) := by
  have hlt : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ g x‖₊ < ‖fderiv ℝ g a‖₊ + 1 :=
    (continuous_nnNorm.continuousAt.comp (((hg.continuousOn_fderiv_of_isOpen hs
      le_rfl).continuousWithinAt ha).continuousAt (hs.mem_nhds ha))).eventually
      (isOpen_Iio.mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (Filter.inter_mem (hs.mem_nhds ha) hlt)
  exact ⟨δ, hδ, ‖fderiv ℝ g a‖₊ + 1, fun _ hx => (hball _ hx).1,
    (convex_ball a δ).lipschitzOnWith_of_nnNorm_fderiv_le (fun _ hx =>
      (hg.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds (hball _ hx).1))
      fun _ hx => (hball _ hx).2.le⟩

/-- Euclidean Inverse Function Theorem with `ε`-ball localization, bi-Lipschitz bounds, and
`C^1` inverse. -/
theorem exists_open_bilipschitzOnWith_of_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {s : Set E} {a : E}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (ha : a ∈ s) (e : E ≃L[ℝ] F)
    (he : (e : E →L[ℝ] F) = fderiv ℝ g a) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set E, IsOpen U ∧ a ∈ U ∧ U ⊆ s ∧
      U ⊆ Metric.ball a ε ∧ g '' U ⊆ Metric.ball (g a) ε ∧ IsOpen (g '' U) ∧ Set.InjOn g U ∧
      ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ g U ∧
      ∃ gInv : F → E, ContDiffOn ℝ 1 gInv (g '' U) ∧ Set.MapsTo gInv (g '' U) U ∧
        (∀ x ∈ U, gInv (g x) = x) ∧ (∀ y ∈ g '' U, g (gInv y) = y) := by
  obtain ⟨Θ, hΘ, haΘ, hΘs, hΘinv⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg hs ha le_rfl he
  obtain ⟨δ₁, hδ₁, K₁, -, hLip₁⟩ := exists_lipschitzOnWith_ball_of_contDiffOn Θ.open_target hΘinv
    ((congrFun hΘ a).symm ▸ Θ.map_source haΘ)
  obtain ⟨δ₂, hδ₂, K₂, hball₂, hLip₂⟩ :=
    exists_lipschitzOnWith_ball_of_contDiffOn Θ.open_source (hΘ ▸ hg.mono hΘs) haΘ
  let U := Metric.ball a (min δ₂ ε) ∩ g ⁻¹' Metric.ball (g a) (min δ₁ ε)
  have hU_sub : U ⊆ Θ.source := fun _ hx => hball₂ (Metric.ball_subset_ball (min_le_left _ _) hx.1)
  have hU_open : IsOpen U := (hg.mono fun _ hx => hΘs (hball₂ (Metric.ball_subset_ball
    (min_le_left _ _) hx))).continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hImg_eq : g '' U = Θ.target ∩ Θ.symm ⁻¹' U := by
    refine Subset.antisymm ?_ fun y ⟨hyT, hyU⟩ =>
      ⟨Θ.symm y, hyU, (congrFun hΘ (Θ.symm y)).symm.trans (Θ.right_inv hyT)⟩
    rintro _ ⟨x, hxU, rfl⟩; have hxΘ := hU_sub hxU; rw [← congrFun hΘ x]
    exact ⟨Θ.map_source hxΘ, by simpa only [mem_preimage, Θ.left_inv hxΘ] using hxU⟩
  have hl : ∀ z ∈ U, Θ.symm (g z) = z := fun z hz =>
    (congrArg Θ.symm (congrFun hΘ z).symm).trans (Θ.left_inv (hU_sub hz))
  have hBiLip : BiLipschitzOnWith K₁ K₂ g U := ⟨fun x hx y hy => by
    simpa only [hl x hx, hl y hy] using hLip₁ (Metric.ball_subset_ball (min_le_left _ _) hx.2)
      (Metric.ball_subset_ball (min_le_left _ _) hy.2),
    (hΘ ▸ hLip₂).mono (inter_subset_left.trans (Metric.ball_subset_ball (min_le_left _ _)))⟩
  refine ⟨U, hU_open, ⟨Metric.mem_ball_self (lt_min hδ₂ hε), mem_preimage.mpr
      (Metric.mem_ball_self (lt_min hδ₁ hε))⟩, fun _ hx => hΘs (hU_sub hx),
    inter_subset_left.trans (Metric.ball_subset_ball (min_le_right _ _)),
    fun _ ⟨_, hxU, hy⟩ => hy ▸ Metric.ball_subset_ball (min_le_right _ _) hxU.2,
    hImg_eq ▸ Θ.continuousOn_symm.isOpen_inter_preimage Θ.open_target hU_open, hBiLip.injOn,
    K₁, K₂, hBiLip, Θ.symm, hΘinv.mono (hImg_eq ▸ inter_subset_left), fun _ hy => (hImg_eq ▸ hy).2,
    hl, fun y hy => (congrFun hΘ (Θ.symm y)).symm.trans (Θ.right_inv (hImg_eq ▸ hy).1)⟩

/-- Injective-derivative form of `exists_open_bilipschitzOnWith_of_contDiffOn` (equal dim). -/
theorem exists_open_bilipschitzOnWith_of_fderiv_inj
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {g : E → F} {s : Set E} {a : E}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (ha : a ∈ s)
    (hker : LinearMap.ker (fderiv ℝ g a).toLinearMap = ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set E, IsOpen U ∧ a ∈ U ∧ U ⊆ s ∧
      U ⊆ Metric.ball a ε ∧ g '' U ⊆ Metric.ball (g a) ε ∧ IsOpen (g '' U) ∧ Set.InjOn g U ∧
      ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ g U ∧
      ∃ gInv : F → E, ContDiffOn ℝ 1 gInv (g '' U) ∧ Set.MapsTo gInv (g '' U) U ∧
        (∀ x ∈ U, gInv (g x) = x) ∧ (∀ y ∈ g '' U, g (gInv y) = y) := by
  have hinj : Function.Injective (fderiv ℝ g a) := LinearMap.ker_eq_bot.mp hker
  exact exists_open_bilipschitzOnWith_of_contDiffOn hs hg ha
    (LinearMap.linearEquivOfInjective (fderiv ℝ g a).toLinearMap hinj hdim).toContinuousLinearEquiv
    (ContinuousLinearMap.ext (LinearMap.linearEquivOfInjective_apply hinj hdim)) hε

private theorem mem_tangentSubspace_iff_snd_fderiv_eq_zero {d k : ℕ} {M : Set (Euc d)}
    {e : OpenPartialHomeomorph (Euc d) ((Fin k → ℝ) × (Fin (Module.finrank ℝ (Euc d) - k) → ℝ))}
    {y : Euc d} (hysrc : y ∈ e.source) (hyM : y ∈ M)
    (hslice : TauCeti.IsSliceChart e
      (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ (Euc d) - k) → ℝ))) M)
    (he : ContMDiffOn 𝓘(ℝ, Euc d)
      𝓘(ℝ, (Fin k → ℝ) × (Fin (Module.finrank ℝ (Euc d) - k) → ℝ)) 1 e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × (Fin (Module.finrank ℝ (Euc d) - k) → ℝ))
      𝓘(ℝ, Euc d) 1 e.symm e.target) (v : Euc d) :
    v ∈ tangentSubspace M y ↔ (fderiv ℝ e y v).2 = 0 := by
  rw [tangentSubspace_def, Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv
    (I := 𝓘(ℝ, Euc d)) (M := Euc d) le_rfl hysrc hyM hslice he hesymm]
  refine ⟨fun ⟨w, hw, hv⟩ => hv ▸ (congrArg Prod.snd (TauCeti.mvfderiv_eq_fderiv_apply (⇑e) y
    w)).symm.trans (LinearMap.mem_ker.1 hw), fun hv => ⟨(NormedSpace.fromTangentSpace y).symm v,
    LinearMap.mem_ker.2 (by
      change (mvfderiv 𝓘(ℝ, Euc d) (⇑e) y ((NormedSpace.fromTangentSpace y).symm v)).2 = 0
      rwa [congrArg Prod.snd (TauCeti.mvfderiv_eq_fderiv_apply (⇑e) y _)]),
    (NormedSpace.fromTangentSpace y).apply_symm_apply v⟩⟩

private theorem range_fderiv_eq_tangentSubspace_of_parametrization {d k : ℕ} {M : Set (Euc d)}
    {Wk : Set (Euc k)} (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 k M)
    {θ : Euc k → Euc d} {u₀ : Euc k} {p : Euc d} (hWk : IsOpen Wk) (hu₀ : u₀ ∈ Wk)
    (hθ : ContDiffOn ℝ 1 θ Wk) (hmaps : Set.MapsTo θ Wk M) (hθp : θ u₀ = p)
    (hinj : Function.Injective (fderiv ℝ θ u₀)) :
    LinearMap.range (fderiv ℝ θ u₀).toLinearMap = tangentSubspace M p := by
  have hpM : p ∈ M := hθp ▸ hmaps hu₀
  obtain ⟨e, hpsrc, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 p hpM
  have hzero : ((ContinuousLinearMap.snd ℝ (Fin k → ℝ)
      (Fin (Module.finrank ℝ (Euc d) - k) → ℝ)) ∘ e ∘ θ) =ᶠ[𝓝 u₀] fun _ => 0 := by
    filter_upwards [Filter.inter_mem (hWk.mem_nhds hu₀)
      ((hθ.continuousOn.continuousAt (hWk.mem_nhds hu₀)).preimage_mem_nhds
        (e.open_source.mem_nhds (hθp ▸ hpsrc)))] with u ⟨huW, huSrc⟩
    exact ((TauCeti.isSliceChart_iff.1 hslice _ huSrc).1 (hmaps huW)).2
  have he_at : HasFDerivAt e (fderiv ℝ e p) (θ u₀) := by
    rw [hθp]
    exact hasFDerivAt_of_contDiffOn (contMDiffOn_iff_contDiffOn.mp he) e.open_source hpsrc
  have hcomp := ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp u₀
    (he_at.comp u₀ (hasFDerivAt_of_contDiffOn hθ hWk hu₀))).unique
    ((hasFDerivAt_const _ u₀).congr_of_eventuallyEq hzero)
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace_fin, finrank_tangentSubspace le_rfl hM hpM])
  rintro _ ⟨w, rfl⟩; rw [mem_tangentSubspace_iff_snd_fderiv_eq_zero hpsrc hpM hslice he hesymm]
  exact congrArg (fun L : Euc k →L[ℝ] _ => L w) hcomp

private lemma exists_slice_parametrization {d k : ℕ} {M : Set (Euc d)}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 k M) {p : Euc d} (hp : p ∈ M) :
    ∃ (S : Set (Euc d)) (Wk : Set (Euc k)) (θ : Euc k → Euc d) (π : Euc d → Euc k),
      IsOpen S ∧ p ∈ S ∧ IsOpen Wk ∧ (0 : Euc k) ∈ Wk ∧
      ContDiffOn ℝ 1 θ Wk ∧ ContDiffOn ℝ 1 π S ∧ Set.MapsTo θ Wk M ∧ Set.MapsTo θ Wk S ∧
      θ 0 = p ∧ π p = 0 ∧ (∀ u ∈ Wk, π (θ u) = u) ∧ (∀ z ∈ M ∩ S, π z ∈ Wk ∧ θ (π z) = z) ∧
      (∀ u ∈ Wk, Function.Injective (fderiv ℝ θ u) ∧
        LinearMap.range (fderiv ℝ θ u).toLinearMap = tangentSubspace M (θ u)) ∧
      (∀ w ∈ tangentSubspace M p, fderiv ℝ π p w = 0 → w = 0) := by
  obtain ⟨e, hpsrc, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hM).2 p hp
  let eE := EuclideanSpace.equiv (Fin k) ℝ
  let π : Euc d → Euc k := fun z => eE.symm (e z).1 - eE.symm (e p).1
  let emb : Euc k → (Fin k → ℝ) × (Fin (Module.finrank ℝ (Euc d) - k) → ℝ) :=
    fun u => (eE u + (e p).1, 0)
  let θ : Euc k → Euc d := fun u => e.symm (emb u); let Wk := emb ⁻¹' e.target
  have hemb_cd : ContDiff ℝ 1 emb :=
    (eE.toContinuousLinearMap.contDiff.add contDiff_const).prodMk contDiff_const
  have hWk_open : IsOpen Wk := e.open_target.preimage hemb_cd.continuous
  have hep_mem : ((e p).1, (0 : Fin (Module.finrank ℝ (Euc d) - k) → ℝ)) = e p :=
    Prod.ext rfl ((TauCeti.isSliceChart_iff.1 hslice p hpsrc).1 hp).2.symm
  have h0Wk : (0 : Euc k) ∈ Wk := by
    simpa only [Wk, mem_preimage, emb, map_zero, zero_add, hep_mem] using e.map_source hpsrc
  have hθ_cd : ContDiffOn ℝ 1 θ Wk :=
    (contMDiffOn_iff_contDiffOn.mp hesymm).comp hemb_cd.contDiffOn fun _ hu => hu
  have hπ_cd : ContDiffOn ℝ 1 π e.source :=
    ((eE.symm.toContinuousLinearMap.contDiff.comp contDiff_fst).comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.mp he)).sub contDiffOn_const
  have hθM : Set.MapsTo θ Wk M := fun u hu => (TauCeti.isSliceChart_iff.1 hslice _
    (e.map_target hu)).2 (by rw [e.right_inv hu]; exact ⟨trivial, rfl⟩)
  have hθ0 : θ 0 = p := by simpa only [θ, emb, map_zero, zero_add, hep_mem] using e.left_inv hpsrc
  have hπθ : ∀ u ∈ Wk, π (θ u) = u := fun u hu => by
    simp only [π, θ, e.right_inv hu, emb, map_add, eE.symm_apply_apply]; abel
  have hθπ : ∀ z ∈ M ∩ e.source, π z ∈ Wk ∧ θ (π z) = z := fun z ⟨hzM, hzSrc⟩ => by
    have hfrom : eE (π z) + (e p).1 = (e z).1 := by
      simp only [π, map_sub, eE.apply_symm_apply]; abel
    have hemb_eq : emb (π z) = e z :=
      Prod.ext hfrom ((TauCeti.isSliceChart_iff.1 hslice z hzSrc).1 hzM).2.symm
    exact ⟨show emb (π z) ∈ e.target from hemb_eq ▸ e.map_source hzSrc,
      show e.symm (emb (π z)) = z from hemb_eq ▸ e.left_inv hzSrc⟩
  have hid : ∀ u ∈ Wk,
      (fderiv ℝ π (θ u)).comp (fderiv ℝ θ u) = ContinuousLinearMap.id ℝ (Euc k) := fun u hu =>
    ((hasFDerivAt_of_contDiffOn hπ_cd e.open_source (e.map_target hu)).comp u
      (hasFDerivAt_of_contDiffOn hθ_cd hWk_open hu)).unique
      ((hasFDerivAt_id u).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWk_open.mem_nhds hu) hπθ : (π ∘ θ) =ᶠ[𝓝 u] id))
  have hprop : ∀ u ∈ Wk, Function.Injective (fderiv ℝ θ u) ∧
      LinearMap.range (fderiv ℝ θ u).toLinearMap = tangentSubspace M (θ u) := fun u hu => by
    have hinj : Function.Injective (fderiv ℝ θ u) := fun v₁ v₂ hv => by
      simpa only [← ContinuousLinearMap.comp_apply, hid u hu, ContinuousLinearMap.id_apply] using
        congrArg (fderiv ℝ π (θ u)) hv
    exact ⟨hinj,
      range_fderiv_eq_tangentSubspace_of_parametrization hM hWk_open hu hθ_cd hθM rfl hinj⟩
  refine ⟨e.source, Wk, θ, π, e.open_source, hpsrc, hWk_open, h0Wk, hθ_cd, hπ_cd, hθM,
    fun _ hu => e.map_target hu, hθ0, sub_self _, hπθ, hθπ, hprop, fun w hw hw0 => ?_⟩
  rw [← hθ0, ← (hprop 0 h0Wk).2] at hw; obtain ⟨v, rfl⟩ := hw
  rw [show v = 0 from (congrArg (fun L : Euc k →L[ℝ] Euc k => L v)
    (hid 0 h0Wk)).symm.trans (by simpa [hθ0] using hw0), map_zero]

private lemma fderiv_mapsTo_tangentSubspace {d ℓ k : ℕ} {M s : Set (Euc d)} {N : Set (Euc ℓ)}
    (hN : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc ℓ) 1 k N) {Wk : Set (Euc k)} {θ : Euc k → Euc d}
    {p : Euc d} (hWk : IsOpen Wk) (h0Wk : (0 : Euc k) ∈ Wk) (hθ : ContDiffOn ℝ 1 θ Wk)
    (hθM : Set.MapsTo θ Wk M) (hθ0 : θ 0 = p)
    (hrng : LinearMap.range (fderiv ℝ θ 0).toLinearMap = tangentSubspace M (θ 0))
    {f : Euc d → Euc ℓ} (hs : IsOpen s) (hps : p ∈ s) (hf : ContDiffOn ℝ 1 f s)
    (hmaps : Set.MapsTo f (M ∩ s) N) :
    ∀ w ∈ tangentSubspace M p, fderiv ℝ f p w ∈ tangentSubspace N (f p) := by
  have hfpN : f p ∈ N := hmaps ⟨hθ0 ▸ hθM h0Wk, hps⟩
  obtain ⟨eN, hpNsrc, hsliceN, heN, heNsymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hN).2 (f p) hfpN
  have hcont_θ := hθ.continuousOn.continuousAt (hWk.mem_nhds h0Wk)
  have hcont_f : ContinuousAt f (θ 0) := hθ0 ▸ hf.continuousOn.continuousAt (hs.mem_nhds hps)
  have hzero : ((ContinuousLinearMap.snd ℝ (Fin k → ℝ)
      (Fin (Module.finrank ℝ (Euc ℓ) - k) → ℝ)) ∘ eN ∘ (f ∘ θ)) =ᶠ[𝓝 (0 : Euc k)] fun _ => 0 := by
    filter_upwards [Filter.inter_mem (hWk.mem_nhds h0Wk) (Filter.inter_mem
      (hcont_θ.preimage_mem_nhds (hs.mem_nhds (hθ0 ▸ hps)))
      ((hcont_f.comp hcont_θ).preimage_mem_nhds
        (eN.open_source.mem_nhds (by rw [Function.comp_apply, hθ0]; exact hpNsrc))))]
      with u ⟨huWk, hus, hueN⟩
    exact ((TauCeti.isSliceChart_iff.1 hsliceN _ hueN).1 (hmaps ⟨hθM huWk, hus⟩)).2
  have heN_at : HasFDerivAt eN (fderiv ℝ eN (f p)) (f (θ 0)) := by
    rw [hθ0]
    exact hasFDerivAt_of_contDiffOn (contMDiffOn_iff_contDiffOn.mp heN) eN.open_source hpNsrc
  have hf_at : HasFDerivAt f (fderiv ℝ f p) (θ 0) := by
    rw [hθ0]; exact hasFDerivAt_of_contDiffOn hf hs hps
  have hcomp := ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp 0
    (heN_at.comp 0 (hf_at.comp 0 (hasFDerivAt_of_contDiffOn hθ hWk h0Wk)))).unique
    ((hasFDerivAt_const _ 0).congr_of_eventuallyEq hzero)
  intro w hw; rw [← hθ0, ← hrng] at hw; obtain ⟨v, rfl⟩ := hw
  rw [mem_tangentSubspace_iff_snd_fderiv_eq_zero hpNsrc hfpN hsliceN heN heNsymm]
  exact congrArg (fun L : Euc k →L[ℝ] _ => L v) hcomp

/-- **Embedded-Submanifold Inverse Function Theorem (`prop:manifoldinversefunction-diffgeo`)**:
a `C^1` map `f : M → N` with injective differential at `p ∈ M` restricts on `ε`-balls to a
bi-Lipschitz homeomorphism `M ∩ U → N ∩ V` with `C^1` ambient inverse on `V`. -/
theorem embeddedSubmanifoldDiffeo_bilipschitz {d ℓ k : ℕ} {M s : Set (Euc d)} {N : Set (Euc ℓ)}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 k M)
    (hN : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc ℓ) 1 k N)
    {f : Euc d → Euc ℓ} {p : Euc d} (hp : p ∈ M) (hs : IsOpen s) (hps : p ∈ s)
    (hf : ContDiffOn ℝ 1 f s) (hmaps : Set.MapsTo f (M ∩ s) N)
    (hinj : LinearMap.ker ((fderiv ℝ f p).toLinearMap.domRestrict (tangentSubspace M p)) = ⊥)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set (Euc d)) (V : Set (Euc ℓ)),
      IsOpen U ∧ p ∈ U ∧ U ⊆ s ∧ U ⊆ Metric.ball p ε ∧
      IsOpen V ∧ f p ∈ V ∧ V ⊆ Metric.ball (f p) ε ∧ f '' (M ∩ U) = N ∩ V ∧ Set.InjOn f (M ∩ U) ∧
      (∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ f (M ∩ U)) ∧
      ∃ gInv : Euc ℓ → Euc d, ContDiffOn ℝ 1 gInv V ∧
        (∀ x ∈ M ∩ U, gInv (f x) = x) ∧ (∀ y ∈ N ∩ V, f (gInv y) = y) := by
  have hfpN : f p ∈ N := hmaps ⟨hp, hps⟩
  obtain ⟨SM, WkM, θM, πM, hSM, hpSM, hWkM, h0WkM, hθM_cd, hπM_cd, hθMM, hθMS, hθM0, hπMp,
    hπθM, hθπM, hθM_prop, -⟩ := exists_slice_parametrization hM hp
  obtain ⟨SN, _WkN, θN, πN, hSN, hpSN, -, -, -, hπN_cd, -, -, -, hπNp, -, hθπN, -, hπN_inj⟩ :=
    exists_slice_parametrization hN hfpN
  obtain ⟨δ_M, hδ_M, C_f, hball_M, hLip_f⟩ := exists_lipschitzOnWith_ball_of_contDiffOn
    ((hf.mono inter_subset_right).continuousOn.isOpen_inter_preimage (hSM.inter hs) hSN)
    (hf.mono (inter_subset_left.trans inter_subset_right)) ⟨⟨hpSM, hps⟩, mem_preimage.mpr hpSN⟩
  obtain ⟨δ_N, hδ_N, C_πN, -, hLip_πN⟩ := exists_lipschitzOnWith_ball_of_contDiffOn hSN hπN_cd hpSN
  obtain ⟨δ_θ, hδ_θ, C_θM, hball_θ, hLip_θM⟩ :=
    exists_lipschitzOnWith_ball_of_contDiffOn hWkM hθM_cd h0WkM
  let r_M := min δ_M ε; let r_N := min δ_N ε
  let W₁ := Metric.ball (0 : Euc k) δ_θ ∩ θM ⁻¹' Metric.ball p r_M
  have hW₁_sub : ∀ u ∈ W₁, θM u ∈ SM ∩ s ∩ f ⁻¹' SN :=
    fun _ hu => hball_M (Metric.ball_subset_ball (min_le_left _ _) hu.2)
  have hfθ_cd : ContDiffOn ℝ 1 (f ∘ θM) W₁ :=
    hf.comp (hθM_cd.mono (inter_subset_left.trans hball_θ)) fun _ hu => (hW₁_sub _ hu).1.2
  let W₀ := W₁ ∩ (f ∘ θM) ⁻¹' (Metric.ball (f p) r_N ∩ SN)
  have hW₀_open : IsOpen W₀ := hfθ_cd.continuousOn.isOpen_inter_preimage
    ((hθM_cd.mono hball_θ).continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball)
    (Metric.isOpen_ball.inter hSN)
  have h0W₀ : (0 : Euc k) ∈ W₀ :=
    ⟨⟨Metric.mem_ball_self hδ_θ, hθM0.symm ▸ Metric.mem_ball_self (lt_min hδ_M hε)⟩,
      show f (θM 0) ∈ Metric.ball (f p) r_N ∩ SN from
        hθM0.symm ▸ ⟨Metric.mem_ball_self (lt_min hδ_N hε), hpSN⟩⟩
  let h := πN ∘ f ∘ θM
  have hh_deriv :
      fderiv ℝ h 0 = (fderiv ℝ πN (f p)).comp ((fderiv ℝ f p).comp (fderiv ℝ θM 0)) := by
    have hπ_at : HasFDerivAt πN (fderiv ℝ πN (f p)) (f (θM 0)) := by
      rw [hθM0]; exact hasFDerivAt_of_contDiffOn hπN_cd hSN hpSN
    have hf_at : HasFDerivAt f (fderiv ℝ f p) (θM 0) := by
      rw [hθM0]; exact hasFDerivAt_of_contDiffOn hf hs hps
    exact (hπ_at.comp 0 (hf_at.comp 0 (hasFDerivAt_of_contDiffOn hθM_cd hWkM h0WkM))).fderiv
  have hh_ker : LinearMap.ker (fderiv ℝ h 0).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro v₁ v₂ hv
    have hdiff : fderiv ℝ θM 0 v₁ - fderiv ℝ θM 0 v₂ ∈ tangentSubspace M p := by
      rw [← hθM0, ← (hθM_prop 0 h0WkM).2]; exact ⟨v₁ - v₂, map_sub _ _ _⟩
    have hv' : fderiv ℝ πN (f p) (fderiv ℝ f p (fderiv ℝ θM 0 v₁ - fderiv ℝ θM 0 v₂)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]; simpa [hh_deriv] using hv
    have hsub : (⟨fderiv ℝ θM 0 v₁ - fderiv ℝ θM 0 v₂, hdiff⟩ : tangentSubspace M p) ∈
        LinearMap.ker ((fderiv ℝ f p).toLinearMap.domRestrict (tangentSubspace M p)) :=
      hπN_inj _ (fderiv_mapsTo_tangentSubspace hN hWkM h0WkM hθM_cd hθMM hθM0
        (hθM_prop 0 h0WkM).2 hs hps hf hmaps _ hdiff) hv'
    rw [hinj, Submodule.mem_bot] at hsub
    exact (hθM_prop 0 h0WkM).1 (sub_eq_zero.mp (congrArg Subtype.val hsub))
  obtain ⟨A₀, hA₀_open, h0A₀, hA₀W₀, -, -, hB₀_open, -, L₁, L₂, hh_bi, hInv, hhInv_cd,
    hhInv_maps, hhInv_left, hhInv_right⟩ :=
    exists_open_bilipschitzOnWith_of_fderiv_inj rfl hW₀_open
      (hπN_cd.comp (hfθ_cd.mono inter_subset_left) fun _ hu => hu.2.2) h0W₀ hh_ker zero_lt_one
  let U := Metric.ball p r_M ∩ SM ∩ πM ⁻¹' A₀
  let V := Metric.ball (f p) r_N ∩ SN ∩ πN ⁻¹' (h '' A₀)
  have hθM_A₀_eq : θM '' A₀ = M ∩ U := by
    refine Subset.antisymm ?_ fun z ⟨hzM, hzU⟩ => ⟨πM z, hzU.2, (hθπM z ⟨hzM, hzU.1.2⟩).2⟩
    rintro _ ⟨u, huA, rfl⟩; have huW₀ := hA₀W₀ huA
    exact ⟨hθMM (hball_θ huW₀.1.1), ⟨huW₀.1.2, hθMS (hball_θ huW₀.1.1)⟩,
      by simpa only [mem_preimage, hπθM u (hball_θ huW₀.1.1)] using huA⟩
  have hImg_eq : f '' (M ∩ U) = N ∩ V := by
    rw [← hθM_A₀_eq]; ext y; constructor
    · rintro ⟨_, ⟨u, huA, rfl⟩, rfl⟩; have huW₀ := hA₀W₀ huA
      exact ⟨hmaps ⟨hθMM (hball_θ huW₀.1.1), (hW₁_sub u huW₀.1).1.2⟩, huW₀.2, ⟨u, huA, rfl⟩⟩
    · rintro ⟨hyN, hyV⟩; obtain ⟨u, huA, huEq⟩ := hyV.2; have huW₀ := hA₀W₀ huA
      have hfuN := hmaps ⟨hθMM (hball_θ huW₀.1.1), (hW₁_sub u huW₀.1).1.2⟩
      refine ⟨θM u, ⟨u, huA, rfl⟩, ?_⟩; change πN (f (θM u)) = πN y at huEq
      rw [← (hθπN (f (θM u)) ⟨hfuN, huW₀.2.2⟩).2, huEq, (hθπN y ⟨hyN, hyV.1.2⟩).2]
  have hf_bi : BiLipschitzOnWith (C_θM * L₁ * C_πN) C_f f (M ∩ U) := by
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => hLip_f
      (Metric.ball_subset_ball (min_le_left _ _) hx.2.1.1)
      (Metric.ball_subset_ball (min_le_left _ _) hy.2.1.1)⟩
    have hx_eq := hθπM x ⟨hx.1, hx.2.1.2⟩; have hy_eq := hθπM y ⟨hy.1, hy.2.1.2⟩
    have hb : ∀ z ∈ M ∩ U, f z ∈ Metric.ball (f p) δ_N := fun z hz => by
      simpa [(hθπM z ⟨hz.1, hz.2.1.2⟩).2] using
        Metric.ball_subset_ball (min_le_left _ _) (hA₀W₀ hz.2.2).2.1
    calc edist x y = edist (θM (πM x)) (θM (πM y)) := by rw [hx_eq.2, hy_eq.2]
      _ ≤ C_θM * edist (πM x) (πM y) := hLip_θM (hA₀W₀ hx.2.2).1.1 (hA₀W₀ hy.2.2).1.1
      _ ≤ C_θM * (L₁ * edist (h (πM x)) (h (πM y))) := mul_right_mono (hh_bi.1 hx.2.2 hy.2.2)
      _ ≤ C_θM * (L₁ * (C_πN * edist (f x) (f y))) := mul_right_mono (mul_right_mono (by
            simpa [h, hx_eq.2, hy_eq.2] using hLip_πN (hb x hx) (hb y hy)))
      _ = ↑(C_θM * L₁ * C_πN) * edist (f x) (f y) := by simp only [ENNReal.coe_mul, mul_assoc]
  refine ⟨U, V, (hπM_cd.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (Metric.isOpen_ball.inter hSM) hA₀_open,
    ⟨⟨Metric.mem_ball_self (lt_min hδ_M hε), hpSM⟩, by simpa [hπMp] using h0A₀⟩,
    fun _ hz => (hball_M (Metric.ball_subset_ball (min_le_left _ _) hz.1.1)).1.2,
    inter_subset_left.trans (inter_subset_left.trans (Metric.ball_subset_ball (min_le_right _ _))),
    (hπN_cd.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (Metric.isOpen_ball.inter hSN) hB₀_open,
    ⟨⟨Metric.mem_ball_self (lt_min hδ_N hε), hpSN⟩, ⟨0, h0A₀, by simp [h, hθM0, hπNp]⟩⟩,
    inter_subset_left.trans (inter_subset_left.trans (Metric.ball_subset_ball (min_le_right _ _))),
    hImg_eq, hf_bi.injOn, ⟨C_θM * L₁ * C_πN, C_f, hf_bi⟩, θM ∘ hInv ∘ πN,
    hθM_cd.comp (hhInv_cd.comp (hπN_cd.mono fun _ hy => hy.1.2) fun _ hy => hy.2)
      fun _ hy => hball_θ (hA₀W₀ (hhInv_maps hy.2)).1.1,
    fun x ⟨hxM, hxU⟩ => by
      have hx_eq := hθπM x ⟨hxM, hxU.1.2⟩; change θM (hInv (πN (f x))) = x
      rw [show πN (f x) = h (πM x) by simp [h, hx_eq.2], hhInv_left _ hxU.2, hx_eq.2],
    fun y ⟨hyN, hyV⟩ => by
      have huW₀ := hA₀W₀ (hhInv_maps hyV.2)
      have hfuN := hmaps ⟨hθMM (hball_θ huW₀.1.1), (hW₁_sub _ huW₀.1).1.2⟩
      change f (θM (hInv (πN y))) = y
      rw [← (hθπN (f (θM (hInv (πN y)))) ⟨hfuN, huW₀.2.2⟩).2]
      change θN ((πN ∘ f ∘ θM) (hInv (πN y))) = y
      rw [hhInv_right _ hyV.2, (hθπN y ⟨hyN, hyV.1.2⟩).2]⟩

/-- **Embedded-Submanifold Inverse Function Theorem (`prop:manifoldinversefunction-diffgeo`)**:
a `C^1` map `F : Euc d → Euc k` with injective `dF(p)|_{T_p M}` is locally bi-Lipschitz on `M`. -/
theorem embeddedSubmanifoldInverseFunction_bilipschitz {d k : ℕ} {M s : Set (Euc d)}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 k M) {F : Euc d → Euc k} {p : Euc d}
    (hp : p ∈ M) (hs : IsOpen s) (hps : p ∈ s) (hF : ContDiffOn ℝ 1 F s)
    (hinj : LinearMap.ker ((fderiv ℝ F p).toLinearMap.domRestrict (tangentSubspace M p)) = ⊥) :
    ∃ U : Set (Euc d), IsOpen U ∧ p ∈ U ∧ U ⊆ s ∧
      IsOpen (F '' (M ∩ U)) ∧ Set.InjOn F (M ∩ U) ∧
      ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ F (M ∩ U) := by
  have hN : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc k) 1 k (Set.univ : Set (Euc k)) := by
    simpa only [finrank_euclideanSpace_fin] using Manifold.isEmbeddedSubmanifold_univ 𝓘(ℝ, Euc k) 1
  obtain ⟨U, V, hU, hpU, hUs, -, hV, -, -, hImg, hInj, hBi, -⟩ :=
    embeddedSubmanifoldDiffeo_bilipschitz hM hN hp hs hps hF (fun _ _ => trivial) hinj zero_lt_one
  rw [univ_inter] at hImg; exact ⟨U, hU, hpU, hUs, hImg ▸ hV, hInj, hBi⟩

end InverseFunction

/-! ### Restricted Rank Equivalences and Openness of Full-Rank Loci -/

section RestrictedRank

private lemma pi_linearMap_eq_mulVecLin {m k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin k) ℝ V) (g : Fin m → (V →ₗ[ℝ] ℝ)) :
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap.comp (LinearMap.pi g) =
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv.toLinearMap.comp
        ((Matrix.of fun j c => g j (b c)).mulVecLin.comp b.equivFun.toLinearMap) := by
  ext v j; change g j v = ∑ c, g j (b c) * b.repr v c
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma span_dual_eq_top_iff_matrix_rank {d k : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (b : Module.Basis (Fin k) ℝ V) (f : Fin d → (V →ₗ[ℝ] ℝ)) :
    Submodule.span ℝ (Set.range f) = ⊤ ↔ (Matrix.of fun j c => f j (b c)).rank = k := by
  let Ψ : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := (b.constr ℝ).symm
  have : FiniteDimensional ℝ (V →ₗ[ℝ] ℝ) := Ψ.symm.finiteDimensional
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) =
      (Matrix.of fun j c => f j (b c)).rank := by
    rw [← LinearEquiv.finrank_map_eq Ψ _, Submodule.map_span, ← Set.range_comp]
    exact (Matrix.rank_eq_finrank_span_row _).symm
  have htop : Module.finrank ℝ (V →ₗ[ℝ] ℝ) = k := Ψ.finrank_eq.trans (Module.finrank_fin_fun ℝ)
  exact ⟨fun h => by rw [← hfin, h, finrank_top, htop],
    fun h => Submodule.eq_top_of_finrank_eq (by rw [hfin, h, htop])⟩

private lemma bijective_mulVecLin_iff_isUnit_det {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    Function.Bijective B.mulVecLin ↔ IsUnit B.det := by
  have hdet : LinearMap.det B.mulVecLin = B.det := by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [isUnit_iff_ne_zero, ← hdet, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
    exact LinearMap.ker_eq_bot.mpr h.injective
  · have hs : Function.Surjective B.mulVecLin := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (by simpa using Matrix.rank_of_det_ne_zero h.ne_zero)
    exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

private lemma rank_eq_of_isUnit_submatrix {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (ι : Fin k → Fin d) (hunit : IsUnit (A.submatrix ι id).det) : A.rank = k :=
  le_antisymm A.rank_le_width
    ((by simpa using (Matrix.rank_of_det_ne_zero hunit.ne_zero).symm :
      k = (A.submatrix ι id).rank).trans_le (A.rank_submatrix_le ι id))

private lemma exists_strictMono_isUnit_det_of_rank_eq {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (hrank : A.rank = k) : ∃ ι : Fin k → Fin d, StrictMono ι ∧ IsUnit (A.submatrix ι id).det := by
  have hspan : Submodule.span ℝ (Set.range A.row) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℝ A.row
  have : Finite κ := Finite.of_injective a ha_inj
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    have h1 := linearIndependent_iff_card_eq_finrank_span.mp ha_li
    change Fintype.card κ = Module.finrank ℝ (Submodule.span ℝ (Set.range (A.row ∘ a))) at h1
    rwa [ha_span, hspan, finrank_top, Module.finrank_fin_fun] at h1
  let S : Finset (Fin d) := Finset.univ.image a
  have hS : S.card = k := by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, hcard]
  let ιEmb : Fin k ↪o Fin d := S.orderEmbOfFin hS
  choose σ hσ using fun r : Fin k => show ∃ c : κ, a c = ιEmb r by
    simpa only [S, Finset.mem_image, Finset.mem_univ, true_and] using S.orderEmbOfFin_mem hS r
  have hli : LinearIndependent ℝ (A.submatrix ιEmb id).row := by
    rw [show (A.submatrix ιEmb id).row = (A.row ∘ a) ∘ σ from
      funext fun r => funext fun c => by simp [Matrix.submatrix_apply, hσ r]]
    exact ha_li.comp σ fun r₁ r₂ h => ιEmb.injective (by rw [← hσ r₁, ← hσ r₂, h])
  have hs : Function.Surjective (A.submatrix ιEmb id).mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hli.rank_matrix)
  exact ⟨ιEmb, ιEmb.strictMono, (bijective_mulVecLin_iff_isUnit_det _).1
    ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩⟩

private lemma subEncoding_bijective_iff_mulVecLin {d k : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (b : Module.Basis (Fin k) ℝ V) (f : Fin d → (V →ₗ[ℝ] ℝ)) (ι : Fin k → Fin d) :
    Function.Bijective ((EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearMap.comp
      (LinearMap.pi fun r => f (ι r))) ↔
    Function.Bijective ((Matrix.of fun j c => f j (b c)).submatrix ι id).mulVecLin := by
  let eOut := (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearEquiv
  rw [pi_linearMap_eq_mulVecLin b fun r => f (ι r),
    show (Matrix.of fun j c => f (ι j) (b c)) =
      (Matrix.of fun j c => f j (b c)).submatrix ι id from rfl]
  exact ⟨fun h => (b.equivFun.bijective.of_comp_iff _).mp
      (by simpa [eOut.coe_toLinearMap] using (eOut.bijective.of_comp_iff' _).mp h),
    fun h => eOut.bijective.comp (h.comp b.equivFun.bijective)⟩

private noncomputable def tangentEquivOfDeriv {d k : ℕ} {M : Set (Euc d)} {p : Euc d}
    {L : Euc k →L[ℝ] Euc d} (hinj : Function.Injective L)
    (hrng : LinearMap.range L.toLinearMap = tangentSubspace M p) :
    Euc k ≃ₗ[ℝ] tangentSubspace M p :=
  LinearEquiv.ofBijective (L.toLinearMap.codRestrict _ fun v => by rw [← hrng]; exact ⟨v, rfl⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, hw⟩ => by
      rw [← hrng] at hw; obtain ⟨v, hv⟩ := hw; exact ⟨v, Subtype.ext hv⟩⟩

private noncomputable def paramBasis {d k : ℕ} {M : Set (Euc d)}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 k M) {p : Euc d}
    {W : Set (Euc k)} {θ : Euc k → Euc d} (hW : IsOpen W) (h0W : (0 : Euc k) ∈ W)
    (hθ : ContDiffOn ℝ 1 θ W) (hmaps : Set.MapsTo θ W M) (hθp : θ 0 = p)
    (hinj : Function.Injective (fderiv ℝ θ 0)) : Module.Basis (Fin k) ℝ (tangentSubspace M p) :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.map (tangentEquivOfDeriv hinj
    (range_fderiv_eq_tangentSubspace_of_parametrization hM hW h0W hθ hmaps hθp hinj))

/-- **Equivalent Forms of Tangential Immersion (`prop:restrictedrankequivalences-diffgeo`)**:
equivalence between maximal restricted rank of `canonicalEncoding φ`, spanning of `(T_p M)*`,
and invertible `k × k` sub-encodings / coordinate minors at `p ∈ M`. -/
theorem restrictedRankEquivalences {d k : ℕ} {M s : Set (Euc d)}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 k M) {φ : Fin d → Euc d → ℝ} {p : Euc d}
    (hp : p ∈ M) (hs : IsOpen s) (hps : p ∈ s) (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) s) :
    [ Module.finrank ℝ (LinearMap.range
        ((fderiv ℝ (canonicalEncoding φ) p).toLinearMap.domRestrict (tangentSubspace M p))) = k,
      Submodule.span ℝ (Set.range fun j : Fin d =>
        (fderiv ℝ (φ j) p).toLinearMap.domRestrict (tangentSubspace M p)) = ⊤,
      ∃ ι : Fin k → Fin d, StrictMono ι ∧ Function.Bijective
        ((fderiv ℝ (subEncoding φ ι) p).toLinearMap.domRestrict (tangentSubspace M p)),
      ∀ (W : Set (Euc k)) (θ : Euc k → Euc d), IsOpen W → (0 : Euc k) ∈ W → ContDiffOn ℝ 1 θ W →
        Set.MapsTo θ W M → θ 0 = p → Function.Injective (fderiv ℝ θ 0) →
        ∃ ι : Fin k → Fin d, StrictMono ι ∧ IsUnit (Matrix.det (Matrix.of fun r c =>
          fderiv ℝ (φ (ι r) ∘ θ) 0 (EuclideanSpace.basisFun (Fin k) ℝ c))) ].TFAE := by
  have hφ_diff : ∀ j, DifferentiableAt ℝ (φ j) p :=
    fun j => ((hφ j).differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hps)
  let f := fun j => (fderiv ℝ (φ j) p).toLinearMap.domRestrict (tangentSubspace M p)
  let H := (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap.comp (LinearMap.pi f)
  have hH_eq : (fderiv ℝ (canonicalEncoding φ) p).toLinearMap.domRestrict (tangentSubspace M p) =
      H := by ext v j; exact fderiv_canonicalEncoding_apply hφ_diff j
  have hHι_eq : ∀ ι, (fderiv ℝ (subEncoding φ ι) p).toLinearMap.domRestrict (tangentSubspace M p) =
      (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearMap.comp (LinearMap.pi fun r => f (ι r)) :=
    fun ι => by ext v r; exact fderiv_subEncoding_apply ι hφ_diff r
  obtain ⟨-, Wk₀, θ₀, -, -, -, hWk₀, h0Wk₀, hθ₀_cd, -, hθ₀M, -, hθ₀0, -, -, -, hθ₀_prop, -⟩ :=
    exists_slice_parametrization hM hp
  let b₀ := paramBasis hM hWk₀ h0Wk₀ hθ₀_cd hθ₀M hθ₀0 (hθ₀_prop 0 h0Wk₀).1
  let A₀ : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun j c => f j (b₀ c)
  have h1_rank : Module.finrank ℝ (LinearMap.range H) = k ↔ A₀.rank = k := by
    rw [show LinearMap.range H = LinearMap.range
        ((EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toLinearMap.comp
          (A₀.mulVecLin.comp b₀.equivFun.toLinearMap)) from
      congrArg LinearMap.range (pi_linearMap_eq_mulVecLin b₀ f), LinearMap.range_comp,
      LinearEquiv.finrank_map_eq, LinearMap.range_comp_of_range_eq_top _ b₀.equivFun.range]; rfl
  have h2_rank : Submodule.span ℝ (Set.range f) = ⊤ ↔ A₀.rank = k :=
    span_dual_eq_top_iff_matrix_rank b₀ f
  have hmat_eq : ∀ (W : Set (Euc k)) (θ : Euc k → Euc d) (hW : IsOpen W) (h0W : (0 : Euc k) ∈ W)
      (hθ : ContDiffOn ℝ 1 θ W) (hMmaps : Set.MapsTo θ W M) (hθp : θ 0 = p)
      (hinj : Function.Injective (fderiv ℝ θ 0)) (ι : Fin k → Fin d),
      Matrix.of (fun r c => fderiv ℝ (φ (ι r) ∘ θ) 0 (EuclideanSpace.basisFun (Fin k) ℝ c)) =
        (Matrix.of fun j c => f j (paramBasis hM hW h0W hθ hMmaps hθp hinj c)).submatrix ι id :=
    fun W θ hW h0W hθ _ hθp _ ι => by
      ext r c; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
      rw [((show HasFDerivAt (φ (ι r)) (fderiv ℝ (φ (ι r)) p) (θ 0) from by
        rw [hθp]; exact (hφ_diff (ι r)).hasFDerivAt).comp 0
        (hasFDerivAt_of_contDiffOn hθ hW h0W)).fderiv]; rfl
  tfae_have 1 ↔ 2 := by rw [hH_eq, h1_rank, h2_rank]
  tfae_have 2 → 3 := fun h2 => by
    obtain ⟨ι, hιm, hu⟩ := exists_strictMono_isUnit_det_of_rank_eq A₀ (h2_rank.mp h2)
    exact ⟨ι, hιm, (hHι_eq ι).symm ▸ (subEncoding_bijective_iff_mulVecLin b₀ f ι).mpr
      ((bijective_mulVecLin_iff_isUnit_det _).mpr hu)⟩
  tfae_have 3 → 4 := fun ⟨ι, _, hbij⟩ W θ hW h0W hθ hMmaps hθp hinj => by
    let b := paramBasis hM hW h0W hθ hMmaps hθp hinj
    let A : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun j c => f j (b c)
    obtain ⟨ι', hι'm, hu'⟩ := exists_strictMono_isUnit_det_of_rank_eq A
      (rank_eq_of_isUnit_submatrix A ι ((bijective_mulVecLin_iff_isUnit_det _).1
        ((subEncoding_bijective_iff_mulVecLin b f ι).1 ((hHι_eq ι).symm ▸ hbij))))
    exact ⟨ι', hι'm, (hmat_eq W θ hW h0W hθ hMmaps hθp hinj ι').symm ▸ hu'⟩
  tfae_have 4 → 1 := fun h4 => by
    obtain ⟨ι, _, hu⟩ := h4 Wk₀ θ₀ hWk₀ h0Wk₀ hθ₀_cd hθ₀M hθ₀0 (hθ₀_prop 0 h0Wk₀).1
    rw [hmat_eq Wk₀ θ₀ hWk₀ h0Wk₀ hθ₀_cd hθ₀M hθ₀0 (hθ₀_prop 0 h0Wk₀).1 ι] at hu
    rw [hH_eq, h1_rank]; exact rank_eq_of_isUnit_submatrix A₀ ι hu
  tfae_finish

/-- The full-rank locus of a `k`-coordinate sub-encoding `subEncoding φ ι` along a `k`-dimensional
`C^1` embedded submanifold `M ⊆ Euc d` is relatively open in `M ∩ s`. -/
theorem isOpen_restrictedRank_full {d k : ℕ} {M s : Set (Euc d)}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 k M) {φ : Fin d → Euc d → ℝ}
    (hs : IsOpen s) (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) s) (ι : Fin k → Fin d) :
    ∃ V : Set (Euc d), IsOpen V ∧
      {p ∈ M ∩ s | Function.Bijective
        ((fderiv ℝ (subEncoding φ ι) p).toLinearMap.domRestrict (tangentSubspace M p))} =
      M ∩ s ∩ V := by
  classical
  let P := {p ∈ M ∩ s | Function.Bijective
    ((fderiv ℝ (subEncoding φ ι) p).toLinearMap.domRestrict (tangentSubspace M p))}
  have hloc : ∀ p ∈ P, ∃ Vp, IsOpen Vp ∧ p ∈ Vp ∧ M ∩ s ∩ Vp ⊆ P := fun p ⟨⟨hpM, hps⟩, hb⟩ => by
    obtain ⟨S, Wk, θ, π, hS, hpS, hWk, h0Wk, hθ_cd, hπ_cd, hθM, -, hθ0, hπp, -, hθπ, hθp, -⟩ :=
      exists_slice_parametrization hM hpM
    let W' := Wk ∩ θ ⁻¹' s
    have hW' : IsOpen W' := hθ_cd.continuousOn.isOpen_inter_preimage hWk hs
    have hdet : ContinuousOn
        (fun u : Euc k => LinearMap.det (fderiv ℝ (subEncoding φ ι ∘ θ) u).toLinearMap) W' :=
      (ContinuousLinearMap.contDiff_det (r := 1)).continuous.comp_continuousOn
        (((subEncoding_contDiffOn ι hφ).comp (hθ_cd.mono inter_subset_left)
          fun _ hu => hu.2).continuousOn_fderiv_of_isOpen hW' le_rfl)
    have hbi : ∀ u ∈ W', LinearMap.det (fderiv ℝ (subEncoding φ ι ∘ θ) u).toLinearMap ≠ 0 ↔
        Function.Bijective ((fderiv ℝ (subEncoding φ ι) (θ u)).toLinearMap.domRestrict
          (tangentSubspace M (θ u))) := fun u hu => by
      let eθ := tangentEquivOfDeriv (hθp u hu.1).1 (hθp u hu.1).2
      let L := (fderiv ℝ (subEncoding φ ι) (θ u)).toLinearMap.domRestrict (tangentSubspace M (θ u))
      have hfac : (fderiv ℝ (subEncoding φ ι ∘ θ) u).toLinearMap = L.comp eθ.toLinearMap := by
        have hc := ((hasFDerivAt_of_contDiffOn (subEncoding_contDiffOn ι hφ) hs hu.2).comp u
          (hasFDerivAt_of_contDiffOn hθ_cd hWk hu.1)).fderiv
        ext v r; exact congrArg (fun M : Euc k →L[ℝ] Euc k => M v r) hc
      have hdimT : Module.finrank ℝ (tangentSubspace M (θ u)) = Module.finrank ℝ (Euc k) :=
        (finrank_tangentSubspace le_rfl hM (hθM hu.1)).trans finrank_euclideanSpace_fin.symm
      rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot, hfac]
      refine ⟨fun hinj => ?_, fun hbij => hbij.injective.comp eθ.injective⟩
      have hinjL : Function.Injective L := fun x y hxy => eθ.symm.injective (hinj (by
        simpa only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
          eθ.apply_symm_apply] using hxy))
      exact ⟨hinjL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimT).mp hinjL⟩
    have h0W' : (0 : Euc k) ∈ W' := ⟨h0Wk, by simpa only [mem_preimage, hθ0] using hps⟩
    refine ⟨S ∩ s ∩ π ⁻¹' (W' ∩ (fun u =>
          LinearMap.det (fderiv ℝ (subEncoding φ ι ∘ θ) u).toLinearMap) ⁻¹' {x | x ≠ 0}),
      (hπ_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hS.inter hs)
        (hdet.isOpen_inter_preimage hW' isOpen_ne),
      ⟨⟨hpS, hps⟩, by simpa [hπp] using ⟨h0W', (hbi 0 h0W').2 (hθ0.symm ▸ hb)⟩⟩,
      fun q ⟨⟨hqM, hqs⟩, hqV⟩ => ⟨⟨hqM, hqs⟩, (hθπ q ⟨hqM, hqV.1.1⟩).2 ▸
        (hbi (π q) hqV.2.1).1 hqV.2.2⟩⟩
  choose Vp hVp_open hpVp hVp_sub using hloc
  refine ⟨⋃ p : P, Vp p.1 p.2, isOpen_iUnion fun p => hVp_open p.1 p.2, ?_⟩
  ext q; exact ⟨fun hqP => ⟨hqP.1, mem_iUnion.2 ⟨⟨q, hqP⟩, hpVp q hqP⟩⟩,
    fun ⟨hqMS, hqU⟩ => let ⟨p, hqp⟩ := mem_iUnion.1 hqU; hVp_sub p.1 p.2 ⟨hqMS, hqp⟩⟩

/-- When `subEncoding φ ι` has bijective restricted differential at `p ∈ M`, it is locally
bi-Lipschitz onto an open subset of `Euc k`. -/
theorem exists_bilipschitz_subEncoding_of_bijective {d k : ℕ} {M s : Set (Euc d)}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 k M)
    {φ : Fin d → Euc d → ℝ} {ι : Fin k → Fin d} {p : Euc d}
    (hp : p ∈ M) (hs : IsOpen s) (hps : p ∈ s) (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) s)
    (hbij : Function.Bijective
      ((fderiv ℝ (subEncoding φ ι) p).toLinearMap.domRestrict (tangentSubspace M p))) :
    ∃ U : Set (Euc d), IsOpen U ∧ p ∈ U ∧ U ⊆ s ∧
      IsOpen (subEncoding φ ι '' (M ∩ U)) ∧ Set.InjOn (subEncoding φ ι) (M ∩ U) ∧
      ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ (subEncoding φ ι) (M ∩ U) :=
  embeddedSubmanifoldInverseFunction_bilipschitz hM hp hs hps (subEncoding_contDiffOn ι hφ)
    (LinearMap.ker_eq_bot.mpr hbij.injective)

end RestrictedRank

/-! ### Regular Level Sets and Kernel Transversality -/

section LevelSetAndTransversality

private lemma mfderiv_euc_apply {d cod : ℕ} (g : Euc d → (Fin cod → ℝ)) (y : Euc d)
    (w : TangentSpace 𝓘(ℝ, Euc d) y) :
    NormedSpace.fromTangentSpace (g y) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Fin cod → ℝ) g y w) =
      fderiv ℝ g y (NormedSpace.fromTangentSpace y w) := by rw [mfderiv_eq_fderiv]; rfl

/-- Global **Regular Level Set Theorem** (`subsec:hypersurfacetransversality-diffgeo`,
`eq:regularleveltangent-diffgeo`): regular zero locus `{z ∈ W | J z = 0}` with `T = ker dJ`. -/
theorem regularLevelSet_submanifold_on {d : ℕ} (hd : 1 ≤ d) {W : Set (Euc d)}
    (hW : IsOpen W) {J : Euc d → ℝ} (hJ : ContDiffOn ℝ 1 J W)
    (hreg : ∀ y ∈ {z ∈ W | J z = 0}, fderiv ℝ J y ≠ 0) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1) {z ∈ W | J z = 0} ∧
      ∀ y ∈ {z ∈ W | J z = 0},
        tangentSubspace {z ∈ W | J z = 0} y = LinearMap.ker (fderiv ℝ J y).toLinearMap := by
  let M : Set (Euc d) := {z ∈ W | J z = 0}; let cod := Module.finrank ℝ (Euc d) - (d - 1)
  have hcod : cod = 1 := by simp only [cod, finrank_euclideanSpace_fin]; omega
  let i₀ : Fin cod := ⟨0, by omega⟩; let g : Euc d → (Fin cod → ℝ) := fun z _ => J z
  have hg_cd : ContMDiffOn 𝓘(ℝ, Euc d) 𝓘(ℝ, Fin cod → ℝ) 1 g W :=
    contMDiffOn_iff_contDiffOn.mpr (contDiffOn_pi.mpr fun _ => hJ)
  have hMW : M ∩ W = {z ∈ W | g z = 0} := by
    ext z; simp only [M, g, mem_inter_iff, mem_ofPred_eq, funext_iff, Pi.zero_apply]
    exact ⟨fun ⟨h, _⟩ => ⟨h.1, fun _ => h.2⟩, fun ⟨hzW, hgz⟩ => ⟨⟨hzW, hgz i₀⟩, hzW⟩⟩
  have hfd_eq : ∀ y ∈ W, fderiv ℝ g y = ContinuousLinearMap.pi fun _ : Fin cod => fderiv ℝ J y :=
    fun y hy => (hasFDerivAt_pi.mpr fun _ => hasFDerivAt_of_contDiffOn hJ hW hy).fderiv
  have hsurj : ∀ y ∈ M, Function.Surjective (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Fin cod → ℝ) g y) := by
    intro y hy w
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ J y v ≠ 0 := by
      by_contra h0; push Not at h0; exact hreg y hy (ContinuousLinearMap.ext h0)
    refine ⟨(NormedSpace.fromTangentSpace y).symm
        ((NormedSpace.fromTangentSpace (g y) w i₀ / fderiv ℝ J y v) • v),
      (NormedSpace.fromTangentSpace (g y)).injective ?_⟩
    rw [mfderiv_euc_apply, ContinuousLinearEquiv.apply_symm_apply, hfd_eq y hy.1]
    ext i; simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Fin.ext (by omega : (i : ℕ) = ↑i₀)]
  have hd_le : d - 1 ≤ Module.finrank ℝ (Euc d) := by rw [finrank_euclideanSpace_fin]; omega
  refine ⟨Manifold.isEmbeddedSubmanifold_of_local_submersion le_rfl hd_le fun y hy =>
    ⟨W, g, hW, hy.1, hg_cd, hMW, hsurj y hy⟩, fun y hy => ?_⟩
  rw [tangentSubspace_def, Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
    (I := 𝓘(ℝ, Euc d)) (M := Euc d) le_rfl hW hy.1 hy hg_cd hMW (hsurj y hy)]
  ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe]
  refine ⟨fun ⟨w, hw, hvw⟩ => hvw ▸ ?_, fun hv => ⟨(NormedSpace.fromTangentSpace y).symm v,
    (NormedSpace.fromTangentSpace (g y)).injective (by
      rw [mfderiv_euc_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero, hfd_eq y hy.1]
      ext _; exact hv), (NormedSpace.fromTangentSpace y).apply_symm_apply v⟩⟩
  have hw0 := congrArg (fun z => NormedSpace.fromTangentSpace (g y) z i₀) hw
  rwa [mfderiv_euc_apply, map_zero, Pi.zero_apply, hfd_eq y hy.1] at hw0

/-- **Regular Level Set Theorem (`subsec:hypersurfacetransversality-diffgeo`,
`eq:regularleveltangent-diffgeo`)**: local `C^1` hypersurface `{z ∈ W | J z = 0}` near `p`. -/
theorem regularLevelSet_submanifold {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsOpen U) {J : Euc d → ℝ} (hJ : ContDiffOn ℝ 1 J U)
    {p : Euc d} (hp : p ∈ U) (hJp : J p = 0) (hdJp : fderiv ℝ J p ≠ 0) :
    ∃ W : Set (Euc d), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ p ∈ {z ∈ W | J z = 0} ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1) {z ∈ W | J z = 0} ∧
      ∀ y ∈ {z ∈ W | J z = 0},
        tangentSubspace {z ∈ W | J z = 0} y = LinearMap.ker (fderiv ℝ J y).toLinearMap := by
  have hW_open : IsOpen (U ∩ (fderiv ℝ J) ⁻¹' {L | L ≠ 0}) :=
    (hJ.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU isOpen_ne
  obtain ⟨hM, hT⟩ := regularLevelSet_submanifold_on hd hW_open (hJ.mono inter_subset_left)
    fun _ hy => hy.1.2
  exact ⟨_, hW_open, ⟨hp, hdJp⟩, inter_subset_left, ⟨⟨hp, hdJp⟩, hJp⟩, hM, hT⟩

/-- Pointwise **Kernel Transversality Criterion (`prop:kerneltransversality-diffgeo`)** for `M` with
`(d - 1)`-dimensional tangent space `tangentSubspace M x₀ = ker (fderiv ℝ J x₀)`. -/
theorem kernelTransversalityCriterion_at {d : ℕ} {M : Set (Euc d)} {H : Euc d → Euc d}
    {J : Euc d → ℝ} {x₀ : Euc d} (hdim : Module.finrank ℝ (tangentSubspace M x₀) = d - 1)
    (hT : tangentSubspace M x₀ = LinearMap.ker (fderiv ℝ J x₀).toLinearMap) :
    [ Module.finrank ℝ
        (LinearMap.range ((fderiv ℝ H x₀).toLinearMap.domRestrict (tangentSubspace M x₀))) = d - 1,
      LinearMap.ker (fderiv ℝ H x₀).toLinearMap ⊓ tangentSubspace M x₀ = ⊥,
      ∀ v ∈ LinearMap.ker (fderiv ℝ H x₀).toLinearMap, v ≠ 0 → fderiv ℝ J x₀ v ≠ 0 ].TFAE := by
  tfae_have 1 ↔ 2 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker
      ((fderiv ℝ H x₀).toLinearMap.domRestrict (tangentSubspace M x₀))
    have hker : LinearMap.ker ((fderiv ℝ H x₀).toLinearMap.domRestrict (tangentSubspace M x₀)) =
        ⊥ ↔ LinearMap.ker (fderiv ℝ H x₀).toLinearMap ⊓ tangentSubspace M x₀ = ⊥ := by
      simp only [Submodule.eq_bot_iff, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        Submodule.mem_inf, Subtype.forall, Subtype.ext_iff, ZeroMemClass.coe_zero]
      exact ⟨fun h v ⟨a, b⟩ => h v b a, fun h v b a => h v ⟨a, b⟩⟩
    rw [hdim] at hsum; rw [← hker, ← Submodule.finrank_eq_zero]; constructor <;> intro h <;> omega
  tfae_have 2 ↔ 3 := by
    rw [hT, Submodule.eq_bot_iff]; simp only [Submodule.mem_inf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun h v a b c => b (h v ⟨a, c⟩), fun h v ⟨a, c⟩ => by_contra fun b => h v a b c⟩
  tfae_finish

/-- **Kernel Transversality Criterion (`prop:kerneltransversality-diffgeo`)**: local `C^1` level
hypersurface `M = {z ∈ W | J z = 0}` for `J = det dH` satisfies the 3-way equivalence. -/
theorem kernelTransversalityCriterion {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U)
    {H : Euc d → Euc d} (hH : ContDiffOn ℝ 2 H U) {x₀ : Euc d} (hx₀ : x₀ ∈ U)
    (hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ H x₀).toLinearMap) = d - 1)
    (hdJ : fderiv ℝ (fun x => LinearMap.det (fderiv ℝ H x).toLinearMap) x₀ ≠ 0) :
    ∃ W : Set (Euc d), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      let J := fun x => LinearMap.det (fderiv ℝ H x).toLinearMap
      let M := {z ∈ W | J z = 0}
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1) M ∧
      tangentSubspace M x₀ = LinearMap.ker (fderiv ℝ J x₀).toLinearMap ∧
      [ Module.finrank ℝ
          (LinearMap.range ((fderiv ℝ H x₀).toLinearMap.domRestrict (tangentSubspace M x₀))) =
            d - 1,
        LinearMap.ker (fderiv ℝ H x₀).toLinearMap ⊓ tangentSubspace M x₀ = ⊥,
        ∀ v ∈ LinearMap.ker (fderiv ℝ H x₀).toLinearMap, v ≠ 0 → fderiv ℝ J x₀ v ≠ 0 ].TFAE := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 => by
    have : Subsingleton (Euc d) := by rw [hd0]; infer_instance
    exact hdJ (ContinuousLinearMap.ext fun v => by simp [Subsingleton.elim v 0])
  have hJx₀ : LinearMap.det (fderiv ℝ H x₀).toLinearMap = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, ← Submodule.finrank_eq_zero]
    have hsum := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H x₀).toLinearMap
    rw [hrank, finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨W, hW_open, hx₀W, hWU, hx₀M, hM_sub, hT⟩ := regularLevelSet_submanifold hd hU
    (ContinuousLinearMap.contDiff_det.comp_contDiffOn (hH.fderiv_of_isOpen hU (by norm_num)))
    hx₀ hJx₀ hdJ
  exact ⟨W, hW_open, hx₀W, hWU, hM_sub, hT x₀ hx₀M,
    kernelTransversalityCriterion_at (finrank_tangentSubspace le_rfl hM_sub hx₀M) (hT x₀ hx₀M)⟩

end LevelSetAndTransversality

/-! ### Fold Non-Degeneracy Implies Admissibility -/

section FoldImpliesAdmissibility

private lemma IsFoldNondegenerateOn.criticalSetOn_submanifold {d : ℕ} (hd : 1 ≤ d)
    {U : Set (Euc d)} (hU : IsOpen U) {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ 2 (φ j) U) (hfold : IsFoldNondegenerateOn U φ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1) (criticalSetOn U φ) ∧
      ∀ x ∈ criticalSetOn U φ, tangentSubspace (criticalSetOn U φ) x =
        LinearMap.ker (fderiv ℝ (jacobianDet φ) x).toLinearMap := by
  have hset : criticalSetOn U φ = {z ∈ U | jacobianDet φ z = 0} :=
    Set.ext fun _ => mem_criticalSetOn_iff_jacobianDet_eq_zero hd
  have hreg : ∀ x ∈ {z ∈ U | jacobianDet φ z = 0}, fderiv ℝ (jacobianDet φ) x ≠ 0 := fun x hx => by
    obtain ⟨hrk, htr⟩ := isFoldNondegenerateAt_iff.1
      (hfold x (criticalSetOn_eq_inter_criticalSet U φ ▸ hset.symm ▸ hx))
    have hsum :=
      LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (canonicalEncoding φ) x).toLinearMap
    rw [hrk, finrank_euclideanSpace_fin] at hsum
    obtain ⟨v, hvk, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show LinearMap.ker (fderiv ℝ (canonicalEncoding φ) x).toLinearMap ≠ ⊥ by
        rw [ne_eq, ← Submodule.finrank_eq_zero]; omega)
    intro h0; exact htr v hvk hv0 (by simp [h0])
  rw [hset]; exact regularLevelSet_submanifold_on hd hU (jacobianDet_contDiffOn hU hφ) hreg

/-- Intrinsic tangent space of `criticalSetOn U φ` equals `ker (fderiv ℝ (jacobianDet φ) x)`. -/
theorem IsFoldNondegenerateOn.tangentSubspace_criticalSetOn {d : ℕ} (hd : 1 ≤ d)
    {U : Set (Euc d)} (hU : IsOpen U) {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ 2 (φ j) U) (hfold : IsFoldNondegenerateOn U φ)
    {x : Euc d} (hx : x ∈ criticalSetOn U φ) :
    tangentSubspace (criticalSetOn U φ) x =
      LinearMap.ker (fderiv ℝ (jacobianDet φ) x).toLinearMap :=
  (hfold.criticalSetOn_submanifold hd hU hφ).2 x hx

/-- **Fold Non-Degeneracy (`lem:foldimpliestangentialimmersion-genexample`, Part 1)**:
`criticalSetOn U φ` satisfies `IsCriticalHypersurfaceOn U φ (criticalSetOn U φ)`. -/
theorem IsFoldNondegenerateOn.isCriticalHypersurfaceOn {d : ℕ} (hd : 1 ≤ d)
    {U : Set (Euc d)} (hU : IsOpen U) {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ 2 (φ j) U) (hfold : IsFoldNondegenerateOn U φ) :
    IsCriticalHypersurfaceOn U φ (criticalSetOn U φ) :=
  isCriticalHypersurfaceOn_iff.2 ⟨fun _ hx => (mem_criticalSetOn_iff.1 hx).1,
    (hfold.criticalSetOn_submanifold hd hU hφ).1, Subset.rfl⟩

/-- **Fold Non-Degeneracy (`lem:foldimpliestangentialimmersion-genexample`, Part 2)**:
`φ` satisfies `IsTangentialImmersionOn φ (criticalSetOn U φ)`. -/
theorem IsFoldNondegenerateOn.isTangentialImmersionOn {d : ℕ} (hd : 1 ≤ d)
    {U : Set (Euc d)} (hU : IsOpen U) {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ 2 (φ j) U) (hfold : IsFoldNondegenerateOn U φ) :
    IsTangentialImmersionOn φ (criticalSetOn U φ) := by
  rw [isTangentialImmersionOn_iff]; intro x hx
  have hcm := hfold.criticalSetOn_submanifold hd hU hφ
  exact ((kernelTransversalityCriterion_at (finrank_tangentSubspace le_rfl hcm.1 hx)
    (hcm.2 x hx)).out 3 1).mp
    (isFoldNondegenerateAt_iff.1 (hfold x (criticalSetOn_eq_inter_criticalSet U φ ▸ hx))).2

/-- **Fold Non-Degeneracy Implies Admissibility (`lem:foldimpliestangentialimmersion-genexample`)**:
if `φ` is `C^2` and fold non-degenerate on open `U ⊆ Euc d` (`1 ≤ d`), then `IsAdmissibleOn U φ`. -/
theorem IsFoldNondegenerateOn.isAdmissibleOn {d : ℕ} (hd : 1 ≤ d)
    {U : Set (Euc d)} (hU : IsOpen U) {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ 2 (φ j) U) (hfold : IsFoldNondegenerateOn U φ) :
    IsAdmissibleOn U φ :=
  isAdmissibleOn_iff.2 ⟨criticalSetOn U φ, hfold.isCriticalHypersurfaceOn hd hU hφ,
    hfold.isTangentialImmersionOn hd hU hφ⟩

end FoldImpliesAdmissibility

end Papers.arxiv_2608_10476
