module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07206.Defs
public import PaperLib.NumberTheory.BracketingCover.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Regular Hidden Geometric Relaxation and $C^r$ Minimizer Sections

This module formalizes Assumption 1 (`ass:regular-relaxation`), sublevel inf-compactness,
continuity and $C^r$ smoothness of unique global minimizer sections in normed spaces and on
boundaryless manifolds, and the hidden-response law from Section 5 and Appendix B.1--B.2 of
Zavier Li, *Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation and Identifiable
Interventions* (`arXiv:2607.07206v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_07206.IsLocallyUniformlyInfCompact`,
  `IsLocallyUniformlyInfCompactOn`, `continuous_uniqueMinimizer_of_locallyUniformlyInfCompact`,
  `continuousAt_uniqueMinimizer_of_locallyUniformlyInfCompactOn`: sublevel inf-compactness and
  continuity of unique global fiber minimizers.
* `Papers.arxiv_2607_07206.gradHidden`, `hessianHidden`, `mixedHiddenParam`,
  `booleanVertex_mem_closedUnitCube`: vertical gradients (`gradient`), Hessians
  (`TauCeti.hessianOperator`), mixed derivatives, and closed unit-cube (`closedUnitCube`)
  containment.
* `Papers.arxiv_2607_07206.contDiffAt_and_fderiv_of_stationary`,
  `contMDiffOn_minimizer_manifold`: local implicit-function smoothness and global manifold $C^r$
  smoothness of the unique minimizer section.
* `Papers.arxiv_2607_07206.IsRegularHiddenRelaxation`,
  `IsRegularHiddenRelaxation.contDiffOn_minimizer`, `IsRegularHiddenRelaxation.fderiv_minimizer`:
  regular hidden relaxation and the hidden-response law $D_{(y,u)}\sigma_\star = -H^{-1}
  E_{\sigma(y,u)}$.

## Source correspondence

* `sections/05_hidden_relaxation.tex`,
  `appendix/b_interaction_proof.tex` (B.1--B.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open Set Filter Topology Finset
open NumberTheory.BracketingCover (closedUnitCube mem_closedUnitCube_iff)
open TauCeti (hessianOperator fderiv_gradient inner_hessianOperator_left gradient_eq_zero_iff)
open scoped RealInnerProductSpace Manifold ContDiff Gradient

/-! ### 1. Continuity of the minimizer section under local uniform inf-compactness -/

/-- Local uniform inf-compactness of $E : Z \times S \to \mathbb{R}$: over every compact parameter
set $K \subseteq Z$, every finite fiber sublevel union has compact closure in $S$. -/
def IsLocallyUniformlyInfCompact {Z S : Type*} [TopologicalSpace Z] [TopologicalSpace S]
    (E : Z × S → ℝ) : Prop :=
  ∀ K : Set Z, IsCompact K → ∀ c : ℝ, IsCompact (closure {σ : S | ∃ z ∈ K, E (z, σ) ≤ c})

/-- Characterization of `IsLocallyUniformlyInfCompact`. -/
@[simp]
theorem isLocallyUniformlyInfCompact_iff {Z S : Type*} [TopologicalSpace Z] [TopologicalSpace S]
    {E : Z × S → ℝ} :
    IsLocallyUniformlyInfCompact E ↔
      ∀ K : Set Z, IsCompact K → ∀ c : ℝ, IsCompact (closure {σ : S | ∃ z ∈ K, E (z, σ) ≤ c}) := by
  rfl

/-- Domain-restricted local uniform inf-compactness over parameter domain `Z_set` and hidden domain
`S_set`. -/
def IsLocallyUniformlyInfCompactOn {Z S : Type*} [TopologicalSpace Z] [TopologicalSpace S]
    (Z_set : Set Z) (S_set : Set S) (E : Z → S → ℝ) : Prop :=
  ∀ K : Set Z, K ⊆ Z_set → IsCompact K → ∀ c : ℝ,
    ∃ C : Set S, C ⊆ S_set ∧ IsCompact C ∧ {σ ∈ S_set | ∃ z ∈ K, E z σ ≤ c} ⊆ C

/-- Characterization of `IsLocallyUniformlyInfCompactOn`. -/
@[simp]
theorem isLocallyUniformlyInfCompactOn_iff {Z S : Type*} [TopologicalSpace Z] [TopologicalSpace S]
    {Z_set : Set Z} {S_set : Set S} {E : Z → S → ℝ} :
    IsLocallyUniformlyInfCompactOn Z_set S_set E ↔
      ∀ K : Set Z, K ⊆ Z_set → IsCompact K → ∀ c : ℝ,
        ∃ C : Set S, C ⊆ S_set ∧ IsCompact C ∧ {σ ∈ S_set | ∃ z ∈ K, E z σ ≤ c} ⊆ C := by
  rfl

/-- Equivalence of `IsLocallyUniformlyInfCompactOn Set.univ Set.univ` and
`IsLocallyUniformlyInfCompact` on Hausdorff `S`. -/
theorem isLocallyUniformlyInfCompactOn_univ_iff {Z S : Type*} [TopologicalSpace Z]
    [TopologicalSpace S] [T2Space S] {E : Z × S → ℝ} :
    IsLocallyUniformlyInfCompactOn Set.univ Set.univ (fun z σ ↦ E (z, σ)) ↔
      IsLocallyUniformlyInfCompact E := by
  refine ⟨fun h K hK c ↦ ?_, fun h K _ hK c ↦ ⟨_, subset_univ _, h K hK c,
      fun _ ⟨_, hσ⟩ ↦ subset_closure hσ⟩⟩
  rcases h K (subset_univ K) hK c with ⟨C, -, hC, hsub⟩
  exact hC.of_isClosed_subset isClosed_closure
    (closure_minimal (fun σ hσ ↦ hsub ⟨trivial, hσ⟩) hC.isClosed)

private theorem tendsto_minimizer_of_compact_trap {Z S : Type*} [TopologicalSpace Z]
    [TopologicalSpace S] {Z_set : Set Z} {S_set : Set S} {E : Z → S → ℝ} {σStar : Z → S}
    {z₀ : Z} {C : Set S} (hZ : Z_set ∈ 𝓝 z₀) (hz₀ : z₀ ∈ Z_set) (hCS : C ⊆ S_set)
    (hC : IsCompact C) (hmem : ∀ᶠ z in 𝓝 z₀, σStar z ∈ C)
    (hE_at : ∀ σ ∈ S_set, ContinuousAt (fun p : Z × S ↦ E p.1 p.2) (z₀, σ))
    (hMaps : MapsTo σStar Z_set S_set) (hMin : ∀ z ∈ Z_set, ∀ σ ∈ S_set, E z (σStar z) ≤ E z σ)
    (hUniq : ∀ z ∈ Z_set, ∀ σ ∈ S_set, E z σ ≤ E z (σStar z) → σ = σStar z) :
    Tendsto σStar (𝓝 z₀) (𝓝 (σStar z₀)) := by
  have hσ₀ : σStar z₀ ∈ S_set := hMaps hz₀
  have hcz : ContinuousAt (fun z ↦ E z (σStar z₀)) z₀ :=
    ContinuousAt.comp (g := fun p : Z × S ↦ E p.1 p.2) (f := fun z ↦ (z, σStar z₀))
      (hE_at _ hσ₀) (continuousAt_id.prodMk continuousAt_const)
  refine hC.tendsto_nhds_of_unique_mapClusterPt hmem fun σ_bar hσC hcl ↦
    hUniq z₀ hz₀ σ_bar (hCS hσC) ?_
  by_contra! hgt
  let m : ℝ := (E z₀ σ_bar + E z₀ (σStar z₀)) / 2
  have h1 : {p : Z × S | m < E p.1 p.2} ∈ 𝓝 (z₀, σ_bar) :=
    (hE_at _ (hCS hσC)).preimage_mem_nhds (lt_mem_nhds (by dsimp [m]; linarith))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at h1
  rcases h1 with ⟨U_z, hUz, U_σ, hUσ, hUsub⟩
  have hVz : {z : Z | z ∈ Z_set ∧ E z (σStar z₀) < m} ∈ 𝓝 z₀ :=
    Filter.inter_mem hZ (hcz.preimage_mem_nhds (gt_mem_nhds (by dsimp [m]; linarith)))
  rw [MapClusterPt, clusterPt_iff_nonempty] at hcl
  rcases hcl hUσ (Filter.image_mem_map (Filter.inter_mem hUz hVz)) with
    ⟨_, hsU, z, ⟨hzU, hzZ, hzV⟩, rfl⟩
  have h_lo : m < E z (σStar z) := hUsub (a := (z, σStar z)) ⟨hzU, hsU⟩
  linarith [hMin z hzZ (σStar z₀) hσ₀]

/-- Continuity of a unique global fiber minimizer section $\sigma_\star : Z \to S$ under
`IsLocallyUniformlyInfCompact`. -/
theorem continuous_uniqueMinimizer_of_locallyUniformlyInfCompact {Z S : Type*}
    [TopologicalSpace Z] [WeaklyLocallyCompactSpace Z] [TopologicalSpace S]
    {E : Z × S → ℝ} {σStar : Z → S}
    (hE : Continuous E) (hInf : IsLocallyUniformlyInfCompact E)
    (hMin : ∀ z σ, E (z, σStar z) ≤ E (z, σ))
    (hUniq : ∀ z σ, E (z, σ) ≤ E (z, σStar z) → σ = σStar z) :
    Continuous σStar := by
  rw [continuous_iff_continuousAt]; intro z₀
  rcases exists_compact_mem_nhds z₀ with ⟨K, hK, hK_nhds⟩
  let c : ℝ := E (z₀, σStar z₀) + 1
  have hlt : ∀ᶠ z in 𝓝 z₀, E (z, σStar z₀) < c :=
    (hE.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by dsimp [c]; linarith))
  refine tendsto_minimizer_of_compact_trap univ_mem trivial (subset_univ _) (hInf K hK c) ?_
    (fun _ _ ↦ hE.continuousAt) (mapsTo_univ _ _) (fun z _ σ _ ↦ hMin z σ)
    (fun z _ σ _ ↦ hUniq z σ)
  filter_upwards [hK_nhds, hlt] with z hzK hzc
  exact subset_closure ⟨z, hzK, (hMin z (σStar z₀)).trans hzc.le⟩

/-- Open-domain continuity of a unique fiber minimizer section under
`IsLocallyUniformlyInfCompactOn`. -/
theorem continuousAt_uniqueMinimizer_of_locallyUniformlyInfCompactOn {Z S : Type*}
    [TopologicalSpace Z] [LocallyCompactSpace Z] [TopologicalSpace S]
    {Z_set : Set Z} {S_set : Set S} {E : Z → S → ℝ} {σStar : Z → S}
    (hZ : IsOpen Z_set) (hS : IsOpen S_set)
    (hE : ContinuousOn (fun p : Z × S ↦ E p.1 p.2) (Z_set ×ˢ S_set))
    (hInf : IsLocallyUniformlyInfCompactOn Z_set S_set E)
    (hMaps : MapsTo σStar Z_set S_set)
    (hMin : ∀ z ∈ Z_set, ∀ σ ∈ S_set, E z (σStar z) ≤ E z σ)
    (hUniq : ∀ z ∈ Z_set, ∀ σ ∈ S_set, E z σ ≤ E z (σStar z) → σ = σStar z)
    {z₀ : Z} (hz₀ : z₀ ∈ Z_set) :
    ContinuousAt σStar z₀ := by
  rcases exists_compact_subset hZ hz₀ with ⟨K, hK, hz₀K, hKZ⟩
  have hE_at : ∀ σ ∈ S_set, ContinuousAt (fun p : Z × S ↦ E p.1 p.2) (z₀, σ) :=
    fun σ hσ ↦ hE.continuousAt ((hZ.prod hS).mem_nhds ⟨hz₀, hσ⟩)
  let c : ℝ := E z₀ (σStar z₀) + 1
  have hlt : ∀ᶠ z in 𝓝 z₀, E z (σStar z₀) < c :=
    (ContinuousAt.comp (g := fun p : Z × S ↦ E p.1 p.2) (f := fun z ↦ (z, σStar z₀))
      (hE_at _ (hMaps hz₀)) (continuousAt_id.prodMk continuousAt_const)).eventually
      (gt_mem_nhds (by dsimp [c]; linarith))
  rcases hInf K hKZ hK c with ⟨C, hCS, hC, hCsub⟩
  refine tendsto_minimizer_of_compact_trap (hZ.mem_nhds hz₀) hz₀ hCS hC ?_ hE_at hMaps hMin hUniq
  filter_upwards [mem_interior_iff_mem_nhds.mp hz₀K, hlt] with z hzK hzc
  exact hCsub ⟨hMaps (hKZ hzK), z, hzK, (hMin z (hKZ hzK) (σStar z₀) (hMaps hz₀)).trans hzc.le⟩

/-! ### 2. Vertical gradients, Hessians, regular hidden relaxation, and $C^r$ smoothness -/

/-- Vertical Riesz gradient $D_\sigma E(y, \sigma, u) \in E_S$. -/
noncomputable def gradHidden {E_Y E_S : Type*} {m : ℕ} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (y : E_Y) (σ : E_S) (u : Fin m → ℝ) : E_S :=
  ∇ (fun σ' ↦ E y σ' u) σ

/-- Definitional unfolding of `gradHidden`. -/
@[simp]
theorem gradHidden_apply {E_Y E_S : Type*} {m : ℕ} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (y : E_Y) (σ : E_S) (u : Fin m → ℝ) :
    gradHidden E y σ u = ∇ (fun σ' ↦ E y σ' u) σ := by rfl

/-- Vertical Hessian operator $H(y, \sigma, u) = D^2_{\sigma\sigma} E(y, \sigma, u) :
E_S \to_L E_S$. -/
noncomputable def hessianHidden {E_Y E_S : Type*} {m : ℕ} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (y : E_Y) (σ : E_S) (u : Fin m → ℝ) : E_S →L[ℝ] E_S :=
  hessianOperator (fun σ' ↦ E y σ' u) σ

/-- Definitional unfolding of `hessianHidden`. -/
@[simp]
theorem hessianHidden_apply {E_Y E_S : Type*} {m : ℕ} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (y : E_Y) (σ : E_S) (u : Fin m → ℝ) :
    hessianHidden E y σ u = hessianOperator (fun σ' ↦ E y σ' u) σ := by rfl

/-- Mixed parameter-to-hidden derivative $E_{\sigma(y,u)}(y, \sigma, u) :
(E_Y \times (\mathrm{Fin}\,m \to \mathbb{R})) \to_L E_S$. -/
noncomputable def mixedHiddenParam {E_Y E_S : Type*} {m : ℕ} [NormedAddCommGroup E_Y]
    [NormedSpace ℝ E_Y] [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S]
    [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (y : E_Y) (σ : E_S) (u : Fin m → ℝ) :
    (E_Y × (Fin m → ℝ)) →L[ℝ] E_S :=
  fderiv ℝ (fun z : E_Y × (Fin m → ℝ) ↦ gradHidden E z.1 σ z.2) (y, u)

/-- Definitional unfolding of `mixedHiddenParam`. -/
theorem mixedHiddenParam_def {E_Y E_S : Type*} {m : ℕ} [NormedAddCommGroup E_Y]
    [NormedSpace ℝ E_Y] [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S]
    [FiniteDimensional ℝ E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (y : E_Y) (σ : E_S) (u : Fin m → ℝ) :
    mixedHiddenParam E y σ u =
      fderiv ℝ (fun z : E_Y × (Fin m → ℝ) ↦ gradHidden E z.1 σ z.2) (y, u) := by rfl

/-- Every Boolean indicator vertex $\mathbf{1}_A$ lies in $[0, 1]^m$. -/
theorem booleanVertex_mem_closedUnitCube {m : ℕ} (A : Finset (Fin m)) :
    booleanVertex A ∈ closedUnitCube m := by
  rw [mem_closedUnitCube_iff]; intro i; rw [booleanVertex_apply]; split_ifs <;> norm_num

/-- Every positive-definite operator on a finite-dimensional real inner product space is
invertible. -/
theorem isInvertible_of_posDef {E_S : Type*} [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S]
    [FiniteDimensional ℝ E_S] {T : E_S →L[ℝ] E_S} (hpos : ∀ v : E_S, v ≠ 0 → 0 < ⟪v, T v⟫) :
    T.IsInvertible := by
  have hinj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    have hlt := hpos v hv0; change T v = 0 at hv; rw [hv, inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩

/-- Left and right inverse identities for `T.inverse`. -/
theorem comp_inverse_of_isInvertible {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {T : E_S →L[ℝ] E_S} (hT : T.IsInvertible) :
    T ∘L T.inverse = ContinuousLinearMap.id ℝ E_S ∧
      T.inverse ∘L T = ContinuousLinearMap.id ℝ E_S := by
  rcases hT with ⟨e, rfl⟩; simp

/-- Symmetry and positive definiteness pass from a self-adjoint operator `T` to `T.inverse`. -/
theorem inverse_symm_and_posDef {E_S : Type*} [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S]
    [FiniteDimensional ℝ E_S] {T : E_S →L[ℝ] E_S}
    (hsym : ∀ u v : E_S, ⟪T u, v⟫ = ⟪u, T v⟫) (hpos : ∀ v : E_S, v ≠ 0 → 0 < ⟪v, T v⟫) :
    (∀ u v : E_S, ⟪T.inverse u, v⟫ = ⟪u, T.inverse v⟫) ∧
      (∀ w : E_S, w ≠ 0 → 0 < ⟪w, T.inverse w⟫) := by
  rcases comp_inverse_of_isInvertible (isInvertible_of_posDef hpos) with ⟨hR, _⟩
  have hApply : ∀ x : E_S, T (T.inverse x) = x :=
    fun x ↦ congrArg (fun L : E_S →L[ℝ] E_S ↦ L x) hR
  refine ⟨fun u v ↦ ?_, fun w hw ↦ ?_⟩
  · calc
      ⟪T.inverse u, v⟫ = ⟪T.inverse u, T (T.inverse v)⟫ := by rw [hApply v]
      _ = ⟪T (T.inverse u), T.inverse v⟫ := (hsym _ _).symm
      _ = ⟪u, T.inverse v⟫ := by rw [hApply u]
  · simpa [hApply w, real_inner_comm] using
      hpos (T.inverse w) (fun h0 ↦ hw (by rw [← hApply w, h0, map_zero]))

/-- Joint $C^r$ smoothness of the vertical Riesz gradient of a $C^{r+1}$ objective. -/
theorem contDiffAt_gradient_uncurry {E_Z E_S : Type*}
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {E_loc : E_Z × E_S → ℝ} {p₀ : E_Z × E_S} {r : ℕ}
    (hE : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) E_loc p₀) :
    ContDiffAt ℝ ((r : ℕ) : ℕ∞ω) (fun p : E_Z × E_S ↦ ∇ (fun σ ↦ E_loc (p.1, σ)) p.2)
      p₀ := by
  let inrCLM := ContinuousLinearMap.inr ℝ E_Z E_S
  let projR := (ContinuousLinearMap.compL ℝ E_S (E_Z × E_S) ℝ).flip inrCLM
  let dualSymm : StrongDual ℝ E_S →L[ℝ] E_S :=
    (InnerProductSpace.toDual ℝ E_S).symm.toLinearIsometry.toContinuousLinearMap
  have h1 : ContDiffAt ℝ ((r : ℕ) : ℕ∞ω) (fderiv ℝ E_loc) p₀ :=
    hE.fderiv_right (le_rfl : (((r : ℕ) : ℕ∞ω) + 1) ≤ ((r + 1 : ℕ) : ℕ∞ω))
  have h2 : ContDiffAt ℝ ((r : ℕ) : ℕ∞ω) (fun p ↦ dualSymm (projR (fderiv ℝ E_loc p))) p₀ :=
    dualSymm.contDiff.contDiffAt.comp p₀ (projR.contDiff.contDiffAt.comp p₀ h1)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hE.eventually (by simp)] with p hp
  have hd : DifferentiableAt ℝ E_loc p :=
    ContDiffAt.differentiableAt hp (by exact_mod_cast Nat.succ_ne_zero r)
  have hc : HasFDerivAt (fun σ ↦ E_loc (p.1, σ)) (fderiv ℝ E_loc p ∘L inrCLM) p.2 :=
    hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  rw [gradient, hc.fderiv]; rfl

/-- Local implicit-function smoothness and response law for a continuous stationary section. -/
theorem contDiffAt_and_fderiv_of_stationary {E_Z E_S : Type*}
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [CompleteSpace E_Z]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {E_loc : E_Z × E_S → ℝ} {σStar : E_Z → E_S} {z₀ : E_Z} {r : ℕ} (hr : 1 ≤ r)
    (hE : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) E_loc (z₀, σStar z₀))
    (hCont : ContinuousAt σStar z₀)
    (hStat : ∀ᶠ z in 𝓝 z₀, fderiv ℝ (fun σ ↦ E_loc (z, σ)) (σStar z) = 0)
    (hPos : ∀ v : E_S, v ≠ 0 → 0 < ⟪v, hessianOperator (fun σ ↦ E_loc (z₀, σ)) (σStar z₀) v⟫) :
    ContDiffAt ℝ ((r : ℕ) : ℕ∞ω) σStar z₀ ∧
      HasStrictFDerivAt σStar
        (-(hessianOperator (fun σ ↦ E_loc (z₀, σ)) (σStar z₀)).inverse ∘L
          fderiv ℝ (fun z ↦ ∇ (fun σ ↦ E_loc (z, σ)) (σStar z₀)) z₀) z₀ := by
  let Φ : E_Z × E_S → E_S := fun p ↦ ∇ (fun σ ↦ E_loc (p.1, σ)) p.2
  have hΦ : ContDiffAt ℝ ((r : ℕ) : ℕ∞ω) Φ (z₀, σStar z₀) := contDiffAt_gradient_uncurry hE
  have hpn : ((r : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hΦ_d : DifferentiableAt ℝ Φ (z₀, σStar z₀) := hΦ.differentiableAt hpn
  have hinr : fderiv ℝ Φ (z₀, σStar z₀) ∘L ContinuousLinearMap.inr ℝ E_Z E_S =
      hessianOperator (fun σ ↦ E_loc (z₀, σ)) (σStar z₀) := by
    rw [← fderiv_gradient]
    exact (HasFDerivAt.comp (g := Φ) (f := fun σ ↦ (z₀, σ)) (σStar z₀)
      hΦ_d.hasFDerivAt (hasFDerivAt_prodMk_right z₀ (σStar z₀))).fderiv.symm
  have hinl : fderiv ℝ Φ (z₀, σStar z₀) ∘L ContinuousLinearMap.inl ℝ E_Z E_S =
      fderiv ℝ (fun z ↦ ∇ (fun σ ↦ E_loc (z, σ)) (σStar z₀)) z₀ :=
    (HasFDerivAt.comp (g := Φ) (f := fun z ↦ (z, σStar z₀)) z₀
      hΦ_d.hasFDerivAt (hasFDerivAt_prodMk_left z₀ (σStar z₀))).fderiv.symm
  have hInv : (fderiv ℝ Φ (z₀, σStar z₀) ∘L ContinuousLinearMap.inr ℝ E_Z E_S).IsInvertible := by
    rw [hinr]; exact isInvertible_of_posDef hPos
  have hEqImp : hΦ.implicitFunction hpn hInv =ᶠ[𝓝 z₀] σStar := by
    have hStat₀ : Φ (z₀, σStar z₀) = 0 := gradient_eq_zero_iff.mpr hStat.self_of_nhds
    filter_upwards [(continuousAt_id.prodMk hCont).eventually
      (hΦ.eventually_apply_eq_iff_implicitFunction hpn hInv), hStat] with z hz_iff hz_stat
    exact hz_iff.mp (by rw [hStat₀]; exact gradient_eq_zero_iff.mpr hz_stat)
  refine ⟨(hΦ.contDiffAt_implicitFunction hpn hInv).congr_of_eventuallyEq hEqImp.symm, ?_⟩
  have hStrict : HasStrictFDerivAt (hΦ.implicitFunction hpn hInv)
      (-(hessianOperator (fun σ ↦ E_loc (z₀, σ)) (σStar z₀)).inverse ∘L
        fderiv ℝ (fun z ↦ ∇ (fun σ ↦ E_loc (z, σ)) (σStar z₀)) z₀) z₀ := by
    simpa [hinr, hinl] using hΦ.hasStrictFDerivAt_implicitFunction hpn hInv
  exact hStrict.congr_of_eventuallyEq hEqImp

/-- Global manifold $C^r$ smoothness of the unique global minimizer section on smooth boundaryless
finite-dimensional manifolds $M_Y$ and $M_S$. -/
theorem contMDiffOn_minimizer_manifold {dY dS m : ℕ}
    {M_Y : Type*} [TopologicalSpace M_Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin dY)) M_Y] [IsManifold (𝓡 dY) ∞ M_Y]
    {M_S : Type*} [TopologicalSpace M_S]
    [ChartedSpace (EuclideanSpace ℝ (Fin dS)) M_S] [IsManifold (𝓡 dS) ∞ M_S]
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) {r : ℕ} (hr : 2 ≤ r)
    {E : (M_Y × (Fin m → ℝ)) × M_S → ℝ} {σStar : M_Y × (Fin m → ℝ) → M_S}
    (hE : ContMDiffOn (((𝓡 dY).prod 𝓘(ℝ, Fin m → ℝ)).prod (𝓡 dS)) 𝓘(ℝ, ℝ)
      ((r + 1 : ℕ) : ℕ∞ω) E ((Set.univ ×ˢ U) ×ˢ Set.univ))
    (hInf : IsLocallyUniformlyInfCompact (fun p : (M_Y × ↥U) × M_S ↦ E ((p.1.1, p.1.2.1), p.2)))
    (hMin : ∀ y : M_Y, ∀ u ∈ U, ∀ σ : M_S, E ((y, u), σStar (y, u)) ≤ E ((y, u), σ))
    (hUniq : ∀ y : M_Y, ∀ u ∈ U, ∀ σ : M_S,
      E ((y, u), σ) ≤ E ((y, u), σStar (y, u)) → σ = σStar (y, u))
    (hPos : ∀ y : M_Y, ∀ u ∈ U,
      let eS := chartAt (EuclideanSpace ℝ (Fin dS)) (σStar (y, u))
      ∀ v : EuclideanSpace ℝ (Fin dS), v ≠ 0 →
        0 < ⟪v, hessianOperator (fun s ↦ E ((y, u), eS.symm s)) (eS (σStar (y, u))) v⟫) :
    ContMDiffOn ((𝓡 dY).prod 𝓘(ℝ, Fin m → ℝ)) (𝓡 dS) ((r : ℕ) : ℕ∞ω) σStar (Set.univ ×ˢ U) := by
  intro z₀ hz₀
  have hOpenZU : IsOpen (Set.univ ×ˢ U : Set (M_Y × (Fin m → ℝ))) := isOpen_univ.prod hU
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hContAt : ContinuousAt σStar z₀ := by
    let eY := chartAt (EuclideanSpace ℝ (Fin dY)) z₀.1
    rcases exists_compact_subset eY.open_target (eY.map_source (mem_chart_source _ z₀.1)) with
      ⟨KY₀, hKY₀, hyKY₀, hKY₀sub⟩
    rcases exists_compact_subset hU hz₀.2 with ⟨KU, hKU, huKU, hKUsub⟩
    have hKY_nhds : eY.symm '' KY₀ ∈ 𝓝 z₀.1 := by
      filter_upwards [eY.open_source.mem_nhds (mem_chart_source _ z₀.1),
        (eY.continuousAt (mem_chart_source _ z₀.1)).preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp hyKY₀)] with y hys hyK using ⟨eY y, hyK, eY.left_inv hys⟩
    have hKU_sub : IsCompact (Subtype.val ⁻¹' KU : Set ↥U) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hKU (by simpa using hKUsub)
    let c : ℝ := E (z₀, σStar z₀) + 1
    have hE_at : ∀ σ : M_S, ContinuousAt E (z₀, σ) :=
      fun _ ↦ hE.continuousOn.continuousAt ((hOpenZU.prod isOpen_univ).mem_nhds ⟨hz₀, trivial⟩)
    have hlt : ∀ᶠ z in 𝓝 z₀, E (z, σStar z₀) < c :=
      (ContinuousAt.comp (g := E) (f := fun z ↦ (z, σStar z₀)) (hE_at (σStar z₀))
        (continuousAt_id.prodMk continuousAt_const)).eventually
        (gt_mem_nhds (by dsimp [c]; linarith))
    refine tendsto_minimizer_of_compact_trap (Z_set := Set.univ ×ˢ U) (S_set := Set.univ)
      (hOpenZU.mem_nhds hz₀) hz₀ (subset_univ _)
      (hInf ((eY.symm '' KY₀) ×ˢ (Subtype.val ⁻¹' KU))
        ((hKY₀.image_of_continuousOn (eY.continuousOn_symm.mono hKY₀sub)).prod hKU_sub) c) ?_
      (fun σ _ ↦ hE_at σ) (mapsTo_univ _ _) (fun z hz σ _ ↦ hMin z.1 z.2 hz.2 σ)
      (fun z hz σ _ ↦ hUniq z.1 z.2 hz.2 σ)
    filter_upwards [prod_mem_nhds hKY_nhds (mem_interior_iff_mem_nhds.mp huKU), hlt] with z hzK hzc
    exact subset_closure ⟨(z.1, ⟨z.2, hKUsub hzK.2⟩), ⟨hzK.1, hzK.2⟩,
      (hMin z.1 z.2 (hKUsub hzK.2) (σStar z₀)).trans hzc.le⟩
  rw [contMDiffAt_iff]; refine ⟨hContAt, ?_⟩
  let I_Z := (𝓡 dY).prod 𝓘(ℝ, Fin m → ℝ); let I_S := 𝓡 dS
  rw [I_Z.range_eq_univ, contDiffWithinAt_univ]
  let zc₀ := extChartAt I_Z z₀ z₀; let eS := chartAt (EuclideanSpace ℝ (Fin dS)) (σStar z₀)
  let σ_loc := extChartAt I_S (σStar z₀) ∘ σStar ∘ (extChartAt I_Z z₀).symm
  let E_loc : ((EuclideanSpace ℝ (Fin dY) × (Fin m → ℝ)) × EuclideanSpace ℝ (Fin dS)) → ℝ :=
    fun p ↦ E ((extChartAt I_Z z₀).symm p.1, (extChartAt I_S (σStar z₀)).symm p.2)
  have hzc₀_inv : (extChartAt I_Z z₀).symm zc₀ = z₀ :=
    (extChartAt I_Z z₀).left_inv (mem_extChartAt_source z₀)
  have hσc₀ : σ_loc zc₀ = extChartAt I_S (σStar z₀) (σStar z₀) := by
    dsimp only [σ_loc, Function.comp_apply]; rw [hzc₀_inv]
  have hσc₀_inv : (extChartAt I_S (σStar z₀)).symm (σ_loc zc₀) = σStar z₀ := by
    rw [hσc₀]; exact (extChartAt I_S (σStar z₀)).left_inv (mem_extChartAt_source (σStar z₀))
  have hE_loc : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) E_loc (zc₀, σ_loc zc₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have hExtZ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dY) × (Fin m → ℝ)) I_Z ∞
        (extChartAt I_Z z₀).symm zc₀ := by
      rw [← contMDiffWithinAt_univ, ← I_Z.range_eq_univ]
      exact contMDiffWithinAt_extChartAt_symm_range z₀ (mem_extChartAt_target z₀)
    have hExtS : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dS)) I_S ∞
        (extChartAt I_S (σStar z₀)).symm (σ_loc zc₀) := by
      rw [hσc₀, ← contMDiffWithinAt_univ, ← I_S.range_eq_univ]
      exact contMDiffWithinAt_extChartAt_symm_range (σStar z₀) (mem_extChartAt_target (σStar z₀))
    have hE_at : ContMDiffAt (I_Z.prod I_S) 𝓘(ℝ, ℝ) ((r + 1 : ℕ) : ℕ∞ω) E
        ((extChartAt I_Z z₀).symm zc₀, (extChartAt I_S (σStar z₀)).symm (σ_loc zc₀)) := by
      rw [hzc₀_inv, hσc₀_inv]
      exact hE.contMDiffAt ((hOpenZU.prod isOpen_univ).mem_nhds ⟨hz₀, trivial⟩)
    exact ContMDiffAt.comp (zc₀, σ_loc zc₀) hE_at
      ((ContMDiffAt.comp (zc₀, σ_loc zc₀) (hExtZ.of_le (WithTop.coe_le_coe.mpr le_top))
        contDiffAt_fst.contMDiffAt).prodMk
        (ContMDiffAt.comp (zc₀, σ_loc zc₀) (hExtS.of_le (WithTop.coe_le_coe.mpr le_top))
          contDiffAt_snd.contMDiffAt))
  have hc1 : ContinuousAt (extChartAt I_Z z₀).symm zc₀ := continuousAt_extChartAt_symm z₀
  have hc2 : ContinuousAt (σStar ∘ (extChartAt I_Z z₀).symm) zc₀ :=
    ContinuousAt.comp (by rw [hzc₀_inv]; exact hContAt) hc1
  have hCont_loc : ContinuousAt σ_loc zc₀ :=
    ContinuousAt.comp (by
      simp only [Function.comp_apply, hzc₀_inv]; exact continuousAt_extChartAt _) hc2
  have hStat_loc : ∀ᶠ zc in 𝓝 zc₀, fderiv ℝ (fun s ↦ E_loc (zc, s)) (σ_loc zc) = 0 := by
    filter_upwards [hc1.preimage_mem_nhds (by rw [hzc₀_inv]; exact hOpenZU.mem_nhds hz₀),
      hc2.preimage_mem_nhds (by
        simp only [Function.comp_apply, hzc₀_inv]
        exact extChartAt_source_mem_nhds (I := I_S) (σStar z₀))] with zc hzc2 hzc3
    refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun _ ↦ ?_)
    dsimp only [E_loc, σ_loc, Function.comp_apply]
    have hinv_s : (extChartAt I_S (σStar z₀)).symm
        ((extChartAt I_S (σStar z₀)) (σStar ((extChartAt I_Z z₀).symm zc))) =
        σStar ((extChartAt I_Z z₀).symm zc) := (extChartAt I_S (σStar z₀)).left_inv hzc3
    rw [hinv_s]; exact hMin _ _ hzc2.2 _
  have hPos_loc : ∀ v : EuclideanSpace ℝ (Fin dS), v ≠ 0 →
      0 < ⟪v, hessianOperator (fun s ↦ E_loc (zc₀, s)) (σ_loc zc₀) v⟫ := fun v hv ↦ by
    have hsl : (fun s ↦ E_loc (zc₀, s)) = (fun s ↦ E (z₀, eS.symm s)) := by
      ext s; dsimp only [E_loc]; rw [hzc₀_inv]; simp [I_S, eS]
    have hpt : σ_loc zc₀ = eS (σStar z₀) := by rw [hσc₀]; simp [I_S, eS]
    rw [hsl, hpt]; exact hPos z₀.1 z₀.2 hz₀.2 v hv
  exact (contDiffAt_and_fderiv_of_stationary (by omega) hE_loc hCont_loc hStat_loc hPos_loc).1

/-- Regular hidden-relaxation hypotheses on open domains `Y_set`, `S_set`, and `U` containing
$[0, 1]^m$, at smoothness order $r \ge 2$. -/
structure IsRegularHiddenRelaxation {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    (Y_set : Set E_Y) (S_set : Set E_S) (U : Set (Fin m → ℝ)) (r : ℕ)
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (σStar : E_Y × (Fin m → ℝ) → E_S) : Prop where
  /-- Openness of the visible coordinate domain. -/
  isOpen_Y : IsOpen Y_set
  /-- Openness of the hidden coordinate domain. -/
  isOpen_S : IsOpen S_set
  /-- Openness of the continuous intervention domain. -/
  isOpen_U : IsOpen U
  /-- Containment of $[0, 1]^m$ inside `U`. -/
  closedUnitCube_subset_U : closedUnitCube m ⊆ U
  /-- Regularity order satisfies $r \ge 2$. -/
  two_le_r : 2 ≤ r
  /-- Joint $C^{r+1}$ smoothness of the unreduced energy. -/
  contDiffOn_E : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
    (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((Y_set ×ˢ U) ×ˢ S_set)
  /-- Local uniform inf-compactness of fiber sublevel unions. -/
  infCompact : IsLocallyUniformlyInfCompactOn (Y_set ×ˢ U) S_set (fun z σ ↦ E z.1 σ z.2)
  /-- The minimizing section maps $Y_{\mathrm{set}} \times U$ into `S_set`. -/
  mapsTo_σStar : MapsTo σStar (Y_set ×ˢ U) S_set
  /-- Fiberwise global optimality of `σStar z` over `S_set`. -/
  isMinimizer : ∀ z ∈ Y_set ×ˢ U, ∀ σ ∈ S_set, E z.1 (σStar z) z.2 ≤ E z.1 σ z.2
  /-- Uniqueness of the fiberwise minimizer `σStar z` over `S_set`. -/
  uniqueMinimizer : ∀ z ∈ Y_set ×ˢ U, ∀ σ ∈ S_set,
    E z.1 σ z.2 ≤ E z.1 (σStar z) z.2 → σ = σStar z
  /-- Positive definiteness of the vertical Hessian operator along `σStar`. -/
  posDef_hessian : ∀ z ∈ Y_set ×ˢ U, ∀ v : E_S, v ≠ 0 →
    0 < ⟪v, hessianHidden E z.1 (σStar z) z.2 v⟫

namespace IsRegularHiddenRelaxation

variable {E_Y E_S : Type*} {m : ℕ}
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {Y_set : Set E_Y} {S_set : Set E_S} {U : Set (Fin m → ℝ)} {r : ℕ}
  {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}

/-- Openness of $Y_{\mathrm{set}} \times U$. -/
theorem isOpen_param (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar) :
    IsOpen (Y_set ×ˢ U) := h.isOpen_Y.prod h.isOpen_U

/-- Continuity of `σStar` at $z \in Y_{\mathrm{set}} \times U$. -/
theorem continuousAt_minimizer (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) : ContinuousAt σStar z :=
  continuousAt_uniqueMinimizer_of_locallyUniformlyInfCompactOn h.isOpen_param h.isOpen_S
    h.contDiffOn_E.continuousOn h.infCompact h.mapsTo_σStar h.isMinimizer h.uniqueMinimizer hz

/-- Global continuity of `σStar` on $Y_{\mathrm{set}} \times U$. -/
theorem continuousOn_minimizer (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar) :
    ContinuousOn σStar (Y_set ×ˢ U) :=
  fun _ hz ↦ (h.continuousAt_minimizer hz).continuousWithinAt

/-- Interior stationarity $D_\sigma E(y, \sigma_\star(y, u), u) = 0$. -/
theorem fderiv_hidden_eq_zero (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    fderiv ℝ (fun σ ↦ E z.1 σ z.2) (σStar z) = 0 := by
  refine IsLocalMin.fderiv_eq_zero ?_
  filter_upwards [h.isOpen_S.mem_nhds (h.mapsTo_σStar hz)] with σ hσ using h.isMinimizer z hz σ hσ

/-- Vanishing of `gradHidden` along `σStar`. -/
theorem gradHidden_eq_zero (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    gradHidden E z.1 (σStar z) z.2 = 0 :=
  gradient_eq_zero_iff.mpr (h.fderiv_hidden_eq_zero hz)

/-- Pointwise $C^{r+1}$ smoothness of `E` at $(z, \sigma_\star(z))$. -/
theorem contDiffAt_E_at_minimizer (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) (z, σStar z) :=
  h.contDiffOn_E.contDiffAt ((h.isOpen_param.prod h.isOpen_S).mem_nhds ⟨hz, h.mapsTo_σStar hz⟩)

/-- Invertibility of $H(y, u)$ at $z \in Y_{\mathrm{set}} \times U$. -/
theorem isInvertible_hessianHidden (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    (hessianHidden E z.1 (σStar z) z.2).IsInvertible :=
  isInvertible_of_posDef (h.posDef_hessian z hz)

/-- Symmetry and positive definiteness of $H(y, u)^{-1}$. -/
theorem symm_and_posDef_hessianHidden_inverse
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    (∀ u v : E_S, ⟪(hessianHidden E z.1 (σStar z) z.2).inverse u, v⟫ =
        ⟪u, (hessianHidden E z.1 (σStar z) z.2).inverse v⟫) ∧
      (∀ w : E_S, w ≠ 0 → 0 < ⟪w, (hessianHidden E z.1 (σStar z) z.2).inverse w⟫) := by
  have hE2 : ContDiffAt ℝ 2 (fun σ ↦ E z.1 σ z.2) (σStar z) :=
    ((h.contDiffAt_E_at_minimizer hz).comp (σStar z) (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by exact_mod_cast (by linarith [h.two_le_r] : (2 : ℕ) ≤ r + 1))
  have hsym : ∀ u v : E_S,
      ⟪hessianOperator (fun σ ↦ E z.1 σ z.2) (σStar z) u, v⟫ =
        ⟪u, hessianOperator (fun σ ↦ E z.1 σ z.2) (σStar z) v⟫ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hE2.isSelfAdjoint_hessianOperator)
  exact inverse_symm_and_posDef hsym (h.posDef_hessian z hz)

/-- Pointwise $C^r$ smoothness and strict derivative of `σStar`. -/
theorem contDiffAt_and_strictFDeriv_minimizer
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    ContDiffAt ℝ ((r : ℕ) : ℕ∞ω) σStar z ∧
      HasStrictFDerivAt σStar
        (-(hessianHidden E z.1 (σStar z) z.2).inverse ∘L
          mixedHiddenParam E z.1 (σStar z) z.2) z := by
  have hres := contDiffAt_and_fderiv_of_stationary
    (E_loc := fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2)
    (σStar := σStar) (z₀ := z) (by linarith [h.two_le_r]) (h.contDiffAt_E_at_minimizer hz)
    (h.continuousAt_minimizer hz)
    (Filter.eventually_of_mem (h.isOpen_param.mem_nhds hz) fun _ hz' ↦ h.fderiv_hidden_eq_zero hz')
    (h.posDef_hessian z hz)
  simpa only [hessianHidden_apply, mixedHiddenParam_def, gradHidden_apply] using hres

/-- Pointwise $C^r$ smoothness of `σStar` at $z \in Y_{\mathrm{set}} \times U$. -/
theorem contDiffAt_minimizer (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) : ContDiffAt ℝ ((r : ℕ) : ℕ∞ω) σStar z :=
  (h.contDiffAt_and_strictFDeriv_minimizer hz).1

/-- Global $C^r$ smoothness of `σStar` on $Y_{\mathrm{set}} \times U$. -/
theorem contDiffOn_minimizer (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar) :
    ContDiffOn ℝ ((r : ℕ) : ℕ∞ω) σStar (Y_set ×ˢ U) :=
  fun _ hz ↦ (h.contDiffAt_minimizer hz).contDiffWithinAt

/-- Hidden-response law $D_{(y,u)} \sigma_\star = -H(y, u)^{-1} E_{\sigma(y,u)}$. -/
theorem fderiv_minimizer (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) :
    fderiv ℝ σStar z =
      -(hessianHidden E z.1 (σStar z) z.2).inverse ∘L mixedHiddenParam E z.1 (σStar z) z.2 :=
  (h.contDiffAt_and_strictFDeriv_minimizer hz).2.hasFDerivAt.fderiv

end IsRegularHiddenRelaxation

end Papers.arxiv_2607_07206
