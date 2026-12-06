module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Gong, Dekui Peng, "Cofinal types of
   topological groups", arXiv:2605.25445, https://arxiv.org/abs/2605.25445. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.RevInclusionDedekind
public import PaperLib.Order.Filter.TukeyTop
public import PaperLib.Order.Filter.Tukey.Additivity
public import PaperLib.Topology.Algebra.Group.FreeUniformTopological
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Topology.UniformSpace.DiscreteUniformity
public import Papers.arxiv_2605_25445.FreeUniformAbelian
public import Papers.arxiv_2605_25445.PrecompactUniformWeight
public import Papers.arxiv_2605_25445.UniformCoveringTrees

import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.UniformFilterBasis
import Mathlib.Topology.UniformSpace.Separation

/-!
# Cofinal Type of Free Uniform Topological Groups

This module formalizes the main theorem (`Theorem \ref{main}`, `CofTypeTopG_revised.tex:931–1036`),
its supporting claims (`Claim \ref{c0}`, `CofTypeTopG_revised.tex:955–969`, and `Claim \ref{c2}`,
`CofTypeTopG_revised.tex:977–1010`), and the countable-base Nickolas–Tkachenko character and Tukey
theorems (`CofTypeTopG_revised.tex:823–850`) for the free uniform topological group
$F(X, \mathcal{U})$:

1. **$\tau$-Precompact Uniform Spaces (`IsTauPrecompactUniformSpace`,
   `CofTypeTopG_revised.tex:922–929`)**: a uniform space $(X, \mathcal{U})$ is $\tau$-precompact
   if every entourage $U \in \mathcal{U}$ admits a subset $A \subseteq X$ with $|A| < \tau$ whose
   $U$-balls cover $X$, together with the $T_0$ characterization
   $\mathrm{cof}(\mathcal{U}) \neq 1 \leftrightarrow \neg \mathrm{DiscreteUniformity}(X)$
   (`CofTypeTopG_revised.tex:828, 932`).
2. **Main Theorem (`\label{main}`, `CofTypeTopG_revised.tex:931–1036`)**: for every non-discrete
   uniform space $(X, \mathcal{U})$ that is $\mathrm{add}(\mathcal{U})$-precompact,
   $$
     \mathcal{N}_e(F(X, \mathcal{U})) =_T \mathcal{U}^\omega.
   $$
   The proof constructs the $\mathrm{add}(\mathcal{U})$-small uniform-cover poset $\Gamma$
   (`UniformCoverPoset`) with $\Gamma =_T \mathcal{U}$ (`Claim \ref{c0}`), characterizes neat
   trees $\mathrm{NT} \cong \Gamma^\omega$, and proves that $\{O_P : P \in \mathrm{NT}^\omega\}$
   forms a local base at $e \in F(X, \mathcal{U})$ (`Claim \ref{c2}`).
3. **Nickolas–Tkachenko Countable-Base Theorems (`CofTypeTopG_revised.tex:823–850`)**: for every
   $\omega$-narrow ($\aleph_1$-precompact) uniform space $(X, \mathcal{U})$, if
   $\mathrm{cof}(\mathcal{U}) \le \aleph_0$ then $\chi(F(X, \mathcal{U})) \le \mathfrak{d}$ with
   equality whenever $\mathrm{cof}(\mathcal{U}) \neq 1$, and if $\mathcal{U} =_T \omega$ then
   $\mathcal{N}_e(F(X, \mathcal{U})) =_T \omega^\omega$.

## Main declarations

- `Papers.arxiv_2605_25445.IsTauPrecompactUniformSpace`,
  `Papers.arxiv_2605_25445.isTauPrecompactUniformSpace_def`,
  `Papers.arxiv_2605_25445.isTauPrecompactUniformSpace_iff`,
  `Papers.arxiv_2605_25445.IsTauPrecompactUniformSpace.mono`,
  `Papers.arxiv_2605_25445.isPrecompactUniformSpace_iff_isTauPrecompact_aleph0`
- `Papers.arxiv_2605_25445.cof_uniformity_eq_one_iff_discreteUniformity`,
  `Papers.arxiv_2605_25445.cof_uniformity_ne_one_iff_not_discreteUniformity`
- `Papers.arxiv_2605_25445.UniformCoverPoset`,
  `Papers.arxiv_2605_25445.claim_c0_uniformCoverPoset_tukeyEquiv_uniformity`,
  `Papers.arxiv_2605_25445.claim_c2_exists_neatTree_localBase`
- `Papers.arxiv_2605_25445.freeUniformTopologicalGroup_nhds_one_tukeyEquiv_uniformity_pow`,
  `freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_not_discreteUniformity`
- `Papers.arxiv_2605_25445.nickolas_tkachenko_freeUniformTopologicalGroup_nhds_one_tukeyEquiv`,
  `Papers.arxiv_2605_25445.pointCharacter_freeUniformTopologicalGroup_le_dominatingNumber`

## Source correspondence

In `CofTypeTopG_revised.tex` (`arXiv:2605.25445` v2):

- Nickolas–Tkachenko character bound (`\cite[Lemma 3.9]{NT}`,
  `CofTypeTopG_revised.tex:823–828`):
  `pointCharacter_freeUniformTopologicalGroup_le_dominatingNumber`,
  `cof_uniformity_ne_one_iff_not_discreteUniformity`.
- Theorem (Nickolas–Tkachenko, `CofTypeTopG_revised.tex:830–850`):
  `nickolas_tkachenko_freeUniformTopologicalGroup_nhds_one_tukeyEquiv`.
- Definition (`CofTypeTopG_revised.tex:922–929`): `IsTauPrecompactUniformSpace`,
  `isPrecompactUniformSpace_iff_isTauPrecompact_aleph0`.
- Poset $\Gamma$ and `Claim \ref{c0}` (`CofTypeTopG_revised.tex:949–969`): `UniformCoverPoset`,
  `claim_c0_uniformCoverPoset_tukeyEquiv_uniformity`.
- Neat trees and `Claim \ref{c2}` (`CofTypeTopG_revised.tex:971–1010`):
  `claim_c2_exists_neatTree_localBase`.
- Theorem `main` (`\label{main}`, `CofTypeTopG_revised.tex:931–1036`):
  `freeUniformTopologicalGroup_nhds_one_tukeyEquiv_uniformity_pow`,
  `freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_not_discreteUniformity`.

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

open Filter Order PaperLib PaperLib.Order PaperLib.UniformSpace Set Topology UniformSpace Uniformity
open scoped Cardinal Ordinal Pointwise SetRel Uniformity

namespace Papers.arxiv_2605_25445

universe u

/-! ### $\tau$-precompactness and non-discrete uniformities -/

section TauPrecompact

/-- A uniform space `(X, 𝒰)` is *`τ`-precompact* if for every entourage `U ∈ uniformity X`,
there exists a subset `A : Set X` with `#A < τ` whose `U`-balls cover `X`. -/
def IsTauPrecompactUniformSpace (τ : Cardinal.{u}) (X : Type u) [UniformSpace X] : Prop :=
  ∀ U ∈ uniformity X, ∃ A : Set X, #A < τ ∧
    (⋃ a ∈ A, {y : X | (a, y) ∈ U}) = Set.univ

/-- Definitional equality for `IsTauPrecompactUniformSpace`. -/
lemma isTauPrecompactUniformSpace_def (τ : Cardinal.{u}) (X : Type u) [UniformSpace X] :
    IsTauPrecompactUniformSpace τ X =
      ∀ U ∈ uniformity X, ∃ A : Set X, #A < τ ∧
        (⋃ a ∈ A, {y : X | (a, y) ∈ U}) = Set.univ := by rfl

/-- Pointwise characterization of `IsTauPrecompactUniformSpace`. -/
@[simp, grind =]
theorem isTauPrecompactUniformSpace_iff {τ : Cardinal.{u}} {X : Type u} [UniformSpace X] :
    IsTauPrecompactUniformSpace τ X ↔
      ∀ U ∈ uniformity X, ∃ A : Set X, #A < τ ∧
        (⋃ a ∈ A, {y : X | (a, y) ∈ U}) = Set.univ := by rfl

/-- Monotonicity of `IsTauPrecompactUniformSpace` in the cardinal bound `τ`. -/
theorem IsTauPrecompactUniformSpace.mono {τ₁ τ₂ : Cardinal.{u}} {X : Type u} [UniformSpace X]
    (h : IsTauPrecompactUniformSpace τ₁ X) (hle : τ₁ ≤ τ₂) :
    IsTauPrecompactUniformSpace τ₂ X := fun U hU ↦
  let ⟨A, hA, hcov⟩ := h U hU
  ⟨A, hA.trans_le hle, hcov⟩

/-- Precompactness (`IsPrecompactUniformSpace X`) is equivalent to `ℵ₀`-precompactness. -/
theorem isPrecompactUniformSpace_iff_isTauPrecompact_aleph0 (X : Type u) [UniformSpace X] :
    IsPrecompactUniformSpace X ↔ IsTauPrecompactUniformSpace ℵ₀ X := by
  classical
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases h U hU with ⟨s, hs⟩
    refine ⟨(s : Set X), Cardinal.lt_aleph0_iff_set_finite.mpr s.finite_toSet, ?_⟩
    simpa using hs
  · rcases h U hU with ⟨A, hA, hcov⟩
    have hfin : A.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hA
    refine ⟨hfin.toFinset, ?_⟩
    simpa using hcov

/-- For a `T₀` uniform space, the uniformity has cofinality `1` if and only if it is the discrete
uniformity. -/
theorem cof_uniformity_eq_one_iff_discreteUniformity (X : Type u) [UniformSpace X] [T0Space X] :
    Order.cof (uniformity X).RevInclusionPoset = 1 ↔ DiscreteUniformity X := by
  rw [Order.cof_eq_one_iff, discreteUniformity_iff_setRelId_mem_uniformity]
  refine ⟨fun ⟨U₀, hU₀⟩ ↦ ?_, fun hid ↦ ⟨Filter.RevInclusionPoset.ofMem SetRel.id hid, ?_⟩⟩
  · refine Filter.mem_of_superset U₀.elem.2 ?_
    rintro ⟨x, y⟩ hxy
    exact t0Space_iff_uniformity.mp ‹T0Space X› x y fun V hV ↦
      hU₀ (Filter.RevInclusionPoset.ofMem V hV) hxy
  · intro U
    rintro ⟨x, y⟩ (rfl : x = y)
    exact refl_mem_uniformity U.elem.2

/-- For a `T₀` uniform space, the uniformity has cofinality different from `1` if and only if it
is non-discrete. -/
theorem cof_uniformity_ne_one_iff_not_discreteUniformity
    (X : Type u) [UniformSpace X] [T0Space X] :
    Order.cof (uniformity X).RevInclusionPoset ≠ 1 ↔ ¬ DiscreteUniformity X :=
  not_congr (cof_uniformity_eq_one_iff_discreteUniformity X)

end TauPrecompact

/-! ### Abelianization quotient reduction -/

section AbelianizationReduction

private lemma tukeyGe_freeUniformTopologicalGroup_freeUniformAbelian
    (X : Type u) [UniformSpace X] :
    Order.TukeyGe (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
      (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset := by
  let F := FreeUniformTopologicalGroup X
  let φ := FreeUniformTopologicalGroup.toFreeUniformAbelian X
  let img : Set (FreeUniformTopologicalGroup X) → Set (FreeUniformAbelianTopologicalGroup X) :=
    fun V ↦ Multiplicative.toAdd '' (φ '' V)
  have himg_open : ∀ V ∈ nhds (1 : FreeUniformTopologicalGroup X),
      img V ∈ nhds (0 : FreeUniformAbelianTopologicalGroup X) := by
    let B : AddGroupFilterBasis (FreeUniformAbelianTopologicalGroup X) :=
      { sets := Set.range fun V : (nhds (1 : F)).RevInclusionPoset ↦ img V.elem.1
        nonempty := ⟨img Set.univ, ⟨⊥, rfl⟩⟩
        inter_sets := by
          rintro _ _ ⟨V₁, rfl⟩ ⟨V₂, rfl⟩
          refine ⟨img (V₁.elem.1 ∩ V₂.elem.1),
            ⟨Filter.RevInclusionPoset.ofMem (V₁.elem.1 ∩ V₂.elem.1)
              (Filter.inter_mem V₁.elem.2 V₂.elem.2), rfl⟩, ?_⟩
          rintro _ ⟨_, ⟨g, ⟨hg₁, hg₂⟩, rfl⟩, rfl⟩
          exact ⟨⟨φ g, ⟨g, hg₁, rfl⟩, rfl⟩, ⟨φ g, ⟨g, hg₂, rfl⟩, rfl⟩⟩
        zero' := by
          rintro _ ⟨V, rfl⟩
          exact ⟨1, ⟨1, mem_of_mem_nhds V.elem.2, map_one φ⟩, rfl⟩
        add' := by
          rintro _ ⟨V, rfl⟩
          rcases exists_open_nhds_one_mul_subset V.elem.2 with ⟨W, hWo, h1W, hWW⟩
          refine ⟨img W, ⟨Filter.RevInclusionPoset.ofMem W (hWo.mem_nhds h1W), rfl⟩, ?_⟩
          rintro _ ⟨_, ⟨_, ⟨g₁, hg₁, rfl⟩, rfl⟩, _, ⟨_, ⟨g₂, hg₂, rfl⟩, rfl⟩, rfl⟩
          refine ⟨φ (g₁ * g₂), ⟨g₁ * g₂, hWW (Set.mul_mem_mul hg₁ hg₂), rfl⟩, ?_⟩
          rw [map_mul]; rfl
        neg' := by
          rintro _ ⟨V, rfl⟩
          have hVinv : (fun g : F ↦ g⁻¹) ⁻¹' V.elem.1 ∈ nhds (1 : F) :=
            continuous_inv.continuousAt.preimage_mem_nhds (by rw [inv_one]; exact V.elem.2)
          refine ⟨img ((fun g : F ↦ g⁻¹) ⁻¹' V.elem.1),
            ⟨Filter.RevInclusionPoset.ofMem _ hVinv, rfl⟩, ?_⟩
          rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          refine ⟨φ g⁻¹, ⟨g⁻¹, hg, rfl⟩, ?_⟩
          rw [map_inv]; rfl
        conj' := by
          rintro x U ⟨V, rfl⟩
          refine ⟨img V.elem.1, ⟨V, rfl⟩, fun y hy ↦ ?_⟩
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hy }
    let tB : TopologicalSpace (FreeUniformAbelianTopologicalGroup X) := B.topology
    have htB : @IsTopologicalAddGroup (FreeUniformAbelianTopologicalGroup X) tB _ :=
      B.isTopologicalAddGroup
    have hnhds : @nhds (FreeUniformAbelianTopologicalGroup X) tB 0 = B.toFilterBasis.filter :=
      B.nhds_zero_eq
    have hof_uc : @UniformContinuous X (FreeUniformAbelianTopologicalGroup X) ‹UniformSpace X›
        (@IsTopologicalAddGroup.twoSidedUniformSpace (FreeUniformAbelianTopologicalGroup X)
          _ tB htB) FreeUniformAbelianTopologicalGroup.of := by
      refine Filter.tendsto_def.mpr fun s hs ↦ ?_
      rcases (@IsTopologicalAddGroup.mem_uniformity_twoSided_iff
        (FreeUniformAbelianTopologicalGroup X) _ tB htB s).mp hs with ⟨U, hU, hUs⟩
      rcases B.toFilterBasis.mem_filter_iff.mp (hnhds ▸ hU) with ⟨_, ⟨V, rfl⟩, hVU⟩
      have htwo := (IsTopologicalGroup.mem_uniformity_twoSided_iff (G := F)).mpr
        ⟨V.elem.1, V.elem.2, Set.Subset.rfl⟩
      refine Filter.mem_of_superset (FreeUniformTopologicalGroup.uniformContinuous_of htwo) ?_
      rintro ⟨x, y⟩ ⟨h1, h2⟩
      apply hUs
      have hmem1 : -FreeUniformAbelianTopologicalGroup.of x +
          FreeUniformAbelianTopologicalGroup.of y ∈ img V.elem.1 := by
        refine ⟨φ ((FreeUniformTopologicalGroup.of x)⁻¹ * FreeUniformTopologicalGroup.of y),
          ⟨_, h1, rfl⟩, ?_⟩
        rw [map_mul, map_inv, FreeUniformTopologicalGroup.toFreeUniformAbelian_of,
          FreeUniformTopologicalGroup.toFreeUniformAbelian_of]; rfl
      have hmem2 : FreeUniformAbelianTopologicalGroup.of y +
          -FreeUniformAbelianTopologicalGroup.of x ∈ img V.elem.1 := by
        refine ⟨φ (FreeUniformTopologicalGroup.of y * (FreeUniformTopologicalGroup.of x)⁻¹),
          ⟨_, h2, rfl⟩, ?_⟩
        rw [map_mul, map_inv, FreeUniformTopologicalGroup.toFreeUniformAbelian_of,
          FreeUniformTopologicalGroup.toFreeUniformAbelian_of]; rfl
      exact ⟨hVU hmem1, hVU hmem2⟩
    have hle : FreeUniformAbelianTopologicalGroup.instTopologicalSpace ≤ tB :=
      FreeUniformAbelianTopologicalGroup.topologicalSpace_le tB htB hof_uc
    intro V hV
    exact nhds_mono hle (hnhds ▸ B.toFilterBasis.mem_filter_of_mem
      ⟨Filter.RevInclusionPoset.ofMem V hV, rfl⟩)
  rw [Filter.tukeyGe_revInclusionPoset_iff_exists_monotone]
  refine ⟨fun V ↦ Filter.RevInclusionPoset.ofMem (img V.elem.1) (himg_open V.elem.1 V.elem.2),
    fun V₁ V₂ hle ↦ ?_, fun W ↦ ?_⟩
  · rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem,
      Filter.RevInclusionPoset.elem_val_ofMem]
    exact Set.image_mono (Set.image_mono (Filter.RevInclusionPoset.le_iff.mp hle))
  · let V : Set F := φ ⁻¹' (Multiplicative.toAdd ⁻¹' W.elem.1)
    have hV : V ∈ nhds (1 : F) :=
      φ.continuous.continuousAt.preimage_mem_nhds (by
        have h1 : φ.toContinuousMap 1 = 1 := map_one φ
        rw [h1]
        exact W.elem.2)
    refine ⟨Filter.RevInclusionPoset.ofMem (img V) (himg_open V hV),
      Set.mem_range_self (Filter.RevInclusionPoset.ofMem V hV), ?_⟩
    rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact hg

end AbelianizationReduction

/-! ### Uniform-cover poset, neat trees, and the main Tukey equivalence -/

section MainTheorem

/-- Poset of entourages of `X` ordered by equality or threefold symmetrized composition refinement
together with reverse inclusion. -/
structure UniformCoverPoset (X : Type u) [UniformSpace X] : Type u where
  /-- The underlying entourage in `(uniformity X).RevInclusionPoset`. -/
  entourage : (uniformity X).RevInclusionPoset

namespace UniformCoverPoset

variable {X : Type u} [UniformSpace X]

/-- Extensionality for `UniformCoverPoset X` via the underlying entourage. -/
@[ext]
theorem ext {U V : UniformCoverPoset X} (h : U.entourage = V.entourage) : U = V := by
  cases U; cases V; cases h; rfl

/-- Partial order on `UniformCoverPoset X` given by equality or threefold symmetrized composition
refinement together with reverse inclusion. -/
scoped instance instPartialOrder : PartialOrder (UniformCoverPoset X) where
  le U V :=
    U = V ∨
      (SetRel.symmetrize V.entourage.elem.1 ○ SetRel.symmetrize V.entourage.elem.1 ○
          SetRel.symmetrize V.entourage.elem.1 ⊆ SetRel.symmetrize U.entourage.elem.1 ∧
        V.entourage.elem.1 ⊆ U.entourage.elem.1)
  le_refl _ := Or.inl rfl
  le_trans U V W hUV hVW := by
    rcases hUV with rfl | ⟨hV3, hVU⟩
    · exact hVW
    rcases hVW with rfl | ⟨hW3, hWV⟩
    · exact Or.inr ⟨hV3, hVU⟩
    have hVs : SetRel.symmetrize V.entourage.elem.1 ∈ uniformity X :=
      symmetrize_mem_uniformity V.entourage.elem.2
    have hWs : SetRel.symmetrize W.entourage.elem.1 ∈ uniformity X :=
      symmetrize_mem_uniformity W.entourage.elem.2
    refine Or.inr ⟨fun p hp ↦ hV3 ?_, hWV.trans hVU⟩
    rcases hp with ⟨b, ⟨a, hpa, hab⟩, hbp⟩
    have hpb : (p.1, b) ∈ SetRel.symmetrize V.entourage.elem.1 :=
      hW3 ⟨b, ⟨a, hpa, hab⟩, refl_mem_uniformity hWs⟩
    exact ⟨b, ⟨b, hpb, refl_mem_uniformity hVs⟩,
      hW3 ⟨b, ⟨b, refl_mem_uniformity hWs, refl_mem_uniformity hWs⟩, hbp⟩⟩
  le_antisymm U V hUV hVU := by
    rcases hUV with rfl | ⟨_, hVU_sub⟩
    · rfl
    rcases hVU with rfl | ⟨_, hUV_sub⟩
    · rfl
    exact ext (Filter.RevInclusionPoset.ext (Set.Subset.antisymm hUV_sub hVU_sub))

/-- Order characterization on `UniformCoverPoset X`. -/
@[simp, grind =]
theorem le_iff {U V : UniformCoverPoset X} :
    U ≤ V ↔
      U = V ∨
        (SetRel.symmetrize V.entourage.elem.1 ○ SetRel.symmetrize V.entourage.elem.1 ○
            SetRel.symmetrize V.entourage.elem.1 ⊆ SetRel.symmetrize U.entourage.elem.1 ∧
          V.entourage.elem.1 ⊆ U.entourage.elem.1) := by rfl

/-- `UniformCoverPoset X` is inhabited by the universal entourage. -/
scoped instance instInhabited : Inhabited (UniformCoverPoset X) := ⟨⟨⊥⟩⟩

end UniformCoverPoset

open scoped UniformCoverPoset

/-- The entourage-indexed uniform-cover poset `UniformCoverPoset X` is Tukey equivalent to
`(uniformity X).RevInclusionPoset`. -/
theorem claim_c0_uniformCoverPoset_tukeyEquiv_uniformity (X : Type u) [UniformSpace X] :
    Order.TukeyEquiv (UniformCoverPoset X) (uniformity X).RevInclusionPoset := by
  rw [Order.tukeyEquiv_iff_tukeyGe]
  refine ⟨?_, ?_⟩
  · refine TukeyGe.of_monotone_isCofinal (φ := fun U : UniformCoverPoset X ↦ U.entourage)
      (fun U V hUV ↦ ?_) (fun W ↦ ⟨W, ⟨⟨W⟩, rfl⟩, le_rfl⟩)
    rcases hUV with rfl | ⟨_, hVU⟩
    · exact le_rfl
    · exact hVU
  · rw [Order.tukeyGe_iff_exists_isTukeyMap]
    refine ⟨fun U : UniformCoverPoset X ↦ U.entourage, fun ℬ ⟨W, hW⟩ ↦ ?_⟩
    rcases comp_mem_uniformity_sets (symmetrize_mem_uniformity W.elem.2) with
      ⟨W₁, hW₁, hW₁_sub⟩
    rcases comp_mem_uniformity_sets hW₁ with ⟨W₂, hW₂, hW₂_sub⟩
    refine ⟨⟨Filter.RevInclusionPoset.ofMem W₂ hW₂⟩, fun U hUℬ ↦ Or.inr ⟨?_, ?_⟩⟩
    · rintro ⟨a, d⟩ ⟨c, ⟨b, hab, hbc⟩, hcd⟩
      have had_W : (a, d) ∈ SetRel.symmetrize W.elem.1 :=
        hW₁_sub ⟨c, hW₂_sub ⟨b, hab.1, hbc.1⟩,
          hW₂_sub ⟨d, hcd.1, refl_mem_uniformity hW₂⟩⟩
      have hWU : W.elem.1 ⊆ U.entourage.elem.1 := hW hUℬ
      exact ⟨hWU had_W.1, hWU had_W.2⟩
    · intro p hp
      have hWU : W.elem.1 ⊆ U.entourage.elem.1 := hW hUℬ
      exact hWU (hW₁_sub ⟨p.1, refl_mem_uniformity hW₁,
        hW₂_sub ⟨p.2, hp, refl_mem_uniformity hW₂⟩⟩).1

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

private lemma setListProd_mono {G : Type*} [Group G] {L₁ L₂ : List (Set G)}
    (hfor : List.Forall₂ (· ⊆ ·) L₁ L₂) : setListProd L₁ ⊆ setListProd L₂ := by
  induction hfor with
  | nil => exact Subset.rfl
  | cons hU _ ih =>
    rintro g ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hU hu, v, ih hv, rfl⟩

private lemma seqProductNeighborhood_mono {X : Type u} [UniformSpace X]
    {P Q : ℕ → UniformCoveringTree X} (hPQ : ∀ n, (P n).wordSet ⊆ (Q n).wordSet) :
    seqProductNeighborhood P ⊆ seqProductNeighborhood Q := by
  intro g hg
  rcases Set.mem_iUnion₂.mp hg with ⟨n, hn, hg1⟩
  rcases Set.mem_iUnion.mp hg1 with ⟨π, hgπ⟩
  refine Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion.mpr ⟨π, setListProd_mono ?_ hgπ⟩⟩
  rw [List.forall₂_iff_get]
  simp only [List.length_ofFn, true_and]
  intro i _ _
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact hPQ (π _)

private lemma tukeyGe_fun_nat_fun_nat_two (P : Type*) [Preorder P] :
    Order.TukeyGe (ℕ → P) (ℕ → ℕ → P) := by
  rw [Order.tukeyGe_iff_exists_isGaloisTukeyConnection]
  refine ⟨fun g k ↦ g (Nat.unpair k).1 (Nat.unpair k).2,
    fun f m n ↦ f (Nat.pair m n), ?_⟩
  rw [Order.isGaloisTukeyConnection_iff]
  intro g f h m n
  simpa [Nat.unpair_pair] using h (Nat.pair m n)

private lemma noTopOrder_revInclusionPoset_uniformity {X : Type u} [UniformSpace X]
    (hcof : Order.cof (uniformity X).RevInclusionPoset ≠ 1) :
    NoTopOrder (uniformity X).RevInclusionPoset where
  exists_not_le U := by
    by_contra! hall
    exact hcof (Order.cof_eq_one_iff.mpr ⟨U, hall⟩)

private def UniformCoverFamily (X : Type u) [UniformSpace X] : Type u :=
  {C : Set (Set X) // (∀ A ∈ C, IsOpen A ∧ A.Nonempty) ∧ IsUniformCover X C}

private instance instPreorderUniformCoverFamily (X : Type u) [UniformSpace X] :
    Preorder (UniformCoverFamily X) where
  le C₁ C₂ := ∀ A ∈ C₂.1, ∃ B ∈ C₁.1, A ⊆ B
  le_refl _ A hA := ⟨A, hA, Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ A hA :=
    let ⟨B, hB, hAB⟩ := h₂₃ A hA
    let ⟨D, hD, hBD⟩ := h₁₂ B hB
    ⟨D, hD, hAB.trans hBD⟩

private def neatTreeOfSeq {X : Type u} [UniformSpace X]
    (f : ℕ → UniformCoverFamily X) : UniformCoveringTree X where
  carrier := {s : List (Set X) | ∀ (i : ℕ) (hi : i < s.length), s[i] ∈ (f i).1}
  nil_mem _ hi := by simp at hi
  all_open_nonempty s hs A hA := by
    rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
    exact (f i).2.1 _ (hs i hi)
  prefix_closed hpref hs i hi := by
    have hi' : i < _ := hi.trans_le hpref.length_le
    have heq : _ = _ := hpref.getElem hi
    rw [heq]
    exact hs i hi'
  branching_uniformCover s hs := by
    rcases (f s.length).2.2 with ⟨E, hE, hcov⟩
    refine ⟨E, hE, fun x ↦ ?_⟩
    rcases hcov x with ⟨A, hAf, hEA⟩
    refine ⟨A, ⟨(f s.length).2.1 A hAf, fun i hi ↦ ?_⟩, hEA⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < s.length
    · rw [List.getElem_append_left hlt]
      exact hs i hlt
    · have heq : i = s.length := by omega
      subst heq
      simpa using hAf

private lemma neatTreeOfSeq_wordSet_anti {X : Type u} [UniformSpace X]
    {f g : ℕ → UniformCoverFamily X} (hle : f ≤ g) :
    (neatTreeOfSeq g).wordSet ⊆ (neatTreeOfSeq f).wordSet := by
  rintro w hw
  rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
  have hex : ∀ i : Fin s.length, ∃ B ∈ (f i.1).1, s[i.1] ⊆ B := fun i ↦
    hle i.1 s[i.1] (hs i.1 i.2)
  choose B hBf hsub using hex
  let t : List (Set X) := List.ofFn B
  have ht_mem : t ∈ (neatTreeOfSeq f).carrier := fun i hi ↦ by
    simp only [t, List.length_ofFn] at hi
    simp only [t, List.getElem_ofFn]
    exact hBf ⟨i, hi⟩
  have hfor : List.Forall₂ (· ⊆ ·) s t := by
    rw [List.forall₂_iff_get]
    simp only [t, List.length_ofFn, true_and]
    intro i hi _
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact hsub ⟨i, hi⟩
  exact Set.mem_iUnion₂.mpr ⟨t, ht_mem, wordNeighborhood_mono hfor hws⟩

private lemma exists_tauSmall_uniformCoverMap {X : Type u} [UniformSpace X] {τ : Cardinal.{u}}
    (hpre : IsTauPrecompactUniformSpace τ X) :
    ∃ γ : UniformCoverPoset X → UniformCoverFamily X,
      Monotone γ ∧ (∀ U : UniformCoverPoset X, #(γ U).1 < τ) ∧
        ∀ W₀ : (uniformity X).RevInclusionPoset,
          ∃ C : UniformCoverPoset X,
            ∀ A ∈ (γ C).1, ∃ y : X, A ⊆ {z : X | (y, z) ∈ W₀.elem.1} := by
  classical
  let symmOf : (uniformity X).RevInclusionPoset → Set (X × X) :=
    fun U ↦ SetRel.symmetrize U.elem.1
  have hsymm_mem : ∀ U, symmOf U ∈ uniformity X :=
    fun U ↦ symmetrize_mem_uniformity U.elem.2
  let openBall3 : (uniformity X).RevInclusionPoset → X → Set X := fun U y ↦
    interior {z : X | (y, z) ∈ symmOf U ○ symmOf U ○ symmOf U}
  have hball2_sub_openBall3 : ∀ U y,
      {z : X | (y, z) ∈ symmOf U ○ symmOf U} ⊆ openBall3 U y := by
    intro U y z hz
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (SetRel.ball_mem_nhds z (hsymm_mem U)) fun w hw ↦ ?_
    have hw' : (w, z) ∈ symmOf U := by simpa [SetRel.ball] using hw
    exact ⟨z, hz, ⟨hw'.2, hw'.1⟩⟩
  choose Y_of hY_card hY_cov using fun U ↦ hpre (symmOf U) (hsymm_mem U)
  let γ : UniformCoverPoset X → UniformCoverFamily X := fun U ↦
    ⟨Set.range fun y : Y_of U.entourage ↦ openBall3 U.entourage y.1,
      ⟨(by
        rintro _ ⟨y, rfl⟩
        refine ⟨isOpen_interior, ⟨y.1, hball2_sub_openBall3 U.entourage y.1 ?_⟩⟩
        exact ⟨y.1, refl_mem_uniformity (hsymm_mem U.entourage),
          refl_mem_uniformity (hsymm_mem U.entourage)⟩),
       ⟨symmOf U.entourage, hsymm_mem U.entourage, fun x ↦ by
        have hx_cov : x ∈ ⋃ y ∈ Y_of U.entourage, {z : X | (y, z) ∈ symmOf U.entourage} :=
          (hY_cov U.entourage).symm ▸ Set.mem_univ x
        rcases Set.mem_iUnion₂.mp hx_cov with ⟨y, hyY, hyx⟩
        refine ⟨openBall3 U.entourage y, ⟨⟨y, hyY⟩, rfl⟩, fun z hxz ↦ ?_⟩
        exact hball2_sub_openBall3 U.entourage y ⟨x, hyx, hxz⟩⟩⟩⟩
  refine ⟨γ, fun U V hUV ↦ ?_,
    fun U ↦ Cardinal.mk_range_le.trans_lt (hY_card U.entourage), fun W₀ ↦ ?_⟩
  · rcases hUV with rfl | ⟨hV3, _⟩
    · exact le_rfl
    rintro _ ⟨y, rfl⟩
    have hy_cov : y.1 ∈ ⋃ u ∈ Y_of U.entourage, {z : X | (u, z) ∈ symmOf U.entourage} :=
      (hY_cov U.entourage).symm ▸ Set.mem_univ y.1
    rcases Set.mem_iUnion₂.mp hy_cov with ⟨u, huY, huy⟩
    refine ⟨openBall3 U.entourage u, ⟨⟨u, huY⟩, rfl⟩, fun z hz ↦ ?_⟩
    exact hball2_sub_openBall3 U.entourage u ⟨y.1, huy, hV3 (interior_subset
      (s := {w : X | (y.1, w) ∈ symmOf V.entourage ○ symmOf V.entourage ○ symmOf V.entourage})
      hz)⟩
  · rcases comp_mem_uniformity_sets W₀.elem.2 with ⟨W₁, hW₁, hW₁_sub⟩
    rcases comp_mem_uniformity_sets hW₁ with ⟨W₂, hW₂, hW₂_sub⟩
    let C : UniformCoverPoset X := ⟨Filter.RevInclusionPoset.ofMem W₂ hW₂⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    refine ⟨y.1, fun z hz ↦ ?_⟩
    rcases interior_subset
      (s := {w : X | (y.1, w) ∈ symmOf C.entourage ○ symmOf C.entourage ○ symmOf C.entourage})
      hz with ⟨w₂, ⟨w₁, hyw₁, hw₁w₂⟩, hw₂z⟩
    exact hW₁_sub ⟨w₂, hW₂_sub ⟨w₁, hyw₁.1, hw₁w₂.1⟩,
      hW₂_sub ⟨z, hw₂z.1, refl_mem_uniformity hW₂⟩⟩

private lemma exists_neatTree_wordSet_subset {X : Type u} [UniformSpace X]
    (hcof : Order.cof (uniformity X).RevInclusionPoset ≠ 1)
    {γ : UniformCoverPoset X → UniformCoverFamily X}
    (hγ_card : ∀ U : UniformCoverPoset X,
      #(γ U).1 < Order.additivity (uniformity X).RevInclusionPoset)
    (hγ_fine : ∀ W₀ : (uniformity X).RevInclusionPoset,
      ∃ C : UniformCoverPoset X,
        ∀ A ∈ (γ C).1, ∃ y : X, A ⊆ {z : X | (y, z) ∈ W₀.elem.1})
    (T : UniformCoveringTree X) :
    ∃ f : ℕ → UniformCoverPoset X,
      (neatTreeOfSeq fun n ↦ γ (f n)).wordSet ⊆ T.wordSet := by
  classical
  have : NoTopOrder (uniformity X).RevInclusionPoset :=
    noTopOrder_revInclusionPoset_uniformity hcof
  let τ : Cardinal.{u} := Order.additivity (uniformity X).RevInclusionPoset
  have hτ_inf : ℵ₀ ≤ τ :=
    Order.aleph0_le_additivity_of_noTopOrder (uniformity X).RevInclusionPoset
  let LevelData (n : ℕ) :=
    {S : Set (List (Set X)) // (∀ s ∈ S, s ∈ T.carrier ∧ s.length = n) ∧ #S < τ}
  have hstep : ∀ (n : ℕ) (prev : LevelData n),
      ∃ (C : UniformCoverPoset X) (next : LevelData (n + 1)),
        ∀ s ∈ prev.1, ∀ A ∈ (γ C).1, ∃ B ∈ T.children s, A ⊆ B ∧ s ++ [B] ∈ next.1 := by
    intro n prev
    have hcov_s : ∀ s : prev.1, ∃ U : (uniformity X).RevInclusionPoset,
        ∀ x : X, ∃ B ∈ T.children s.1, {y : X | (x, y) ∈ U.elem.1} ⊆ B := by
      intro s
      rcases T.isUniformCover_children (prev.2.1 s.1 s.2).1 with ⟨E, hE, hcov⟩
      exact ⟨Filter.RevInclusionPoset.ofMem E hE, hcov⟩
    choose U_of hU_cov using hcov_s
    rcases Order.bddAbove_of_cardinal_lt_additivity
      (Cardinal.mk_range_le.trans_lt prev.2.2) with ⟨W₀, hW₀⟩
    rcases hγ_fine W₀ with ⟨C, hC_sub⟩
    have hex_B : ∀ p : prev.1 × (γ C).1, ∃ B ∈ T.children p.1.1, p.2.1 ⊆ B := by
      rintro ⟨s, A⟩
      rcases hC_sub A.1 A.2 with ⟨y, hy_sub⟩
      rcases hU_cov s y with ⟨B, hBT, hUB⟩
      exact ⟨B, hBT, fun z hz ↦ hUB (hW₀ (Set.mem_range_self s) (hy_sub hz))⟩
    choose B_of hB_mem hB_sub using hex_B
    let S_next : Set (List (Set X)) :=
      Set.range fun p : prev.1 × (γ C).1 ↦ p.1.1 ++ [B_of p]
    have hS_next_spec : ∀ t ∈ S_next, t ∈ T.carrier ∧ t.length = n + 1 := by
      rintro _ ⟨p, rfl⟩
      refine ⟨(hB_mem p).2, ?_⟩
      rw [List.length_append, List.length_singleton, (prev.2.1 p.1.1 p.1.2).2]
    have hS_next_lt : #S_next < τ := by
      refine Cardinal.mk_range_le.trans_lt ?_
      simp only [Cardinal.mk_prod, Cardinal.lift_id]
      let μ := max #prev.1 #(γ C).1
      have hμ_lt : μ < τ := max_lt prev.2.2 (hγ_card C)
      have hmul_le : #prev.1 * #(γ C).1 ≤ μ * μ :=
        mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      refine hmul_le.trans_lt ?_
      rcases lt_or_ge μ ℵ₀ with hfin | hinf
      · exact (Cardinal.mul_lt_aleph0 hfin hfin).trans_le hτ_inf
      · rwa [Cardinal.mul_eq_self hinf]
    exact ⟨C, ⟨S_next, hS_next_spec, hS_next_lt⟩, fun s hs A hA ↦
      ⟨B_of (⟨s, hs⟩, ⟨A, hA⟩), hB_mem (⟨s, hs⟩, ⟨A, hA⟩), hB_sub (⟨s, hs⟩, ⟨A, hA⟩),
        Set.mem_range_self (f := fun p : prev.1 × (γ C).1 ↦ p.1.1 ++ [B_of p])
          (⟨s, hs⟩, ⟨A, hA⟩)⟩⟩
  let L₀ : LevelData 0 :=
    ⟨{[]}, ⟨by rintro _ rfl; exact ⟨T.nil_mem, rfl⟩,
      by rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hτ_inf⟩⟩
  let recPair : ∀ n : ℕ, LevelData n × UniformCoverPoset X := fun n ↦
    Nat.recOn n (L₀, (hstep 0 L₀).choose) fun k prev ↦
      let h := hstep k prev.1
      (h.choose_spec.choose, (hstep (k + 1) h.choose_spec.choose).choose)
  let f : ℕ → UniformCoverPoset X := fun n ↦ (recPair n).2
  let L : ∀ n : ℕ, LevelData n := fun n ↦ (recPair n).1
  have hf_eq : ∀ n : ℕ, f n = (hstep n (L n)).choose := fun n ↦ by cases n <;> rfl
  have hL_step : ∀ (n : ℕ) (s : List (Set X)), s ∈ (L n).1 → ∀ A ∈ (γ (f n)).1,
      ∃ B ∈ T.children s, A ⊆ B ∧ s ++ [B] ∈ (L (n + 1)).1 := fun n s hs A hA ↦
    (hstep n (L n)).choose_spec.choose_spec s hs A (hf_eq n ▸ hA)
  have hmatch : ∀ (k : ℕ) (s : List (Set X)),
      s.length = k → s ∈ (neatTreeOfSeq fun n ↦ γ (f n)).carrier →
      ∃ t ∈ (L k).1, List.Forall₂ (· ⊆ ·) s t := by
    intro k
    induction k with
    | zero =>
        intro s hlen _; cases s with
        | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
        | cons _ _ => simp at hlen
    | succ k ih =>
        intro s hlen hs
        rcases List.eq_nil_or_concat s with rfl | ⟨s₀, A, hs_eq⟩
        · simp at hlen
        rw [List.concat_eq_append] at hs_eq; subst hs_eq
        rw [List.length_append, List.length_singleton] at hlen
        have hk : s₀.length = k := Nat.succ.inj hlen
        have hs₀ : s₀ ∈ (neatTreeOfSeq fun n ↦ γ (f n)).carrier :=
          (neatTreeOfSeq fun n ↦ γ (f n)).prefix_closed ⟨[A], rfl⟩ hs
        have hA : A ∈ (γ (f k)).1 := by simpa [hk] using hs k (by simp [hk])
        rcases ih s₀ hk hs₀ with ⟨t₀, ht₀L, hfor₀⟩
        rcases hL_step k t₀ ht₀L A hA with ⟨B, _, hAB, htB⟩
        exact ⟨t₀ ++ [B], htB, forall₂_append hfor₀ (List.Forall₂.cons hAB List.Forall₂.nil)⟩
  refine ⟨f, fun w hw ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
  rcases hmatch s.length s rfl hs with ⟨t, htL, hfor⟩
  exact Set.mem_iUnion₂.mpr ⟨t, ((L s.length).2.1 t htL).1, wordNeighborhood_mono hfor hws⟩

private lemma neatTreeOfSeq_children {X : Type u} [UniformSpace X]
    (f : ℕ → UniformCoverFamily X) {s : List (Set X)} (hs : s ∈ (neatTreeOfSeq f).carrier) :
    (neatTreeOfSeq f).children s = (f s.length).1 := by
  ext A
  rw [UniformCoveringTree.children_def]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun hAf ↦ ⟨(f s.length).2.1 A hAf, fun i hi ↦ ?_⟩⟩
  · have hi : s.length < (s ++ [A]).length := by simp
    have hmem := h.2 s.length hi
    simpa using hmem
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < s.length
    · rw [List.getElem_append_left hlt]
      exact hs i hlt
    · have heq : i = s.length := by omega
      subst heq
      simpa using hAf

/-- For a uniform space `(X, 𝒰)` with `cof(𝒰) ≠ 1` that is `add(𝒰)`-precompact, countable
sequences in `UniformCoverPoset X` parameterize an antitone family of neat uniform covering trees
(whose children at any node `s` depend only on `s.length` via an `< add(𝒰)`-sized uniform cover
`γ (f s.length)`) whose sequence-product neighborhoods form a local base at `1` in
`FreeUniformTopologicalGroup X`. -/
theorem claim_c2_exists_neatTree_localBase
    (X : Type u) [UniformSpace X]
    (hcof : Order.cof (uniformity X).RevInclusionPoset ≠ 1)
    (hpre : IsTauPrecompactUniformSpace
      (Order.additivity (uniformity X).RevInclusionPoset) X) :
    ∃ (γ : UniformCoverPoset X → Set (Set X))
      (neatTree : (ℕ → UniformCoverPoset X) → UniformCoveringTree X),
      (∀ U : UniformCoverPoset X,
        (∀ A ∈ γ U, IsOpen A ∧ A.Nonempty) ∧ IsUniformCover X (γ U) ∧
          #(γ U) < Order.additivity (uniformity X).RevInclusionPoset) ∧
      (∀ (f : ℕ → UniformCoverPoset X) {s : List (Set X)},
        s ∈ (neatTree f).carrier → (neatTree f).children s = γ (f s.length)) ∧
      (∀ (f : ℕ → UniformCoverPoset X) {s t : List (Set X)},
        s ∈ (neatTree f).carrier → t ∈ (neatTree f).carrier → s.length = t.length →
          (neatTree f).children s = (neatTree f).children t) ∧
      (∀ {f g : ℕ → UniformCoverPoset X}, f ≤ g →
        (neatTree g).wordSet ⊆ (neatTree f).wordSet) ∧
      (∀ T : UniformCoveringTree X,
        ∃ f : ℕ → UniformCoverPoset X, (neatTree f).wordSet ⊆ T.wordSet) ∧
      ((∀ P : ℕ → ℕ → UniformCoverPoset X,
          seqProductNeighborhood (fun n ↦ neatTree (P n)) ∈
            nhds (1 : FreeUniformTopologicalGroup X)) ∧
        ∀ V ∈ nhds (1 : FreeUniformTopologicalGroup X),
          ∃ P : ℕ → ℕ → UniformCoverPoset X,
            seqProductNeighborhood (fun n ↦ neatTree (P n)) ⊆ V) := by
  classical
  rcases exists_tauSmall_uniformCoverMap hpre with ⟨γ, hγ_mono, hγ_card, hγ_fine⟩
  let neatTree : (ℕ → UniformCoverPoset X) → UniformCoveringTree X :=
    fun f ↦ neatTreeOfSeq fun n ↦ γ (f n)
  have hchildren : ∀ (f : ℕ → UniformCoverPoset X) {s : List (Set X)},
      s ∈ (neatTree f).carrier → (neatTree f).children s = (γ (f s.length)).1 :=
    fun f _ hs ↦ neatTreeOfSeq_children (fun n ↦ γ (f n)) hs
  have hbase_tree : ∀ T : UniformCoveringTree X,
      ∃ f : ℕ → UniformCoverPoset X, (neatTree f).wordSet ⊆ T.wordSet :=
    exists_neatTree_wordSet_subset hcof hγ_card hγ_fine
  refine ⟨fun U ↦ (γ U).1, neatTree,
    fun U ↦ ⟨(γ U).2.1, (γ U).2.2, hγ_card U⟩,
    hchildren,
    fun f _ _ hs ht hlen ↦ (hchildren f hs).trans (hlen ▸ (hchildren f ht).symm),
    fun hle ↦ neatTreeOfSeq_wordSet_anti fun n ↦ hγ_mono (hle n),
    hbase_tree,
    ⟨fun P ↦ seqProductNeighborhood_mem_nhds_one _, fun V hV ↦ ?_⟩⟩
  rcases (isLocalBase_one_freeUniformTopologicalGroup X).2 V hV with ⟨Q, hQV⟩
  choose P hPQ using fun n ↦ hbase_tree (Q n)
  exact ⟨P, (seqProductNeighborhood_mono hPQ).trans hQV⟩

/-- For a uniform space `(X, 𝒰)` with `cof(𝒰) ≠ 1` that is `add(𝒰)`-precompact, the neighborhood
filter at `1` in `FreeUniformTopologicalGroup X` is Tukey equivalent to
`ℕ → (uniformity X).RevInclusionPoset`. -/
theorem freeUniformTopologicalGroup_nhds_one_tukeyEquiv_uniformity_pow
    (X : Type u) [UniformSpace X]
    (hcof : Order.cof (uniformity X).RevInclusionPoset ≠ 1)
    (hpre : IsTauPrecompactUniformSpace
      (Order.additivity (uniformity X).RevInclusionPoset) X) :
    Order.TukeyEquiv (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
      (ℕ → (uniformity X).RevInclusionPoset) := by
  rcases claim_c2_exists_neatTree_localBase X hcof hpre with
    ⟨_, neatTree, -, -, -, hneat_anti, -, hnhds_mem, hnhds_base⟩
  have hN_le_pi2 : Order.TukeyGe (ℕ → ℕ → UniformCoverPoset X)
      (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset := by
    rw [Filter.tukeyGe_revInclusionPoset_iff_exists_monotone]
    refine ⟨fun P ↦ Filter.RevInclusionPoset.ofMem
        (seqProductNeighborhood fun n ↦ neatTree (P n)) (hnhds_mem P),
      fun P₁ P₂ hle ↦ ?_, fun V ↦ ?_⟩
    · rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem,
        Filter.RevInclusionPoset.elem_val_ofMem]
      exact seqProductNeighborhood_mono fun n ↦ hneat_anti (hle n)
    · rcases hnhds_base V.elem.1 V.elem.2 with ⟨P, hPV⟩
      refine ⟨Filter.RevInclusionPoset.ofMem
        (seqProductNeighborhood fun n ↦ neatTree (P n)) (hnhds_mem P),
        Set.mem_range_self P, ?_⟩
      rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
      exact hPV
  have hpiΓ_U : Order.TukeyGe (ℕ → (uniformity X).RevInclusionPoset)
      (ℕ → UniformCoverPoset X) :=
    (Order.tukeyEquiv_iff_tukeyGe.mp (Order.TukeyEquiv.piCongr fun _ : ℕ ↦
      claim_c0_uniformCoverPoset_tukeyEquiv_uniformity X)).2
  have hU_ge_N : Order.TukeyGe (ℕ → (uniformity X).RevInclusionPoset)
      (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset :=
    (hpiΓ_U.trans (tukeyGe_fun_nat_fun_nat_two (UniformCoverPoset X))).trans hN_le_pi2
  have hN_ge_U : Order.TukeyGe (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
      (ℕ → (uniformity X).RevInclusionPoset) :=
    (tukeyGe_freeUniformTopologicalGroup_freeUniformAbelian X).trans
      (Order.tukeyEquiv_iff_tukeyGe.mp
        (freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).1).1
  exact Order.tukeyEquiv_iff_tukeyGe.mpr ⟨hN_ge_U, hU_ge_N⟩

/-- For a `T₀` non-discrete uniform space `(X, 𝒰)` that is `add(𝒰)`-precompact, the neighborhood
filter at `1` in `FreeUniformTopologicalGroup X` is Tukey equivalent to
`ℕ → (uniformity X).RevInclusionPoset`. -/
theorem freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_not_discreteUniformity
    (X : Type u) [UniformSpace X] [T0Space X]
    (hdisc : ¬ DiscreteUniformity X)
    (hpre : IsTauPrecompactUniformSpace
      (Order.additivity (uniformity X).RevInclusionPoset) X) :
    Order.TukeyEquiv (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
      (ℕ → (uniformity X).RevInclusionPoset) :=
  freeUniformTopologicalGroup_nhds_one_tukeyEquiv_uniformity_pow X
    ((cof_uniformity_ne_one_iff_not_discreteUniformity X).mpr hdisc) hpre

end MainTheorem

/-! ### Countable-base Tukey equivalence and character bound -/

section NickolasTkachenkoCountableBase

private lemma exists_open_symm_countable_uniformity_base {X : Type u} [UniformSpace X]
    {B_raw : ℕ → Set (X × X)} (hB_mem : ∀ n, B_raw n ∈ uniformity X)
    (hB_base : ∀ U ∈ uniformity X, ∃ n, B_raw n ⊆ U) :
    ∃ V : ℕ → Set (X × X),
      (∀ n, V n ∈ uniformity X) ∧ (∀ n, IsOpen (V n)) ∧
        (∀ n, V (n + 1) ○ V (n + 1) ⊆ V n) ∧ Antitone V ∧
        (∀ U ∈ uniformity X, ∃ n, V n ⊆ U) := by
  classical
  have hstepV : ∀ (n : ℕ) (Vprev : Set (X × X)), Vprev ∈ uniformity X →
      ∃ Vnext : Set (X × X), Vnext ∈ uniformity X ∧ IsOpen Vnext ∧
        Vnext ⊆ B_raw (n + 1) ∧ Vnext ○ Vnext ⊆ Vprev := by
    intro n Vprev hVprev
    rcases comp_mem_uniformity_sets (Filter.inter_mem hVprev (hB_mem (n + 1))) with
      ⟨E, hE, hE_sub⟩
    rcases uniformity_hasBasis_open_symmetric.mem_iff.mp hE with
      ⟨Vnext, ⟨hVm, hVo, _⟩, hVE⟩
    refine ⟨Vnext, hVm, hVo, ?_, ?_⟩
    · intro p hp
      exact (hE_sub ⟨p.1, refl_mem_uniformity hE, hVE (show (p.1, p.2) ∈ id Vnext from hp)⟩).2
    · rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      exact (hE_sub ⟨y, hVE (show (x, y) ∈ id Vnext from hxy),
        hVE (show (y, z) ∈ id Vnext from hyz)⟩).1
  rcases uniformity_hasBasis_open_symmetric.mem_iff.mp (hB_mem 0) with
    ⟨V₀, ⟨hV₀m, hV₀o, _⟩, hV₀B⟩
  let recV : ∀ n : ℕ,
      {V : Set (X × X) // V ∈ uniformity X ∧ IsOpen V ∧ V ⊆ B_raw n} :=
    fun n ↦ Nat.recOn n ⟨V₀, hV₀m, hV₀o, hV₀B⟩ fun k prev ↦
      let h := hstepV k prev.1 prev.2.1
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩
  let V : ℕ → Set (X × X) := fun n ↦ (recV n).1
  have hV_mem : ∀ n, V n ∈ uniformity X := fun n ↦ (recV n).2.1
  have hV_comp : ∀ n, V (n + 1) ○ V (n + 1) ⊆ V n :=
    fun n ↦ (hstepV n (recV n).1 (recV n).2.1).choose_spec.2.2.2
  refine ⟨V, hV_mem, fun n ↦ (recV n).2.2.1, hV_comp,
    antitone_nat_of_succ_le fun n p hp ↦
      hV_comp n ⟨p.1, refl_mem_uniformity (hV_mem (n + 1)), hp⟩,
    fun U hU ↦ ?_⟩
  rcases hB_base U hU with ⟨n, hn⟩
  exact ⟨n, (recV n).2.2.2.trans hn⟩

private def codedCoveringTree {X : Type u} [UniformSpace X]
    (ball : ℕ → ℕ → Set X)
    (hball_open : ∀ r k, IsOpen (ball r k))
    (hball_ne : ∀ r k, (ball r k).Nonempty)
    (hball_cov : ∀ r : ℕ, ∃ E ∈ uniformity X,
      ∀ x : X, ∃ k : ℕ, {y : X | (x, y) ∈ E} ⊆ ball r k)
    (f : ℕ → ℕ) : UniformCoveringTree X :=
  let code : List (ℕ × ℕ) ≃ ℕ := Denumerable.eqv (List (ℕ × ℕ))
  let coverAt : ℕ → ℕ × ℕ → Set (Set X) := fun r p ↦
    {A : Set X | r ≤ p.1 ∧ A = ball p.1 p.2}
  { carrier := {s : List (Set X) |
      ∃ u : List (ℕ × ℕ), ∃ hulen : u.length = s.length,
        ∀ (i : ℕ) (hi : i < s.length),
          s[i] ∈ coverAt (f (code (u.take i))) (u[i]'(hulen ▸ hi))}
    nil_mem := ⟨[], rfl, fun _ hi ↦ by simp at hi⟩
    all_open_nonempty := by
      rintro s ⟨u, _, hs⟩ A hA
      rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
      rcases hs i hi with ⟨_, hsi⟩
      rw [hsi]
      exact ⟨hball_open _ _, hball_ne _ _⟩
    prefix_closed := by
      rintro s t hpref ⟨u, hulen, ht⟩
      refine ⟨u.take s.length, ?_, fun i hi ↦ ?_⟩
      · simp [hulen, hpref.length_le]
      · have hi' : i < t.length := hi.trans_le hpref.length_le
        have heq : s[i] = t[i] := hpref.getElem hi
        rw [heq]
        have htake : (u.take s.length).take i = u.take i := by
          rw [List.take_take, Nat.min_eq_left hi.le]
        have hget : (u.take s.length)[i]'(by simp [hulen, hpref.length_le, hi]) =
            u[i]'(by omega) := List.getElem_take
        rw [htake, hget]
        exact ht i hi'
    branching_uniformCover := by
      rintro s ⟨u, hulen, hs⟩
      rcases hball_cov (f (code u)) with ⟨E, hE, hcov⟩
      refine ⟨E, hE, fun x ↦ ?_⟩
      rcases hcov x with ⟨k, hEx⟩
      refine ⟨ball (f (code u)) k,
        ⟨⟨hball_open _ k, hball_ne _ k⟩,
          ⟨u ++ [(f (code u), k)], ?_, fun i hi ↦ ?_⟩⟩, hEx⟩
      · simp [hulen]
      · rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < s.length
        · rw [List.getElem_append_left hlt,
            List.take_append_of_le_length (by omega)]
          have hget : (u ++ [(f (code u), k)])[i]'(by simp [hulen]; omega) =
              u[i]'(by omega) := List.getElem_append_left (by omega)
          rw [hget]
          exact hs i hlt
        · have heq : i = s.length := by omega
          subst heq
          have htake : (u ++ [(f (code u), k)]).take s.length = u := by
            rw [← hulen]
            exact List.take_left
          have hget : (u ++ [(f (code u), k)])[s.length]'(by simp [hulen]) =
              (f (code u), k) := by simp [hulen]
          rw [htake, hget]
          exact ⟨le_rfl, by simp⟩ }

private lemma codedCoveringTree_wordSet_anti {X : Type u} [UniformSpace X]
    {ball : ℕ → ℕ → Set X}
    {hball_open : ∀ r k, IsOpen (ball r k)}
    {hball_ne : ∀ r k, (ball r k).Nonempty}
    {hball_cov : ∀ r : ℕ, ∃ E ∈ uniformity X,
      ∀ x : X, ∃ k : ℕ, {y : X | (x, y) ∈ E} ⊆ ball r k}
    {f g : ℕ → ℕ} (hfg : f ≤ g) :
    (codedCoveringTree ball hball_open hball_ne hball_cov g).wordSet ⊆
      (codedCoveringTree ball hball_open hball_ne hball_cov f).wordSet := by
  intro w hw
  rcases Set.mem_iUnion₂.mp hw with ⟨s, ⟨u, hulen, hs⟩, hws⟩
  refine Set.mem_iUnion₂.mpr ⟨s, ⟨u, hulen, fun i hi ↦ ?_⟩, hws⟩
  rcases hs i hi with ⟨hm, hsi⟩
  exact ⟨(hfg _).trans hm, hsi⟩

private lemma exists_codedCoveringTree_wordSet_subset {X : Type u} [UniformSpace X]
    {V : ℕ → Set (X × X)} (hV_anti : Antitone V)
    (hV_base : ∀ U ∈ uniformity X, ∃ n, V n ⊆ U)
    (center : ℕ → ℕ → X)
    (hball_open : ∀ r k, IsOpen {y : X | (center (r + 1) k, y) ∈ V r})
    (hball_ne : ∀ r k, {y : X | (center (r + 1) k, y) ∈ V r}.Nonempty)
    (hball_cov : ∀ r : ℕ, ∃ E ∈ uniformity X,
      ∀ x : X, ∃ k : ℕ, {y : X | (x, y) ∈ E} ⊆ {y : X | (center (r + 1) k, y) ∈ V r})
    (T : UniformCoveringTree X) :
    ∃ f : ℕ → ℕ,
      (codedCoveringTree (fun r k ↦ {y : X | (center (r + 1) k, y) ∈ V r})
        hball_open hball_ne hball_cov f).wordSet ⊆ T.wordSet := by
  classical
  let ball : ℕ → ℕ → Set X := fun r k ↦ {y : X | (center (r + 1) k, y) ∈ V r}
  let code : List (ℕ × ℕ) ≃ ℕ := Denumerable.eqv (List (ℕ × ℕ))
  let coverAt : ℕ → ℕ × ℕ → Set (Set X) := fun r p ↦
    {A : Set X | r ≤ p.1 ∧ A = ball p.1 p.2}
  have hrad : ∀ t ∈ T.carrier, ∃ r : ℕ,
      ∀ x : X, ∃ B ∈ T.children t, {y : X | (x, y) ∈ V r} ⊆ B := by
    intro t ht
    rcases T.isUniformCover_children ht with ⟨E, hE, hcov⟩
    rcases hV_base E hE with ⟨r, hrE⟩
    refine ⟨r, fun x ↦ ?_⟩
    rcases hcov x with ⟨B, hBT, hEB⟩
    exact ⟨B, hBT, fun z hz ↦ hEB (hrE hz)⟩
  let radOf : ∀ t ∈ T.carrier, ℕ := fun t ht ↦ (hrad t ht).choose
  let matchNode : ∀ (n : ℕ), {u : List (ℕ × ℕ) // u.length = n} →
      {t : List (Set X) // t ∈ T.carrier} := fun n ↦
    Nat.recOn n (fun _ ↦ ⟨[], T.nil_mem⟩) fun m prev w ↦
      let u : {u : List (ℕ × ℕ) // u.length = m} := ⟨w.1.take m, by simp [w.2]⟩
      let p : ℕ × ℕ := w.1[m]'(by omega)
      let tprev := prev u
      let hB := (hrad tprev.1 tprev.2).choose_spec (center (p.1 + 1) p.2)
      ⟨tprev.1 ++ [hB.choose], hB.choose_spec.1.2⟩
  let f : ℕ → ℕ := fun c ↦
    let u := code.symm c
    let t := matchNode u.length ⟨u, rfl⟩
    radOf t.1 t.2
  refine ⟨f, fun w hw ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hw with ⟨s, ⟨u, hulen, hs⟩, hws⟩
  have hforall2 : ∀ (n : ℕ) (s' : List (Set X)) (u' : List (ℕ × ℕ))
      (hs' : s'.length = n) (hu' : u'.length = n),
      (∀ (i : ℕ) (hi : i < n),
        s'[i]'(by omega) ∈ coverAt (f (code (u'.take i))) (u'[i]'(by omega))) →
      List.Forall₂ (· ⊆ ·) s' (matchNode n ⟨u', hu'⟩).1 := by
    intro n
    induction n with
    | zero =>
      intro s' _ hs' _ _
      cases s'
      · exact List.Forall₂.nil
      · simp at hs'
    | succ m ih =>
      intro s' u' hs' hu' hstep
      rcases List.eq_nil_or_concat s' with rfl | ⟨s₀, A, hs'_eq⟩
      · simp at hs'
      rcases List.eq_nil_or_concat u' with rfl | ⟨u₀, p, hu'_eq⟩
      · simp at hu'
      rw [List.concat_eq_append] at hs'_eq hu'_eq
      subst hs'_eq hu'_eq
      have hs₀ : s₀.length = m := by simpa using hs'
      have hu₀ : u₀.length = m := by simpa using hu'
      have hprev : List.Forall₂ (· ⊆ ·) s₀ (matchNode m ⟨u₀, hu₀⟩).1 := by
        refine ih s₀ u₀ hs₀ hu₀ fun i hi ↦ ?_
        have hstep_i := hstep i (by omega)
        rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.take_append_of_le_length (by omega)] at hstep_i
      have hlast := hstep m (Nat.lt_succ_self m)
      have hget_sm : (s₀ ++ [A])[m]'(by simp [hs₀]) = A := by simp [hs₀]
      have hget_um : (u₀ ++ [p])[m]'(by simp [hu₀]) = p := by simp [hu₀]
      have htake_um : (u₀ ++ [p]).take m = u₀ := hu₀ ▸ List.take_left
      rw [hget_sm, hget_um, htake_um] at hlast
      have hu_sub : (⟨(u₀ ++ [p]).take m, by simp [hu']⟩ :
          {u : List (ℕ × ℕ) // u.length = m}) = ⟨u₀, hu₀⟩ := Subtype.ext htake_um
      set tprev := matchNode m ⟨u₀, hu₀⟩
      have hnode_eq : (matchNode (m + 1) ⟨u₀ ++ [p], hu'⟩).1 =
          tprev.1 ++ [((hrad tprev.1 tprev.2).choose_spec (center (p.1 + 1) p.2)).choose] := by
        dsimp [matchNode]; rw [hu_sub]; simp only [hget_um, tprev, matchNode]
      rw [hnode_eq]
      refine forall₂_append hprev (List.Forall₂.cons ?_ List.Forall₂.nil)
      rcases hlast with ⟨hr', rfl⟩
      have hf_eq : f (code u₀) = radOf tprev.1 tprev.2 := by
        dsimp [f, tprev]; rw [Equiv.symm_apply_apply]; subst hu₀; rfl
      rw [hf_eq] at hr'
      exact fun z (hz : (center (p.1 + 1) p.2, z) ∈ V p.1) ↦
        ((hrad tprev.1 tprev.2).choose_spec (center (p.1 + 1) p.2)).choose_spec.2
          (hV_anti hr' hz)
  exact Set.mem_iUnion₂.mpr ⟨(matchNode s.length ⟨u, hulen⟩).1,
    (matchNode s.length ⟨u, hulen⟩).2,
    wordNeighborhood_mono (hforall2 s.length s u rfl hulen hs) hws⟩

/-- If `(X, 𝒰)` is an `ℵ₁`-precompact uniform space with `(uniformity X).RevInclusionPoset`
Tukey equivalent to `ℕ`, then the neighborhood filter at `1` in `FreeUniformTopologicalGroup X`
is Tukey equivalent to `ℕ → ℕ`. -/
theorem nickolas_tkachenko_freeUniformTopologicalGroup_nhds_one_tukeyEquiv
    (X : Type u) [UniformSpace X]
    (hnarrow : IsTauPrecompactUniformSpace (Order.succ ℵ₀) X)
    (hU_omega : Order.TukeyEquiv (uniformity X).RevInclusionPoset ℕ) :
    Order.TukeyEquiv (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset (ℕ → ℕ) := by
  classical
  have hN_ge_nat : Order.TukeyGe (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
      (ℕ → ℕ) :=
    ((tukeyGe_freeUniformTopologicalGroup_freeUniformAbelian X).trans
      (Order.tukeyEquiv_iff_tukeyGe.mp
        (freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).1).1).trans
      (Order.tukeyEquiv_iff_tukeyGe.mp (Order.TukeyEquiv.piCongr fun _ : ℕ ↦ hU_omega)).1
  have hcount : ∃ B_raw : ℕ → Set (X × X),
      (∀ n, B_raw n ∈ uniformity X) ∧ ∀ U ∈ uniformity X, ∃ n, B_raw n ⊆ U := by
    rcases (Order.tukeyEquiv_iff_tukeyGe.mp hU_omega).2 with ⟨φ, hφ⟩
    refine ⟨fun n ↦ (φ n).elem.1, fun n ↦ (φ n).elem.2, fun U hU ↦ ?_⟩
    have h := hφ Set.univ (fun n _ ↦ ⟨n, Set.mem_univ _, le_rfl⟩)
      (Set.mem_univ (Filter.RevInclusionPoset.ofMem U hU))
    rw [Set.image_univ] at h
    rcases h with ⟨_, ⟨n, rfl⟩, hcU⟩
    exact ⟨n, hcU⟩
  rcases hcount with ⟨B_raw, hB_mem, hB_base⟩
  rcases exists_open_symm_countable_uniformity_base hB_mem hB_base with
    ⟨V, hV_mem, hV_open, hV_comp, hV_anti, hV_base⟩
  have hneX : Nonempty X := by
    by_contra! hemp
    rcases (Order.tukeyEquiv_iff_tukeyGe.mp hU_omega).1 with ⟨ψ, hψ⟩
    have h := hψ Set.univ (fun a _ ↦ ⟨a, Set.mem_univ _, le_rfl⟩) (Set.mem_univ (ψ ⊥ + 1))
    rw [Set.image_univ] at h
    have hsub : Subsingleton (uniformity X).RevInclusionPoset :=
      ⟨fun _ _ ↦ Filter.RevInclusionPoset.ext (Set.ext fun p ↦ (hemp.false p.1).elim)⟩
    rcases h with ⟨_, ⟨a, rfl⟩, ha⟩
    rw [Subsingleton.elim a ⊥] at ha; omega
  have hex_center : ∀ m : ℕ, ∃ c : ℕ → X,
      (⋃ k : ℕ, {y : X | (c k, y) ∈ V m}) = Set.univ := fun m ↦ by
    rcases hnarrow (V m) (hV_mem m) with ⟨A, hA_lt, hA_cov⟩
    have hA_ne : A.Nonempty := by
      by_contra! hA_emp; rw [hA_emp, Set.biUnion_empty] at hA_cov; exact Set.empty_ne_univ hA_cov
    rcases (Cardinal.le_aleph0_iff_set_countable.mp
      (Order.lt_succ_iff.mp hA_lt)).exists_eq_range hA_ne with ⟨c, rfl⟩
    exact ⟨c, by simpa [Set.mem_range] using hA_cov⟩
  let center : ℕ → ℕ → X := fun m ↦ (hex_center m).choose
  have hcenter_cov : ∀ m : ℕ, (⋃ k : ℕ, {y : X | (center m k, y) ∈ V m}) = Set.univ :=
    fun m ↦ (hex_center m).choose_spec
  let ball : ℕ → ℕ → Set X := fun r k ↦ {y : X | (center (r + 1) k, y) ∈ V r}
  have hball_open : ∀ r k, IsOpen (ball r k) := fun r k ↦
    (hV_open r).preimage (Continuous.prodMk_right (center (r + 1) k))
  have hball_ne : ∀ r k, (ball r k).Nonempty := fun r k ↦
    ⟨center (r + 1) k, refl_mem_uniformity (hV_mem r)⟩
  have hball_cov : ∀ r : ℕ, ∃ E ∈ uniformity X,
      ∀ x : X, ∃ k : ℕ, {y : X | (x, y) ∈ E} ⊆ ball r k := fun r ↦
    ⟨V (r + 1), hV_mem (r + 1), fun x ↦
      let ⟨k, hkx⟩ := Set.mem_iUnion.mp ((hcenter_cov (r + 1)).symm ▸ Set.mem_univ x)
      ⟨k, fun _ hy ↦ hV_comp r ⟨x, hkx, hy⟩⟩⟩
  let treeOfCode : (ℕ → ℕ) → UniformCoveringTree X :=
    codedCoveringTree ball hball_open hball_ne hball_cov
  have hN_le_pi2 : Order.TukeyGe (ℕ → ℕ → ℕ)
      (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset := by
    rw [Filter.tukeyGe_revInclusionPoset_iff_exists_monotone]
    refine ⟨fun P ↦ Filter.RevInclusionPoset.ofMem
        (seqProductNeighborhood fun n ↦ treeOfCode (P n))
        (seqProductNeighborhood_mem_nhds_one _),
      fun P₁ P₂ hle ↦ ?_, fun W ↦ ?_⟩
    · rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem,
        Filter.RevInclusionPoset.elem_val_ofMem]
      exact seqProductNeighborhood_mono fun n ↦ codedCoveringTree_wordSet_anti (hle n)
    · rcases (isLocalBase_one_freeUniformTopologicalGroup X).2 W.elem.1 W.elem.2 with ⟨Q, hQW⟩
      choose P hPQ using fun n ↦
        exists_codedCoveringTree_wordSet_subset hV_anti hV_base center hball_open hball_ne
          hball_cov (Q n)
      refine ⟨Filter.RevInclusionPoset.ofMem
          (seqProductNeighborhood fun n ↦ treeOfCode (P n))
          (seqProductNeighborhood_mem_nhds_one _),
        Set.mem_range_self P, ?_⟩
      rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
      exact (seqProductNeighborhood_mono hPQ).trans hQW
  exact Order.tukeyEquiv_iff_tukeyGe.mpr
    ⟨hN_ge_nat, (tukeyGe_fun_nat_fun_nat_two ℕ).trans hN_le_pi2⟩

private lemma pointCharacter_one_eq_cof_nhds (G : Type u) [Group G] [TopologicalSpace G] :
    TopologicalSpace.pointCharacter (1 : G) =
      Order.cof (nhds (1 : G)).RevInclusionPoset := by
  apply le_antisymm
  · rcases Order.exists_cof_eq (nhds (1 : G)).RevInclusionPoset with ⟨C, hC_cof, hC_mk⟩
    have hopen : ∀ c : C, ∃ U : Set G, (IsOpen U ∧ (1 : G) ∈ U) ∧ U ⊆ c.1.elem.1 := fun c ↦
      let ⟨U, hU_sub, hUo, h1U⟩ := mem_nhds_iff.mp c.1.elem.2
      ⟨U, ⟨hUo, h1U⟩, hU_sub⟩
    choose U hU_open hU_sub using hopen
    refine (TopologicalSpace.pointCharacter_le_of_isBase
      (ℬ := Set.range U) (Set.range_subset_iff.mpr hU_open) fun V hV ↦ ?_).trans
      (Cardinal.mk_range_le.trans hC_mk.le)
    rcases hC_cof (Filter.RevInclusionPoset.ofMem V (hV.1.mem_nhds hV.2)) with ⟨c, hcC, hle⟩
    exact ⟨U ⟨c, hcC⟩, Set.mem_range_self _,
      (hU_sub ⟨c, hcC⟩).trans (Filter.RevInclusionPoset.le_iff.mp hle)⟩
  · rcases TopologicalSpace.exists_eq_pointCharacter (1 : G) with ⟨ℬ, ⟨hℬ_sub, hℬ_base⟩, hℬ_mk⟩
    have hcof : IsCofinal ((fun U : ℬ ↦ Filter.RevInclusionPoset.ofMem U.1
        ((hℬ_sub U.2).1.mem_nhds (hℬ_sub U.2).2)) '' Set.univ) := fun W ↦ by
      rcases mem_nhds_iff.mp W.elem.2 with ⟨V, hVW, hV_open, h1V⟩
      rcases hℬ_base V ⟨hV_open, h1V⟩ with ⟨B, hBℬ, hBV⟩
      refine ⟨Filter.RevInclusionPoset.ofMem B ((hℬ_sub hBℬ).1.mem_nhds (hℬ_sub hBℬ).2),
        ⟨⟨B, hBℬ⟩, Set.mem_univ _, rfl⟩, ?_⟩
      rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
      exact hBV.trans hVW
    exact (Order.cof_le hcof).trans ((Cardinal.mk_image_le.trans (by simp)).trans hℬ_mk.le)

private lemma cof_nhds_one_freeUniformTopologicalGroup_eq_one_of_cof_uniformity_eq_one
    {X : Type u} [UniformSpace X]
    (hcof1 : Order.cof (uniformity X).RevInclusionPoset = 1) :
    Order.cof (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset = 1 := by
  rcases Order.cof_eq_one_iff.mp hcof1 with ⟨U_top, hU_top⟩
  rcases uniformity_hasBasis_open_symmetric.mem_iff.mp U_top.elem.2 with
    ⟨U₀, ⟨hU₀_mem, hU₀_open, _⟩, hU₀_sub⟩
  have hU₀_min : ∀ E ∈ uniformity X, U₀ ⊆ E := fun E hE ↦
    hU₀_sub.trans (hU_top (Filter.RevInclusionPoset.ofMem E hE))
  let C₀ : UniformCoverFamily X :=
    ⟨Set.range fun x : X ↦ {y : X | (x, y) ∈ U₀},
      ⟨by
        rintro _ ⟨x, rfl⟩
        exact ⟨hU₀_open.preimage (Continuous.prodMk_right x), ⟨x, refl_mem_uniformity hU₀_mem⟩⟩,
       ⟨U₀, hU₀_mem, fun x ↦ ⟨{y : X | (x, y) ∈ U₀}, ⟨x, rfl⟩, Subset.rfl⟩⟩⟩⟩
  let T₀ : UniformCoveringTree X := neatTreeOfSeq fun _ ↦ C₀
  have hT₀_sub : ∀ T : UniformCoveringTree X, T₀.wordSet ⊆ T.wordSet := by
    intro T
    have hmatch : ∀ (k : ℕ) (s : List (Set X)),
        s.length = k → s ∈ T₀.carrier → ∃ t ∈ T.carrier, List.Forall₂ (· ⊆ ·) s t := by
      intro k
      induction k with
      | zero =>
        intro s hlen _; cases s with
        | nil => exact ⟨[], T.nil_mem, List.Forall₂.nil⟩
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro s hlen hs
        rcases List.eq_nil_or_concat s with rfl | ⟨s₀, A, hs_eq⟩
        · simp at hlen
        rw [List.concat_eq_append] at hs_eq; subst hs_eq
        rw [List.length_append, List.length_singleton] at hlen
        have hk : s₀.length = k := Nat.succ.inj hlen
        have hs₀ : s₀ ∈ T₀.carrier := T₀.prefix_closed ⟨[A], rfl⟩ hs
        have hA : A ∈ C₀.1 := by simpa [hk] using hs k (by simp [hk])
        rcases hA with ⟨x, rfl⟩
        rcases ih s₀ hk hs₀ with ⟨t₀, ht₀, hfor₀⟩
        rcases T.isUniformCover_children ht₀ with ⟨E, hE, hcov⟩
        rcases hcov x with ⟨B, hBT, hEB⟩
        exact ⟨t₀ ++ [B], hBT.2, forall₂_append hfor₀
          (List.Forall₂.cons (fun y hy ↦ hEB (hU₀_min E hE hy)) List.Forall₂.nil)⟩
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
    rcases hmatch s.length s rfl hs with ⟨t, ht, hfor⟩
    exact Set.mem_iUnion₂.mpr ⟨t, ht, wordNeighborhood_mono hfor hws⟩
  rw [Order.cof_eq_one_iff]
  refine ⟨Filter.RevInclusionPoset.ofMem (seqProductNeighborhood fun _ ↦ T₀)
    (seqProductNeighborhood_mem_nhds_one _), fun V ↦ ?_⟩
  rcases (isLocalBase_one_freeUniformTopologicalGroup X).2 V.elem.1 V.elem.2 with ⟨P, hPV⟩
  rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
  exact (seqProductNeighborhood_mono fun n ↦ hT₀_sub (P n)).trans hPV

private lemma tukeyEquiv_nat_of_cof_eq_aleph0 (P : Type u) [SemilatticeSup P] [OrderBot P]
    (hcof : Order.cof P = ℵ₀) : Order.TukeyEquiv P ℕ := by
  rcases Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
  rw [hcof] at hC_mk
  have hC_ne : C.Nonempty := by
    by_contra! hemp
    simp [hemp] at hC_mk
    exact Cardinal.aleph0_ne_zero hC_mk.symm
  rcases (Cardinal.le_aleph0_iff_set_countable.mp hC_mk.le).exists_eq_range hC_ne with ⟨c, rfl⟩
  let d : ℕ → P := fun n ↦ (Finset.range (n + 1)).sup c
  have hd_mono : Monotone d := fun m n hmn ↦
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hd_cof : IsCofinal (Set.range d) := fun p ↦
    let ⟨_, ⟨n, rfl⟩, hpc⟩ := hC_cof p
    ⟨d n, Set.mem_range_self n,
      hpc.trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  have : Countable (Set.range d) := (Set.countable_range d).to_subtype
  have : Nonempty (Set.range d) := ⟨⟨d 0, 0, rfl⟩⟩
  have : IsDirectedOrder (Set.range d) :=
    ⟨fun ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ ↦
      ⟨⟨d (max m n), max m n, rfl⟩, hd_mono (le_max_left m n), hd_mono (le_max_right m n)⟩⟩
  have : NoTopOrder (Set.range d) :=
    ⟨fun ⟨t, _⟩ ↦ by
      by_contra! hall
      have htop : IsTop t := fun p ↦
        let ⟨y, hy, hpy⟩ := hd_cof p
        hpy.trans (hall ⟨y, hy⟩)
      exact Cardinal.one_lt_aleph0.ne ((Order.cof_eq_one_iff.mpr ⟨t, htop⟩).symm.trans hcof)⟩
  exact hd_cof.tukeyEquiv_subtype.symm.trans
    (Order.tukeyEquiv_nat_of_countable_noTopOrder (Set.range d))

/-- If `(X, 𝒰)` is an `ℵ₁`-precompact uniform space with `cof(𝒰) ≤ ℵ₀`, then the local character
at `1` in `FreeUniformTopologicalGroup X` is at most the dominating number, with equality whenever
`cof(𝒰) ≠ 1`. -/
theorem pointCharacter_freeUniformTopologicalGroup_le_dominatingNumber
    (X : Type u) [UniformSpace X]
    (hnarrow : IsTauPrecompactUniformSpace (Order.succ ℵ₀) X)
    (hcof : Order.cof (uniformity X).RevInclusionPoset ≤ ℵ₀) :
    TopologicalSpace.pointCharacter (1 : FreeUniformTopologicalGroup X) ≤
        Cardinal.lift.{u} Order.dominatingNumber ∧
      (Order.cof (uniformity X).RevInclusionPoset ≠ 1 →
        TopologicalSpace.pointCharacter (1 : FreeUniformTopologicalGroup X) =
          Cardinal.lift.{u} Order.dominatingNumber) := by
  have hχ_eq := pointCharacter_one_eq_cof_nhds (FreeUniformTopologicalGroup X)
  rcases Order.cof_eq_one_or_aleph0_le_of_isDirectedOrder
    (uniformity X).RevInclusionPoset with hcof1 | hcof_ge
  · rw [hχ_eq, cof_nhds_one_freeUniformTopologicalGroup_eq_one_of_cof_uniformity_eq_one hcof1]
    refine ⟨?_, fun hne ↦ absurd hcof1 hne⟩
    have h1_lt_dom : (1 : Cardinal.{0}) < Order.dominatingNumber :=
      Cardinal.one_lt_aleph0.trans
        (Order.aleph0_lt_boundingNumber.trans_le Order.boundingNumber_le_dominatingNumber)
    simpa only [Cardinal.lift_one] using Cardinal.lift_le.{u, 0}.mpr h1_lt_dom.le
  · have hcof_eq : Order.cof (uniformity X).RevInclusionPoset = ℵ₀ := le_antisymm hcof hcof_ge
    have hU_nat := tukeyEquiv_nat_of_cof_eq_aleph0 (uniformity X).RevInclusionPoset hcof_eq
    have hN_nat := nickolas_tkachenko_freeUniformTopologicalGroup_nhds_one_tukeyEquiv
      X hnarrow hU_nat
    have heq_dom : TopologicalSpace.pointCharacter (1 : FreeUniformTopologicalGroup X) =
        Cardinal.lift.{u} Order.dominatingNumber := by
      rw [hχ_eq, ← Order.cof_fun_nat_eq_dominatingNumber]
      simpa only [Cardinal.lift_uzero] using hN_nat.lift_cof_congr
    exact ⟨heq_dom.le, fun _ ↦ heq_dom⟩

end NickolasTkachenkoCountableBase

end Papers.arxiv_2605_25445
