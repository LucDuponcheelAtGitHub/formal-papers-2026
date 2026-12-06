module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthew Collinson,
"Topologically valued transition structures", arXiv:2604.14031v1,
https://arxiv.org/abs/2604.14031v1. Original paper copyright (c) 2026 Matthew Collinson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/
public import PaperLib.CategoryTheory.Adjunction.Idempotent
public import Papers.arxiv_2604_14031.Functors

/-!
# Algebraic and Geometric Units and Idempotent Contravariant Adjunctions

This module formalizes Section 5 of Matthew Collinson, *Topologically valued transition structures*
(`arXiv:2604.14031v1`), establishing the algebraic and geometric unit natural transformations, their
transposed isomorphism and strict equality theorems, and the resulting idempotent contravariant
adjunctions between topologically valued transition structures (plots) and enriched frames over
topological spaces (gardens):
- **Algebraic unit** $\Game_{\mathfrak{A}} : \mathfrak{A} \to (\mathcal{G} \circ \mathcal{F})
  \mathfrak{A}$ (`Garden.algUnit`): the covering frame homomorphism $\alpha : A \to \mathcal{O}S$ of
  any garden $\mathfrak{A} = (A, \alpha, S)$ is a lax bed morphism into the harvest-lifted topology
  bed `A.harvestPlot.opensBed` (`Garden.cover_box_le_boxLift`, `Garden.cover_dia_le_diaLift`,
  `Garden.coverBedHom`), assembling into the natural transformation `algUnitNatTrans` (and opposite
  counit `algCounitNatTrans`).
- **Geometric unit** $\Finv_{\mathfrak{S}} : \mathfrak{S} \to (\mathcal{F} \circ \mathcal{G})
  \mathfrak{S}$ (`PlotL.geomUnit`): each node $P$ of a plot $\mathfrak{S} = (\mathbb{S}, \sigma, S)$
  determines an open stalk $\mathrm{St}(P) = (\overline{\sigma[P^\to]})^c$ (`Plot.nodeStalk`,
  `Plot.coe_nodeStalk`) and an open-neighborhood bloom filter $\mathrm{Bl}(P)$ (`Plot.nodeBloom`),
  forming a healthy flower of `S.toGarden` (`Plot.geomUnitHealthyFlower`). This induces a lentile
  plot map (`Plot.isLentile_geomUnitPlotHom`) natural with respect to lentile plot morphisms
  (`PlotHom.IsLentile.nodeStalk_nodeMap`, `PlotHom.IsLentile.nodeBloom_nodeMap`,
  `PlotLHom.geomUnit_naturality`, `geomUnitNatTrans`, `geomCounitNatTrans`), and shows that every
  plot with surjective valuation maps to a garden with surjective harvest
  (`Plot.IsSurjective.hasSurjectiveHarvest_toGarden`, `surjPlotToSurjGrdn`).
- **Idempotency and strict equality**: on the harvest $\mathcal{F}\mathfrak{A}$ of any garden
  $\mathfrak{A}$, the geometric unit acts by $(p, a, F) \mapsto (p, \alpha(a), \alpha[F])$
  (`Garden.harvestPlot_nodeStalk_eq`, `Garden.harvestPlot_nodeBloom_eq`), yielding the inverse pair
  of plot isomorphisms $\Finv_{\mathcal{F}\mathfrak{A}}$ and $\mathcal{F}(\Game_{\mathfrak{A}})$
  (`Garden.harvestAlgUnitIso`). On the topology garden $\mathcal{G}\mathfrak{S}$ of any plot
  $\mathfrak{S}$, the lifted modal operators coincide strictly (`Plot.opensBed_harvestPlot_eq`),
  giving strict garden equality $(\mathcal{G} \circ \mathcal{F} \circ \mathcal{G})\mathfrak{S} =
  \mathcal{G}\mathfrak{S}$ (`Plot.toGarden_harvestPlot_eq`) and inverse garden morphisms
  (`Plot.toGardenGeomUnitIso`).
- **Idempotent contravariant adjunctions**: `plotGrdnAdjunction`, `grdnPlotAdjunction`, their
  surjective-valuation specializations `surjPlotGrdnAdjunction` and `surjGrdnPlotAdjunction`, their
  fixed-space fibre specialization `plotLFibreGrdnFibreAdjunction`, all certified as
  `CategoryTheory.Adjunction.IsIdempotent`, together with the induced Applegate–Tierney fixed
  essential-image equivalence `plotGrdnEssImageEquivalence` and a concrete non-flat surjective
  Sierpinski plot witness (`Plot.nonFlatSierpinskiPlot`).

## Main declarations

- `Garden.cover_box_le_boxLift`, `Garden.cover_dia_le_diaLift`, `Garden.coverBedHom`,
  `Garden.algUnit`, `GardenHom.algUnit_naturality`, `algUnitNatTrans`, `algCounitNatTrans`:
  algebraic unit morphism and naturality.
- `Plot.nodeStalk`, `Plot.coe_nodeStalk`, `Plot.nodeBloom`, `Plot.geomUnitFlower`,
  `Plot.geomUnitHealthyFlower`, `Plot.IsSurjective.hasSurjectiveHarvest_toGarden`,
  `surjPlotToSurjGrdn`, `surjPlotOpToSurjGrdn`: geometric unit flowers and surjective-harvest
  preservation.
- `Plot.geomUnitPlotHom`, `Plot.isUpLentile_geomUnitPlotHom`,
  `Plot.isClosureLentile_geomUnitPlotHom`, `Plot.isLentile_geomUnitPlotHom`, `PlotL.geomUnit`,
  `PlotHom.IsLentile.nodeStalk_nodeMap`, `PlotHom.IsLentile.nodeBloom_nodeMap`,
  `PlotLHom.geomUnit_naturality`, `geomUnitNatTrans`, `geomCounitNatTrans`: lentility and naturality
  of the geometric unit.
- `Garden.harvestPlot_nodeStalk_eq`, `Garden.harvestPlot_nodeBloom_eq`,
  `Garden.geomUnit_comp_harvestPlotLHom_algUnit`, `Garden.harvestPlotLHom_algUnit_comp_geomUnit`,
  `Garden.harvestAlgUnitIso`: evaluation of $\Finv_{\mathcal{F}\mathfrak{A}}$ and the algebraic
  induced isomorphism in `PlotL`.
- `Plot.boxLift_le_harvestPlot_boxLift`, `Plot.diaLift_le_harvestPlot_diaLift`,
  `Plot.harvestPlot_boxLift_le_boxLift`, `Plot.harvestPlot_diaLift_le_diaLift`,
  `Plot.opensBed_harvestPlot_eq`, `Plot.toGarden_harvestPlot_eq`, `Plot.toGardenGeomUnitIso`:
  equality of lifted modal operators and strict equality $\overline{\mathcal{G}}\mathfrak{S} =
  \mathcal{G}\mathfrak{S}$.
- `plotGrdnAdjunction`, `instIsIdempotentPlotGrdnAdjunction`, `plotGrdnEssImageEquivalence`,
  `grdnPlotAdjunction`, `instIsIdempotentGrdnPlotAdjunction`, `surjPlotGrdnAdjunction`,
  `instIsIdempotentSurjPlotGrdnAdjunction`, `surjGrdnPlotAdjunction`,
  `instIsIdempotentSurjGrdnPlotAdjunction`, `plotLFibreGrdnFibreAdjunction`,
  `instIsIdempotentPlotLFibreGrdnFibreAdjunction`: idempotent contravariant adjunctions and fixed
  essential-image equivalence.
- `Plot.nonFlatSierpinskiPlot`, `Plot.isSurjective_nonFlatSierpinskiPlot`,
  `Plot.not_injective_val_nonFlatSierpinskiPlot`,
  `Plot.nonFlatSierpinskiPlot_diaLift_singleton_true_ne_bot`,
  `Plot.geomUnitHealthyFlower_zero_ne_one_nonFlatSierpinskiPlot`: non-flat surjective witness.

## Source correspondence

- `Topsy-paper.tex` (`arXiv:2604.14031v1`, Section 5):
  - Section 5.1 (`\label{subsec5.1}`), Lemma `\label{item-250-a}`, Definition of
    $\Game_{\mathfrak{A}}$, and Naturality Theorem (lines 1602–1720):
    `Garden.cover_box_le_boxLift`, `Garden.cover_dia_le_diaLift`, `Garden.coverBedHom`,
    `Garden.algUnit`, `GardenHom.algUnit_naturality`, `algUnitNatTrans`, `algCounitNatTrans`.
  - Section 5.2 (`\label{subsec5.2}`), Definition `\label{item-250-g}`, Flower & Healthiness Lemmas
    (`\label{item-250-f}`), Lentility Theorem, and Naturality Theorem (lines 1772–2116):
    `Plot.nodeStalk`, `Plot.coe_nodeStalk`, `Plot.nodeBloom`, `Plot.geomUnitFlower`,
    `Plot.geomUnitFlower_rel`, `Plot.isHealthySet_range_geomUnitFlower`,
    `Plot.geomUnitHealthyFlower`, `Plot.geomUnitPlotHom`, `Plot.isUpLentile_geomUnitPlotHom`,
    `Plot.isClosureLentile_geomUnitPlotHom`, `Plot.isLentile_geomUnitPlotHom`, `PlotL.geomUnit`,
    `PlotHom.IsLentile.nodeStalk_nodeMap`, `PlotHom.IsLentile.nodeBloom_nodeMap`,
    `PlotLHom.geomUnit_naturality`, `geomUnitNatTrans`, `geomCounitNatTrans`.
  - Section 5.3 (`\label{sec5.3}`), Theorem `\label{item-250-k}`, Algebraic Induced Isomorphism
    Theorem, Geometric Induced Isomorphism Lemmas & Strict Equality Theorem, and Idempotent
    Contravariant Adjunction (lines 2283–2533): `Garden.harvestPlot_nodeStalk_eq`,
    `Garden.harvestPlot_nodeBloom_eq`, `Garden.geomUnit_comp_harvestPlotLHom_algUnit`,
    `Garden.harvestPlotLHom_algUnit_comp_geomUnit`, `Garden.harvestAlgUnitIso`,
    `Plot.boxLift_le_harvestPlot_boxLift`, `Plot.diaLift_le_harvestPlot_diaLift`,
    `Plot.harvestPlot_boxLift_le_boxLift`, `Plot.harvestPlot_diaLift_le_diaLift`,
    `Plot.opensBed_harvestPlot_eq`, `Plot.toGarden_harvestPlot_eq`, `Plot.toGardenGeomUnitIso`,
    `plotGrdnAdjunction`, `instIsIdempotentPlotGrdnAdjunction`, `plotGrdnEssImageEquivalence`,
    `grdnPlotAdjunction`, `instIsIdempotentGrdnPlotAdjunction`, `surjPlotGrdnAdjunction`,
    `instIsIdempotentSurjPlotGrdnAdjunction`, `surjGrdnPlotAdjunction`,
    `instIsIdempotentSurjGrdnPlotAdjunction`, `plotLFibreGrdnFibreAdjunction`,
    `instIsIdempotentPlotLFibreGrdnFibreAdjunction`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace Papers.arxiv_2604_14031

/-! ### Section 5.1: The algebraic unit -/

section AlgebraicUnit

universe u

namespace Garden

/-- For any garden `A` and `x : A.bed`, $\alpha([A](x)) \le [\alpha](\alpha(x))$ in the open-set
frame of `A.harvestPlot`. -/
theorem cover_box_le_boxLift (A : Garden.{u}) (x : A.bed) :
    A.cover (A.bed.box x) ≤ A.harvestPlot.boxLift (A.cover x) := by
  refine A.harvestPlot.le_boxLift_iff.mpr fun (P : A.HealthyFlower) hP Q hPQ ↦ ?_
  have hxP : x ∈ P.bloom := P.mem_bloom_of_mem_cover_box hP
  have hrel : (P.toFlower, Q.toFlower) ∈ A.flowerRel :=
    TransitionStructure.mem_succ_iff.mp hPQ
  exact (mem_flowerRel_iff.mp hrel).2 hxP

/-- For any garden `A` and `x : A.bed`,
$\alpha(\langle A\rangle(x)) \le \langle\alpha\rangle(\alpha(x))$ in the open-set frame of
`A.harvestPlot`. -/
theorem cover_dia_le_diaLift (A : Garden.{u}) (x : A.bed) :
    A.cover (A.bed.dia x) ≤ A.harvestPlot.diaLift (A.cover x) := by
  refine A.harvestPlot.le_diaLift_iff.mpr fun (P : A.HealthyFlower) hP ↦ ?_
  have hnot_le : ¬ x ≤ P.stalk := fun hle ↦
    P.notMem_cover_dia_stalk (OrderHomClass.mono A.cover (A.bed.dia_mono hle) hP)
  obtain ⟨Q, hPQ, hxQ⟩ := P.exists_rel_mem_nbhdFilter hnot_le
  exact TransitionStructure.mem_diaOp_iff.mpr ⟨Q, hxQ, hPQ⟩

/-- The covering frame homomorphism `A.cover` of a garden `A` upgraded to a lax bed morphism into
the harvest-lifted topology bed `A.harvestPlot.opensBed`. -/
def coverBedHom (A : Garden.{u}) : BedHom A.bed A.harvestPlot.opensBed where
  toFrameHom := A.cover
  map_box_le' := A.cover_box_le_boxLift
  map_dia_le' := A.cover_dia_le_diaLift

/-- Structural unfolding equation for `Garden.coverBedHom`. -/
lemma coverBedHom_def (A : Garden.{u}) :
    A.coverBedHom =
      { toFrameHom := A.cover
        map_box_le' := A.cover_box_le_boxLift
        map_dia_le' := A.cover_dia_le_diaLift } :=
  rfl

@[simp]
lemma coverBedHom_toFrameHom (A : Garden.{u}) : A.coverBedHom.toFrameHom = A.cover :=
  rfl

@[simp, grind =]
lemma coverBedHom_apply (A : Garden.{u}) (x : A.bed) : A.coverBedHom x = A.cover x :=
  rfl

/-- The algebraic unit garden morphism $\Game_{\mathfrak{A}} = (\mathrm{id}_S, \alpha) :
\mathfrak{A} \to (\mathcal{G} \circ \mathcal{F})\mathfrak{A}$. -/
def algUnit (A : Garden.{u}) : GardenHom A A.harvestPlot.toGarden where
  spaceMap := ContinuousMap.id A.space
  bedHom := A.coverBedHom
  comm' _ := rfl

/-- Structural unfolding equation for `Garden.algUnit`. -/
lemma algUnit_def (A : Garden.{u}) :
    A.algUnit =
      { spaceMap := ContinuousMap.id A.space
        bedHom := A.coverBedHom
        comm' := fun _ ↦ rfl } :=
  rfl

@[simp]
lemma algUnit_spaceMap (A : Garden.{u}) : A.algUnit.spaceMap = ContinuousMap.id A.space :=
  rfl

@[simp]
lemma algUnit_bedHom (A : Garden.{u}) : A.algUnit.bedHom = A.coverBedHom :=
  rfl

end Garden

/-- Naturality square $f \gg \Game_{\mathfrak{A}} = \Game_{\mathfrak{B}} \gg
(\mathcal{G} \circ \mathcal{F})(f)$ for any garden morphism `f : GardenHom B A`. -/
theorem GardenHom.algUnit_naturality {B A : Garden.{u}} (f : GardenHom B A) :
    @CategoryStruct.comp Garden.{u} _ B A A.harvestPlot.toGarden f A.algUnit =
      @CategoryStruct.comp Garden.{u} _ B B.harvestPlot.toGarden A.harvestPlot.toGarden
        B.algUnit f.harvestPlotLHom.toGardenHom := by
  refine GardenHom.ext rfl (BedHom.ext fun b ↦ ?_)
  exact (f.comm b).symm

/-- Natural transformation $\Game : \mathbf{1}_{\mathbf{Grdn}} \Rightarrow \mathcal{G} \circ
\mathcal{F}$ on `Garden.{u}`. -/
def algUnitNatTrans : 𝟭 Garden.{u} ⟶ grdnToPlotOp.{u} ⋙ plotOpToGrdn.{u} where
  app A := A.algUnit
  naturality _ _ f := f.algUnit_naturality

@[simp]
lemma algUnitNatTrans_app (A : Garden.{u}) : algUnitNatTrans.app A = A.algUnit :=
  rfl

/-- Opposite presentation $\Game^{\mathrm{op}} : \mathcal{F} \circ \mathcal{G} \Rightarrow
\mathbf{1}_{\mathbf{Grdn}^{\mathrm{op}}}$ serving as the counit on `(Garden.{u})ᵒᵖ`. -/
def algCounitNatTrans : grdnOpToPlot.{u} ⋙ plotToGrdn.{u} ⟶ 𝟭 (Garden.{u})ᵒᵖ where
  app A := Quiver.Hom.op A.unop.algUnit
  naturality _ _ f := congrArg Quiver.Hom.op f.unop.algUnit_naturality.symm

@[simp]
lemma algCounitNatTrans_app (A : (Garden.{u})ᵒᵖ) :
    algCounitNatTrans.app A = Quiver.Hom.op A.unop.algUnit :=
  rfl

end AlgebraicUnit

/-! ### Section 5.2: The geometric unit -/

section GeometricUnit

universe u

namespace Plot

/-- The open stalk $\mathrm{St}(P) \in \mathcal{O}S$ attached to a node `P` of a plot `S`,
characterized by $U \le \mathrm{St}(P) \iff \sigma^{-1}(U) \subseteq (P^\to)^c$. -/
def nodeStalk (S : Plot.{u}) (P : S.nodes) : Opens S.space :=
  S.valPreimageFrameHom.rightAdjoint (S.nodes.succ P)ᶜ

/-- Definitional expansion of `Plot.nodeStalk`. -/
lemma nodeStalk_def (S : Plot.{u}) (P : S.nodes) :
    S.nodeStalk P = S.valPreimageFrameHom.rightAdjoint (S.nodes.succ P)ᶜ :=
  rfl

/-- Universal Galois-connection characterization of `Plot.nodeStalk`:
$U \le \mathrm{St}(P) \iff \sigma^{-1}(U) \subseteq (P^\to)^c$. -/
@[simp]
theorem le_nodeStalk_iff {S : Plot.{u}} {P : S.nodes} {U : Opens S.space} :
    U ≤ S.nodeStalk P ↔ S.val ⁻¹' (U : Set S.space) ⊆ (S.nodes.succ P)ᶜ :=
  S.valPreimageFrameHom.le_rightAdjoint_iff

/-- Counit inclusion $\sigma^{-1}(\mathrm{St}(P)) \subseteq (P^\to)^c$. -/
theorem val_preimage_nodeStalk_subset (S : Plot.{u}) (P : S.nodes) :
    S.val ⁻¹' (S.nodeStalk P : Set S.space) ⊆ (S.nodes.succ P)ᶜ :=
  S.le_nodeStalk_iff.mp le_rfl

/-- Explicit topological formula $\mathrm{St}(P) = (\overline{\sigma[P^\to]})^c$ for the carrier of
`Plot.nodeStalk`. -/
theorem coe_nodeStalk (S : Plot.{u}) (P : S.nodes) :
    (S.nodeStalk P : Set S.space) = (closure (S.val '' S.nodes.succ P))ᶜ := by
  let W : Opens S.space :=
    ⟨(closure (S.val '' S.nodes.succ P))ᶜ, isClosed_closure.isOpen_compl⟩
  suffices hW : S.nodeStalk P = W from congrArg SetLike.coe hW
  refine le_antisymm (fun p hp hpcl ↦ ?_) (S.le_nodeStalk_iff.mpr fun Q hQW hPQ ↦ ?_)
  · obtain ⟨_, ⟨hpSt, Q, hPQ, rfl⟩⟩ :=
      mem_closure_iff.mp hpcl (S.nodeStalk P) (S.nodeStalk P).isOpen hp
    exact S.val_preimage_nodeStalk_subset P hpSt hPQ
  · exact hQW (subset_closure ⟨Q, hPQ, rfl⟩)

/-- The bloom filter $\mathrm{Bl}(P) = \{U \in \mathcal{O}S \mid P^\to \subseteq \sigma^{-1}(U)\}$
of open neighborhoods of $\sigma[P^\to]$ attached to a node `P` of a plot `S`. -/
def nodeBloom (S : Plot.{u}) (P : S.nodes) : Order.PFilter (Opens S.space) :=
  Order.PFilter.ofFramePred {U : Opens S.space | S.nodes.succ P ⊆ S.val ⁻¹' (U : Set S.space)}
    (fun _ _ ↦ trivial)
    (fun _ _ hU hV _ hQ ↦ ⟨hU hQ, hV hQ⟩)
    (fun _ _ hUV hU _ hQ ↦ hUV (hU hQ))

/-- Underlying carrier-set equation for `Plot.nodeBloom`. -/
lemma nodeBloom_def (S : Plot.{u}) (P : S.nodes) :
    (S.nodeBloom P : Set (Opens S.space)) =
      {U : Opens S.space | S.nodes.succ P ⊆ S.val ⁻¹' (U : Set S.space)} :=
  rfl

@[simp, norm_cast]
lemma coe_nodeBloom (S : Plot.{u}) (P : S.nodes) :
    (S.nodeBloom P : Set (Opens S.space)) =
      {U : Opens S.space | S.nodes.succ P ⊆ S.val ⁻¹' (U : Set S.space)} :=
  rfl

/-- An open set `U` belongs to `S.nodeBloom P` iff `S.nodes.succ P ⊆ S.val ⁻¹' U`. -/
@[simp, grind =]
theorem mem_nodeBloom_iff {S : Plot.{u}} {P : S.nodes} {U : Opens S.space} :
    U ∈ S.nodeBloom P ↔ S.nodes.succ P ⊆ S.val ⁻¹' (U : Set S.space) :=
  Iff.rfl

/-- The flower $(\sigma(P), \mathrm{St}(P), \mathrm{Bl}(P))$ of `S.toGarden` attached to a node `P`
of a plot `S`. -/
def geomUnitFlower (S : Plot.{u}) (P : S.nodes) : S.toGarden.Flower where
  root := S.val P
  stalk := S.nodeStalk P
  bloom := S.nodeBloom P
  stalk_mem_diaSet := S.mem_toGarden_diaSet_iff.mpr fun hP ↦ by
    have hmem := S.val_preimage_diaLift_subset (S.nodeStalk P) hP
    obtain ⟨Q, hQSt, hPQ⟩ := TransitionStructure.mem_diaOp_iff.mp hmem
    exact S.val_preimage_nodeStalk_subset P hQSt (TransitionStructure.mem_succ_iff.mpr hPQ)
  boxFilter_le_bloom W hW := S.val_preimage_boxLift_subset W hW

@[simp]
lemma geomUnitFlower_root (S : Plot.{u}) (P : S.nodes) :
    (S.geomUnitFlower P).root = S.val P :=
  rfl

@[simp]
lemma geomUnitFlower_stalk (S : Plot.{u}) (P : S.nodes) :
    (S.geomUnitFlower P).stalk = S.nodeStalk P :=
  rfl

@[simp]
lemma geomUnitFlower_bloom (S : Plot.{u}) (P : S.nodes) :
    (S.geomUnitFlower P).bloom = S.nodeBloom P :=
  rfl

/-- Every node transition `(P, Q) ∈ S.nodes.rel` induces a flower transition
`(S.geomUnitFlower P, S.geomUnitFlower Q) ∈ S.toGarden.flowerRel`. -/
theorem geomUnitFlower_rel {S : Plot.{u}} {P Q : S.nodes} (h : (P, Q) ∈ S.nodes.rel) :
    (S.geomUnitFlower P, S.geomUnitFlower Q) ∈ S.toGarden.flowerRel :=
  ⟨fun hQ ↦ S.val_preimage_nodeStalk_subset P hQ (TransitionStructure.mem_succ_iff.mpr h),
    fun _ hU ↦ hU (TransitionStructure.mem_succ_iff.mpr h)⟩

/-- For any plot `S`, the range `Set.range S.geomUnitFlower` is a healthy set of flowers in
`S.toGarden`. -/
theorem isHealthySet_range_geomUnitFlower (S : Plot.{u}) :
    S.toGarden.IsHealthySet (Set.range S.geomUnitFlower) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨P, rfl⟩ U hU
    let U₀ : Opens S.space := U
    have hU₀ : U₀ ∉ S.nodeBloom P := hU
    rw [mem_nodeBloom_iff, Set.not_subset] at hU₀
    obtain ⟨Q, hPQ, hQU⟩ := hU₀
    exact ⟨S.geomUnitFlower Q, ⟨Q, rfl⟩,
      S.geomUnitFlower_rel (TransitionStructure.mem_succ_iff.mp hPQ), hQU⟩
  · rintro _ ⟨P, rfl⟩ U hU
    let U₀ : Opens S.space := U
    have hnot : ¬ S.val ⁻¹' (U₀ : Set S.space) ⊆ (S.nodes.succ P)ᶜ :=
      fun hsub ↦ hU (S.le_nodeStalk_iff.mpr hsub)
    rw [Set.not_subset] at hnot
    obtain ⟨Q, hQU, hPQc⟩ := hnot
    rw [Set.notMem_compl_iff, TransitionStructure.mem_succ_iff] at hPQc
    exact ⟨S.geomUnitFlower Q, ⟨Q, rfl⟩, S.geomUnitFlower_rel hPQc, hQU⟩

/-- Every node flower `S.geomUnitFlower P` is healthy in `S.toGarden`. -/
theorem isHealthy_geomUnitFlower (S : Plot.{u}) (P : S.nodes) :
    (S.geomUnitFlower P).IsHealthy :=
  ⟨Set.range S.geomUnitFlower, S.isHealthySet_range_geomUnitFlower, ⟨P, rfl⟩⟩

/-- The bundled healthy flower $\Finv_{\mathfrak{S}}(P) = (\sigma(P), \mathrm{St}(P),
\mathrm{Bl}(P))$ of `S.toGarden` attached to a node `P : S.nodes`. -/
def geomUnitHealthyFlower (S : Plot.{u}) (P : S.nodes) : S.toGarden.HealthyFlower :=
  ⟨S.geomUnitFlower P, S.isHealthy_geomUnitFlower P⟩

@[simp]
lemma geomUnitHealthyFlower_toFlower (S : Plot.{u}) (P : S.nodes) :
    (S.geomUnitHealthyFlower P).toFlower = S.geomUnitFlower P :=
  rfl

@[simp]
lemma geomUnitHealthyFlower_root (S : Plot.{u}) (P : S.nodes) :
    (S.geomUnitHealthyFlower P).root = S.val P :=
  rfl

@[simp]
lemma geomUnitHealthyFlower_stalk (S : Plot.{u}) (P : S.nodes) :
    (S.geomUnitHealthyFlower P).stalk = S.nodeStalk P :=
  rfl

@[simp]
lemma geomUnitHealthyFlower_bloom (S : Plot.{u}) (P : S.nodes) :
    (S.geomUnitHealthyFlower P).bloom = S.nodeBloom P :=
  rfl

/-- Whenever a plot `S` has a surjective valuation, the topology garden `S.toGarden` has a
surjective healthy-flower harvest. -/
theorem IsSurjective.hasSurjectiveHarvest_toGarden {S : Plot.{u}} (hS : S.IsSurjective) :
    S.toGarden.HasSurjectiveHarvest := fun p ↦
  let ⟨P, hP⟩ := hS p
  ⟨S.geomUnitHealthyFlower P, hP⟩

/-- The discrete transition morphism `P ↦ S.geomUnitHealthyFlower P` from `S.nodes` into the
harvest transition structure `S.toGarden.harvestNodes`. -/
def geomUnitNodeHom (S : Plot.{u}) : TransitionHom S.nodes S.toGarden.harvestNodes where
  toFun := S.geomUnitHealthyFlower
  map_rel' _ _ h := S.geomUnitFlower_rel h

@[simp, grind =]
lemma geomUnitNodeHom_apply (S : Plot.{u}) (P : S.nodes) :
    S.geomUnitNodeHom P = S.geomUnitHealthyFlower P :=
  rfl

/-- The geometric unit plot map $\Finv_{\mathfrak{S}} : \mathfrak{S} \to
(\mathcal{F} \circ \mathcal{G})\mathfrak{S}$ over `ContinuousMap.id S.space`. -/
def geomUnitPlotHom (S : Plot.{u}) : PlotHom S S.toGarden.harvestPlot where
  spaceMap := ContinuousMap.id S.space
  nodeMap := S.geomUnitNodeHom
  comm' _ := rfl

@[simp]
lemma geomUnitPlotHom_spaceMap (S : Plot.{u}) :
    S.geomUnitPlotHom.spaceMap = ContinuousMap.id S.space :=
  rfl

@[simp]
lemma geomUnitPlotHom_nodeMap (S : Plot.{u}) :
    S.geomUnitPlotHom.nodeMap = S.geomUnitNodeHom :=
  rfl

/-- For every plot `S`, `S.geomUnitPlotHom` satisfies the specialization-lifting condition
`PlotHom.IsUpLentile`. -/
theorem isUpLentile_geomUnitPlotHom (S : Plot.{u}) : S.geomUnitPlotHom.IsUpLentile := by
  intro P (R : S.toGarden.HealthyFlower) hPR
  have hPR' : (S.geomUnitFlower P, R.toFlower) ∈ S.toGarden.flowerRel := hPR
  let r : S.space := R.root
  let U : Opens S.space := ⟨(closure ({r} : Set S.space))ᶜ, isClosed_closure.isOpen_compl⟩
  have hU_not_bloom : U ∉ S.nodeBloom P := by
    intro hU
    have hR : r ∈ U := (Garden.mem_flowerRel_iff.mp hPR').2 hU
    exact hR (TopologicalSpace.specLe_refl r)
  rw [mem_nodeBloom_iff, Set.not_subset] at hU_not_bloom
  obtain ⟨Q, hPQ, hQU⟩ := hU_not_bloom
  change S.val Q ∉ (closure ({r} : Set S.space))ᶜ at hQU
  rw [Set.notMem_compl_iff, ← TopologicalSpace.specLe_iff_mem_closure_singleton] at hQU
  exact ⟨Q, TransitionStructure.mem_succ_iff.mp hPQ, hQU⟩

/-- For every plot `S`, `S.geomUnitPlotHom` satisfies the open-neighborhood lifting condition
`PlotHom.IsClosureLentile`. -/
theorem isClosureLentile_geomUnitPlotHom (S : Plot.{u}) : S.geomUnitPlotHom.IsClosureLentile := by
  intro P (R : S.toGarden.HealthyFlower) (U : Opens S.space) hPR hRU
  have hPR' : (S.geomUnitFlower P, R.toFlower) ∈ S.toGarden.flowerRel := hPR
  have hR_not_stalk : R.root ∉ S.nodeStalk P := (Garden.mem_flowerRel_iff.mp hPR').1
  have hnot_le : ¬ U ≤ S.nodeStalk P := fun hle ↦ hR_not_stalk (hle hRU)
  rw [S.le_nodeStalk_iff, Set.not_subset] at hnot_le
  obtain ⟨Q, hQU, hPQc⟩ := hnot_le
  rw [Set.notMem_compl_iff, TransitionStructure.mem_succ_iff] at hPQc
  exact ⟨Q, hPQc, hQU⟩

/-- For every plot `S`, the geometric unit plot map `S.geomUnitPlotHom` is lentile. -/
theorem isLentile_geomUnitPlotHom (S : Plot.{u}) : S.geomUnitPlotHom.IsLentile :=
  PlotHom.isLentile_iff_isUpLentile_and_isClosureLentile.mpr
    ⟨S.isUpLentile_geomUnitPlotHom, S.isClosureLentile_geomUnitPlotHom⟩

end Plot

/-- Convert a surjective plot `S : SurjPlot` into a surjective-harvest garden `SurjGarden`. -/
def SurjPlot.toSurjGarden (S : SurjPlot.{u}) : SurjGarden.{u} :=
  ⟨S.toPlot.toGarden, S.isSurjective.hasSurjectiveHarvest_toGarden⟩

/-- Convert an object `S : SurjPlotL` into a surjective-harvest garden `SurjGarden`. -/
def SurjPlotL.toSurjGarden (S : SurjPlotL.{u}) : SurjGarden.{u} :=
  ⟨S.toPlotL.toPlot.toGarden, S.isSurjective.hasSurjectiveHarvest_toGarden⟩

/-- Contravariant topology-enrichment functor `SurjPlotL.{u} ⥤ (SurjGarden.{u})ᵒᵖ` on plots with
surjective valuations. -/
def surjPlotToSurjGrdn : SurjPlotL.{u} ⥤ (SurjGarden.{u})ᵒᵖ where
  obj S := Opposite.op S.toSurjGarden
  map {S T} f := @Quiver.Hom.op SurjGarden.{u} _ T.toSurjGarden S.toSurjGarden f.toGardenHom
  map_id S := congrArg (@Quiver.Hom.op SurjGarden.{u} _ S.toSurjGarden S.toSurjGarden)
    (PlotLHom.toGardenHom_id S.toPlotL)
  map_comp {S _ U} f g := congrArg (@Quiver.Hom.op SurjGarden.{u} _ U.toSurjGarden S.toSurjGarden)
    (PlotLHom.toGardenHom_comp g f)

@[simp]
lemma surjPlotToSurjGrdn_obj (S : SurjPlotL.{u}) :
    surjPlotToSurjGrdn.obj S = Opposite.op S.toSurjGarden :=
  rfl

@[simp]
lemma surjPlotToSurjGrdn_map {S T : SurjPlotL.{u}} (f : S ⟶ T) :
    surjPlotToSurjGrdn.map f =
      @Quiver.Hom.op SurjGarden.{u} _ T.toSurjGarden S.toSurjGarden f.toGardenHom :=
  rfl

/-- Opposite-domain presentation `(SurjPlotL.{u})ᵒᵖ ⥤ SurjGarden.{u}` of the surjective
topology-enrichment functor. -/
def surjPlotOpToSurjGrdn : (SurjPlotL.{u})ᵒᵖ ⥤ SurjGarden.{u} where
  obj S := S.unop.toSurjGarden
  map f := f.unop.toGardenHom
  map_id S := PlotLHom.toGardenHom_id S.unop.toPlotL
  map_comp f g := PlotLHom.toGardenHom_comp f.unop g.unop

@[simp]
lemma surjPlotOpToSurjGrdn_obj (S : (SurjPlotL.{u})ᵒᵖ) :
    surjPlotOpToSurjGrdn.obj S = S.unop.toSurjGarden :=
  rfl

@[simp]
lemma surjPlotOpToSurjGrdn_map {S T : (SurjPlotL.{u})ᵒᵖ} (f : S ⟶ T) :
    surjPlotOpToSurjGrdn.map f = f.unop.toGardenHom :=
  rfl

/-- The bundled geometric unit lentile morphism $\Finv_{\mathfrak{S}} : \mathfrak{S} \to
(\mathcal{F} \circ \mathcal{G})\mathfrak{S}$ in `PlotL`. -/
def PlotL.geomUnit (S : PlotL.{u}) : PlotLHom S S.toPlot.toGarden.harvestPlotL where
  toPlotHom := S.toPlot.geomUnitPlotHom
  isLentile := S.toPlot.isLentile_geomUnitPlotHom

/-- Structural unfolding equation for `PlotL.geomUnit`. -/
lemma PlotL.geomUnit_def (S : PlotL.{u}) :
    S.geomUnit = ⟨S.toPlot.geomUnitPlotHom, S.toPlot.isLentile_geomUnitPlotHom⟩ :=
  rfl

@[simp]
lemma PlotL.geomUnit_toPlotHom (S : PlotL.{u}) :
    S.geomUnit.toPlotHom = S.toPlot.geomUnitPlotHom :=
  rfl

namespace PlotHom

/-- Stalk naturality identity $(\mathrm{St} \circ \Phi)(P) = (\phi_* \circ \mathrm{St})(P)$ along
any lentile plot map `f = (φ, Φ) : PlotHom S T`. -/
theorem IsLentile.nodeStalk_nodeMap {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile)
    (P : S.nodes) :
    T.nodeStalk (f.nodeMap P) = (Opens.comap f.spaceMap).rightAdjoint (S.nodeStalk P) := by
  obtain ⟨_, hfCl⟩ := isLentile_iff_isUpLentile_and_isClosureLentile.mp hf
  refine eq_of_forall_le_iff fun V ↦ ?_
  rw [T.le_nodeStalk_iff, (Opens.comap f.spaceMap).le_rightAdjoint_iff, S.le_nodeStalk_iff]
  refine ⟨fun hT Q hQV hPQ ↦ ?_, fun hS R hRV hPR ↦ ?_⟩
  · have hVQ : T.val (f.nodeMap Q) ∈ V := by
      rw [← f.comm Q]
      exact hQV
    exact hT hVQ (TransitionStructure.mem_succ_iff.mpr
      (f.nodeMap.map_rel (TransitionStructure.mem_succ_iff.mp hPQ)))
  · obtain ⟨Q, hPQ, hQV⟩ := hfCl P R V (TransitionStructure.mem_succ_iff.mp hPR) hRV
    exact hS hQV (TransitionStructure.mem_succ_iff.mpr hPQ)

/-- Bloom naturality identity $(\mathrm{Bl} \circ \Phi)(P) = (\phi^\Leftarrow \circ \mathrm{Bl})(P)$
along any lentile plot map `f = (φ, Φ) : PlotHom S T`. -/
theorem IsLentile.nodeBloom_nodeMap {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile)
    (P : S.nodes) :
    T.nodeBloom (f.nodeMap P) =
      Order.PFilter.comapFrameHom (Opens.comap f.spaceMap) (S.nodeBloom P) := by
  obtain ⟨hfUp, _⟩ := isLentile_iff_isUpLentile_and_isClosureLentile.mp hf
  refine SetLike.ext fun V ↦ ?_
  rw [Plot.mem_nodeBloom_iff, Order.PFilter.mem_comapFrameHom_iff, Plot.mem_nodeBloom_iff]
  refine ⟨fun hT Q hPQ ↦ ?_, fun hS R hPR ↦ ?_⟩
  · have hR : f.nodeMap Q ∈ T.nodes.succ (f.nodeMap P) :=
      TransitionStructure.mem_succ_iff.mpr
        (f.nodeMap.map_rel (TransitionStructure.mem_succ_iff.mp hPQ))
    change f.spaceMap (S.val Q) ∈ V
    rw [f.comm Q]
    exact hT hR
  · obtain ⟨Q, hPQ, hspec⟩ := hfUp P R (TransitionStructure.mem_succ_iff.mp hPR)
    have hQV : f.spaceMap (S.val Q) ∈ V := hS (TransitionStructure.mem_succ_iff.mpr hPQ)
    exact (TopologicalSpace.specLe_iff_forall_opens.mp hspec) V hQV

end PlotHom

/-- Naturality square $f \gg \Finv_{\mathfrak{T}} = \Finv_{\mathfrak{S}} \gg
(\mathcal{F} \circ \mathcal{G})(f)$ for any lentile plot morphism `f : PlotLHom S T`. -/
theorem PlotLHom.geomUnit_naturality {S T : PlotL.{u}} (f : PlotLHom S T) :
    @CategoryStruct.comp PlotL.{u} _ S T T.toPlot.toGarden.harvestPlotL f T.geomUnit =
      @CategoryStruct.comp PlotL.{u} _ S S.toPlot.toGarden.harvestPlotL
        T.toPlot.toGarden.harvestPlotL S.geomUnit f.toGardenHom.harvestPlotLHom := by
  refine PlotLHom.ext (PlotHom.ext rfl (TransitionHom.ext fun P ↦ ?_))
  exact Garden.HealthyFlower.ext_components (f.toPlotHom.comm P).symm
    (f.isLentile.nodeStalk_nodeMap P) (f.isLentile.nodeBloom_nodeMap P)

/-- Natural transformation $\Finv : \mathbf{1}_{\mathbf{PlotL}} \Rightarrow \mathcal{F} \circ
\mathcal{G}$ on `PlotL.{u}`. -/
def geomUnitNatTrans : 𝟭 PlotL.{u} ⟶ plotToGrdn.{u} ⋙ grdnOpToPlot.{u} where
  app S := S.geomUnit
  naturality _ _ f := f.geomUnit_naturality

@[simp]
lemma geomUnitNatTrans_app (S : PlotL.{u}) : geomUnitNatTrans.app S = S.geomUnit :=
  rfl

/-- Opposite presentation $\Finv^{\mathrm{op}} : \mathcal{G} \circ \mathcal{F} \Rightarrow
\mathbf{1}_{\mathbf{PlotL}^{\mathrm{op}}}$ serving as the counit on `(PlotL.{u})ᵒᵖ`. -/
def geomCounitNatTrans : plotOpToGrdn.{u} ⋙ grdnToPlotOp.{u} ⟶ 𝟭 (PlotL.{u})ᵒᵖ where
  app S := Quiver.Hom.op S.unop.geomUnit
  naturality _ _ f := congrArg Quiver.Hom.op f.unop.geomUnit_naturality.symm

@[simp]
lemma geomCounitNatTrans_app (S : (PlotL.{u})ᵒᵖ) :
    geomCounitNatTrans.app S = Quiver.Hom.op S.unop.geomUnit :=
  rfl

end GeometricUnit

/-! ### Section 5.3: Idempotency, strict garden equality, and contravariant adjunctions -/

section IdempotencyAndAdjunction

universe u

namespace Garden

/-- For every garden `A` and healthy flower `P : A.HealthyFlower`, the stalk of `P` in
`A.harvestPlot` equals `A.cover P.stalk`. -/
theorem harvestPlot_nodeStalk_eq (A : Garden.{u}) (P : A.HealthyFlower) :
    A.harvestPlot.nodeStalk P = A.cover P.stalk := by
  have hx_iff : ∀ x : A.bed, x ≤ P.stalk ↔ A.cover x ≤ A.harvestPlot.nodeStalk P := by
    intro x
    refine ⟨fun hle ↦ A.harvestPlot.le_nodeStalk_iff.mpr fun (Q : A.HealthyFlower) hQx hPQ ↦ ?_,
      fun hle ↦ ?_⟩
    · have hrel : (P.toFlower, Q.toFlower) ∈ A.flowerRel :=
        TransitionStructure.mem_succ_iff.mp hPQ
      exact (mem_flowerRel_iff.mp hrel).1 (OrderHomClass.mono A.cover hle hQx)
    · have hsub := A.harvestPlot.le_nodeStalk_iff.mp hle
      by_contra hnot
      obtain ⟨Q, hPQ, hxQ⟩ := P.exists_rel_mem_nbhdFilter hnot
      exact hsub hxQ (TransitionStructure.mem_succ_iff.mpr hPQ)
  refine eq_of_forall_le_iff fun V ↦ ?_
  obtain ⟨x, rfl⟩ := A.cover_surjective V
  refine ⟨fun hle ↦ OrderHomClass.mono A.cover ((hx_iff x).mpr hle), fun hle ↦ (hx_iff x).mp ?_⟩
  calc
    x ≤ A.coverClosure x := A.le_coverClosure x
    _ ≤ A.coverClosure P.stalk := OrderHomClass.mono A.coverRightAdjoint hle
    _ = P.stalk := P.coverClosure_stalk_eq

/-- For every garden `A` and healthy flower `P : A.HealthyFlower`, the bloom filter of `P` in
`A.harvestPlot` equals the direct-image filter `Order.PFilter.mapSurjective A.cover
A.cover_surjective P.bloom`. -/
theorem harvestPlot_nodeBloom_eq (A : Garden.{u}) (P : A.HealthyFlower) :
    A.harvestPlot.nodeBloom P =
      Order.PFilter.mapSurjective A.cover A.cover_surjective P.bloom := by
  have hx_iff : ∀ x : A.bed, x ∈ P.bloom ↔ A.cover x ∈ A.harvestPlot.nodeBloom P := by
    intro x
    refine ⟨fun hx ↦ Plot.mem_nodeBloom_iff.mpr fun (Q : A.HealthyFlower) hPQ ↦ ?_,
      fun hmem ↦ ?_⟩
    · have hrel : (P.toFlower, Q.toFlower) ∈ A.flowerRel :=
        TransitionStructure.mem_succ_iff.mp hPQ
      exact (mem_flowerRel_iff.mp hrel).2 hx
    · have hsub := Plot.mem_nodeBloom_iff.mp hmem
      by_contra hnot
      obtain ⟨Q, hPQ, hxQ⟩ := P.exists_rel_notMem_nbhdFilter hnot
      exact hxQ (hsub (TransitionStructure.mem_succ_iff.mpr hPQ))
  refine SetLike.ext fun (V : Opens A.space) ↦
    Iff.trans ?_ (Order.PFilter.mem_mapSurjective_iff).symm
  refine ⟨fun hV ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := A.cover_surjective V
    exact ⟨x, (hx_iff x).mpr hV, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hx_iff y).mp hy

@[simp]
lemma harvestPlot_geomUnitHealthyFlower_root (A : Garden.{u}) (P : A.HealthyFlower) :
    (A.harvestPlot.geomUnitHealthyFlower P).root = P.root :=
  rfl

/-- Evaluation of the stalk component of $\Finv_{\mathcal{F}\mathfrak{A}}(P)$ as
$\alpha(P.\mathrm{stalk})$. -/
theorem harvestPlot_geomUnitHealthyFlower_stalk (A : Garden.{u}) (P : A.HealthyFlower) :
    (A.harvestPlot.geomUnitHealthyFlower P).stalk = A.cover P.stalk :=
  A.harvestPlot_nodeStalk_eq P

/-- Evaluation of the bloom component of $\Finv_{\mathcal{F}\mathfrak{A}}(P)$ as
$\alpha[P.\mathrm{bloom}]$. -/
theorem harvestPlot_geomUnitHealthyFlower_bloom (A : Garden.{u}) (P : A.HealthyFlower) :
    (A.harvestPlot.geomUnitHealthyFlower P).bloom =
      Order.PFilter.mapSurjective A.cover A.cover_surjective P.bloom :=
  A.harvestPlot_nodeBloom_eq P

/-- First composite identity $\Finv_{\mathcal{F}\mathfrak{A}} \gg \mathcal{F}(\Game_{\mathfrak{A}})
= \mathrm{id}_{\mathcal{F}\mathfrak{A}}$ in `PlotL`. -/
theorem geomUnit_comp_harvestPlotLHom_algUnit (A : Garden.{u}) :
    A.harvestPlotL.geomUnit ≫ A.algUnit.harvestPlotLHom = 𝟙 A.harvestPlotL := by
  refine PlotLHom.ext (PlotHom.ext rfl (TransitionHom.ext fun P ↦ ?_))
  refine HealthyFlower.ext_components rfl ?_ ?_
  · change A.coverRightAdjoint (A.harvestPlot.nodeStalk P) = P.stalk
    rw [A.harvestPlot_nodeStalk_eq P]
    exact P.coverClosure_stalk_eq
  · change Order.PFilter.comapFrameHom A.cover (A.harvestPlot.nodeBloom P) = P.bloom
    rw [A.harvestPlot_nodeBloom_eq P]
    exact P.filterClosure_bloom_eq

/-- Second composite identity $\mathcal{F}(\Game_{\mathfrak{A}}) \gg \Finv_{\mathcal{F}\mathfrak{A}}
= \mathrm{id}_{\overline{\mathcal{F}}\mathfrak{A}}$ in `PlotL`. -/
theorem harvestPlotLHom_algUnit_comp_geomUnit (A : Garden.{u}) :
    A.algUnit.harvestPlotLHom ≫ A.harvestPlotL.geomUnit =
      𝟙 A.harvestPlot.toGarden.harvestPlotL := by
  refine PlotLHom.ext (PlotHom.ext rfl (TransitionHom.ext fun R ↦ ?_))
  let P : A.HealthyFlower := A.algUnit.mapHealthyFlower R
  refine HealthyFlower.ext_components rfl ?_ ?_
  · change A.harvestPlot.nodeStalk P = R.stalk
    rw [A.harvestPlot_nodeStalk_eq P]
    exact A.cover_coverRightAdjoint R.stalk
  · change A.harvestPlot.nodeBloom P = R.bloom
    rw [A.harvestPlot_nodeBloom_eq P]
    exact Order.PFilter.mapSurjective_comapFrameHom A.cover A.cover_surjective R.bloom

/-- The algebraic induced isomorphism $\mathcal{F}\mathfrak{A} \cong \overline{\mathcal{F}}
\mathfrak{A}$ in `PlotL` formed by $\Finv_{\mathcal{F}\mathfrak{A}}$ and
$\mathcal{F}(\Game_{\mathfrak{A}})$. -/
def harvestAlgUnitIso (A : Garden.{u}) :
    A.harvestPlotL ≅ A.harvestPlot.toGarden.harvestPlotL where
  hom := A.harvestPlotL.geomUnit
  inv := A.algUnit.harvestPlotLHom
  hom_inv_id := A.geomUnit_comp_harvestPlotLHom_algUnit
  inv_hom_id := A.harvestPlotLHom_algUnit_comp_geomUnit

end Garden

namespace Plot

/-- For every plot `S`, $[\sigma] \le [\overline{\sigma}]$ on `Opens S.space`. -/
theorem boxLift_le_harvestPlot_boxLift (S : Plot.{u}) :
    S.boxLift ≤ S.toGarden.harvestPlot.boxLift :=
  fun U ↦ S.toGarden.cover_box_le_boxLift U

/-- For every plot `S`, $\langle\sigma\rangle \le \langle\overline{\sigma}\rangle$ on
`Opens S.space`. -/
theorem diaLift_le_harvestPlot_diaLift (S : Plot.{u}) :
    S.diaLift ≤ S.toGarden.harvestPlot.diaLift :=
  fun U ↦ S.toGarden.cover_dia_le_diaLift U

/-- For every plot `S`, $[\overline{\sigma}] \le [\sigma]$ on `Opens S.space`. -/
theorem harvestPlot_boxLift_le_boxLift (S : Plot.{u}) :
    S.toGarden.harvestPlot.boxLift ≤ S.boxLift :=
  fun U ↦ S.geomUnitPlotHom.comap_boxLift_le U

/-- For every plot `S`, $\langle\overline{\sigma}\rangle \le \langle\sigma\rangle$ on
`Opens S.space`. -/
theorem harvestPlot_diaLift_le_diaLift (S : Plot.{u}) :
    S.toGarden.harvestPlot.diaLift ≤ S.diaLift :=
  fun U ↦ S.isLentile_geomUnitPlotHom.comap_diaLift_le U

/-- Equality $[\overline{\sigma}] = [\sigma]$ of the lifted $\Box$-operators on `Opens S.space`. -/
theorem harvestPlot_boxLift_eq (S : Plot.{u}) :
    S.toGarden.harvestPlot.boxLift = S.boxLift :=
  DFunLike.ext _ _ fun U ↦
    le_antisymm (S.harvestPlot_boxLift_le_boxLift U) (S.boxLift_le_harvestPlot_boxLift U)

/-- Equality $\langle\overline{\sigma}\rangle = \langle\sigma\rangle$ of the lifted
$\Diamond$-operators on `Opens S.space`. -/
theorem harvestPlot_diaLift_eq (S : Plot.{u}) :
    S.toGarden.harvestPlot.diaLift = S.diaLift :=
  DFunLike.ext _ _ fun U ↦
    le_antisymm (S.harvestPlot_diaLift_le_diaLift U) (S.diaLift_le_harvestPlot_diaLift U)

/-- Equality of the open-set beds `S.toGarden.harvestPlot.opensBed = S.opensBed` for every plot
`S`. -/
theorem opensBed_harvestPlot_eq (S : Plot.{u}) :
    S.toGarden.harvestPlot.opensBed = S.opensBed :=
  Bed.mk_eq_mk_iff.mpr ⟨S.harvestPlot_boxLift_eq, S.harvestPlot_diaLift_eq⟩

private lemma mk_opensGarden_eq {X : TopCat.{u}}
    {b₁ b₂ : InfTopHom (Opens X) (Opens X)} {d₁ d₂ : Opens X →o Opens X}
    {h₁ : ∀ U W : Opens X, b₁ U ⊓ d₁ W ≤ d₁ (U ⊓ W)}
    {h₂ : ∀ U W : Opens X, b₂ U ⊓ d₂ W ≤ d₂ (U ⊓ W)}
    (hb : b₁ = b₂) (hd : d₁ = d₂) :
    Garden.mk (@Bed.mk (Opens X) inferInstance b₁ d₁ h₁) X
      (FrameHom.id (Opens X)) Function.surjective_id =
    Garden.mk (@Bed.mk (Opens X) inferInstance b₂ d₂ h₂) X
      (FrameHom.id (Opens X)) Function.surjective_id := by
  subst hb
  subst hd
  rfl

/-- Strict equality $(\mathcal{G} \circ \mathcal{F} \circ \mathcal{G})\mathfrak{S} =
\mathcal{G}\mathfrak{S}$ of gardens for every plot `S`. -/
theorem toGarden_harvestPlot_eq (S : Plot.{u}) :
    S.toGarden.harvestPlot.toGarden = S.toGarden :=
  mk_opensGarden_eq S.harvestPlot_boxLift_eq S.harvestPlot_diaLift_eq

/-- First composite identity $\Game_{\mathcal{G}\mathfrak{S}} \gg \mathcal{G}(\Finv_{\mathfrak{S}})
= \mathrm{id}_{\mathcal{G}\mathfrak{S}}$ in `Garden`. -/
theorem algUnit_toGarden_comp_geomUnit_toGardenHom (S : Plot.{u}) :
    S.toGarden.algUnit ≫ S.isLentile_geomUnitPlotHom.toGardenHom = 𝟙 S.toGarden :=
  GardenHom.ext rfl (BedHom.ext fun _ ↦ rfl)

/-- Second composite identity $\mathcal{G}(\Finv_{\mathfrak{S}}) \gg \Game_{\mathcal{G}\mathfrak{S}}
= \mathrm{id}_{\overline{\mathcal{G}}\mathfrak{S}}$ in `Garden`. -/
theorem geomUnit_toGardenHom_comp_algUnit_toGarden (S : Plot.{u}) :
    S.isLentile_geomUnitPlotHom.toGardenHom ≫ S.toGarden.algUnit =
      𝟙 S.toGarden.harvestPlot.toGarden :=
  GardenHom.ext rfl (BedHom.ext fun _ ↦ rfl)

/-- The geometric induced isomorphism $\mathcal{G}\mathfrak{S} \cong
\overline{\mathcal{G}}\mathfrak{S}$ in `Garden` formed by $\Game_{\mathcal{G}\mathfrak{S}}$ and
$\mathcal{G}(\Finv_{\mathfrak{S}})$. -/
def toGardenGeomUnitIso (S : Plot.{u}) :
    S.toGarden ≅ S.toGarden.harvestPlot.toGarden where
  hom := S.toGarden.algUnit
  inv := S.isLentile_geomUnitPlotHom.toGardenHom
  hom_inv_id := S.algUnit_toGarden_comp_geomUnit_toGardenHom
  inv_hom_id := S.geomUnit_toGardenHom_comp_algUnit_toGarden

end Plot

/-- Contravariant adjunction $\mathcal{G} \dashv \mathcal{F}$ presented as
`plotToGrdn ⊣ grdnOpToPlot` between `PlotL` and `(Garden)ᵒᵖ`. -/
def plotGrdnAdjunction : plotToGrdn.{u} ⊣ grdnOpToPlot.{u} where
  unit := geomUnitNatTrans.{u}
  counit := algCounitNatTrans.{u}
  left_triangle_components S :=
    congrArg Quiver.Hom.op S.toPlot.algUnit_toGarden_comp_geomUnit_toGardenHom
  right_triangle_components A :=
    A.unop.geomUnit_comp_harvestPlotLHom_algUnit

/-- The contravariant adjunction `plotGrdnAdjunction` is idempotent. -/
instance instIsIdempotentPlotGrdnAdjunction : plotGrdnAdjunction.{u}.IsIdempotent :=
  (plotGrdnAdjunction.{u}.isIdempotent_iff_isIso_counit_app).mpr fun S ↦
    ⟨⟨Quiver.Hom.op S.toPlot.isLentile_geomUnitPlotHom.toGardenHom,
      congrArg Quiver.Hom.op S.toPlot.geomUnit_toGardenHom_comp_algUnit_toGarden,
      congrArg Quiver.Hom.op S.toPlot.algUnit_toGarden_comp_geomUnit_toGardenHom⟩⟩

/-- Applegate–Tierney equivalence between the fixed essential images of `grdnOpToPlot` in `PlotL`
and `plotToGrdn` in `(Garden)ᵒᵖ`. -/
noncomputable def plotGrdnEssImageEquivalence :
    grdnOpToPlot.{u}.EssImageSubcategory ≌ plotToGrdn.{u}.EssImageSubcategory :=
  plotGrdnAdjunction.{u}.essImageEquivalence instIsIdempotentPlotGrdnAdjunction

/-- Dual contravariant adjunction presentation `grdnToPlotOp ⊣ plotOpToGrdn` between `Garden` and
`(PlotL)ᵒᵖ`. -/
def grdnPlotAdjunction : grdnToPlotOp.{u} ⊣ plotOpToGrdn.{u} where
  unit := algUnitNatTrans.{u}
  counit := geomCounitNatTrans.{u}
  left_triangle_components A :=
    congrArg Quiver.Hom.op A.geomUnit_comp_harvestPlotLHom_algUnit
  right_triangle_components S :=
    S.unop.toPlot.algUnit_toGarden_comp_geomUnit_toGardenHom

/-- The dual contravariant adjunction `grdnPlotAdjunction` is idempotent. -/
instance instIsIdempotentGrdnPlotAdjunction : grdnPlotAdjunction.{u}.IsIdempotent :=
  (grdnPlotAdjunction.{u}.isIdempotent_iff_isIso_counit_app).mpr fun A ↦
    ⟨⟨Quiver.Hom.op A.algUnit.harvestPlotLHom,
      congrArg Quiver.Hom.op A.harvestPlotLHom_algUnit_comp_geomUnit,
      congrArg Quiver.Hom.op A.geomUnit_comp_harvestPlotLHom_algUnit⟩⟩

/-- Applegate–Tierney equivalence between the fixed essential images of `plotOpToGrdn` in `Garden`
and `grdnToPlotOp` in `(PlotL)ᵒᵖ`. -/
noncomputable def grdnPlotEssImageEquivalence :
    plotOpToGrdn.{u}.EssImageSubcategory ≌ grdnToPlotOp.{u}.EssImageSubcategory :=
  grdnPlotAdjunction.{u}.essImageEquivalence instIsIdempotentGrdnPlotAdjunction

/-- Contravariant adjunction `surjPlotToSurjGrdn ⊣ surjGrdnOpToSurjPlot` between surjective-valued
plots `SurjPlotL` and `(SurjGarden)ᵒᵖ`. -/
def surjPlotGrdnAdjunction : surjPlotToSurjGrdn.{u} ⊣ surjGrdnOpToSurjPlot.{u} where
  unit :=
    { app := fun S ↦ S.toPlotL.geomUnit
      naturality := fun _ _ f ↦ PlotLHom.geomUnit_naturality f }
  counit :=
    { app := fun A ↦ @Quiver.Hom.op SurjGarden.{u} _ A.unop
        ⟨A.unop.toGarden.harvestPlot.toGarden,
          A.unop.hasSurjectiveHarvest.hasSurjectiveHarvest_toGarden⟩
        A.unop.toGarden.algUnit
      naturality := fun ⦃B A⦄ f ↦ congrArg (@Quiver.Hom.op SurjGarden.{u} _ A.unop
        ⟨B.unop.toGarden.harvestPlot.toGarden,
          B.unop.hasSurjectiveHarvest.hasSurjectiveHarvest_toGarden⟩)
        (GardenHom.algUnit_naturality f.unop).symm }
  left_triangle_components S := congrArg (@Quiver.Hom.op SurjGarden.{u} _ S.toSurjGarden
    S.toSurjGarden) S.toPlotL.toPlot.algUnit_toGarden_comp_geomUnit_toGardenHom
  right_triangle_components A :=
    A.unop.toGarden.geomUnit_comp_harvestPlotLHom_algUnit

/-- The surjective-valuation contravariant adjunction `surjPlotGrdnAdjunction` is idempotent. -/
instance instIsIdempotentSurjPlotGrdnAdjunction : surjPlotGrdnAdjunction.{u}.IsIdempotent :=
  (surjPlotGrdnAdjunction.{u}.isIdempotent_iff_isIso_counit_app).mpr fun S ↦
    ⟨⟨@Quiver.Hom.op SurjGarden.{u} _
        ⟨S.toPlotL.toPlot.toGarden.harvestPlot.toGarden,
          S.toSurjGarden.hasSurjectiveHarvest.hasSurjectiveHarvest_toGarden⟩
        S.toSurjGarden S.toPlotL.toPlot.isLentile_geomUnitPlotHom.toGardenHom,
      congrArg (@Quiver.Hom.op SurjGarden.{u} _ _ _)
        S.toPlotL.toPlot.geomUnit_toGardenHom_comp_algUnit_toGarden,
      congrArg (@Quiver.Hom.op SurjGarden.{u} _ _ _)
        S.toPlotL.toPlot.algUnit_toGarden_comp_geomUnit_toGardenHom⟩⟩

/-- Applegate–Tierney equivalence between the fixed essential images of `surjGrdnOpToSurjPlot` in
`SurjPlotL` and `surjPlotToSurjGrdn` in `(SurjGarden)ᵒᵖ`. -/
noncomputable def surjPlotGrdnEssImageEquivalence :
    surjGrdnOpToSurjPlot.{u}.EssImageSubcategory ≌ surjPlotToSurjGrdn.{u}.EssImageSubcategory :=
  surjPlotGrdnAdjunction.{u}.essImageEquivalence instIsIdempotentSurjPlotGrdnAdjunction

/-- Dual surjective-valuation contravariant adjunction `surjGrdnToSurjPlotOp ⊣
surjPlotOpToSurjGrdn` between `SurjGarden` and `(SurjPlotL)ᵒᵖ`. -/
def surjGrdnPlotAdjunction : surjGrdnToSurjPlotOp.{u} ⊣ surjPlotOpToSurjGrdn.{u} where
  unit :=
    { app := fun A ↦ A.toGarden.algUnit
      naturality := fun _ _ f ↦ GardenHom.algUnit_naturality f }
  counit :=
    { app := fun S ↦ @Quiver.Hom.op SurjPlotL.{u} _ S.unop
        ⟨S.unop.toPlotL.toPlot.toGarden.harvestPlotL,
          S.unop.isSurjective.hasSurjectiveHarvest_toGarden⟩
        S.unop.toPlotL.geomUnit
      naturality := fun ⦃S T⦄ f ↦ congrArg (@Quiver.Hom.op SurjPlotL.{u} _ T.unop
        ⟨S.unop.toPlotL.toPlot.toGarden.harvestPlotL,
          S.unop.isSurjective.hasSurjectiveHarvest_toGarden⟩)
        (PlotLHom.geomUnit_naturality f.unop).symm }
  left_triangle_components A := congrArg (@Quiver.Hom.op SurjPlotL.{u} _
    ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩
    ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩)
    A.toGarden.geomUnit_comp_harvestPlotLHom_algUnit
  right_triangle_components S :=
    S.unop.toPlotL.toPlot.algUnit_toGarden_comp_geomUnit_toGardenHom

/-- The dual surjective-valuation contravariant adjunction `surjGrdnPlotAdjunction` is idempotent.
-/
instance instIsIdempotentSurjGrdnPlotAdjunction : surjGrdnPlotAdjunction.{u}.IsIdempotent :=
  (surjGrdnPlotAdjunction.{u}.isIdempotent_iff_isIso_counit_app).mpr fun A ↦
    ⟨⟨@Quiver.Hom.op SurjPlotL.{u} _
        ⟨A.toGarden.harvestPlot.toGarden.harvestPlotL,
          A.hasSurjectiveHarvest.hasSurjectiveHarvest_toGarden⟩
        ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩
        A.toGarden.algUnit.harvestPlotLHom,
      congrArg (@Quiver.Hom.op SurjPlotL.{u} _ _ _)
        A.toGarden.harvestPlotLHom_algUnit_comp_geomUnit,
      congrArg (@Quiver.Hom.op SurjPlotL.{u} _ _ _)
        A.toGarden.geomUnit_comp_harvestPlotLHom_algUnit⟩⟩

/-- Algebraic unit morphism in the fixed-space fibre category `GardenFibre X`. -/
def GardenFibre.algUnit {X : TopCat.{u}} (A : GardenFibre X) :
    GardenFibreHom A A.harvestPlotFibre.toGardenFibre where
  bedHom := A.toGarden.coverBedHom
  comm' _ := rfl

/-- Geometric unit morphism in the fixed-space lentile fibre category `PlotLFibre X`. -/
def PlotLFibre.geomUnit {X : TopCat.{u}} (S : PlotLFibre X) :
    PlotLFibreHom S S.toPlotFibre.toGardenFibre.harvestPlotLFibre where
  toPlotFibreHom :=
    { nodeMap := S.toPlotFibre.toPlot.geomUnitNodeHom
      comm' := fun _ ↦ rfl }
  isLentile := S.toPlotFibre.toPlot.isLentile_geomUnitPlotHom

/-- Fixed-space fibred contravariant adjunction `plotLFibreToGrdnFibreOp X ⊣
grdnFibreOpToPlotLFibre X` over `X : TopCat.{u}`. -/
def plotLFibreGrdnFibreAdjunction (X : TopCat.{u}) :
    plotLFibreToGrdnFibreOp X ⊣ grdnFibreOpToPlotLFibre X where
  unit :=
    { app := PlotLFibre.geomUnit
      naturality := fun _ _ f ↦ PlotLFibreHom.ext (PlotFibreHom.ext (TransitionHom.ext fun P ↦
        Garden.HealthyFlower.ext_components (f.toPlotFibreHom.comm P).symm
          (f.isLentile.nodeStalk_nodeMap P) (f.isLentile.nodeBloom_nodeMap P))) }
  counit :=
    { app := fun A ↦ Quiver.Hom.op A.unop.algUnit
      naturality := fun _ _ f ↦ congrArg Quiver.Hom.op
        (GardenFibreHom.ext (BedHom.ext fun b ↦
          (f.unop.comm b).trans (DFunLike.congr_fun Opens.comap_id.symm _))) }
  left_triangle_components _ :=
    congrArg Quiver.Hom.op (GardenFibreHom.ext (BedHom.ext fun _ ↦ rfl))
  right_triangle_components A :=
    PlotLFibreHom.ext (PlotFibreHom.ext
      (congrArg PlotHom.nodeMap
        (congrArg PlotLHom.toPlotHom A.unop.toGarden.geomUnit_comp_harvestPlotLHom_algUnit)))

/-- The fixed-space fibred contravariant adjunction `plotLFibreGrdnFibreAdjunction X` is
idempotent. -/
instance instIsIdempotentPlotLFibreGrdnFibreAdjunction (X : TopCat.{u}) :
    (plotLFibreGrdnFibreAdjunction X).IsIdempotent :=
  ((plotLFibreGrdnFibreAdjunction X).isIdempotent_iff_isIso_counit_app).mpr fun S ↦
    ⟨⟨Quiver.Hom.op (PlotLFibre.geomUnit S).toGardenFibreHom,
      congrArg Quiver.Hom.op (GardenFibreHom.ext (BedHom.ext fun _ ↦ rfl)),
      congrArg Quiver.Hom.op (GardenFibreHom.ext (BedHom.ext fun _ ↦ rfl))⟩⟩

end IdempotencyAndAdjunction

/-! ### Non-flat surjective Sierpinski witness -/

section NonFlatSierpinskiWitness

namespace Plot

/-- Concrete non-flat, surjective fibred plot over `Bool` equipped with `Plot.sierpinskiTopology`,
with three nodes `Fin 3`, transitions `{(0, 2), (1, 1), (2, 2)}`, and valuation sending `0, 1 ↦
false` and `2 ↦ true`. -/
def nonFlatSierpinskiPlot : Plot.{0} where
  nodes := ⟨Fin 3, {(0, 2), (1, 1), (2, 2)}⟩
  space := @TopCat.of Bool sierpinskiTopology
  val := fun i ↦ match i with
    | 0 => false
    | 1 => false
    | 2 => true

/-- `Plot.nonFlatSierpinskiPlot` has a surjective valuation onto `Bool`. -/
theorem isSurjective_nonFlatSierpinskiPlot : nonFlatSierpinskiPlot.IsSurjective := by
  rintro (_ | _)
  · exact ⟨(0 : Fin 3), rfl⟩
  · exact ⟨(2 : Fin 3), rfl⟩

/-- The valuation of `Plot.nonFlatSierpinskiPlot` is not injective (`0 ≠ 1` both map to `false`),
confirming that `Plot.nonFlatSierpinskiPlot` is genuinely non-flat. -/
theorem not_injective_val_nonFlatSierpinskiPlot :
    ¬ Function.Injective nonFlatSierpinskiPlot.val := by
  intro hinj
  let n₀ : nonFlatSierpinskiPlot.nodes := (0 : Fin 3)
  let n₁ : nonFlatSierpinskiPlot.nodes := (1 : Fin 3)
  have heq : (0 : Fin 3) = 1 := hinj (rfl : nonFlatSierpinskiPlot.val n₀ =
    nonFlatSierpinskiPlot.val n₁)
  exact absurd heq (by decide)

/-- In `Plot.nonFlatSierpinskiPlot`, the lifted $\Diamond$-operator sends the open singleton
`{true}` to a non-bottom open set (`true ∈ diaLift {true}`). -/
theorem nonFlatSierpinskiPlot_diaLift_singleton_true_ne_bot :
    nonFlatSierpinskiPlot.diaLift
      (⟨{true}, isOpen_singleton_true_sierpinski⟩ : Opens nonFlatSierpinskiPlot.space) ≠ ⊥ := by
  let U : Opens nonFlatSierpinskiPlot.space := ⟨{true}, isOpen_singleton_true_sierpinski⟩
  let n₂ : nonFlatSierpinskiPlot.nodes := (2 : Fin 3)
  have hle : U ≤ nonFlatSierpinskiPlot.diaLift U := by
    refine nonFlatSierpinskiPlot.le_diaLift_iff.mpr fun (i : Fin 3) hi ↦ ?_
    have hi_val : nonFlatSierpinskiPlot.val i = true := Set.mem_singleton_iff.mp hi
    have hi2 : i = (2 : Fin 3) := by
      fin_cases i
      · exact False.elim (Bool.false_ne_true hi_val)
      · exact False.elim (Bool.false_ne_true hi_val)
      · rfl
    refine TransitionStructure.mem_diaOp_iff.mpr
      ⟨n₂, Set.mem_singleton true, ?_⟩
    change (i, (2 : Fin 3)) ∈ ({(0, 2), (1, 1), (2, 2)} : SetRel (Fin 3) (Fin 3))
    rw [hi2]
    exact Or.inr (Or.inr rfl)
  intro hbot
  rw [hbot, le_bot_iff] at hle
  have hmem : (true : nonFlatSierpinskiPlot.space) ∈ U := Set.mem_singleton true
  rw [hle] at hmem
  exact hmem

/-- In `(Plot.nonFlatSierpinskiPlot.toGarden).harvestPlot`, nodes `0` and `1` induce distinct
healthy flowers over the same root `false`. -/
theorem geomUnitHealthyFlower_zero_ne_one_nonFlatSierpinskiPlot :
    nonFlatSierpinskiPlot.geomUnitHealthyFlower ((0 : Fin 3) : nonFlatSierpinskiPlot.nodes) ≠
      nonFlatSierpinskiPlot.geomUnitHealthyFlower ((1 : Fin 3) : nonFlatSierpinskiPlot.nodes) := by
  intro heq
  let n₀ : nonFlatSierpinskiPlot.nodes := (0 : Fin 3)
  let n₁ : nonFlatSierpinskiPlot.nodes := (1 : Fin 3)
  let U : Opens nonFlatSierpinskiPlot.space := ⟨{true}, isOpen_singleton_true_sierpinski⟩
  have h0 : U ∈ nonFlatSierpinskiPlot.nodeBloom n₀ := by
    refine mem_nodeBloom_iff.mpr fun (j : Fin 3) hj ↦ ?_
    rcases (TransitionStructure.mem_succ_iff.mp hj) with h02 | h11 | h22
    · have hj2 : j = (2 : Fin 3) := (Prod.ext_iff.mp h02).2
      rw [hj2]
      exact Set.mem_singleton true
    · have h01 : (0 : Fin 3) = 1 := congrArg Prod.fst h11
      exact absurd h01 (by decide)
    · have h02' : (0 : Fin 3) = 2 := congrArg Prod.fst h22
      exact absurd h02' (by decide)
  have hbloom_eq : nonFlatSierpinskiPlot.nodeBloom n₀ = nonFlatSierpinskiPlot.nodeBloom n₁ :=
    congrArg Garden.HealthyFlower.bloom heq
  have h1 : U ∈ nonFlatSierpinskiPlot.nodeBloom n₁ := hbloom_eq ▸ h0
  have h11 : n₁ ∈ nonFlatSierpinskiPlot.nodes.succ n₁ :=
    TransitionStructure.mem_succ_iff.mpr (Or.inr (Or.inl rfl))
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp (mem_nodeBloom_iff.mp h1 h11))

end Plot

/-- `Plot.nonFlatSierpinskiPlot` bundled as a non-flat object of `SurjPlotL.{0}`. -/
def SurjPlotL.nonFlatSierpinskiSurjPlotL : SurjPlotL.{0} :=
  ⟨⟨Plot.nonFlatSierpinskiPlot⟩, Plot.isSurjective_nonFlatSierpinskiPlot⟩

end NonFlatSierpinskiWitness

end Papers.arxiv_2604_14031
