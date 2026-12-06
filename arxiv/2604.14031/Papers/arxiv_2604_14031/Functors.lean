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
public import Papers.arxiv_2604_14031.Gardens
public import Papers.arxiv_2604_14031.Plots

/-!
# Contravariant Topology-Enrichment and Garden-Harvesting Functors

This module formalizes the contravariant functor $\mathcal{G} : \mathbf{PlotL} \to \mathbf{Grdn}$
enriching the value-space topology of a plot into a garden and the contravariant functor
$\mathcal{F} : \mathbf{Grdn} \to \mathbf{PlotL}$ harvesting healthy flowers of a garden into a
lentile plot, from Sections 3.1, 3.3, and 4.1–4.3 of Matthew Collinson, *Topologically valued
transition structures* (`arXiv:2604.14031v1`):
- Enrichment of any plot $\mathfrak{S} = (\mathbb{S}, \sigma, S)$ into the garden
  $(\mathcal{O}S, \mathrm{id}, S)$ (`Plot.toGarden`), characterizations of its pointwise filters and
  diamond lower set (`Plot.mem_toGarden_nbhdFilter_iff`, `Plot.mem_toGarden_boxFilter_iff`,
  `Plot.mem_toGarden_diaSet_iff`), contravariant action of lentile plot morphisms
  (`PlotHom.IsLentile.comapBedHom`, `PlotHom.IsLentile.toGardenHom`, `PlotLHom.toGardenHom`), and
  the contravariant functors `plotToGrdn`, `plotOpToGrdn`, and `plotLFibreToGrdnFibreOp`.
- Packaging of the healthy flower transition structure and root projection of any garden
  $\mathfrak{A} = (A, \alpha, S)$ into its harvest plot $\mathcal{F}\mathfrak{A} = (\mathbb{S},
  \mathrm{proj}, S)$ (`Garden.harvestPlot`), contravariant action of garden morphisms on harvest
  plots (`GardenHom.harvestPlotHom`), verification that every induced harvest plot map satisfies
  both lentile lifting conditions (`GardenHom.isUpLentile_harvestPlotHom`,
  `GardenHom.isClosureLentile_harvestPlotHom`, `GardenHom.isLentile_harvestPlotHom`), and the
  contravariant harvest functors `grdnOpToPlot`, `grdnToPlotOp`, and `grdnFibreOpToPlotLFibre`.
- Plot-level non-surjectivity counterexamples
  (`Garden.not_isSurjective_harvestPlot_cofiniteNatErratumGarden`,
  `Garden.not_isSurjective_harvestPlot_fin3ErratumGarden`), positive surjectivity on reflexive
  open-set gardens (`Garden.isSurjective_harvestPlot_reflOpensGarden`), and the full subcategory
  `SurjGarden` of gardens with surjective harvests equipped with `surjGrdnOpToSurjPlot` and
  `surjGrdnToSurjPlotOp` into `SurjPlotL`.

## Main declarations

- `Plot.toGarden`, `Plot.mem_toGarden_nbhdFilter_iff`, `Plot.mem_toGarden_boxFilter_iff`,
  `Plot.mem_toGarden_diaSet_iff`: garden $(\mathcal{O}S, \mathrm{id}, S)$ induced by a plot and its
  pointwise assignments.
- `PlotHom.IsLentile.comapBedHom`, `PlotHom.IsLentile.toGardenHom`, `PlotLHom.toGardenHom`,
  `plotToGrdn`, `plotOpToGrdn`, `plotLFibreToGrdnFibreOp`: garden morphisms induced by lentile plot
  maps and the contravariant functor $\mathcal{G}$ (globally and on spatial fibres).
- `Garden.harvestPlot`, `GardenHom.harvestPlotHom`, `GardenHom.isUpLentile_harvestPlotHom`,
  `GardenHom.isClosureLentile_harvestPlotHom`, `GardenHom.isLentile_harvestPlotHom`,
  `Garden.harvestPlotL`, `GardenHom.harvestPlotLHom`, `grdnOpToPlot`, `grdnToPlotOp`,
  `grdnFibreOpToPlotLFibre`: harvest plots, lentility of harvest plot maps, and the contravariant
  functor $\mathcal{F}$ (globally and on spatial fibres).
- `Garden.not_isSurjective_harvestPlot_cofiniteNatErratumGarden`,
  `Garden.not_isSurjective_harvestPlot_fin3ErratumGarden`,
  `Garden.isSurjective_harvestPlot_reflOpensGarden`, `Garden.HasSurjectiveHarvest`, `SurjGarden`,
  `surjGardenToGarden`, `surjGrdnOpToSurjPlot`, `surjGrdnToSurjPlotOp`: empty-harvest surjectivity
  counterexamples and the full subcategory of surjective-harvest gardens.

## Source correspondence

- `Topsy-paper.tex` (`arXiv:2604.14031v1`, Sections 3.1, 3.3, and
  4.1–4.3):
  - Section 3.1, Lemma `\label{item-230-c}` (lines 920–926): `Plot.toGarden`,
    `Plot.mem_toGarden_nbhdFilter_iff`, `Plot.mem_toGarden_boxFilter_iff`,
    `Plot.mem_toGarden_diaSet_iff`.
  - Section 3.2–3.3, Fibre remarks, Lemma, and Theorem (lines 995–1106):
    `PlotHom.IsLentile.comapBedHom`, `PlotHom.IsLentile.toGardenHom`, `PlotLHom.toGardenHom`,
    `plotToGrdn`, `plotOpToGrdn`, `PlotFibre.toGardenFibre`, `PlotLFibreHom.toGardenFibreHom`,
    `plotLFibreToGrdnFibreOp`.
  - Section 4.1–4.2, Definitions `\label{item-240-e}` and harvest arrow assignment (lines
    1225–1232, 1420–1429): `Garden.harvestPlot`, `GardenHom.harvestPlotHom`.
  - Section 4.3 (`\label{subsec4.3}`), Lentility Lemma and Harvest Functor Theorem (lines
    1442–1515): `GardenHom.isUpLentile_harvestPlotHom`,
    `GardenHom.isClosureLentile_harvestPlotHom`, `GardenHom.isLentile_harvestPlotHom`,
    `Garden.harvestPlotL`, `GardenHom.harvestPlotLHom`, `grdnOpToPlot`, `grdnToPlotOp`,
    `GardenFibre.harvestPlotLFibre`, `GardenFibreHom.harvestPlotLFibreHom`,
    `grdnFibreOpToPlotLFibre`, `SurjGarden`, `surjGrdnOpToSurjPlot`, `surjGrdnToSurjPlotOp`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace Papers.arxiv_2604_14031

/-! ### Section 3.1 & 3.3: Topology-enrichment functor $\mathcal{G}$ from plots to gardens -/

section PlotToGarden

universe u

namespace Plot

/-- The garden $(\mathcal{O}S, \mathrm{id}, S)$ induced by equipping the open-set frame of a plot
`S` with the lifted modal operators `S.opensBed` and the identity covering frame homomorphism. -/
def toGarden (S : Plot.{u}) : Garden.{u} where
  bed := S.opensBed
  space := S.space
  cover := FrameHom.id (Opens S.space)
  cover_surjective := Function.surjective_id

/-- Structural unfolding equation for `Plot.toGarden`. -/
lemma toGarden_def (S : Plot.{u}) :
    S.toGarden =
      { bed := S.opensBed
        space := S.space
        cover := FrameHom.id (Opens S.space)
        cover_surjective := Function.surjective_id } :=
  rfl

/-- Underlying bed of `S.toGarden`. -/
theorem toGarden_bed (S : Plot.{u}) : S.toGarden.bed = S.opensBed :=
  rfl

/-- Underlying base space of `S.toGarden`. -/
theorem toGarden_space (S : Plot.{u}) : S.toGarden.space = S.space :=
  rfl

/-- Covering frame homomorphism of `S.toGarden`. -/
theorem toGarden_cover (S : Plot.{u}) : S.toGarden.cover = FrameHom.id (Opens S.space) :=
  rfl

@[simp]
lemma toGarden_cover_apply (S : Plot.{u}) (U : Opens S.space) :
    S.toGarden.cover U = U :=
  rfl

@[simp]
lemma toGarden_bed_box_apply (S : Plot.{u}) (U : Opens S.space) :
    S.toGarden.bed.box U = S.boxLift U :=
  rfl

@[simp]
lemma toGarden_bed_dia_apply (S : Plot.{u}) (U : Opens S.space) :
    S.toGarden.bed.dia U = S.diaLift U :=
  rfl

/-- Pointwise characterization of `Garden.nbhdFilter` on `S.toGarden`:
$U \in \nabla(p) \iff p \in U$. -/
@[simp, grind =]
theorem mem_toGarden_nbhdFilter_iff {S : Plot.{u}} {p : S.space} {U : Opens S.space} :
    U ∈ S.toGarden.nbhdFilter p ↔ p ∈ U :=
  Iff.rfl

/-- Pointwise characterization of `Garden.boxFilter` on `S.toGarden`:
$U \in [\shortmid \mathcal{O}S \shortmid](p) \iff p \in [\sigma](U)$. -/
@[simp, grind =]
theorem mem_toGarden_boxFilter_iff {S : Plot.{u}} {p : S.space} {U : Opens S.space} :
    U ∈ S.toGarden.boxFilter p ↔ p ∈ S.boxLift U :=
  Iff.rfl

/-- Pointwise characterization of `Garden.diaSet` on `S.toGarden`:
$U \in \langle\shortmid \mathcal{O}S \shortmid\rangle(p) \iff p \notin \langle\sigma\rangle(U)$. -/
@[simp, grind =]
theorem mem_toGarden_diaSet_iff {S : Plot.{u}} {p : S.space} {U : Opens S.space} :
    U ∈ S.toGarden.diaSet p ↔ p ∉ S.diaLift U :=
  Iff.rfl

end Plot

namespace PlotHom

/-- For any lentile plot map `f : PlotHom S T`, the open-set preimage frame homomorphism
`Opens.comap f.spaceMap` is a lax bed morphism `T.opensBed → S.opensBed`. -/
def IsLentile.comapBedHom {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile) :
    BedHom T.opensBed S.opensBed where
  toFrameHom := Opens.comap f.spaceMap
  map_box_le' := f.comap_boxLift_le
  map_dia_le' := hf.comap_diaLift_le

/-- Structural unfolding equation for `PlotHom.IsLentile.comapBedHom`. -/
lemma IsLentile.comapBedHom_def {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile) :
    hf.comapBedHom =
      { toFrameHom := Opens.comap f.spaceMap
        map_box_le' := f.comap_boxLift_le
        map_dia_le' := hf.comap_diaLift_le } :=
  rfl

@[simp]
lemma IsLentile.comapBedHom_toFrameHom {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile) :
    hf.comapBedHom.toFrameHom = Opens.comap f.spaceMap :=
  rfl

@[simp, grind =]
lemma IsLentile.comapBedHom_apply {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile)
    (W : Opens T.space) :
    hf.comapBedHom W = Opens.comap f.spaceMap W :=
  rfl

/-- Every lentile plot map $(\phi, \Phi) : \mathfrak{S} \to \mathfrak{T}$ induces a contravariant
garden morphism $(\phi, \phi^{\leftarrow}) : \mathcal{G}\mathfrak{T} \to \mathcal{G}\mathfrak{S}$.
-/
def IsLentile.toGardenHom {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile) :
    GardenHom T.toGarden S.toGarden where
  spaceMap := f.spaceMap
  bedHom := hf.comapBedHom
  comm' _ := rfl

/-- Structural unfolding equation for `PlotHom.IsLentile.toGardenHom`. -/
lemma IsLentile.toGardenHom_def {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile) :
    hf.toGardenHom =
      { spaceMap := f.spaceMap
        bedHom := hf.comapBedHom
        comm' := fun _ ↦ rfl } :=
  rfl

@[simp]
lemma IsLentile.toGardenHom_spaceMap {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile) :
    hf.toGardenHom.spaceMap = f.spaceMap :=
  rfl

@[simp]
lemma IsLentile.toGardenHom_bedHom {S T : Plot.{u}} {f : PlotHom S T} (hf : f.IsLentile) :
    hf.toGardenHom.bedHom = hf.comapBedHom :=
  rfl

@[simp]
theorem IsLentile.toGardenHom_id (S : Plot.{u}) :
    (PlotHom.isLentile_id S).toGardenHom = GardenHom.id S.toGarden := by
  refine GardenHom.ext rfl ?_
  ext U
  exact DFunLike.congr_fun Opens.comap_id U

/-- Contravariant functoriality of `PlotHom.IsLentile.toGardenHom` under composition of lentile plot
maps. -/
theorem IsLentile.toGardenHom_comp {S T U : Plot.{u}} {g : PlotHom T U} {f : PlotHom S T}
    (hg : g.IsLentile) (hf : f.IsLentile) :
    (hg.comp hf).toGardenHom = hf.toGardenHom.comp hg.toGardenHom := by
  refine GardenHom.ext rfl ?_
  ext W
  rfl

end PlotHom

namespace PlotLHom

/-- The garden morphism `T.toPlot.toGarden → S.toPlot.toGarden` induced by a bundled lentile plot
map `f : PlotLHom S T`. -/
def toGardenHom {S T : PlotL.{u}} (f : PlotLHom S T) :
    GardenHom T.toPlot.toGarden S.toPlot.toGarden :=
  f.isLentile.toGardenHom

/-- Definitional expansion of `PlotLHom.toGardenHom`. -/
lemma toGardenHom_def {S T : PlotL.{u}} (f : PlotLHom S T) :
    f.toGardenHom = f.isLentile.toGardenHom :=
  rfl

@[simp]
lemma toGardenHom_spaceMap {S T : PlotL.{u}} (f : PlotLHom S T) :
    f.toGardenHom.spaceMap = f.toPlotHom.spaceMap :=
  rfl

@[simp]
lemma toGardenHom_bedHom {S T : PlotL.{u}} (f : PlotLHom S T) :
    f.toGardenHom.bedHom = f.isLentile.comapBedHom :=
  rfl

@[simp]
theorem toGardenHom_id (S : PlotL.{u}) :
    (PlotLHom.id S).toGardenHom = GardenHom.id S.toPlot.toGarden :=
  PlotHom.IsLentile.toGardenHom_id S.toPlot

@[simp]
theorem toGardenHom_comp {S T U : PlotL.{u}} (g : PlotLHom T U) (f : PlotLHom S T) :
    (g.comp f).toGardenHom = f.toGardenHom.comp g.toGardenHom :=
  PlotHom.IsLentile.toGardenHom_comp g.isLentile f.isLentile

end PlotLHom

/-- The topology-enrichment functor $\mathcal{G} : \mathbf{PlotL} \to \mathbf{Grdn}^{\mathrm{op}}$
sending each plot $\mathfrak{S}$ to $(\mathcal{O}S, \mathrm{id}, S)$ and each lentile plot map
$(\phi, \Phi)$ to $(\phi, \phi^{\leftarrow})^{\mathrm{op}}$. -/
def plotToGrdn : PlotL.{u} ⥤ (Garden.{u})ᵒᵖ where
  obj S := Opposite.op S.toPlot.toGarden
  map f := Quiver.Hom.op f.toGardenHom
  map_id S := congrArg Quiver.Hom.op (PlotLHom.toGardenHom_id S)
  map_comp f g := congrArg Quiver.Hom.op (PlotLHom.toGardenHom_comp g f)

@[simp]
lemma plotToGrdn_obj (S : PlotL.{u}) :
    plotToGrdn.obj S = Opposite.op S.toPlot.toGarden :=
  rfl

@[simp]
lemma plotToGrdn_map {S T : PlotL.{u}} (f : S ⟶ T) :
    plotToGrdn.map f = Quiver.Hom.op f.toGardenHom :=
  rfl

/-- Opposite-domain presentation $\mathcal{G} : \mathbf{PlotL}^{\mathrm{op}} \to \mathbf{Grdn}$ of
the topology-enrichment functor. -/
def plotOpToGrdn : (PlotL.{u})ᵒᵖ ⥤ Garden.{u} where
  obj S := S.unop.toPlot.toGarden
  map f := f.unop.toGardenHom
  map_id S := PlotLHom.toGardenHom_id S.unop
  map_comp f g := PlotLHom.toGardenHom_comp f.unop g.unop

@[simp]
lemma plotOpToGrdn_obj (S : (PlotL.{u})ᵒᵖ) :
    plotOpToGrdn.obj S = S.unop.toPlot.toGarden :=
  rfl

@[simp]
lemma plotOpToGrdn_map {S T : (PlotL.{u})ᵒᵖ} (f : S ⟶ T) :
    plotOpToGrdn.map f = f.unop.toGardenHom :=
  rfl

/-- Convert an object of the spatial fibre `PlotFibre X` into the garden $(\mathcal{O}X,
\mathrm{id}, X)$ in `GardenFibre X`. -/
def PlotFibre.toGardenFibre {X : TopCat.{u}} (S : PlotFibre X) : GardenFibre X where
  bed := S.toPlot.opensBed
  cover := FrameHom.id (Opens X)
  cover_surjective := Function.surjective_id

@[simp]
lemma PlotFibre.toGardenFibre_toGarden {X : TopCat.{u}} (S : PlotFibre X) :
    S.toGardenFibre.toGarden = S.toPlot.toGarden :=
  rfl

/-- Every lentile fibre morphism `f : PlotLFibreHom S T` over `X` induces the identity-carrier bed
morphism in `GardenFibre X` from `T.toPlotFibre.toGardenFibre` to `S.toPlotFibre.toGardenFibre`. -/
def PlotLFibreHom.toGardenFibreHom {X : TopCat.{u}} {S T : PlotLFibre X} (f : PlotLFibreHom S T) :
    GardenFibreHom T.toPlotFibre.toGardenFibre S.toPlotFibre.toGardenFibre where
  bedHom := f.isLentile.comapBedHom
  comm' W := DFunLike.congr_fun Opens.comap_id.symm W

/-- Restriction of the topology-enrichment functor $\mathcal{G}$ to the fixed-space fibre categories
$\mathbf{PlotL}_X \to \mathbf{Grdn}_X^{\mathrm{op}}$. -/
def plotLFibreToGrdnFibreOp (X : TopCat.{u}) : PlotLFibre X ⥤ (GardenFibre X)ᵒᵖ where
  obj S := Opposite.op S.toPlotFibre.toGardenFibre
  map f := Quiver.Hom.op f.toGardenFibreHom
  map_id _ := by
    refine congrArg Quiver.Hom.op (GardenFibreHom.ext ?_)
    ext W
    exact DFunLike.congr_fun Opens.comap_id W
  map_comp _ _ := by
    refine congrArg Quiver.Hom.op (GardenFibreHom.ext ?_)
    ext W
    rfl

@[simp]
lemma plotLFibreToGrdnFibreOp_obj (X : TopCat.{u}) (S : PlotLFibre X) :
    (plotLFibreToGrdnFibreOp X).obj S = Opposite.op S.toPlotFibre.toGardenFibre :=
  rfl

@[simp]
lemma plotLFibreToGrdnFibreOp_map {X : TopCat.{u}} {S T : PlotLFibre X} (f : S ⟶ T) :
    (plotLFibreToGrdnFibreOp X).map f = Quiver.Hom.op f.toGardenFibreHom :=
  rfl

end PlotToGarden

/-! ### Section 4.1–4.3: Garden-harvesting functor $\mathcal{F}$ from gardens to lentile plots -/

section GardenToPlot

universe u

namespace Garden

/-- The harvest plot $\mathcal{F}\mathfrak{A} = (\mathbb{S}, \mathrm{proj}, S)$ of a garden `A`,
pairing the transition structure `A.harvestNodes` of healthy flowers with the root projection
`A.harvestVal` to `A.space`. -/
def harvestPlot (A : Garden.{u}) : Plot.{u} where
  nodes := A.harvestNodes
  space := A.space
  val := A.harvestVal

/-- Structural unfolding equation for `Garden.harvestPlot`. -/
lemma harvestPlot_def (A : Garden.{u}) :
    A.harvestPlot = ⟨A.harvestNodes, A.space, A.harvestVal⟩ :=
  rfl

/-- Underlying transition structure of `A.harvestPlot`. -/
theorem harvestPlot_nodes (A : Garden.{u}) : A.harvestPlot.nodes = A.harvestNodes :=
  rfl

/-- Underlying value space of `A.harvestPlot`. -/
theorem harvestPlot_space (A : Garden.{u}) : A.harvestPlot.space = A.space :=
  rfl

/-- Underlying valuation map of `A.harvestPlot`. -/
theorem harvestPlot_val (A : Garden.{u}) : A.harvestPlot.val = A.harvestVal :=
  rfl

@[simp]
lemma harvestPlot_val_apply (A : Garden.{u}) (P : A.HealthyFlower) :
    A.harvestPlot.val P = P.root :=
  rfl

end Garden

namespace GardenHom

/-- The contravariant plot map $\mathcal{F}(\phi, f) = (\phi, \Psi) :
\mathcal{F}\mathfrak{A} \to \mathcal{F}\mathfrak{B}$ induced by a garden morphism
`f : GardenHom B A`. -/
def harvestPlotHom {B A : Garden.{u}} (f : GardenHom B A) :
    PlotHom A.harvestPlot B.harvestPlot where
  spaceMap := f.spaceMap
  nodeMap := f.harvestNodeHom
  comm' P := (f.harvestVal_harvestNodeHom P).symm

/-- Structural unfolding equation for `GardenHom.harvestPlotHom`. -/
lemma harvestPlotHom_def {B A : Garden.{u}} (f : GardenHom B A) :
    f.harvestPlotHom =
      { spaceMap := f.spaceMap
        nodeMap := f.harvestNodeHom
        comm' := fun P ↦ (f.harvestVal_harvestNodeHom P).symm } :=
  rfl

@[simp]
lemma harvestPlotHom_spaceMap {B A : Garden.{u}} (f : GardenHom B A) :
    f.harvestPlotHom.spaceMap = f.spaceMap :=
  rfl

@[simp]
lemma harvestPlotHom_nodeMap {B A : Garden.{u}} (f : GardenHom B A) :
    f.harvestPlotHom.nodeMap = f.harvestNodeHom :=
  rfl

@[simp]
theorem harvestPlotHom_id (A : Garden.{u}) :
    (GardenHom.id A).harvestPlotHom = PlotHom.id A.harvestPlot :=
  PlotHom.ext rfl (harvestNodeHom_id A)

@[simp]
theorem harvestPlotHom_comp {C B A : Garden.{u}} (g : GardenHom B A) (f : GardenHom C B) :
    (g.comp f).harvestPlotHom = f.harvestPlotHom.comp g.harvestPlotHom :=
  PlotHom.ext rfl (harvestNodeHom_comp g f)

/-- For every garden morphism `f : GardenHom B A`, the induced plot map `f.harvestPlotHom` satisfies
the specialization-lifting condition `PlotHom.IsUpLentile` (using surjectivity of `B.cover` on the
open complement of `closure {R.root}`). -/
theorem isUpLentile_harvestPlotHom {B A : Garden.{u}} (f : GardenHom B A) :
    f.harvestPlotHom.IsUpLentile := by
  intro (P : A.HealthyFlower) (R : B.HealthyFlower) hPR
  have hPR' : (f.mapFlower P.toFlower, R.toFlower) ∈ B.flowerRel := hPR
  let U : Opens B.space := ⟨(closure ({R.root} : Set B.space))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨y, hy⟩ := B.cover_surjective U
  have hy_not_R : y ∉ B.nbhdFilter R.root := by
    rw [Garden.mem_nbhdFilter_iff, hy]
    change R.root ∉ (closure ({R.root} : Set B.space))ᶜ
    rw [Set.notMem_compl_iff]
    exact TopologicalSpace.specLe_refl R.root
  have hfy_not_bloom : f.bedHom y ∉ P.bloom := by
    intro hfy
    exact hy_not_R ((Garden.mem_flowerRel_iff.mp hPR').2 hfy)
  obtain ⟨Q, hPQ, hfy_not_Q⟩ := P.exists_rel_notMem_nbhdFilter hfy_not_bloom
  refine ⟨Q, hPQ, ?_⟩
  rw [Garden.mem_nbhdFilter_iff, f.mem_cover_bedHom_iff, hy] at hfy_not_Q
  change f.spaceMap Q.root ∉ (closure ({R.root} : Set B.space))ᶜ at hfy_not_Q
  rwa [Set.notMem_compl_iff, ← TopologicalSpace.specLe_iff_mem_closure_singleton] at hfy_not_Q

/-- For every garden morphism `f : GardenHom B A`, the induced plot map `f.harvestPlotHom` satisfies
the open-neighborhood lifting condition `PlotHom.IsClosureLentile` (using surjectivity of `B.cover`
on open neighborhoods in `B.space`). -/
theorem isClosureLentile_harvestPlotHom {B A : Garden.{u}} (f : GardenHom B A) :
    f.harvestPlotHom.IsClosureLentile := by
  intro (P : A.HealthyFlower) (R : B.HealthyFlower) (V : Opens B.space) hPR hRV
  have hPR' : (f.mapFlower P.toFlower, R.toFlower) ∈ B.flowerRel := hPR
  have hR_not_stalk : R.root ∉ B.cover (f.bedHom.toFrameHom.rightAdjoint P.stalk) :=
    (Garden.mem_flowerRel_iff.mp hPR').1
  obtain ⟨y, hy⟩ := B.cover_surjective V
  have hfy_not_le : ¬ f.bedHom y ≤ P.stalk := by
    intro hle
    have hy_le : y ≤ f.bedHom.toFrameHom.rightAdjoint P.stalk :=
      f.bedHom.toFrameHom.le_rightAdjoint_iff.mpr hle
    have hR_mem : R.root ∈ B.cover y := by
      rw [hy]
      exact hRV
    exact hR_not_stalk (OrderHomClass.mono B.cover hy_le hR_mem)
  obtain ⟨Q, hPQ, hfy_Q⟩ := P.exists_rel_mem_nbhdFilter hfy_not_le
  rw [Garden.mem_nbhdFilter_iff, f.mem_cover_bedHom_iff, hy] at hfy_Q
  exact ⟨Q, hPQ, hfy_Q⟩

/-- For every garden morphism `f : GardenHom B A`, the induced harvest plot map `f.harvestPlotHom`
is lentile. -/
theorem isLentile_harvestPlotHom {B A : Garden.{u}} (f : GardenHom B A) :
    f.harvestPlotHom.IsLentile :=
  PlotHom.isLentile_iff_isUpLentile_and_isClosureLentile.mpr
    ⟨f.isUpLentile_harvestPlotHom, f.isClosureLentile_harvestPlotHom⟩

end GardenHom

namespace Garden

/-- The harvest plot `A.harvestPlot` bundled as an object of `PlotL`. -/
def harvestPlotL (A : Garden.{u}) : PlotL.{u} :=
  ⟨A.harvestPlot⟩

/-- Structural unfolding equation for `Garden.harvestPlotL`. -/
lemma harvestPlotL_def (A : Garden.{u}) : A.harvestPlotL = ⟨A.harvestPlot⟩ :=
  rfl

/-- Underlying `Plot` of `A.harvestPlotL`. -/
theorem harvestPlotL_toPlot (A : Garden.{u}) : A.harvestPlotL.toPlot = A.harvestPlot :=
  rfl

end Garden

namespace GardenHom

/-- The bundled lentile plot morphism `A.harvestPlotL → B.harvestPlotL` induced by a garden morphism
`f : GardenHom B A`. -/
def harvestPlotLHom {B A : Garden.{u}} (f : GardenHom B A) :
    PlotLHom A.harvestPlotL B.harvestPlotL where
  toPlotHom := f.harvestPlotHom
  isLentile := f.isLentile_harvestPlotHom

/-- Structural unfolding equation for `GardenHom.harvestPlotLHom`. -/
lemma harvestPlotLHom_def {B A : Garden.{u}} (f : GardenHom B A) :
    f.harvestPlotLHom = ⟨f.harvestPlotHom, f.isLentile_harvestPlotHom⟩ :=
  rfl

@[simp]
lemma harvestPlotLHom_toPlotHom {B A : Garden.{u}} (f : GardenHom B A) :
    f.harvestPlotLHom.toPlotHom = f.harvestPlotHom :=
  rfl

@[simp]
theorem harvestPlotLHom_id (A : Garden.{u}) :
    (GardenHom.id A).harvestPlotLHom = PlotLHom.id A.harvestPlotL :=
  PlotLHom.ext (harvestPlotHom_id A)

@[simp]
theorem harvestPlotLHom_comp {C B A : Garden.{u}} (g : GardenHom B A) (f : GardenHom C B) :
    (g.comp f).harvestPlotLHom = f.harvestPlotLHom.comp g.harvestPlotLHom :=
  PlotLHom.ext (harvestPlotHom_comp g f)

end GardenHom

/-- The contravariant garden-harvesting functor $\mathcal{F} : \mathbf{Grdn}^{\mathrm{op}} \to
\mathbf{PlotL}$ sending each garden $\mathfrak{A}$ to its healthy flower harvest plot
$\mathcal{F}\mathfrak{A}$ and each garden morphism $(\phi, f)$ to $(\phi, \Psi)$. -/
def grdnOpToPlot : (Garden.{u})ᵒᵖ ⥤ PlotL.{u} where
  obj A := A.unop.harvestPlotL
  map f := f.unop.harvestPlotLHom
  map_id A := GardenHom.harvestPlotLHom_id A.unop
  map_comp f g := GardenHom.harvestPlotLHom_comp f.unop g.unop

@[simp]
lemma grdnOpToPlot_obj (A : (Garden.{u})ᵒᵖ) :
    grdnOpToPlot.obj A = A.unop.harvestPlotL :=
  rfl

@[simp]
lemma grdnOpToPlot_map {B A : (Garden.{u})ᵒᵖ} (f : B ⟶ A) :
    grdnOpToPlot.map f = f.unop.harvestPlotLHom :=
  rfl

/-- Opposite-codomain presentation $\mathcal{F} : \mathbf{Grdn} \to \mathbf{PlotL}^{\mathrm{op}}$ of
the garden-harvesting functor. -/
def grdnToPlotOp : Garden.{u} ⥤ (PlotL.{u})ᵒᵖ where
  obj A := Opposite.op A.harvestPlotL
  map f := Quiver.Hom.op f.harvestPlotLHom
  map_id A := congrArg Quiver.Hom.op (GardenHom.harvestPlotLHom_id A)
  map_comp f g := congrArg Quiver.Hom.op (GardenHom.harvestPlotLHom_comp g f)

@[simp]
lemma grdnToPlotOp_obj (A : Garden.{u}) :
    grdnToPlotOp.obj A = Opposite.op A.harvestPlotL :=
  rfl

@[simp]
lemma grdnToPlotOp_map {B A : Garden.{u}} (f : B ⟶ A) :
    grdnToPlotOp.map f = Quiver.Hom.op f.harvestPlotLHom :=
  rfl

/-- Harvest an object `A` of the fixed-space fibre `GardenFibre X` into `PlotFibre X`. -/
def GardenFibre.harvestPlotFibre {X : TopCat.{u}} (A : GardenFibre X) : PlotFibre X where
  nodes := A.toGarden.harvestNodes
  val := A.toGarden.harvestVal

/-- Harvest an object `A` of `GardenFibre X` into the lentile fibre `PlotLFibre X`. -/
def GardenFibre.harvestPlotLFibre {X : TopCat.{u}} (A : GardenFibre X) : PlotLFibre X :=
  ⟨A.harvestPlotFibre⟩

/-- Induced fibre plot map `A.harvestPlotFibre → B.harvestPlotFibre` attached to a fibre garden
morphism `f : GardenFibreHom B A`. -/
def GardenFibreHom.harvestPlotFibreHom {X : TopCat.{u}} {B A : GardenFibre X}
    (f : GardenFibreHom B A) : PlotFibreHom A.harvestPlotFibre B.harvestPlotFibre where
  nodeMap := f.toGardenHom.harvestNodeHom
  comm' P := (f.toGardenHom.harvestVal_harvestNodeHom P).symm

/-- Induced lentile fibre morphism `A.harvestPlotLFibre → B.harvestPlotLFibre` attached to a fibre
garden morphism `f : GardenFibreHom B A`. -/
def GardenFibreHom.harvestPlotLFibreHom {X : TopCat.{u}} {B A : GardenFibre X}
    (f : GardenFibreHom B A) : PlotLFibreHom A.harvestPlotLFibre B.harvestPlotLFibre where
  toPlotFibreHom := f.harvestPlotFibreHom
  isLentile := f.toGardenHom.isLentile_harvestPlotHom

/-- Restriction of the garden-harvesting functor $\mathcal{F}$ to the fixed-space fibre categories
$\mathbf{Grdn}_X^{\mathrm{op}} \to \mathbf{PlotL}_X$. -/
def grdnFibreOpToPlotLFibre (X : TopCat.{u}) : (GardenFibre X)ᵒᵖ ⥤ PlotLFibre X where
  obj A := A.unop.harvestPlotLFibre
  map f := f.unop.harvestPlotLFibreHom
  map_id A := PlotLFibreHom.ext (PlotFibreHom.ext (GardenHom.harvestNodeHom_id A.unop.toGarden))
  map_comp f g := PlotLFibreHom.ext (PlotFibreHom.ext
    (GardenHom.harvestNodeHom_comp f.unop.toGardenHom g.unop.toGardenHom))

@[simp]
lemma grdnFibreOpToPlotLFibre_obj (X : TopCat.{u}) (A : (GardenFibre X)ᵒᵖ) :
    (grdnFibreOpToPlotLFibre X).obj A = A.unop.harvestPlotLFibre :=
  rfl

@[simp]
lemma grdnFibreOpToPlotLFibre_map {X : TopCat.{u}} {B A : (GardenFibre X)ᵒᵖ} (f : B ⟶ A) :
    (grdnFibreOpToPlotLFibre X).map f = f.unop.harvestPlotLFibreHom :=
  rfl

end GardenToPlot

/-! ### Harvest valuation surjectivity counterexamples and the subcategory `SurjGarden` -/

section SurjectiveHarvests

universe u

namespace Garden

/-- The harvest plot `Garden.cofiniteNatErratumGarden.harvestPlot` over `CofiniteTopology ℕ` fails
to have a surjective valuation. -/
theorem not_isSurjective_harvestPlot_cofiniteNatErratumGarden :
    ¬ cofiniteNatErratumGarden.harvestPlot.IsSurjective :=
  not_surjective_harvestVal_cofiniteNatErratumGarden

/-- The harvest plot `Garden.fin3ErratumGarden.harvestPlot` over `PUnit` fails to have a surjective
valuation. -/
theorem not_isSurjective_harvestPlot_fin3ErratumGarden :
    ¬ fin3ErratumGarden.harvestPlot.IsSurjective :=
  not_surjective_harvestVal_fin3ErratumGarden

/-- For every topological space `X`, `(Garden.reflOpensGarden X).harvestPlot` has a surjective
valuation. -/
theorem isSurjective_harvestPlot_reflOpensGarden (X : TopCat.{u}) :
    (reflOpensGarden X).harvestPlot.IsSurjective :=
  harvestVal_reflOpensGarden_surjective X

/-- A garden `A` *has a surjective harvest* if its harvest plot `A.harvestPlot` has a surjective
root valuation `A.harvestVal : A.harvestNodes → A.space`. -/
def HasSurjectiveHarvest (A : Garden.{u}) : Prop :=
  A.harvestPlot.IsSurjective

/-- Definitional expansion of `Garden.HasSurjectiveHarvest`. -/
lemma hasSurjectiveHarvest_def (A : Garden.{u}) :
    A.HasSurjectiveHarvest = A.harvestPlot.IsSurjective :=
  rfl

@[simp, grind =]
theorem hasSurjectiveHarvest_iff {A : Garden.{u}} :
    A.HasSurjectiveHarvest ↔ A.harvestPlot.IsSurjective :=
  Iff.rfl

/-- Characterization of `Garden.HasSurjectiveHarvest` directly via `Function.Surjective
A.harvestVal`. -/
theorem hasSurjectiveHarvest_iff_surjective_harvestVal {A : Garden.{u}} :
    A.HasSurjectiveHarvest ↔ Function.Surjective A.harvestVal :=
  Iff.rfl

end Garden

/-- Bundled object of the full subcategory `SurjGarden` of `Garden` spanned by gardens whose healthy
flower harvest has a surjective root valuation. -/
structure SurjGarden : Type (u + 1) where
  /-- The underlying garden. -/
  toGarden : Garden.{u}
  /-- Surjectivity of the root valuation on the harvest plot of `toGarden`. -/
  hasSurjectiveHarvest : toGarden.HasSurjectiveHarvest

namespace SurjGarden

/-- Default inhabited instance on `SurjGarden` via `Garden.reflOpensGarden (TopCat.of PUnit)`. -/
instance instInhabited : Inhabited SurjGarden.{u} :=
  ⟨⟨Garden.reflOpensGarden (TopCat.of PUnit),
    Garden.isSurjective_harvestPlot_reflOpensGarden (TopCat.of PUnit)⟩⟩

/-- Full subcategory structure on `SurjGarden` induced from `Garden`. -/
instance instCategory : Category SurjGarden.{u} where
  Hom B A := B.toGarden ⟶ A.toGarden
  id A := 𝟙 A.toGarden
  comp f g := f ≫ g

end SurjGarden

/-- Full and faithful forgetful inclusion functor from `SurjGarden` into `Garden`. -/
def surjGardenToGarden : SurjGarden.{u} ⥤ Garden.{u} where
  obj A := A.toGarden
  map f := f

/-- `surjGardenToGarden` is full. -/
instance instFullSurjGardenToGarden : Functor.Full surjGardenToGarden.{u} where
  map_surjective f := ⟨f, rfl⟩

/-- `surjGardenToGarden` is faithful. -/
instance instFaithfulSurjGardenToGarden : Functor.Faithful surjGardenToGarden.{u} where
  map_injective h := h

/-- Contravariant harvest functor `(SurjGarden.{u})ᵒᵖ ⥤ SurjPlotL.{u}` landing in lentile plots
with surjective valuations. -/
def surjGrdnOpToSurjPlot : (SurjGarden.{u})ᵒᵖ ⥤ SurjPlotL.{u} where
  obj A := ⟨A.unop.toGarden.harvestPlotL, A.unop.hasSurjectiveHarvest⟩
  map f := f.unop.harvestPlotLHom
  map_id A := GardenHom.harvestPlotLHom_id A.unop.toGarden
  map_comp f g := GardenHom.harvestPlotLHom_comp f.unop g.unop

@[simp]
lemma surjGrdnOpToSurjPlot_obj (A : (SurjGarden.{u})ᵒᵖ) :
    surjGrdnOpToSurjPlot.obj A = ⟨A.unop.toGarden.harvestPlotL, A.unop.hasSurjectiveHarvest⟩ :=
  rfl

@[simp]
lemma surjGrdnOpToSurjPlot_map {B A : (SurjGarden.{u})ᵒᵖ} (f : B ⟶ A) :
    surjGrdnOpToSurjPlot.map f = f.unop.harvestPlotLHom :=
  rfl

/-- Opposite-codomain presentation `SurjGarden.{u} ⥤ (SurjPlotL.{u})ᵒᵖ` of the surjective-harvest
functor. -/
def surjGrdnToSurjPlotOp : SurjGarden.{u} ⥤ (SurjPlotL.{u})ᵒᵖ where
  obj A := Opposite.op ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩
  map {B A} f := @Quiver.Hom.op SurjPlotL.{u} _
    ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩
    ⟨B.toGarden.harvestPlotL, B.hasSurjectiveHarvest⟩ f.harvestPlotLHom
  map_id A := congrArg (@Quiver.Hom.op SurjPlotL.{u} _
    ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩
    ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩)
    (GardenHom.harvestPlotLHom_id A.toGarden)
  map_comp {C _ A} f g := congrArg (@Quiver.Hom.op SurjPlotL.{u} _
    ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩
    ⟨C.toGarden.harvestPlotL, C.hasSurjectiveHarvest⟩)
    (GardenHom.harvestPlotLHom_comp g f)

@[simp]
lemma surjGrdnToSurjPlotOp_obj (A : SurjGarden.{u}) :
    surjGrdnToSurjPlotOp.obj A = Opposite.op ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩ :=
  rfl

@[simp]
lemma surjGrdnToSurjPlotOp_map {B A : SurjGarden.{u}} (f : B ⟶ A) :
    surjGrdnToSurjPlotOp.map f = @Quiver.Hom.op SurjPlotL.{u} _
      ⟨A.toGarden.harvestPlotL, A.hasSurjectiveHarvest⟩
      ⟨B.toGarden.harvestPlotL, B.hasSurjectiveHarvest⟩ f.harvestPlotLHom :=
  rfl

end SurjectiveHarvests

end Papers.arxiv_2604_14031
