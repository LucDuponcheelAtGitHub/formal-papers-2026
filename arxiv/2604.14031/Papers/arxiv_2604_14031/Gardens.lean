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

public import PaperLib.Order.Frame.Point
public import Papers.arxiv_2604_14031.Beds
public import Papers.arxiv_2604_14031.Transitions

/-!
# Gardens, Garden Morphisms, Flowers, and Healthy Harvest Transition Structures

This module formalizes the algebraic category of gardens, the contravariant flower-harvesting
machinery on transition structures, the cover/filter closure fixed-point laws on healthy flowers,
and the root-projection surjectivity counterexamples from Sections 3.1–3.2, 4.1–4.2, and 5.3 of
Matthew Collinson, *Topologically valued transition structures* (`arXiv:2604.14031v1`):
- Bundled gardens (`Garden`) pairing a bed `A`, a base topological space `S`, and a surjective
  covering frame homomorphism `α : A → 𝒪(S)`, together with the right-adjoint Galois insertion API
  (`Garden.coverRightAdjoint`, `Garden.cover_coverRightAdjoint`) and the canonical point-space
  garden (`Bed.pointGarden`) over the localic spectrum `Locale.PT A`.
- Garden morphisms (`GardenHom`) pairing a contravariant continuous map `φ : S → T` with a covariant
  lax bed morphism `f : B → A` strictly intertwining the covering frame homomorphisms, forming the
  category `CategoryTheory.Category Garden`, alongside the fibre categories (`GardenFibre`,
  `GardenFibreHom`) over a fixed base space `S` and their faithful embedding into `Garden`.
- Pointwise assignments (`Garden.nbhdFilter`, `Garden.boxFilter`, `Garden.diaSet`), flowers
  (`Garden.Flower`), the flower transition relation (`Garden.flowerRel`, `Garden.flowerNodes`),
  healthy sets of flowers (`Garden.IsHealthySet`, `Garden.isHealthySet_sUnion`), the maximum healthy
  set (`Garden.isHealthySet_setOf_isHealthy`), bundled healthy flowers (`Garden.HealthyFlower`), and
  the harvest transition structure and root valuation (`Garden.harvestNodes`, `Garden.harvestVal`).
- Contravariant functorial transport of flowers, transitions, healthy sets, and harvest nodes across
  garden morphisms (`GardenHom.nbhdFilter_spaceMap`, `GardenHom.boxFilter_spaceMap_le`,
  `GardenHom.mapFlower`, `GardenHom.mapFlower_rel`, `GardenHom.flowerNodeHom`,
  `GardenHom.isHealthySet_image_mapFlower`, `GardenHom.mapHealthyFlower`,
  `GardenHom.harvestNodeHom`, `GardenHom.harvestVal_harvestNodeHom`).
- The elementwise cover closure `j_𝔄` (`Garden.coverClosure`) and filter closure `J_𝔄`
  (`Garden.filterClosure`) induced by the surjective covering morphism, and the fixed-point theorem
  that every healthy flower has `j_𝔄`-closed stalk and `J_𝔄`-closed bloom
  (`Garden.HealthyFlower.coverClosure_stalk_eq`, `Garden.HealthyFlower.filterClosure_bloom_eq`).
- Positive non-vacuity over arbitrary base spaces (`Garden.reflOpensGarden`,
  `Garden.harvestVal_reflOpensGarden_surjective`) and explicit counterexample gardens showing that
  `Garden.HealthyFlower` can be empty over nonempty base spaces (`Garden.cofiniteNatErratumGarden`,
  `Garden.fin3ErratumGarden`).

## Main declarations

- `Garden`, `Garden.coverRightAdjoint`, `Garden.le_coverRightAdjoint_iff`,
  `Garden.cover_coverRightAdjoint`, `Bed.pointGarden`: bundled gardens, right adjoint of the
  covering morphism, and the canonical localic-spectrum garden of a bed.
- `GardenHom`, `Garden.instCategory`, `GardenFibre`, `GardenFibreHom`,
  `GardenFibre.instCategory`, `GardenFibre.inclusion`, `GardenFibre.instFaithfulInclusion`: garden
  morphisms, the category of gardens, fixed-space fibre categories, and their faithful inclusion.
- `Garden.nbhdFilter`, `Garden.boxFilter`, `Garden.diaSet`, `Garden.Flower`, `Garden.flowerRel`,
  `Garden.flowerNodes`: point filters/lower sets, flowers, and the full flower transition structure.
- `Garden.IsHealthySet`, `Garden.isHealthySet_sUnion`, `Garden.Flower.IsHealthy`,
  `Garden.isHealthySet_setOf_isHealthy`, `Garden.HealthyFlower`,
  `Garden.HealthyFlower.exists_rel_notMem_nbhdFilter`,
  `Garden.HealthyFlower.exists_rel_mem_nbhdFilter`, `Garden.harvestNodes`, `Garden.harvestVal`:
  healthy sets, maximum healthy set, bundled healthy flowers, and the harvest transition structure.
- `GardenHom.nbhdFilter_spaceMap`, `GardenHom.boxFilter_spaceMap_le`, `GardenHom.mapFlower`,
  `GardenHom.mapFlower_rel`, `GardenHom.flowerNodeHom`, `GardenHom.isHealthySet_image_mapFlower`,
  `GardenHom.isHealthy_mapFlower`, `GardenHom.mapHealthyFlower`, `GardenHom.harvestNodeHom`,
  `GardenHom.harvestVal_harvestNodeHom`: contravariant transport of flowers and healthy harvests
  across garden morphisms.
- `Garden.coverClosure`, `Garden.filterClosure`, `Garden.HealthyFlower.coverClosure_stalk_eq`,
  `Garden.HealthyFlower.filterClosure_bloom_eq`: elementwise and filter closures and fixed-point
  laws on healthy flowers.
- `Garden.reflOpensGarden`, `Garden.harvestVal_reflOpensGarden_surjective`,
  `Garden.cofiniteNatErratumGarden`, `Garden.instIsEmptyHealthyFlowerCofiniteNatErratumGarden`,
  `Garden.fin3ErratumGarden`, `Garden.instIsEmptyHealthyFlowerFin3ErratumGarden`: positive
  surjectivity witnesses and empty-harvest counterexample gardens.

## Source correspondence

- `Topsy-paper.tex` (`arXiv:2604.14031v1`, Sections 3.1–3.2,
  4.1–4.2, and 5.3):
  - Section 3.1, Definition of gardens and Example 3.2 (`\label{sec3}`, `\label{item-230-b}`,
    lines 882–915): `Garden`, `Garden.coverRightAdjoint`, `Garden.le_coverRightAdjoint_iff`,
    `Garden.cover_coverRightAdjoint`, `Bed.pointGarden`.
  - Section 3.2, Garden morphisms, category `Grdn`, and fibre categories `Grdn_S`
    (`\label{item-230-d}`, lines 950–1003): `GardenHom`, `GardenHom.comm`,
    `GardenHom.mem_cover_bedHom_iff`, `GardenHom.id`, `GardenHom.comp`, `Garden.instCategory`,
    `GardenFibre`, `GardenFibreHom`, `GardenFibre.instCategory`, `GardenFibre.inclusion`,
    `GardenFibre.instFaithfulInclusion`, `GardenFibreHom.exists_eq_toGardenHom_iff`.
  - Section 4.1, Point assignments, flowers, flower transitions, healthiness, and harvest nodes
    (`\label{sec4}`, `\label{item-240-a}`, `\label{item-240-b}`, `\label{item-240-c}`,
    `\label{item-240-e}`, lines 1129–1232): `Garden.nbhdFilter`, `Garden.boxFilter`,
    `Garden.diaSet`, `Garden.isLowerSet_diaSet`, `Garden.Flower`, `Garden.flowerRel`,
    `Garden.flowerNodes`, `Garden.IsHealthySet`, `Garden.isHealthySet_sUnion`,
    `Garden.Flower.IsHealthy`, `Garden.isHealthySet_setOf_isHealthy`, `Garden.HealthyFlower`,
    `Garden.harvestNodes`, `Garden.harvestVal`.
  - Section 4.2, Passing across a garden morphism (`\label{subsec4.2}`, `\label{item-240-f}`,
    `\label{item-240-h}`, `\label{item-240-i}`, lines 1251–1429):
    `GardenHom.nbhdFilter_spaceMap`, `GardenHom.boxFilter_spaceMap_le`,
    `GardenHom.rightAdjoint_mem_diaSet_spaceMap`, `GardenHom.mapFlower`, `GardenHom.mapFlower_rel`,
    `GardenHom.flowerNodeHom`, `GardenHom.isHealthySet_image_mapFlower`,
    `GardenHom.isHealthy_mapFlower`, `GardenHom.mapHealthyFlower`, `GardenHom.harvestNodeHom`,
    `GardenHom.harvestVal_harvestNodeHom`.
  - Section 5.3, Cover and filter closures and fixed points on healthy flowers
    (`\label{item-250-j}`, lines 2199–2262): `Garden.coverClosure`, `Garden.le_coverClosure`,
    `Garden.cover_coverClosure`, `Garden.coverClosure_idem`, `Garden.filterClosure`,
    `Garden.le_filterClosure`, `Garden.mapSurjective_filterClosure`, `Garden.filterClosure_idem`,
    `Garden.HealthyFlower.coverClosure_stalk_eq`, `Garden.HealthyFlower.filterClosure_bloom_eq`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace Papers.arxiv_2604_14031

/-! ### Gardens, right adjoint of the covering morphism, and point-space gardens -/

/-- A garden `𝔄 = (A, α, S)` over a topological space `S` consists of a bed `A`, the base space
`S`, and a surjective covering frame homomorphism `α : A → 𝒪(S)`. -/
structure Garden.{u} : Type (u + 1) where
  /-- The underlying enriched frame (bed) `A`. -/
  bed : Bed.{u}
  /-- The underlying base topological space `S`. -/
  space : TopCat.{u}
  /-- The covering frame homomorphism `α : A → 𝒪(S)`. -/
  cover : FrameHom bed (Opens space)
  /-- Surjectivity of the covering frame homomorphism `α`. -/
  cover_surjective : Function.Surjective cover

namespace Garden

universe u

/-- The `sInf`-preserving right adjoint `α_* : 𝒪(S) → A` of the covering frame homomorphism
`α : A → 𝒪(S)` of a garden `𝔄 = (A, α, S)`. -/
def coverRightAdjoint (A : Garden.{u}) : sInfHom (Opens A.space) A.bed :=
  A.cover.rightAdjoint

/-- Definitional expansion of `Garden.coverRightAdjoint`. -/
theorem coverRightAdjoint_def (A : Garden.{u}) :
    A.coverRightAdjoint = A.cover.rightAdjoint :=
  rfl

/-- Pointwise supremum formula `α_*(U) = sSup {x ∈ A | α(x) ≤ U}` for `Garden.coverRightAdjoint`. -/
theorem coverRightAdjoint_apply (A : Garden.{u}) (U : Opens A.space) :
    A.coverRightAdjoint U = sSup {x : A.bed | A.cover x ≤ U} :=
  rfl

/-- Monotone Galois connection between `A.cover` and `A.coverRightAdjoint`. -/
theorem gc_cover_coverRightAdjoint (A : Garden.{u}) :
    GaloisConnection A.cover A.coverRightAdjoint :=
  A.cover.gc

/-- Galois insertion between `A.cover` and `A.coverRightAdjoint` induced by `A.cover_surjective`. -/
def giCover (A : Garden.{u}) : GaloisInsertion A.cover A.coverRightAdjoint :=
  A.cover.giOfSurjective A.cover_surjective

/-- Fundamental adjunction equivalence `x ≤ α_*(U) ↔ α(x) ≤ U` for a garden `A`. -/
theorem le_coverRightAdjoint_iff {A : Garden.{u}} {x : A.bed} {U : Opens A.space} :
    x ≤ A.coverRightAdjoint U ↔ A.cover x ≤ U :=
  A.cover.le_rightAdjoint_iff

/-- Surjectivity counit identity `(α ∘ α_*)(U) = U` for every open set `U` of the base space of a
garden `A`. -/
@[simp]
theorem cover_coverRightAdjoint (A : Garden.{u}) (U : Opens A.space) :
    A.cover (A.coverRightAdjoint U) = U :=
  (A.cover.surjective_iff_apply_rightAdjoint_eq.mp A.cover_surjective) U

end Garden

namespace Bed

universe u

/-- The canonical point-space garden `(A, Σ, pt(A))` associated to a bed `A`, with base space the
localic spectrum `Locale.PT A` and covering frame homomorphism `Locale.spatialOpenHom A`. -/
def pointGarden (A : Bed.{u}) : Garden.{u} where
  bed := A
  space := TopCat.of (Locale.PT A)
  cover := Locale.spatialOpenHom A
  cover_surjective := Locale.spatialOpenHom_surjective

@[simp] lemma pointGarden_bed (A : Bed.{u}) : A.pointGarden.bed = A := rfl
@[simp] lemma pointGarden_space (A : Bed.{u}) : A.pointGarden.space = TopCat.of (Locale.PT A) := rfl
@[simp] lemma pointGarden_cover (A : Bed.{u}) : A.pointGarden.cover = Locale.spatialOpenHom A := rfl

end Bed

/-! ### Garden morphisms, the category `Garden`, and fixed-space fibre categories -/

/-- A garden morphism `(φ, f) : 𝔅 → 𝔄` from `𝔅 = (B, β, T)` to `𝔄 = (A, α, S)` consists of a
continuous map `φ : S → T` in the opposite direction between base spaces and a lax bed morphism
`f : B → A` strictly satisfying `(φ^← ∘ β)(b) = (α ∘ f)(b)` for every `b ∈ B`. -/
structure GardenHom.{u} (B A : Garden.{u}) : Type u where
  /-- The contravariant continuous map `φ : S → T` between base spaces. -/
  spaceMap : C(A.space, B.space)
  /-- The covariant lax bed morphism `f : B → A`. -/
  bedHom : BedHom B.bed A.bed
  /-- Strict commutation `φ^←(β(b)) = α(f(b))` of the frame-homomorphism square for each `b ∈ B`. -/
  comm' : ∀ b : B.bed, Opens.comap spaceMap (B.cover b) = A.cover (bedHom b)

namespace GardenHom

universe u

variable {D C B A : Garden.{u}}

/-- Extensionality for garden morphisms: two garden morphisms agree iff both their spatial maps and
their bed morphisms coincide. -/
@[ext]
theorem ext {f g : GardenHom B A} (hspace : f.spaceMap = g.spaceMap)
    (hbed : f.bedHom = g.bedHom) : f = g := by
  cases f
  cases g
  cases hspace
  cases hbed
  rfl

/-- Strict commutation identity `Opens.comap f.spaceMap (B.cover b) = A.cover (f.bedHom b)` for a
garden morphism `f : GardenHom B A`. -/
theorem comm (f : GardenHom B A) (b : B.bed) :
    Opens.comap f.spaceMap (B.cover b) = A.cover (f.bedHom b) :=
  f.comm' b

/-- Bundled frame-homomorphism square `(Opens.comap f.spaceMap).comp B.cover =
A.cover.comp f.bedHom.toFrameHom` for a garden morphism `f`. -/
theorem comap_comp_cover (f : GardenHom B A) :
    (Opens.comap f.spaceMap).comp B.cover = A.cover.comp f.bedHom.toFrameHom :=
  FrameHom.ext f.comm

/-- Pointwise membership form of the garden-morphism square: `p ∈ α(f(b)) ↔ φ(p) ∈ β(b)`. -/
@[simp, grind =]
theorem mem_cover_bedHom_iff {f : GardenHom B A} {p : A.space} {b : B.bed} :
    p ∈ A.cover (f.bedHom b) ↔ f.spaceMap p ∈ B.cover b := by
  rw [← f.comm b, Opens.mem_comap]

/-- The identity garden morphism on a garden `A`. -/
def id (A : Garden.{u}) : GardenHom A A where
  spaceMap := ContinuousMap.id A.space
  bedHom := BedHom.id A.bed
  comm' b := by simp

@[simp]
lemma id_spaceMap (A : Garden.{u}) : (GardenHom.id A).spaceMap = ContinuousMap.id A.space :=
  rfl

@[simp]
lemma id_bedHom (A : Garden.{u}) : (GardenHom.id A).bedHom = BedHom.id A.bed :=
  rfl

/-- Composition `g.comp f : GardenHom C A` of garden morphisms `g : GardenHom B A` and
`f : GardenHom C B`, composing bed morphisms covariantly and base-space maps contravariantly. -/
def comp (g : GardenHom B A) (f : GardenHom C B) : GardenHom C A where
  spaceMap := f.spaceMap.comp g.spaceMap
  bedHom := g.bedHom.comp f.bedHom
  comm' c := by
    rw [← Opens.comap_comap, f.comm c, g.comm (f.bedHom c), BedHom.comp_apply]

@[simp]
lemma comp_spaceMap (g : GardenHom B A) (f : GardenHom C B) :
    (g.comp f).spaceMap = f.spaceMap.comp g.spaceMap :=
  rfl

@[simp]
lemma comp_bedHom (g : GardenHom B A) (f : GardenHom C B) :
    (g.comp f).bedHom = g.bedHom.comp f.bedHom :=
  rfl

@[simp]
theorem id_comp (f : GardenHom B A) : (GardenHom.id A).comp f = f :=
  ext rfl (BedHom.id_comp f.bedHom)

@[simp]
theorem comp_id (f : GardenHom B A) : f.comp (GardenHom.id B) = f :=
  ext rfl (BedHom.comp_id f.bedHom)

@[simp]
theorem comp_assoc (h : GardenHom B A) (g : GardenHom C B) (f : GardenHom D C) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext rfl (BedHom.comp_assoc h.bedHom g.bedHom f.bedHom)

end GardenHom

namespace Garden

universe u

/-- Category structure on `Garden.{u}` with `GardenHom B A` as morphisms. -/
instance instCategory : Category Garden.{u} where
  Hom B A := GardenHom B A
  id := GardenHom.id
  comp f g := g.comp f

/-- Categorical identity `𝟙 A` in `Garden.{u}` unfolds to `GardenHom.id A`. -/
theorem id_def (A : Garden.{u}) : (𝟙 A : A ⟶ A) = GardenHom.id A := rfl

/-- Categorical composition `f ≫ g` in `Garden.{u}` unfolds to `g.comp f`. -/
theorem comp_def {C B A : Garden.{u}} (f : C ⟶ B) (g : B ⟶ A) : (f ≫ g : C ⟶ A) = g.comp f := rfl

@[simp] lemma id_spaceMap (A : Garden.{u}) : (𝟙 A : A ⟶ A).spaceMap = ContinuousMap.id A.space :=
  rfl
@[simp] lemma id_bedHom (A : Garden.{u}) : (𝟙 A : A ⟶ A).bedHom = BedHom.id A.bed := rfl
@[simp] lemma comp_spaceMap {C B A : Garden.{u}} (f : C ⟶ B) (g : B ⟶ A) :
    (f ≫ g : C ⟶ A).spaceMap = f.spaceMap.comp g.spaceMap := rfl
@[simp] lemma comp_bedHom {C B A : Garden.{u}} (f : C ⟶ B) (g : B ⟶ A) :
    (f ≫ g : C ⟶ A).bedHom = g.bedHom.comp f.bedHom := rfl

/-- Forgetful functor from `Garden.{u}` to `Bed.{u}` sending `(A, α, S)` to `A` and `(φ, f)` to
`f`. -/
def forgetToBed : Garden.{u} ⥤ Bed.{u} where
  obj A := A.bed
  map f := f.bedHom

end Garden

/-- An object in the fibre category `Grdn_S` of gardens over a fixed base topological space `S`,
consisting of a bed `A` and a surjective covering frame homomorphism `α : A → 𝒪(S)`. -/
structure GardenFibre.{u} (S : TopCat.{u}) : Type (u + 1) where
  /-- The underlying enriched frame (bed) `A`. -/
  bed : Bed.{u}
  /-- The covering frame homomorphism `α : A → 𝒪(S)`. -/
  cover : FrameHom bed (Opens S)
  /-- Surjectivity of the covering frame homomorphism `α`. -/
  cover_surjective : Function.Surjective cover

/-- A morphism in the fibre category `Grdn_S` over a fixed topological space `S`, consisting of a
lax bed morphism `f : B → A` whose spatial component is `id_S`, i.e., `β(b) = α(f(b))` for all
`b ∈ B`. -/
structure GardenFibreHom.{u} {S : TopCat.{u}} (B A : GardenFibre S) : Type u where
  /-- The underlying lax bed morphism `f : B → A`. -/
  bedHom : BedHom B.bed A.bed
  /-- Strict commutation `β(b) = α(f(b))` over the identity map on `S`. -/
  comm' : ∀ b : B.bed, B.cover b = A.cover (bedHom b)

namespace GardenFibre

universe u

variable {S : TopCat.{u}}

/-- View an object `A` of the fibre `GardenFibre S` as a bundled `Garden.{u}` with `space = S`. -/
def toGarden (A : GardenFibre S) : Garden.{u} where
  bed := A.bed
  space := S
  cover := A.cover
  cover_surjective := A.cover_surjective

@[simp] lemma toGarden_bed (A : GardenFibre S) : A.toGarden.bed = A.bed := rfl
@[simp] lemma toGarden_space (A : GardenFibre S) : A.toGarden.space = S := rfl
@[simp] lemma toGarden_cover (A : GardenFibre S) : A.toGarden.cover = A.cover := rfl

end GardenFibre

namespace Garden

universe u

/-- View a garden `A : Garden.{u}` as an object in the fibre `GardenFibre A.space` over its own base
space. -/
def toFibre (A : Garden.{u}) : GardenFibre A.space where
  bed := A.bed
  cover := A.cover
  cover_surjective := A.cover_surjective

@[simp] lemma toFibre_toGarden (A : Garden.{u}) : A.toFibre.toGarden = A := rfl
@[simp] lemma toGarden_toFibre {S : TopCat.{u}} (A : GardenFibre S) : A.toGarden.toFibre = A := rfl

end Garden

namespace GardenFibreHom

universe u

variable {S : TopCat.{u}} {D C B A : GardenFibre S}

/-- Extensionality for morphisms in `GardenFibre S`. -/
@[ext]
theorem ext {f g : GardenFibreHom B A} (h : f.bedHom = g.bedHom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Commutation `B.cover b = A.cover (f.bedHom b)` for a fibre morphism `f : GardenFibreHom B A`. -/
theorem comm (f : GardenFibreHom B A) (b : B.bed) : B.cover b = A.cover (f.bedHom b) :=
  f.comm' b

@[simp]
lemma cover_bedHom (f : GardenFibreHom B A) (b : B.bed) : A.cover (f.bedHom b) = B.cover b :=
  (f.comm b).symm

/-- Identity morphism in `GardenFibre S`. -/
def id (A : GardenFibre S) : GardenFibreHom A A where
  bedHom := BedHom.id A.bed
  comm' _ := rfl

@[simp]
lemma id_bedHom (A : GardenFibre S) : (GardenFibreHom.id A).bedHom = BedHom.id A.bed :=
  rfl

/-- Composition `g.comp f` of morphisms in `GardenFibre S`. -/
def comp (g : GardenFibreHom B A) (f : GardenFibreHom C B) : GardenFibreHom C A where
  bedHom := g.bedHom.comp f.bedHom
  comm' c := (f.comm c).trans (g.comm (f.bedHom c))

@[simp]
lemma comp_bedHom (g : GardenFibreHom B A) (f : GardenFibreHom C B) :
    (g.comp f).bedHom = g.bedHom.comp f.bedHom :=
  rfl

@[simp]
theorem id_comp (f : GardenFibreHom B A) : (GardenFibreHom.id A).comp f = f :=
  ext (BedHom.id_comp f.bedHom)

@[simp]
theorem comp_id (f : GardenFibreHom B A) : f.comp (GardenFibreHom.id B) = f :=
  ext (BedHom.comp_id f.bedHom)

@[simp]
theorem comp_assoc (h : GardenFibreHom B A) (g : GardenFibreHom C B) (f : GardenFibreHom D C) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext (BedHom.comp_assoc h.bedHom g.bedHom f.bedHom)

/-- Embed a fibre morphism `f : GardenFibreHom B A` as a `GardenHom` with spatial map `id_S`. -/
def toGardenHom (f : GardenFibreHom B A) : GardenHom B.toGarden A.toGarden where
  spaceMap := ContinuousMap.id S
  bedHom := f.bedHom
  comm' b := Opens.ext (congrArg SetLike.coe (f.comm b))

@[simp]
lemma toGardenHom_spaceMap (f : GardenFibreHom B A) :
    f.toGardenHom.spaceMap = ContinuousMap.id S :=
  rfl

@[simp]
lemma toGardenHom_bedHom (f : GardenFibreHom B A) :
    f.toGardenHom.bedHom = f.bedHom :=
  rfl

/-- A garden morphism between `B.toGarden` and `A.toGarden` arises from `GardenFibreHom B A` if and
only if its spatial component is `ContinuousMap.id S`. -/
theorem exists_eq_toGardenHom_iff {g : GardenHom B.toGarden A.toGarden} :
    (∃ f : GardenFibreHom B A, f.toGardenHom = g) ↔ g.spaceMap = ContinuousMap.id S := by
  refine ⟨by rintro ⟨f, rfl⟩; rfl, fun hs ↦ ?_⟩
  refine ⟨⟨g.bedHom, fun b ↦ ?_⟩, GardenHom.ext hs.symm rfl⟩
  refine Opens.ext (Set.ext fun p ↦ ?_)
  have hc := g.mem_cover_bedHom_iff (p := p) (b := b)
  change p ∈ A.cover (g.bedHom b) ↔ g.spaceMap p ∈ B.cover b at hc
  rw [hs] at hc
  exact hc.symm

end GardenFibreHom

namespace GardenFibre

universe u

/-- Category structure on the fibre `GardenFibre S` of gardens over a fixed base space `S`. -/
instance instCategory (S : TopCat.{u}) : Category (GardenFibre S) where
  Hom B A := GardenFibreHom B A
  id := GardenFibreHom.id
  comp f g := g.comp f

/-- Canonical embedding functor from the fibre category `GardenFibre S` into `Garden.{u}`. -/
def inclusion (S : TopCat.{u}) : GardenFibre S ⥤ Garden.{u} where
  obj := toGarden
  map := GardenFibreHom.toGardenHom
  map_id _ := GardenHom.ext rfl rfl
  map_comp _ _ := GardenHom.ext rfl rfl

@[simp]
lemma inclusion_obj (S : TopCat.{u}) (A : GardenFibre S) : (inclusion S).obj A = A.toGarden :=
  rfl

@[simp]
lemma inclusion_map {S : TopCat.{u}} {B A : GardenFibre S} (f : B ⟶ A) :
    (inclusion S).map f = f.toGardenHom :=
  rfl

/-- The inclusion functor `GardenFibre.inclusion S : GardenFibre S ⥤ Garden.{u}` is faithful. -/
instance instFaithfulInclusion (S : TopCat.{u}) : (inclusion S).Faithful where
  map_injective h := GardenFibreHom.ext (congrArg GardenHom.bedHom h)

end GardenFibre

/-! ### Point assignments, flowers, healthiness, and harvest transition structures -/

namespace Garden

universe u

section PointAssignments

/-- The open-cover filter `∇(p) = {x ∈ A | p ∈ α(x)}` on `A.bed` determined by a point `p` of the
base space `A.space`. -/
def nbhdFilter (A : Garden.{u}) (p : A.space) : Order.PFilter A.bed :=
  Order.PFilter.ofFramePred {x : A.bed | p ∈ A.cover x}
    (by rw [Set.mem_ofPred_eq, map_top]; trivial)
    (fun x y hx hy ↦ by
      rw [Set.mem_ofPred_eq, map_inf]
      exact ⟨hx, hy⟩)
    (fun _ _ hxy hx ↦ OrderHomClass.mono A.cover hxy hx)

/-- Underlying carrier-set equation for `Garden.nbhdFilter`. -/
theorem nbhdFilter_def (A : Garden.{u}) (p : A.space) :
    (A.nbhdFilter p : Set A.bed) = {x : A.bed | p ∈ A.cover x} :=
  rfl

@[simp, norm_cast]
lemma coe_nbhdFilter (A : Garden.{u}) (p : A.space) :
    (A.nbhdFilter p : Set A.bed) = {x : A.bed | p ∈ A.cover x} :=
  rfl

@[simp, grind =]
theorem mem_nbhdFilter_iff {A : Garden.{u}} {p : A.space} {x : A.bed} :
    x ∈ A.nbhdFilter p ↔ p ∈ A.cover x :=
  Iff.rfl

/-- The box filter `[|A|](p) = {x ∈ A | [A](x) ∈ ∇(p)}` on `A.bed` associated to `p : A.space`. -/
def boxFilter (A : Garden.{u}) (p : A.space) : Order.PFilter A.bed :=
  Order.PFilter.ofFramePred {x : A.bed | A.bed.box x ∈ A.nbhdFilter p}
    (by rw [Set.mem_ofPred_eq, A.bed.box_top]; exact Order.PFilter.top_mem)
    (fun x y hx hy ↦ by
      rw [Set.mem_ofPred_eq, A.bed.box_inf]
      exact Order.PFilter.inf_mem hx hy)
    (fun _ _ hxy hx ↦ Order.PFilter.mem_of_le (A.bed.box_mono hxy) hx)

/-- Underlying carrier-set equation for `Garden.boxFilter` in terms of `Garden.nbhdFilter`. -/
theorem boxFilter_def (A : Garden.{u}) (p : A.space) :
    (A.boxFilter p : Set A.bed) = {x : A.bed | A.bed.box x ∈ A.nbhdFilter p} :=
  rfl

@[simp, norm_cast]
lemma coe_boxFilter (A : Garden.{u}) (p : A.space) :
    (A.boxFilter p : Set A.bed) = {x : A.bed | p ∈ A.cover (A.bed.box x)} :=
  rfl

@[simp, grind =]
theorem mem_boxFilter_iff {A : Garden.{u}} {p : A.space} {x : A.bed} :
    x ∈ A.boxFilter p ↔ p ∈ A.cover (A.bed.box x) :=
  Iff.rfl

/-- Membership in `Garden.boxFilter` characterized via `Garden.nbhdFilter`. -/
theorem mem_boxFilter_iff_mem_nbhdFilter {A : Garden.{u}} {p : A.space} {x : A.bed} :
    x ∈ A.boxFilter p ↔ A.bed.box x ∈ A.nbhdFilter p :=
  Iff.rfl

/-- The diamond lower set `⟨|A|⟩(p) = {x ∈ A | ⟨A⟩(x) ∉ ∇(p)}` associated to `p : A.space`. -/
def diaSet (A : Garden.{u}) (p : A.space) : Set A.bed :=
  {x : A.bed | A.bed.dia x ∉ A.nbhdFilter p}

/-- Definitional expansion of `Garden.diaSet`. -/
theorem diaSet_def (A : Garden.{u}) (p : A.space) :
    A.diaSet p = {x : A.bed | A.bed.dia x ∉ A.nbhdFilter p} :=
  rfl

@[simp, grind =]
theorem mem_diaSet_iff {A : Garden.{u}} {p : A.space} {x : A.bed} :
    x ∈ A.diaSet p ↔ p ∉ A.cover (A.bed.dia x) :=
  Iff.rfl

/-- Membership in `Garden.diaSet` characterized via `Garden.nbhdFilter`. -/
theorem mem_diaSet_iff_notMem_nbhdFilter {A : Garden.{u}} {p : A.space} {x : A.bed} :
    x ∈ A.diaSet p ↔ A.bed.dia x ∉ A.nbhdFilter p :=
  Iff.rfl

/-- For every point `p : A.space`, `A.diaSet p` is a lower set (`IsLowerSet`) in `A.bed`. -/
theorem isLowerSet_diaSet (A : Garden.{u}) (p : A.space) : IsLowerSet (A.diaSet p) :=
  fun _ _ hxy hx hp ↦ hx (OrderHomClass.mono A.cover (A.bed.dia_mono hxy) hp)

end PointAssignments

section FlowersAndHealthiness

/-- A flower `(p, a, F)` of a garden `𝔄 = (A, α, S)` consists of a root `p ∈ S`, a stalk `a ∈ A`,
and a bloom filter `F` on `A` satisfying `a ∈ ⟨|A|⟩(p)` and `[|A|](p) ⊆ F`. -/
structure Flower (A : Garden.{u}) : Type u where
  /-- The root point `p ∈ S`. -/
  root : A.space
  /-- The stalk element `a ∈ A`. -/
  stalk : A.bed
  /-- The bloom filter `F` on `A`. -/
  bloom : Order.PFilter A.bed
  /-- Diamond condition `a ∈ ⟨|A|⟩(p)`, i.e., `p ∉ α(⟨A⟩(a))`. -/
  stalk_mem_diaSet : stalk ∈ A.diaSet root
  /-- Box filter inclusion `[|A|](p) ≤ F`. -/
  boxFilter_le_bloom : A.boxFilter root ≤ bloom

namespace Flower

variable {A : Garden.{u}}

/-- Extensionality for flowers: two flowers are equal iff their roots, stalks, and blooms agree. -/
@[ext]
theorem ext {P Q : A.Flower} (hroot : P.root = Q.root) (hstalk : P.stalk = Q.stalk)
    (hbloom : P.bloom = Q.bloom) : P = Q := by
  cases P
  cases Q
  cases hroot
  cases hstalk
  cases hbloom
  rfl

/-- For any flower `P = (p, a, F)`, `p ∉ α(⟨A⟩(a))`. -/
theorem notMem_cover_dia_stalk (P : A.Flower) : P.root ∉ A.cover (A.bed.dia P.stalk) :=
  P.stalk_mem_diaSet

/-- For any flower `P = (p, a, F)` and `x ∈ A`, `p ∈ α([A](x))` implies `x ∈ F`. -/
theorem mem_bloom_of_mem_cover_box (P : A.Flower) {x : A.bed}
    (hx : P.root ∈ A.cover (A.bed.box x)) : x ∈ P.bloom :=
  P.boxFilter_le_bloom hx

end Flower

/-- The binary transition relation `(p, a, F) ⟶ (q, b, G)` on flowers of `A`, holding iff
`a ∉ ∇(q)` and `F ⊆ ∇(q)`. -/
def flowerRel (A : Garden.{u}) : SetRel A.Flower A.Flower :=
  {pq | pq.1.stalk ∉ A.nbhdFilter pq.2.root ∧ pq.1.bloom ≤ A.nbhdFilter pq.2.root}

/-- Definitional expansion of `Garden.flowerRel`. -/
theorem flowerRel_def (A : Garden.{u}) :
    A.flowerRel =
      {pq | pq.1.stalk ∉ A.nbhdFilter pq.2.root ∧ pq.1.bloom ≤ A.nbhdFilter pq.2.root} :=
  rfl

@[simp, grind =]
theorem mem_flowerRel_iff {A : Garden.{u}} {P Q : A.Flower} :
    (P, Q) ∈ A.flowerRel ↔ Q.root ∉ A.cover P.stalk ∧ P.bloom ≤ A.nbhdFilter Q.root :=
  Iff.rfl

/-- Characterization of `Garden.flowerRel` purely in terms of `Garden.nbhdFilter`. -/
theorem mem_flowerRel_iff_nbhdFilter {A : Garden.{u}} {P Q : A.Flower} :
    (P, Q) ∈ A.flowerRel ↔ P.stalk ∉ A.nbhdFilter Q.root ∧ P.bloom ≤ A.nbhdFilter Q.root :=
  Iff.rfl

/-- The full transition structure `𝔽` of all (not necessarily healthy) flowers of a garden `A`. -/
def flowerNodes (A : Garden.{u}) : TransitionStructure.{u} :=
  ⟨A.Flower, A.flowerRel⟩

@[simp]
lemma mem_flowerNodes_rel_iff {A : Garden.{u}} {P Q : A.flowerNodes} :
    (P, Q) ∈ A.flowerNodes.rel ↔ (P, Q) ∈ A.flowerRel :=
  Iff.rfl

/-- A set `H` of flowers of `A` is *healthy* if:
- `(↑)` for every `P ∈ H` and `x ∉ P.bloom`, some `Q ∈ H` satisfies `(P, Q) ∈ A.flowerRel` and
  `x ∉ ∇(Q.root)`; and
- `(-)` for every `P ∈ H` and `x ≰ P.stalk`, some `Q ∈ H` satisfies `(P, Q) ∈ A.flowerRel` and
  `x ∈ ∇(Q.root)`. -/
def IsHealthySet (A : Garden.{u}) (H : Set A.Flower) : Prop :=
  (∀ P ∈ H, ∀ x : A.bed, x ∉ P.bloom →
    ∃ Q ∈ H, (P, Q) ∈ A.flowerRel ∧ x ∉ A.nbhdFilter Q.root) ∧
  (∀ P ∈ H, ∀ x : A.bed, ¬ x ≤ P.stalk →
    ∃ Q ∈ H, (P, Q) ∈ A.flowerRel ∧ x ∈ A.nbhdFilter Q.root)

/-- Definitional expansion of `Garden.IsHealthySet`. -/
theorem isHealthySet_def (A : Garden.{u}) (H : Set A.Flower) :
    A.IsHealthySet H =
      ((∀ P ∈ H, ∀ x : A.bed, x ∉ P.bloom →
          ∃ Q ∈ H, (P, Q) ∈ A.flowerRel ∧ x ∉ A.nbhdFilter Q.root) ∧
        (∀ P ∈ H, ∀ x : A.bed, ¬ x ≤ P.stalk →
          ∃ Q ∈ H, (P, Q) ∈ A.flowerRel ∧ x ∈ A.nbhdFilter Q.root)) :=
  rfl

@[simp, grind =]
theorem isHealthySet_iff {A : Garden.{u}} {H : Set A.Flower} :
    A.IsHealthySet H ↔
      (∀ P ∈ H, ∀ x : A.bed, x ∉ P.bloom →
        ∃ Q ∈ H, (P, Q) ∈ A.flowerRel ∧ x ∉ A.nbhdFilter Q.root) ∧
      (∀ P ∈ H, ∀ x : A.bed, ¬ x ≤ P.stalk →
        ∃ Q ∈ H, (P, Q) ∈ A.flowerRel ∧ x ∈ A.nbhdFilter Q.root) :=
  Iff.rfl

/-- The empty set of flowers is vacuously healthy in every garden. -/
theorem isHealthySet_empty (A : Garden.{u}) : A.IsHealthySet ∅ :=
  ⟨fun _ hP ↦ False.elim hP, fun _ hP ↦ False.elim hP⟩

/-- Arbitrary unions of healthy sets of flowers in a garden `A` remain healthy. -/
theorem isHealthySet_sUnion {A : Garden.{u}} {ℋ : Set (Set A.Flower)}
    (h : ∀ H ∈ ℋ, A.IsHealthySet H) : A.IsHealthySet (⋃₀ ℋ) := by
  refine ⟨fun P ⟨H, hH, hPH⟩ x hx ↦ ?_, fun P ⟨H, hH, hPH⟩ x hx ↦ ?_⟩
  · obtain ⟨Q, hQH, hPQ, hxQ⟩ := (h H hH).1 P hPH x hx
    exact ⟨Q, ⟨H, hH, hQH⟩, hPQ, hxQ⟩
  · obtain ⟨Q, hQH, hPQ, hxQ⟩ := (h H hH).2 P hPH x hx
    exact ⟨Q, ⟨H, hH, hQH⟩, hPQ, hxQ⟩

/-- A flower `P` of `A` is *healthy* if it belongs to some healthy set of flowers of `A`. -/
def Flower.IsHealthy {A : Garden.{u}} (P : A.Flower) : Prop :=
  ∃ H : Set A.Flower, A.IsHealthySet H ∧ P ∈ H

/-- Definitional expansion of `Garden.Flower.IsHealthy`. -/
theorem Flower.isHealthy_def {A : Garden.{u}} (P : A.Flower) :
    P.IsHealthy = ∃ H : Set A.Flower, A.IsHealthySet H ∧ P ∈ H :=
  rfl

@[simp, grind =]
theorem Flower.isHealthy_iff {A : Garden.{u}} {P : A.Flower} :
    P.IsHealthy ↔ ∃ H : Set A.Flower, A.IsHealthySet H ∧ P ∈ H :=
  Iff.rfl

/-- Every healthy set of flowers is contained in `{P : A.Flower | P.IsHealthy}`. -/
theorem IsHealthySet.subset_setOf_isHealthy {A : Garden.{u}} {H : Set A.Flower}
    (hH : A.IsHealthySet H) : H ⊆ {P : A.Flower | P.IsHealthy} :=
  fun _ hP ↦ ⟨H, hH, hP⟩

/-- The set `{P : A.Flower | P.IsHealthy}` of all healthy flowers is itself healthy, hence the
largest healthy subset of `A.Flower`. -/
theorem isHealthySet_setOf_isHealthy (A : Garden.{u}) :
    A.IsHealthySet {P : A.Flower | P.IsHealthy} := by
  have heq : {P : A.Flower | P.IsHealthy} = ⋃₀ {H : Set A.Flower | A.IsHealthySet H} := by
    ext P
    simp only [Set.mem_ofPred_eq, Flower.isHealthy_iff, Set.mem_sUnion]
  rw [heq]
  exact A.isHealthySet_sUnion fun _ hH ↦ hH

/-- A bundled healthy flower of a garden `A`, forming the node type `𝕊` of the harvest transition
structure `A.harvestNodes`. -/
structure HealthyFlower (A : Garden.{u}) : Type u where
  /-- The underlying flower `(p, a, F)`. -/
  toFlower : A.Flower
  /-- Witness that `toFlower` belongs to some healthy set of flowers of `A`. -/
  isHealthy : toFlower.IsHealthy

namespace HealthyFlower

variable {A : Garden.{u}}

/-- The root point `p ∈ S` of a healthy flower `P`. -/
def root (P : A.HealthyFlower) : A.space := P.toFlower.root

/-- The stalk element `a ∈ A` of a healthy flower `P`. -/
def stalk (P : A.HealthyFlower) : A.bed := P.toFlower.stalk

/-- The bloom filter `F` on `A` of a healthy flower `P`. -/
def bloom (P : A.HealthyFlower) : Order.PFilter A.bed := P.toFlower.bloom

/-- Definitional expansion of `Garden.HealthyFlower.root`. -/
theorem root_def (P : A.HealthyFlower) : P.root = P.toFlower.root := rfl

/-- Definitional expansion of `Garden.HealthyFlower.stalk`. -/
theorem stalk_def (P : A.HealthyFlower) : P.stalk = P.toFlower.stalk := rfl

/-- Definitional expansion of `Garden.HealthyFlower.bloom`. -/
theorem bloom_def (P : A.HealthyFlower) : P.bloom = P.toFlower.bloom := rfl

@[simp] lemma toFlower_root (P : A.HealthyFlower) : P.toFlower.root = P.root := rfl
@[simp] lemma toFlower_stalk (P : A.HealthyFlower) : P.toFlower.stalk = P.stalk := rfl
@[simp] lemma toFlower_bloom (P : A.HealthyFlower) : P.toFlower.bloom = P.bloom := rfl
@[simp] lemma mk_root (P : A.Flower) (hP : P.IsHealthy) : (HealthyFlower.mk P hP).root = P.root :=
  rfl
@[simp] lemma mk_stalk (P : A.Flower) (hP : P.IsHealthy) :
    (HealthyFlower.mk P hP).stalk = P.stalk := rfl
@[simp] lemma mk_bloom (P : A.Flower) (hP : P.IsHealthy) :
    (HealthyFlower.mk P hP).bloom = P.bloom := rfl

/-- `HealthyFlower.toFlower` is injective. -/
theorem toFlower_injective : Function.Injective (@HealthyFlower.toFlower A) := by
  rintro ⟨P, _⟩ ⟨Q, _⟩ h
  cases h
  rfl

/-- Extensionality for healthy flowers via their underlying `Flower`. -/
@[ext]
theorem ext {P Q : A.HealthyFlower} (h : P.toFlower = Q.toFlower) : P = Q :=
  toFlower_injective h

/-- Componentwise extensionality for healthy flowers via `root`, `stalk`, and `bloom`. -/
theorem ext_components {P Q : A.HealthyFlower} (hroot : P.root = Q.root)
    (hstalk : P.stalk = Q.stalk) (hbloom : P.bloom = Q.bloom) : P = Q :=
  ext (Flower.ext hroot hstalk hbloom)

/-- For any healthy flower `P`, its stalk belongs to `A.diaSet P.root`. -/
theorem stalk_mem_diaSet (P : A.HealthyFlower) : P.stalk ∈ A.diaSet P.root :=
  P.toFlower.stalk_mem_diaSet

/-- For any healthy flower `P = (p, a, F)`, `p ∉ α(⟨A⟩(a))`. -/
theorem notMem_cover_dia_stalk (P : A.HealthyFlower) : P.root ∉ A.cover (A.bed.dia P.stalk) :=
  P.toFlower.notMem_cover_dia_stalk

/-- For any healthy flower `P`, `[|A|](P.root) ≤ P.bloom`. -/
theorem boxFilter_le_bloom (P : A.HealthyFlower) : A.boxFilter P.root ≤ P.bloom :=
  P.toFlower.boxFilter_le_bloom

/-- For any healthy flower `P = (p, a, F)` and `x ∈ A`, `p ∈ α([A](x))` implies `x ∈ F`. -/
theorem mem_bloom_of_mem_cover_box (P : A.HealthyFlower) {x : A.bed}
    (hx : P.root ∈ A.cover (A.bed.box x)) : x ∈ P.bloom :=
  P.toFlower.mem_bloom_of_mem_cover_box hx

/-- `(↑)`-healthiness eliminator on `HealthyFlower`: for every `x ∉ P.bloom`, there is a healthy
successor `Q` with `(P.toFlower, Q.toFlower) ∈ A.flowerRel` and `x ∉ ∇(Q.root)`. -/
theorem exists_rel_notMem_nbhdFilter (P : A.HealthyFlower) {x : A.bed} (hx : x ∉ P.bloom) :
    ∃ Q : A.HealthyFlower, (P.toFlower, Q.toFlower) ∈ A.flowerRel ∧ x ∉ A.nbhdFilter Q.root := by
  obtain ⟨Q, hQ, hPQ, hxQ⟩ := A.isHealthySet_setOf_isHealthy.1 P.toFlower P.isHealthy x hx
  exact ⟨⟨Q, hQ⟩, hPQ, hxQ⟩

/-- `(-)`-healthiness eliminator on `HealthyFlower`: for every `x ≰ P.stalk`, there is a healthy
successor `Q` with `(P.toFlower, Q.toFlower) ∈ A.flowerRel` and `x ∈ ∇(Q.root)`. -/
theorem exists_rel_mem_nbhdFilter (P : A.HealthyFlower) {x : A.bed} (hx : ¬ x ≤ P.stalk) :
    ∃ Q : A.HealthyFlower, (P.toFlower, Q.toFlower) ∈ A.flowerRel ∧ x ∈ A.nbhdFilter Q.root := by
  obtain ⟨Q, hQ, hPQ, hxQ⟩ := A.isHealthySet_setOf_isHealthy.2 P.toFlower P.isHealthy x hx
  exact ⟨⟨Q, hQ⟩, hPQ, hxQ⟩

end HealthyFlower

/-- The harvest transition structure `𝕊` of a garden `A`, whose nodes are `A.HealthyFlower` with the
transition relation induced from `A.flowerRel`. -/
def harvestNodes (A : Garden.{u}) : TransitionStructure.{u} where
  carrier := A.HealthyFlower
  rel := {PQ | (PQ.1.toFlower, PQ.2.toFlower) ∈ A.flowerRel}

/-- Definitional expansion of `Garden.harvestNodes`. -/
theorem harvestNodes_def (A : Garden.{u}) :
    A.harvestNodes = ⟨A.HealthyFlower, {PQ | (PQ.1.toFlower, PQ.2.toFlower) ∈ A.flowerRel}⟩ :=
  rfl

@[simp, grind =]
theorem mem_harvestNodes_rel_iff {A : Garden.{u}} {P Q : A.harvestNodes} :
    (P, Q) ∈ A.harvestNodes.rel ↔ (P.toFlower, Q.toFlower) ∈ A.flowerRel :=
  Iff.rfl

/-- Explicit cover/bloom characterization of transitions in `Garden.harvestNodes`. -/
theorem mem_harvestNodes_rel_iff_cover {A : Garden.{u}} {P Q : A.harvestNodes} :
    (P, Q) ∈ A.harvestNodes.rel ↔ Q.root ∉ A.cover P.stalk ∧ P.bloom ≤ A.nbhdFilter Q.root :=
  Iff.rfl

/-- The root-projection valuation map `proj : 𝕊 → S` on the harvest transition structure
`A.harvestNodes`. -/
def harvestVal (A : Garden.{u}) (P : A.harvestNodes) : A.space :=
  P.root

/-- Definitional expansion of `Garden.harvestVal`. -/
theorem harvestVal_def (A : Garden.{u}) : A.harvestVal = HealthyFlower.root :=
  rfl

@[simp, grind =]
theorem harvestVal_apply (A : Garden.{u}) (P : A.harvestNodes) : A.harvestVal P = P.root :=
  rfl

end FlowersAndHealthiness

end Garden

/-! ### Contravariant flower and harvest transport across garden morphisms -/

namespace GardenHom

universe u

variable {C B A : Garden.{u}}

/-- For a garden morphism `f = (φ, f) : 𝔅 → 𝔄` and `p ∈ S`, `(∇ ∘ φ)(p) = (f^← ∘ ∇)(p)`. -/
theorem nbhdFilter_spaceMap (f : GardenHom B A) (p : A.space) :
    B.nbhdFilter (f.spaceMap p) =
      Order.PFilter.comapFrameHom f.bedHom.toFrameHom (A.nbhdFilter p) :=
  SetLike.ext fun _ ↦ by simp

/-- For a garden morphism `f = (φ, f) : 𝔅 → 𝔄` and `p ∈ S`, `([|B|] ∘ φ)(p) ⊆ (f^← ∘ [|A|])(p)`. -/
theorem boxFilter_spaceMap_le (f : GardenHom B A) (p : A.space) :
    B.boxFilter (f.spaceMap p) ≤
      Order.PFilter.comapFrameHom f.bedHom.toFrameHom (A.boxFilter p) := by
  intro b hb
  rw [Garden.mem_boxFilter_iff, ← f.mem_cover_bedHom_iff] at hb
  exact OrderHomClass.mono A.cover (f.bedHom.map_box_le b) hb

/-- If `a ∈ ⟨|A|⟩(p)` for `f = (φ, f) : 𝔅 → 𝔄`, then `f_*(a) ∈ ⟨|B|⟩(φ(p))`. -/
theorem rightAdjoint_mem_diaSet_spaceMap (f : GardenHom B A) {p : A.space} {a : A.bed}
    (ha : a ∈ A.diaSet p) :
    f.bedHom.toFrameHom.rightAdjoint a ∈ B.diaSet (f.spaceMap p) := by
  rw [Garden.mem_diaSet_iff, ← f.mem_cover_bedHom_iff]
  intro hp
  have hle : f.bedHom (B.bed.dia (f.bedHom.toFrameHom.rightAdjoint a)) ≤ A.bed.dia a :=
    (f.bedHom.map_dia_le _).trans (A.bed.dia_mono (f.bedHom.toFrameHom.apply_rightAdjoint_le a))
  exact ha (OrderHomClass.mono A.cover hle hp)

/-- Contravariant action `Ψ : 𝔽(𝔄) → 𝔽(𝔅)` of a garden morphism `f = (φ, f) : 𝔅 → 𝔄` sending each
flower `(p, a, F)` of `𝔄` to `(φ(p), f_*(a), f^←(F))` of `𝔅`. -/
def mapFlower (f : GardenHom B A) (P : A.Flower) : B.Flower where
  root := f.spaceMap P.root
  stalk := f.bedHom.toFrameHom.rightAdjoint P.stalk
  bloom := Order.PFilter.comapFrameHom f.bedHom.toFrameHom P.bloom
  stalk_mem_diaSet := f.rightAdjoint_mem_diaSet_spaceMap P.stalk_mem_diaSet
  boxFilter_le_bloom :=
    (f.boxFilter_spaceMap_le P.root).trans (Order.PFilter.comapFrameHom_mono P.boxFilter_le_bloom)

@[simp, grind =]
theorem mapFlower_root (f : GardenHom B A) (P : A.Flower) :
    (f.mapFlower P).root = f.spaceMap P.root :=
  rfl

@[simp, grind =]
theorem mapFlower_stalk (f : GardenHom B A) (P : A.Flower) :
    (f.mapFlower P).stalk = f.bedHom.toFrameHom.rightAdjoint P.stalk :=
  rfl

@[simp, grind =]
theorem mapFlower_bloom (f : GardenHom B A) (P : A.Flower) :
    (f.mapFlower P).bloom = Order.PFilter.comapFrameHom f.bedHom.toFrameHom P.bloom :=
  rfl

@[simp]
theorem mapFlower_id (A : Garden.{u}) (P : A.Flower) :
    (GardenHom.id A).mapFlower P = P := by
  ext <;> simp

@[simp]
theorem mapFlower_comp (g : GardenHom B A) (f : GardenHom C B) (P : A.Flower) :
    (g.comp f).mapFlower P = f.mapFlower (g.mapFlower P) := by
  ext <;> simp

/-- `GardenHom.mapFlower` preserves flower transitions: `(P, Q) ∈ A.flowerRel` implies
`(f.mapFlower P, f.mapFlower Q) ∈ B.flowerRel`. -/
theorem mapFlower_rel (f : GardenHom B A) {P Q : A.Flower} (h : (P, Q) ∈ A.flowerRel) :
    (f.mapFlower P, f.mapFlower Q) ∈ B.flowerRel := by
  rw [Garden.mem_flowerRel_iff] at h ⊢
  rcases h with ⟨hstalk, hbloom⟩
  refine ⟨?_, ?_⟩
  · rw [mapFlower_root, mapFlower_stalk, ← f.mem_cover_bedHom_iff]
    intro hq
    exact hstalk
      (OrderHomClass.mono A.cover (f.bedHom.toFrameHom.apply_rightAdjoint_le P.stalk) hq)
  · rw [mapFlower_root, mapFlower_bloom, f.nbhdFilter_spaceMap Q.root]
    exact Order.PFilter.comapFrameHom_mono hbloom

/-- The induced transition morphism `Ψ : A.flowerNodes → B.flowerNodes` on full flower transition
structures attached to a garden morphism `f : GardenHom B A`. -/
def flowerNodeHom (f : GardenHom B A) : TransitionHom A.flowerNodes B.flowerNodes where
  toFun := f.mapFlower
  map_rel' _ _ h := f.mapFlower_rel h

@[simp, grind =]
theorem flowerNodeHom_apply (f : GardenHom B A) (P : A.flowerNodes) :
    f.flowerNodeHom P = f.mapFlower P :=
  rfl

@[simp]
theorem flowerNodeHom_id (A : Garden.{u}) :
    (GardenHom.id A).flowerNodeHom = TransitionHom.id A.flowerNodes := by
  ext P
  exact mapFlower_id A P

@[simp]
theorem flowerNodeHom_comp (g : GardenHom B A) (f : GardenHom C B) :
    (g.comp f).flowerNodeHom = f.flowerNodeHom.comp g.flowerNodeHom := by
  ext P
  exact mapFlower_comp g f P

/-- Direct images of healthy sets of flowers under `f.mapFlower` are healthy in `B`. -/
theorem isHealthySet_image_mapFlower (f : GardenHom B A) {H : Set A.Flower}
    (hH : A.IsHealthySet H) : B.IsHealthySet (f.mapFlower '' H) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨P, hPH, rfl⟩ y hy
    rw [mapFlower_bloom, Order.PFilter.mem_comapFrameHom_iff, BedHom.coe_toFrameHom] at hy
    obtain ⟨Q, hQH, hPQ, hyQ⟩ := hH.1 P hPH (f.bedHom y) hy
    refine ⟨f.mapFlower Q, ⟨Q, hQH, rfl⟩, f.mapFlower_rel hPQ, ?_⟩
    rw [mapFlower_root, f.nbhdFilter_spaceMap Q.root, Order.PFilter.mem_comapFrameHom_iff,
      BedHom.coe_toFrameHom]
    exact hyQ
  · rintro _ ⟨P, hPH, rfl⟩ y hy
    rw [mapFlower_stalk, FrameHom.le_rightAdjoint_iff, BedHom.coe_toFrameHom] at hy
    obtain ⟨Q, hQH, hPQ, hyQ⟩ := hH.2 P hPH (f.bedHom y) hy
    refine ⟨f.mapFlower Q, ⟨Q, hQH, rfl⟩, f.mapFlower_rel hPQ, ?_⟩
    rw [mapFlower_root, f.nbhdFilter_spaceMap Q.root, Order.PFilter.mem_comapFrameHom_iff,
      BedHom.coe_toFrameHom]
    exact hyQ

/-- `GardenHom.mapFlower` maps healthy flowers of `A` to healthy flowers of `B`. -/
theorem isHealthy_mapFlower (f : GardenHom B A) (P : A.Flower) (hP : P.IsHealthy) :
    (f.mapFlower P).IsHealthy := by
  obtain ⟨H, hH, hPH⟩ := hP
  exact ⟨f.mapFlower '' H, f.isHealthySet_image_mapFlower hH, ⟨P, hPH, rfl⟩⟩

/-- Restriction of `GardenHom.mapFlower` to bundled healthy flowers `A.HealthyFlower →
B.HealthyFlower`. -/
def mapHealthyFlower (f : GardenHom B A) (P : A.HealthyFlower) : B.HealthyFlower where
  toFlower := f.mapFlower P.toFlower
  isHealthy := f.isHealthy_mapFlower P.toFlower P.isHealthy

@[simp]
lemma mapHealthyFlower_toFlower (f : GardenHom B A) (P : A.HealthyFlower) :
    (f.mapHealthyFlower P).toFlower = f.mapFlower P.toFlower :=
  rfl

@[simp]
lemma mapHealthyFlower_root (f : GardenHom B A) (P : A.HealthyFlower) :
    (f.mapHealthyFlower P).root = f.spaceMap P.root :=
  rfl

@[simp]
lemma mapHealthyFlower_stalk (f : GardenHom B A) (P : A.HealthyFlower) :
    (f.mapHealthyFlower P).stalk = f.bedHom.toFrameHom.rightAdjoint P.stalk :=
  rfl

@[simp]
lemma mapHealthyFlower_bloom (f : GardenHom B A) (P : A.HealthyFlower) :
    (f.mapHealthyFlower P).bloom = Order.PFilter.comapFrameHom f.bedHom.toFrameHom P.bloom :=
  rfl

@[simp]
theorem mapHealthyFlower_id (A : Garden.{u}) (P : A.HealthyFlower) :
    (GardenHom.id A).mapHealthyFlower P = P :=
  Garden.HealthyFlower.ext (mapFlower_id A P.toFlower)

@[simp]
theorem mapHealthyFlower_comp (g : GardenHom B A) (f : GardenHom C B) (P : A.HealthyFlower) :
    (g.comp f).mapHealthyFlower P = f.mapHealthyFlower (g.mapHealthyFlower P) :=
  Garden.HealthyFlower.ext (mapFlower_comp g f P.toFlower)

/-- The induced transition morphism `Ψ : A.harvestNodes → B.harvestNodes` on healthy harvest
transition structures attached to a garden morphism `f : GardenHom B A`. -/
def harvestNodeHom (f : GardenHom B A) : TransitionHom A.harvestNodes B.harvestNodes where
  toFun := f.mapHealthyFlower
  map_rel' _ _ h := f.mapFlower_rel h

@[simp, grind =]
theorem harvestNodeHom_apply (f : GardenHom B A) (P : A.harvestNodes) :
    f.harvestNodeHom P = f.mapHealthyFlower P :=
  rfl

@[simp]
theorem harvestNodeHom_id (A : Garden.{u}) :
    (GardenHom.id A).harvestNodeHom = TransitionHom.id A.harvestNodes := by
  ext P
  exact mapHealthyFlower_id A P

@[simp]
theorem harvestNodeHom_comp (g : GardenHom B A) (f : GardenHom C B) :
    (g.comp f).harvestNodeHom = f.harvestNodeHom.comp g.harvestNodeHom := by
  ext P
  exact mapHealthyFlower_comp g f P

/-- Root-valuation commutation `B.harvestVal (f.harvestNodeHom P) = f.spaceMap (A.harvestVal P)`
for a garden morphism `f : GardenHom B A`. -/
theorem harvestVal_harvestNodeHom (f : GardenHom B A) (P : A.harvestNodes) :
    B.harvestVal (f.harvestNodeHom P) = f.spaceMap (A.harvestVal P) :=
  rfl

end GardenHom

/-! ### Cover/filter closures and fixed-point theorems on healthy flowers -/

namespace Garden

universe u

/-- The elementwise cover closure operator `j_𝔄(x) = (α_* ∘ α)(x)` on `A.bed` induced by the
covering frame homomorphism of a garden `A`. -/
def coverClosure (A : Garden.{u}) (x : A.bed) : A.bed :=
  A.coverRightAdjoint (A.cover x)

/-- Definitional expansion of `Garden.coverClosure`. -/
theorem coverClosure_def (A : Garden.{u}) (x : A.bed) :
    A.coverClosure x = A.coverRightAdjoint (A.cover x) :=
  rfl

/-- `Garden.coverClosure` is monotone on `A.bed`. -/
theorem coverClosure_mono (A : Garden.{u}) : Monotone A.coverClosure :=
  (OrderHomClass.mono A.coverRightAdjoint).comp (OrderHomClass.mono A.cover)

/-- Inflationary unit law `x ≤ j_𝔄(x)` for `Garden.coverClosure`. -/
theorem le_coverClosure (A : Garden.{u}) (x : A.bed) : x ≤ A.coverClosure x :=
  A.cover.le_rightAdjoint_apply x

/-- Applying `A.cover` to `A.coverClosure x` recovers `A.cover x`. -/
@[simp]
theorem cover_coverClosure (A : Garden.{u}) (x : A.bed) :
    A.cover (A.coverClosure x) = A.cover x :=
  A.cover_coverRightAdjoint (A.cover x)

/-- Idempotence `j_𝔄(j_𝔄(x)) = j_𝔄(x)` of `Garden.coverClosure`. -/
@[simp]
theorem coverClosure_idem (A : Garden.{u}) (x : A.bed) :
    A.coverClosure (A.coverClosure x) = A.coverClosure x := by
  rw [coverClosure_def, cover_coverClosure, ← coverClosure_def]

/-- The filter closure operator `J_𝔄(F) = α^←(α[F])` on filters of `A.bed` induced by the
surjective covering frame homomorphism of a garden `A`. -/
def filterClosure (A : Garden.{u}) (F : Order.PFilter A.bed) : Order.PFilter A.bed :=
  Order.PFilter.comapFrameHom A.cover (Order.PFilter.mapSurjective A.cover A.cover_surjective F)

/-- Definitional expansion of `Garden.filterClosure`. -/
theorem filterClosure_def (A : Garden.{u}) (F : Order.PFilter A.bed) :
    A.filterClosure F =
      Order.PFilter.comapFrameHom A.cover
        (Order.PFilter.mapSurjective A.cover A.cover_surjective F) :=
  rfl

/-- An element `x` lies in `A.filterClosure F` iff `A.cover x = A.cover y` for some `y ∈ F`. -/
theorem mem_filterClosure_iff {A : Garden.{u}} {F : Order.PFilter A.bed} {x : A.bed} :
    x ∈ A.filterClosure F ↔ ∃ y ∈ F, A.cover y = A.cover x := by
  rw [filterClosure_def, Order.PFilter.mem_comapFrameHom_iff, Order.PFilter.mem_mapSurjective_iff]

/-- `Garden.filterClosure` is monotone with respect to filter inclusion. -/
theorem filterClosure_mono (A : Garden.{u}) : Monotone A.filterClosure :=
  (Order.PFilter.gc_mapSurjective_comapFrameHom A.cover A.cover_surjective).monotone_u.comp
    (Order.PFilter.gc_mapSurjective_comapFrameHom A.cover A.cover_surjective).monotone_l

/-- Inflationary unit law `F ⊆ J_𝔄(F)` for `Garden.filterClosure`. -/
theorem le_filterClosure (A : Garden.{u}) (F : Order.PFilter A.bed) :
    F ≤ A.filterClosure F :=
  Order.PFilter.le_comapFrameHom_mapSurjective A.cover A.cover_surjective F

/-- Direct image along `A.cover` identifies `A.filterClosure F` with `F`. -/
@[simp]
theorem mapSurjective_filterClosure (A : Garden.{u}) (F : Order.PFilter A.bed) :
    Order.PFilter.mapSurjective A.cover A.cover_surjective (A.filterClosure F) =
      Order.PFilter.mapSurjective A.cover A.cover_surjective F :=
  Order.PFilter.mapSurjective_comapFrameHom A.cover A.cover_surjective _

/-- Idempotence `J_𝔄(J_𝔄(F)) = J_𝔄(F)` of `Garden.filterClosure`. -/
@[simp]
theorem filterClosure_idem (A : Garden.{u}) (F : Order.PFilter A.bed) :
    A.filterClosure (A.filterClosure F) = A.filterClosure F := by
  rw [filterClosure_def, mapSurjective_filterClosure, ← filterClosure_def]

namespace HealthyFlower

/-- Every healthy flower `P = (p, a, F)` of a garden `A` has `j_𝔄`-fixed stalk:
`A.coverClosure P.stalk = P.stalk`. -/
theorem coverClosure_stalk_eq {A : Garden.{u}} (P : A.HealthyFlower) :
    A.coverClosure P.stalk = P.stalk := by
  refine le_antisymm ?_ (A.le_coverClosure P.stalk)
  by_contra hnot
  obtain ⟨Q, hPQ, hmem⟩ := P.exists_rel_mem_nbhdFilter hnot
  rw [Garden.mem_nbhdFilter_iff, A.cover_coverClosure] at hmem
  exact (Garden.mem_flowerRel_iff.mp hPQ).1 hmem

/-- Every healthy flower `P = (p, a, F)` of a garden `A` has `J_𝔄`-fixed bloom:
`A.filterClosure P.bloom = P.bloom`. -/
theorem filterClosure_bloom_eq {A : Garden.{u}} (P : A.HealthyFlower) :
    A.filterClosure P.bloom = P.bloom := by
  refine le_antisymm (fun x hx ↦ ?_) (A.le_filterClosure P.bloom)
  obtain ⟨y, hy, hyx⟩ := Garden.mem_filterClosure_iff.mp hx
  by_contra hxnot
  obtain ⟨Q, hPQ, hxQ⟩ := P.exists_rel_notMem_nbhdFilter hxnot
  have hyQ : y ∈ A.nbhdFilter Q.root := (Garden.mem_flowerRel_iff.mp hPQ).2 hy
  rw [Garden.mem_nbhdFilter_iff, hyx] at hyQ
  exact hxQ hyQ

end HealthyFlower

/-! ### Positive non-vacuity and empty-harvest errata counterexample gardens -/

section ReflOpensGarden

/-- The spatial garden `(𝒪(S), id, S)` over an arbitrary topological space `S` equipped with the
identity `□`- and `◇`-operators `Bed.withIdDia (Opens S) (Order.idBoxHom (Opens S))`. -/
def reflOpensGarden (S : TopCat.{u}) : Garden.{u} where
  bed := Bed.withIdDia (Opens S) (Order.idBoxHom (Opens S)) (fun _ ↦ le_rfl)
  space := S
  cover := FrameHom.id (Opens S)
  cover_surjective := Function.surjective_id

private def reflPointFlower (S : TopCat.{u}) (p : S) : (reflOpensGarden S).Flower where
  root := p
  stalk := sSup {U : Opens S | p ∉ U}
  bloom := (reflOpensGarden S).nbhdFilter p
  stalk_mem_diaSet := by
    change p ∉ sSup {U : Opens S | p ∉ U}
    rw [Opens.mem_sSup]
    rintro ⟨U, hpU, hpU'⟩
    exact hpU hpU'
  boxFilter_le_bloom _ hU := hU

private lemma reflPointFlower_self_rel (S : TopCat.{u}) (p : S) :
    (reflPointFlower S p, reflPointFlower S p) ∈ (reflOpensGarden S).flowerRel :=
  ⟨(reflPointFlower S p).stalk_mem_diaSet, le_rfl⟩

private lemma isHealthySet_range_reflPointFlower (S : TopCat.{u}) :
    (reflOpensGarden S).IsHealthySet (Set.range (reflPointFlower S)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ U hU
    exact ⟨reflPointFlower S p, ⟨p, rfl⟩, reflPointFlower_self_rel S p, hU⟩
  · rintro _ ⟨p, rfl⟩ U hU
    refine ⟨reflPointFlower S p, ⟨p, rfl⟩, reflPointFlower_self_rel S p, ?_⟩
    let U₀ : Opens S := U
    change p ∈ U₀
    by_contra hpU
    exact hU (le_sSup (s := {V : Opens S | p ∉ V}) (a := U₀) hpU)

/-- For every base space `S`, the root valuation `harvestVal` on `(reflOpensGarden S).harvestNodes`
is surjective (hence `(reflOpensGarden S).HealthyFlower` is nonempty whenever `S` is nonempty, and
nontrivial whenever `S` is nontrivial). -/
theorem harvestVal_reflOpensGarden_surjective (S : TopCat.{u}) :
    Function.Surjective (reflOpensGarden S).harvestVal := fun p ↦
  ⟨⟨reflPointFlower S p, Set.range (reflPointFlower S),
    isHealthySet_range_reflPointFlower S, ⟨p, rfl⟩⟩, rfl⟩

end ReflOpensGarden

section CofiniteNatErratum

private lemma cofiniteNat_inf_ne_bot {U V : Opens (CofiniteTopology ℕ)} (hU : U ≠ ⊥)
    (hV : V ≠ ⊥) : U ⊓ V ≠ ⊥ := by
  have hUne : (U : Set (CofiniteTopology ℕ)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ hU (Opens.ext h)
  have hVne : (V : Set (CofiniteTopology ℕ)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ hV (Opens.ext h)
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hUne hVne
  intro hbot
  have hxbot : x ∈ (⊥ : Opens (CofiniteTopology ℕ)) := hbot ▸ hx
  exact hxbot

/-- Spatial `T₁` erratum counterexample garden `(𝒪(CofiniteTopology ℕ), id, CofiniteTopology ℕ)`
with `[A] = id` and `⟨A⟩` sending `⊥ ↦ ⊥` and every nonempty open `U ≠ ⊥` to `⊤`. -/
noncomputable def cofiniteNatErratumGarden : Garden.{0} where
  bed :=
    { carrier := Opens (CofiniteTopology ℕ)
      box := Order.idBoxHom (Opens (CofiniteTopology ℕ))
      dia :=
        { toFun := fun U ↦ @ite _ (U = ⊥) (Classical.propDecidable _) ⊥ ⊤
          monotone' := fun U V hUV ↦ by
            classical
            by_cases hU : U = ⊥
            · simp [hU]
            · have hV : V ≠ ⊥ := fun hV0 ↦ hU (le_bot_iff.mp (hV0 ▸ hUV))
              simp [hU, hV] }
      companion := fun U V ↦ by
        classical
        change U ⊓ @ite _ (V = ⊥) (Classical.propDecidable _) ⊥ ⊤ ≤
          @ite _ (U ⊓ V = ⊥) (Classical.propDecidable _) ⊥ ⊤
        by_cases hU : U = ⊥
        · simp [hU]
        · by_cases hV : V = ⊥
          · simp [hV]
          · have hUV : U ⊓ V ≠ ⊥ := cofiniteNat_inf_ne_bot hU hV
            simp [hV, hUV] }
  space := TopCat.of (CofiniteTopology ℕ)
  cover := FrameHom.id (Opens (CofiniteTopology ℕ))
  cover_surjective := Function.surjective_id

/-- In `Garden.cofiniteNatErratumGarden`, the `◇`-operator preserves `⊥`: `⟨A⟩(⊥) = ⊥`. -/
@[simp]
theorem cofiniteNatErratumGarden_dia_bot : cofiniteNatErratumGarden.bed.dia ⊥ = ⊥ :=
  @ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) ⊥ ⊤ (eq_true rfl)

/-- Every point of `CofiniteTopology ℕ` carries an (unhealthy) flower in
`Garden.cofiniteNatErratumGarden`, so `cofiniteNatErratumGarden.Flower` is nonempty. -/
theorem nonempty_flower_cofiniteNatErratumGarden : Nonempty cofiniteNatErratumGarden.Flower := by
  let p₀ : cofiniteNatErratumGarden.space := CofiniteTopology.of 0
  refine ⟨{ root := p₀
            stalk := ⊥
            bloom := cofiniteNatErratumGarden.boxFilter p₀
            stalk_mem_diaSet := ?_
            boxFilter_le_bloom := le_rfl }⟩
  intro h
  rw [cofiniteNatErratumGarden_dia_bot] at h
  exact h

/-- `Garden.cofiniteNatErratumGarden` has no healthy flowers (`IsEmpty HealthyFlower`), despite its
base space `CofiniteTopology ℕ` being nonempty and `T₁` with `A = 𝒪(S)`, `α = id`, and
`⟨A⟩(⊥) = ⊥`. -/
instance instIsEmptyHealthyFlowerCofiniteNatErratumGarden :
    IsEmpty cofiniteNatErratumGarden.HealthyFlower := by
  refine ⟨fun P ↦ ?_⟩
  have hstalk : P.stalk = ⊥ := by
    by_contra hne
    let s : Opens (CofiniteTopology ℕ) := P.stalk
    have hs : s ≠ ⊥ := hne
    have hdia : cofiniteNatErratumGarden.cover (cofiniteNatErratumGarden.bed.dia P.stalk) = ⊤ :=
      @ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) ⊥ ⊤ (eq_false hs)
    have hnot := P.notMem_cover_dia_stalk
    rw [hdia] at hnot
    exact hnot (Opens.mem_top P.root)
  let V : Opens (CofiniteTopology ℕ) := ⟨{P.root}ᶜ, isOpen_compl_singleton⟩
  have hex : ∃ r : CofiniteTopology ℕ, r ≠ P.root := by
    by_cases h0 : (P.root : CofiniteTopology ℕ) = CofiniteTopology.of 0
    · refine ⟨CofiniteTopology.of 1, fun h1 ↦ ?_⟩
      have h01 : (0 : ℕ) = 1 := CofiniteTopology.of.injective (h0.symm.trans h1.symm)
      omega
    · exact ⟨CofiniteTopology.of 0, Ne.symm h0⟩
  obtain ⟨r, hr⟩ := hex
  have hV_not_le : ¬ (V : cofiniteNatErratumGarden.bed) ≤ P.stalk := by
    rw [hstalk]
    intro hle
    exact hle hr
  obtain ⟨Q, hPQ, hQV⟩ := P.exists_rel_mem_nbhdFilter hV_not_le
  have hQP : (Q.root : CofiniteTopology ℕ) ≠ P.root := hQV
  let W : Opens (CofiniteTopology ℕ) := ⟨{Q.root}ᶜ, isOpen_compl_singleton⟩
  have hPW : (W : cofiniteNatErratumGarden.bed) ∈ P.bloom :=
    P.mem_bloom_of_mem_cover_box hQP.symm
  have hQW : (W : cofiniteNatErratumGarden.bed) ∈
      cofiniteNatErratumGarden.nbhdFilter Q.root :=
    (mem_flowerRel_iff.mp hPQ).2 hPW
  exact hQW rfl

/-- The root valuation `harvestVal` on `Garden.cofiniteNatErratumGarden` is not surjective onto
`CofiniteTopology ℕ`. -/
theorem not_surjective_harvestVal_cofiniteNatErratumGarden :
    ¬ Function.Surjective cofiniteNatErratumGarden.harvestVal := by
  intro hsurj
  obtain ⟨P, _⟩ := hsurj (CofiniteTopology.of 0 : cofiniteNatErratumGarden.space)
  exact instIsEmptyHealthyFlowerCofiniteNatErratumGarden.false P

end CofiniteNatErratum

section Fin3Erratum

/-- Finite 3-element erratum counterexample garden `(Fin 3, α, PUnit)` with `[A] = id`, `⟨A⟩`
sending `0 ↦ 0` and `1, 2 ↦ 2`, and surjective cover `α` sending `0, 1 ↦ ⊥` and `2 ↦ ⊤`. -/
noncomputable def fin3ErratumGarden : Garden.{0} where
  bed :=
    { carrier := Fin 3
      box := Order.idBoxHom (Fin 3)
      dia :=
        { toFun := fun x ↦ if x = 0 then 0 else 2
          monotone' := fun x y hxy ↦ by
            by_cases hx : x = 0
            · subst hx; exact Fin.zero_le _
            · have hy : y ≠ 0 := fun hy0 ↦ hx (le_antisymm (hy0 ▸ hxy) (Fin.zero_le x))
              simp [hx, hy] }
      companion := fun x y ↦ by
        change x ⊓ (if y = 0 then (0 : Fin 3) else 2) ≤ if x ⊓ y = 0 then 0 else 2
        fin_cases x <;> fin_cases y <;> decide }
  space := TopCat.of PUnit
  cover :=
    { toFun := fun x ↦ if x = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥
      map_inf' := fun (x y : Fin 3) ↦ by
        change (if x ⊓ y = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥) =
          (if x = 2 then ⊤ else ⊥) ⊓ (if y = 2 then ⊤ else ⊥)
        fin_cases x <;> fin_cases y <;> simp
      map_top' := by
        change (if (2 : Fin 3) = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥) = ⊤
        simp
      map_sSup' := fun (S : Set (Fin 3)) ↦ by
        change (if sSup S = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥) =
          sSup ((fun x : Fin 3 ↦ if x = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥) '' S)
        by_cases h2 : (2 : Fin 3) ∈ S
        · have hsup : sSup S = (2 : Fin 3) := le_antisymm le_top (le_sSup h2)
          have htop : sSup ((fun x : Fin 3 ↦
              if x = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥) '' S) = ⊤ :=
            top_unique (le_sSup ⟨2, h2, by simp⟩)
          rw [hsup, htop]
          simp
        · have hle1 : sSup S ≤ (1 : Fin 3) := sSup_le fun s hs ↦ by
            have hs2 : s ≠ 2 := fun h ↦ h2 (h ▸ hs)
            fin_cases s
            · decide
            · decide
            · exact False.elim (hs2 rfl)
          have hne2 : sSup S ≠ (2 : Fin 3) := fun h ↦ by
            rw [h] at hle1
            exact absurd hle1 (by decide)
          have himg : sSup ((fun x : Fin 3 ↦
              if x = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥) '' S) = ⊥ :=
            le_bot_iff.mp <| sSup_le <| by
              rintro _ ⟨s, hs, rfl⟩
              have hs2 : s ≠ 2 := fun h ↦ h2 (h ▸ hs)
              simp [hs2]
          rw [himg]
          simp [hne2] }
  cover_surjective := fun U ↦ by
    by_cases hU : PUnit.unit ∈ U
    · refine ⟨2, Opens.ext (Set.ext fun u ↦ ?_)⟩
      cases u
      exact ⟨fun _ ↦ hU, fun _ ↦ trivial⟩
    · refine ⟨0, Opens.ext (Set.ext fun u ↦ ?_)⟩
      cases u
      exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim (hU h)⟩

/-- In `Garden.fin3ErratumGarden`, the `◇`-operator preserves `⊥`: `⟨A⟩(⊥) = ⊥`. -/
@[simp]
theorem fin3ErratumGarden_dia_bot : fin3ErratumGarden.bed.dia ⊥ = ⊥ :=
  rfl

/-- `Garden.fin3ErratumGarden` possesses an (unhealthy) flower `((), 0, {2})` over `PUnit.unit`. -/
theorem nonempty_flower_fin3ErratumGarden : Nonempty fin3ErratumGarden.Flower := by
  let p₀ : fin3ErratumGarden.space := PUnit.unit
  refine ⟨{ root := p₀
            stalk := ⊥
            bloom := fin3ErratumGarden.boxFilter p₀
            stalk_mem_diaSet := ?_
            boxFilter_le_bloom := le_rfl }⟩
  intro h
  rw [fin3ErratumGarden_dia_bot] at h
  exact h

/-- `Garden.fin3ErratumGarden` has no healthy flowers (`IsEmpty HealthyFlower`), despite its base
space `PUnit` being nonempty and `⟨A⟩(⊥) = ⊥`. -/
instance instIsEmptyHealthyFlowerFin3ErratumGarden :
    IsEmpty fin3ErratumGarden.HealthyFlower := by
  refine ⟨fun P ↦ ?_⟩
  let s : Fin 3 := P.stalk
  have hs0 : s = 0 := by
    by_contra hne
    let d : Fin 3 := fin3ErratumGarden.bed.dia P.stalk
    have hd : d = 2 := by
      change (if s = 0 then (0 : Fin 3) else 2) = 2
      simp [hne]
    have hcov : fin3ErratumGarden.cover (fin3ErratumGarden.bed.dia P.stalk) = ⊤ := by
      change (if d = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥) = ⊤
      simp [hd]
    have hnot := P.notMem_cover_dia_stalk
    rw [hcov] at hnot
    exact hnot (Opens.mem_top P.root)
  let x₁ : fin3ErratumGarden.bed := (1 : Fin 3)
  have hnot_le : ¬ x₁ ≤ P.stalk := by
    change ¬ (1 : Fin 3) ≤ s
    rw [hs0]
    decide
  obtain ⟨Q, _, hQ1⟩ := P.exists_rel_mem_nbhdFilter hnot_le
  have hQ1' : Q.root ∈ fin3ErratumGarden.cover x₁ := hQ1
  have hcov1 : fin3ErratumGarden.cover x₁ = ⊥ := by
    change (if (1 : Fin 3) = 2 then (⊤ : Opens (TopCat.of PUnit)) else ⊥) = ⊥
    simp
  rw [hcov1] at hQ1'
  exact hQ1'

/-- The root valuation `harvestVal` on `Garden.fin3ErratumGarden` is not surjective onto `PUnit`. -/
theorem not_surjective_harvestVal_fin3ErratumGarden :
    ¬ Function.Surjective fin3ErratumGarden.harvestVal := by
  intro hsurj
  obtain ⟨P, _⟩ := hsurj (PUnit.unit : fin3ErratumGarden.space)
  exact instIsEmptyHealthyFlowerFin3ErratumGarden.false P

end Fin3Erratum

end Garden

end Papers.arxiv_2604_14031
