module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Simon Pacaud Lemay, "Characterizing
   (Co)Free Dagger Categories", arXiv:2609.14285, https://arxiv.org/abs/2609.14285. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14285.Defs

import Mathlib.CategoryTheory.SingleObj

/-!
# Zigzag Structures, Free Comonad Coalgebras, and Canonical Witness

This module introduces the zigzag-decomposition structures, zigzag dagger category bundles, and
comonad coalgebra definitions characterizing free dagger categories, together with a canonical
instance and non-degenerate witness on `SingleObj (Multiplicative ℤ)`, following Pacaud Lemay
(*Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`).

## Main declarations

- `Papers.arxiv_2609_14285.AltZigzag`, `Papers.arxiv_2609_14285.ZigzagStructure`,
  `Papers.arxiv_2609_14285.ZigCat`, `Papers.arxiv_2609_14285.inclZig`: alternating zigzag
  decompositions, zigzag dagger category structure, and wide subcategory of zig morphisms.
- `Papers.arxiv_2609_14285.PreservesZig`, `Papers.arxiv_2609_14285.ZZDaggerCat`:
  zig-preserving functors and the large category `ZZDAG` of zigzag dagger categories.
- `Papers.arxiv_2609_14285.ZCoalgDaggerCat`, `Papers.arxiv_2609_14285.IsZCoalgStr`,
  `Papers.arxiv_2609_14285.IsZCoalg`: coEilenberg-Moore category `Z-COALG` for
  `DaggerCat.freeComonad` and unpacked coalgebra structure predicates.
- `Papers.arxiv_2609_14285.zigzagDaggerZig`, `Papers.arxiv_2609_14285.preZigzagToAltZigzag`,
  `Papers.arxiv_2609_14285.instZigzagStructureZigzagDagger`,
  `Papers.arxiv_2609_14285.zigzagIntZZDaggerCat`,
  `Papers.arxiv_2609_14285.zigzagInt_exists_isTrueZig`: canonical zigzag structure on
  `ZigzagDagger B` and non-degenerate bundled witness over `SingleObj (Multiplicative ℤ)`.

## Source correspondence

Formalizes the zigzag and coalgebra definitions of Section 4 of Pacaud Lemay, *Characterizing
(Co)Free Dagger Categories*, `arXiv:2609.14285`:
- Section 4.2 (`\label{sec:zigzag-decomp}`, `main.tex:1111`):
  `AltZigzag`, `ZigzagStructure`, `ZigCat`, `inclZig`, `zigzagDaggerZig`,
  `instZigzagStructureZigzagDagger`.
- Section 4.3: `PreservesZig`, `ZZDaggerCat`, `ZCoalgDaggerCat`, `IsZCoalgStr`,
  `IsZCoalg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Alternating Zigzag Paths and `ZigzagStructure` -/

/-- Non-empty ordered alternating zig-zag list of morphisms in `D`: each step consists of a forward
morphism `zigMap : X ⟶ M` followed by a morphism `zagMap : M ⟶ Z`. -/
inductive AltZigzag (D : Type u) [Category.{v} D] : D → D → Type (max u v) where
  /-- Single zig-zag pair `X ─zigMap→ M ─zagMap→ Y`. -/
  | single {X M Y : D} (zigMap : X ⟶ M) (zagMap : M ⟶ Y) : AltZigzag D X Y
  /-- Prepend a zig-zag pair `X ─zigMap→ M ─zagMap→ Z` to `rest : AltZigzag D Z Y`. -/
  | cons {X M Z Y : D} (zigMap : X ⟶ M) (zagMap : M ⟶ Z) (rest : AltZigzag D Z Y) :
      AltZigzag D X Y

namespace AltZigzag

section Basic
variable {D : Type u} [Category.{v} D]

/-- Number of zig-zag pairs in `AltZigzag` (half of the even morphism-list length). -/
def length : ∀ {X Y : D}, AltZigzag D X Y → ℕ
  | _, _, single _ _ => 1
  | _, _, cons _ _ rest => rest.length + 1

/-- Length of a single zig-zag pair. -/
@[simp, grind =] theorem length_single {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y) :
    (single z w).length = 1 := by rfl

/-- Length of a prepended zig-zag pair. -/
@[simp, grind =] theorem length_cons {X M Z Y : D} (z : X ⟶ M) (w : M ⟶ Z)
    (rest : AltZigzag D Z Y) : (cons z w rest).length = rest.length + 1 := by rfl

/-- Every `AltZigzag` has positive length. -/
theorem length_pos {X Y : D} (p : AltZigzag D X Y) : 0 < p.length := by cases p <;> simp

/-- Composite morphism in `D` obtained by composing all zig-zag steps of `p`. -/
def compVal : ∀ {X Y : D}, AltZigzag D X Y → (X ⟶ Y)
  | _, _, single z w => z ≫ w
  | _, _, cons z w rest => (z ≫ w) ≫ rest.compVal

/-- Composite value of `AltZigzag.single`. -/
@[simp, grind =] theorem compVal_single {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y) :
    (single z w).compVal = z ≫ w := by rfl

/-- Composite value of `AltZigzag.cons`. -/
@[simp, grind =] theorem compVal_cons {X M Z Y : D} (z : X ⟶ M) (w : M ⟶ Z)
    (rest : AltZigzag D Z Y) : (cons z w rest).compVal = (z ≫ w) ≫ rest.compVal := by rfl

/-- Push an `AltZigzag` forward along any functor `F : D ⥤ E`. -/
def map {E : Type u₂} [Category.{v₂} E] (F : D ⥤ E) :
    ∀ {X Y : D}, AltZigzag D X Y → AltZigzag E (F.obj X) (F.obj Y)
  | _, _, single z w => single (F.map z) (F.map w)
  | _, _, cons z w rest => cons (F.map z) (F.map w) (rest.map F)

/-- Functor action on `AltZigzag.single`. -/
@[simp, grind =] theorem map_single {E : Type u₂} [Category.{v₂} E] (F : D ⥤ E)
    {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y) :
    (single z w).map F = single (F.map z) (F.map w) := by rfl

/-- Functor action on `AltZigzag.cons`. -/
@[simp, grind =] theorem map_cons {E : Type u₂} [Category.{v₂} E] (F : D ⥤ E)
    {X M Z Y : D} (z : X ⟶ M) (w : M ⟶ Z) (rest : AltZigzag D Z Y) :
    (cons z w rest).map F = cons (F.map z) (F.map w) (rest.map F) := by rfl

/-- Evaluating `compVal` after `AltZigzag.map F` equals applying `F.map` to `compVal`. -/
@[simp, grind =] theorem compVal_map {E : Type u₂} [Category.{v₂} E] (F : D ⥤ E)
    {X Y : D} (p : AltZigzag D X Y) : (p.map F).compVal = F.map p.compVal := by
  induction p with
  | single z w => simp
  | cons z w rest ih => simp [ih]

/-- Equality of `AltZigzag.single` constructors unpacks into apex and morphism equalities. -/
theorem single_eq_single_iff {X M₁ M₂ Y : D}
    {z₁ : X ⟶ M₁} {w₁ : M₁ ⟶ Y} {z₂ : X ⟶ M₂} {w₂ : M₂ ⟶ Y} :
    single z₁ w₁ = single z₂ w₂ ↔ M₁ = M₂ ∧ HEq z₁ z₂ ∧ HEq w₁ w₂ := by
  refine ⟨fun h ↦ by cases h; exact ⟨rfl, .rfl, .rfl⟩, ?_⟩
  rintro ⟨rfl, hz, hw⟩; cases eq_of_heq hz; cases eq_of_heq hw; rfl

end Basic

section Predicates
variable {D : Type u} [DaggerCategory.{v} D]

/-- Whether the leading morphism of an `AltZigzag` is a true zig (`zig z ∧ ¬ zig (z†)`). -/
def HeadTrueZig (zig : MorphismProperty D) : ∀ {X Y : D}, AltZigzag D X Y → Prop
  | _, _, single z _ => zig z ∧ ¬ zig (z†)
  | _, _, cons z _ _ => zig z ∧ ¬ zig (z†)

/-- `HeadTrueZig` on `AltZigzag.single`. -/
@[simp, grind =] theorem headTrueZig_single (zig : MorphismProperty D)
    {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y) :
    (single z w).HeadTrueZig zig ↔ zig z ∧ ¬ zig (z†) := by exact Iff.rfl

/-- `HeadTrueZig` on `AltZigzag.cons`. -/
@[simp, grind =] theorem headTrueZig_cons (zig : MorphismProperty D) {X M Z Y : D}
    (z : X ⟶ M) (w : M ⟶ Z) (rest : AltZigzag D Z Y) :
    (cons z w rest).HeadTrueZig zig ↔ zig z ∧ ¬ zig (z†) := by exact Iff.rfl

/-- Zigzag-decomposition condition on `AltZigzag`: first map is a zig, last map is a zag, inner
zig maps are true zigs, and inner zag maps are true zags. -/
def IsZigzagDecomp (zig : MorphismProperty D) : ∀ {X Y : D}, AltZigzag D X Y → Prop
  | _, _, single z w => zig z ∧ zig (w†)
  | _, _, cons z w rest =>
      zig z ∧ (zig (w†) ∧ ¬ zig w) ∧ rest.HeadTrueZig zig ∧ rest.IsZigzagDecomp zig

/-- `IsZigzagDecomp` on `AltZigzag.single`. -/
@[simp, grind =] theorem isZigzagDecomp_single (zig : MorphismProperty D)
    {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y) :
    (single z w).IsZigzagDecomp zig ↔ zig z ∧ zig (w†) := by exact Iff.rfl

/-- `IsZigzagDecomp` on `AltZigzag.cons`. -/
@[simp, grind =] theorem isZigzagDecomp_cons (zig : MorphismProperty D) {X M Z Y : D}
    (z : X ⟶ M) (w : M ⟶ Z) (rest : AltZigzag D Z Y) :
    (cons z w rest).IsZigzagDecomp zig ↔
      zig z ∧ (zig (w†) ∧ ¬ zig w) ∧ rest.HeadTrueZig zig ∧ rest.IsZigzagDecomp zig := by
  exact Iff.rfl

end Predicates

end AltZigzag

/-- A zigzag dagger category `(D, †, Zig)` equips `(D, †)` with a morphism class `zig` closed under
identities and composition such that every morphism `f : X ⟶ Y` admits a unique alternating
zigzag decomposition `p : AltZigzag D X Y` satisfying `p.IsZigzagDecomp zig` and
`p.compVal = f`. -/
class ZigzagStructure (D : Type u) [DaggerCategory.{v} D] : Type (max u v) where
  /-- Chosen class `Zig` of zig morphisms in `D`. -/
  zig : MorphismProperty D
  /-- Identity morphisms are zigs. -/
  zig_id : ∀ (X : D), zig (𝟙 X)
  /-- Compositions of zigs are zigs. -/
  zig_comp : ∀ {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}, zig f → zig g → zig (f ≫ g)
  /-- Existence and uniqueness of the alternating zigzag decomposition for every morphism. -/
  existsUnique_decomp : ∀ {X Y : D} (f : X ⟶ Y),
    ∃! p : AltZigzag D X Y, p.IsZigzagDecomp zig ∧ p.compVal = f

namespace ZigzagStructure

/-- Extensionality for `ZigzagStructure`: determined uniquely by the class of zig morphisms. -/
@[ext] theorem ext {D : Type u} [DaggerCategory.{v} D] {z₁ z₂ : ZigzagStructure D}
    (h : ∀ {X Y : D} (f : X ⟶ Y), z₁.zig f ↔ z₂.zig f) : z₁ = z₂ := by
  cases z₁; cases z₂; congr 1; funext X Y f; exact propext (h f)

section API
variable {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]

/-- `ZigzagStructure.zig` contains identities and is closed under composition. -/
instance isMultiplicative_zig : (zig (D := D)).IsMultiplicative :=
  { id_mem := zig_id, comp_mem := fun _ _ hf hg ↦ zig_comp hf hg }

/-- A morphism `f` is a *zag* if `f†` is a zig. -/
def IsZag {X Y : D} (f : X ⟶ Y) : Prop := zig (f†)

/-- Definitional formula for `ZigzagStructure.IsZag`. -/
theorem isZag_def {X Y : D} (f : X ⟶ Y) : IsZag f = zig (f†) := by rfl

/-- Characterization of `ZigzagStructure.IsZag`. -/
@[simp, grind =] theorem isZag_iff {X Y : D} {f : X ⟶ Y} :
    IsZag f ↔ zig (f†) := by exact Iff.rfl

/-- A morphism `f` is a *true zig* if `f` is a zig and not a zag. -/
def IsTrueZig {X Y : D} (f : X ⟶ Y) : Prop := zig f ∧ ¬ zig (f†)

/-- Definitional formula for `ZigzagStructure.IsTrueZig`. -/
theorem isTrueZig_def {X Y : D} (f : X ⟶ Y) :
    IsTrueZig f = (zig f ∧ ¬ zig (f†)) := by rfl

/-- Characterization of `ZigzagStructure.IsTrueZig`. -/
@[simp, grind =] theorem isTrueZig_iff {X Y : D} {f : X ⟶ Y} :
    IsTrueZig f ↔ zig f ∧ ¬ zig (f†) := by exact Iff.rfl

/-- A morphism `f` is a *true zag* if `f` is a zag and not a zig. -/
def IsTrueZag {X Y : D} (f : X ⟶ Y) : Prop := zig (f†) ∧ ¬ zig f

/-- Definitional formula for `ZigzagStructure.IsTrueZag`. -/
theorem isTrueZag_def {X Y : D} (f : X ⟶ Y) :
    IsTrueZag f = (zig (f†) ∧ ¬ zig f) := by rfl

/-- Characterization of `ZigzagStructure.IsTrueZag`. -/
@[simp, grind =] theorem isTrueZag_iff {X Y : D} {f : X ⟶ Y} :
    IsTrueZag f ↔ zig (f†) ∧ ¬ zig f := by exact Iff.rfl

/-- Identity morphisms are zigs (`simp` lemma). -/
@[simp] theorem zig_id_eq (X : D) : zig (𝟙 X) := zig_id X

/-- Canonical alternating zigzag decomposition `Z[f]` of `f : X ⟶ Y`. -/
noncomputable def decomp {X Y : D} (f : X ⟶ Y) : AltZigzag D X Y :=
  Classical.choose (existsUnique_decomp f).exists

/-- `decomp f` satisfies `AltZigzag.IsZigzagDecomp zig`. -/
theorem isZigzagDecomp_decomp {X Y : D} (f : X ⟶ Y) : (decomp f).IsZigzagDecomp zig :=
  (Classical.choose_spec (existsUnique_decomp f).exists).1

/-- Composing `decomp f` recovers `f`. -/
@[simp, grind =] theorem compVal_decomp {X Y : D} (f : X ⟶ Y) : (decomp f).compVal = f :=
  (Classical.choose_spec (existsUnique_decomp f).exists).2

/-- Uniqueness of `decomp f`. -/
theorem decomp_unique {X Y : D} {f : X ⟶ Y} {p : AltZigzag D X Y}
    (hp : p.IsZigzagDecomp zig) (hc : p.compVal = f) : p = decomp f :=
  (existsUnique_decomp f).unique ⟨hp, hc⟩ ⟨isZigzagDecomp_decomp f, compVal_decomp f⟩

/-- Characterization of `decomp f = p` for any valid zigzag decomposition `p`. -/
theorem decomp_eq_iff {X Y : D} {f : X ⟶ Y} {p : AltZigzag D X Y}
    (hp : p.IsZigzagDecomp zig) : decomp f = p ↔ p.compVal = f :=
  ⟨fun h ↦ h ▸ compVal_decomp f, fun hc ↦ (decomp_unique hp hc).symm⟩

end API

end ZigzagStructure

/-- Wide subcategory `D_{Zig}` of zig morphisms in a zigzag dagger category `D`. -/
abbrev ZigCat (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D] : Type u :=
  WideSubcategory (ZigzagStructure.zig (D := D))

/-- Canonical faithful inclusion functor `N_{Zig} : ZigCat D ⥤ D`. -/
abbrev inclZig (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D] : ZigCat D ⥤ D :=
  wideSubcategoryInclusion (ZigzagStructure.zig (D := D))

/-- Object action of `inclZig D`. -/
theorem inclZig_obj {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D] (X : ZigCat D) :
    (inclZig D).obj X = X.obj := by rfl

/-- Morphism action of `inclZig D`. -/
theorem inclZig_map {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {X Y : ZigCat D} (f : X ⟶ Y) : (inclZig D).map f = f.hom := by rfl

/-! ### 2. Zig-Preserving Functors, `ZZDaggerCat`, and `ZCoalgDaggerCat` -/

/-- Predicate class asserting that `F : C ⥤ D` maps zig morphisms to zig morphisms. -/
class PreservesZig {C : Type u₁} [DaggerCategory.{v₁} C] [ZigzagStructure C]
    {D : Type u₂} [DaggerCategory.{v₂} D] [ZigzagStructure D] (F : C ⥤ D) : Prop where
  /-- Image of a zig morphism under `F` is a zig morphism. -/
  map_zig : ∀ {X Y : C} {f : X ⟶ Y}, ZigzagStructure.zig f → ZigzagStructure.zig (F.map f)

/-- Characterization of `PreservesZig`. -/
theorem preservesZig_iff {C : Type u₁} [DaggerCategory.{v₁} C] [ZigzagStructure C]
    {D : Type u₂} [DaggerCategory.{v₂} D] [ZigzagStructure D] (F : C ⥤ D) :
    PreservesZig F ↔
      ∀ {X Y : C} {f : X ⟶ Y}, ZigzagStructure.zig f → ZigzagStructure.zig (F.map f) := by
  exact ⟨fun h ↦ h.map_zig, fun h ↦ ⟨h⟩⟩

/-- Apply `PreservesZig.map_zig` to a zig morphism. -/
theorem map_zig_of_zig {C : Type u₁} [DaggerCategory.{v₁} C] [ZigzagStructure C]
    {D : Type u₂} [DaggerCategory.{v₂} D] [ZigzagStructure D]
    (F : C ⥤ D) [PreservesZig F] {X Y : C} {f : X ⟶ Y} (hf : ZigzagStructure.zig f) :
    ZigzagStructure.zig (F.map f) := PreservesZig.map_zig hf

/-- Identity functors preserve zig morphisms. -/
instance instPreservesZigId (C : Type u) [DaggerCategory.{v} C] [ZigzagStructure C] :
    PreservesZig (𝟭 C) where map_zig hf := hf

/-- Composites of zig-preserving functors preserve zig morphisms. -/
instance instPreservesZigComp
    {C : Type u₁} [DaggerCategory.{v₁} C] [ZigzagStructure C]
    {D : Type u₂} [DaggerCategory.{v₂} D] [ZigzagStructure D]
    {E : Type u₃} [DaggerCategory.{v₃} E] [ZigzagStructure E]
    (F : C ⥤ D) (G : D ⥤ E) [PreservesZig F] [PreservesZig G] :
    PreservesZig (F ⋙ G) where map_zig hf := map_zig_of_zig G (map_zig_of_zig F hf)

/-- Bundled large category `ZZDAG` of zigzag dagger categories and zigzag dagger functors. -/
structure ZZDaggerCat : Type (max (u + 1) (v + 1)) where
  /-- Underlying type of objects. -/
  α : Type u
  /-- Underlying dagger category structure. -/
  [str : DaggerCategory.{v} α]
  /-- Underlying zigzag structure. -/
  [zzStr : ZigzagStructure α]

namespace ZZDaggerCat

instance : CoeSort ZZDaggerCat.{v, u} (Type u) := ⟨ZZDaggerCat.α⟩

/-- Dagger category instance on a bundled `ZZDaggerCat`. -/
instance strInst (D : ZZDaggerCat.{v, u}) : DaggerCategory.{v} D := D.str

/-- ZigzagStructure instance on a bundled `ZZDaggerCat`. -/
instance zzInst (D : ZZDaggerCat.{v, u}) : ZigzagStructure D := D.zzStr

/-- Bundle a type equipped with `DaggerCategory` and `ZigzagStructure` as an object of
`ZZDaggerCat`. -/
@[expose, implicit_reducible]
def of (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D] : ZZDaggerCat.{v, u} := ⟨D⟩

/-- Coercion of `ZZDaggerCat.of D` to `Type u` recovers `D`. -/
theorem coe_of (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D] :
    (of D : Type u) = D := by rfl

/-- Carrier field of `ZZDaggerCat.of D`. -/
@[simp, grind =] theorem alpha_of (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D] :
    (of D).α = D := by rfl

/-- Morphisms in `ZZDaggerCat`: dagger functors mapping zig morphisms to zig morphisms. -/
@[ext] structure Hom (C D : ZZDaggerCat.{v, u}) where
  /-- Construct a morphism in `ZZDaggerCat` from a zig-preserving dagger functor. -/
  ofFunctor ::
  /-- Underlying functor. -/
  toFunctor : C ⥤ D
  /-- Witness that `toFunctor` is a dagger functor. -/
  isDagger : toFunctor.IsDagger
  /-- Witness that `toFunctor` preserves zig morphisms. -/
  preservesZig : PreservesZig toFunctor

instance : Quiver ZZDaggerCat.{v, u} where Hom C D := Hom C D

/-- Promote a zigzag dagger functor `F : C ⥤ D` to `of C ⟶ of D` in `ZZDaggerCat`. -/
@[expose]
def homOfFunctor {C D : Type u} [DaggerCategory.{v} C] [ZigzagStructure C]
    [DaggerCategory.{v} D] [ZigzagStructure D]
    (F : C ⥤ D) [hDag : F.IsDagger] [hZig : PreservesZig F] : of C ⟶ of D := ⟨F, hDag, hZig⟩

/-- Extensionality for morphisms in `ZZDaggerCat`. -/
@[ext] theorem ext {C D : ZZDaggerCat.{v, u}} {F G : C ⟶ D} (h : F.toFunctor = G.toFunctor) :
    F = G := by cases F; cases G; congr 1

/-- The underlying functor of a morphism in `ZZDaggerCat` is a dagger functor. -/
instance instIsDaggerToFunctor {C D : ZZDaggerCat.{v, u}} (F : C ⟶ D) : F.toFunctor.IsDagger :=
  F.isDagger

/-- The underlying functor of a morphism in `ZZDaggerCat` preserves zig morphisms. -/
instance instPreservesZigToFunctor {C D : ZZDaggerCat.{v, u}} (F : C ⟶ D) :
    PreservesZig F.toFunctor := F.preservesZig

/-- Large category structure on `ZZDaggerCat.{v, u}`. -/
instance category : LargeCategory.{max v u} ZZDaggerCat.{v, u} where
  id C := ⟨𝟭 C, inferInstance, inferInstance⟩
  comp F G := ⟨F.toFunctor ⋙ G.toFunctor, Functor.IsDagger.comp F.toFunctor G.toFunctor,
    inferInstance⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Underlying functor of the identity morphism in `ZZDaggerCat`. -/
@[simp] theorem id_toFunctor {C : ZZDaggerCat.{v, u}} : (𝟙 C : C ⟶ C).toFunctor = 𝟭 C := by rfl

/-- Underlying functor of a composite morphism in `ZZDaggerCat`. -/
@[simp] theorem comp_toFunctor {C D E : ZZDaggerCat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor := by rfl

/-- Underlying functor of `ZZDaggerCat.homOfFunctor F`. -/
@[simp] theorem homOfFunctor_toFunctor {C D : Type u}
    [DaggerCategory.{v} C] [ZigzagStructure C]
    [DaggerCategory.{v} D] [ZigzagStructure D]
    (F : C ⥤ D) [F.IsDagger] [PreservesZig F] : (homOfFunctor F).toFunctor = F := by rfl

/-- Identity functor promotes to identity morphism in `ZZDaggerCat`. -/
@[simp] theorem homOfFunctor_id (C : Type u) [DaggerCategory.{v} C] [ZigzagStructure C] :
    homOfFunctor (𝟭 C) = 𝟙 (of C) := by rfl

/-- Promotion to `ZZDaggerCat` commutes with functor composition. -/
@[simp] theorem homOfFunctor_comp {C D E : Type u}
    [DaggerCategory.{v} C] [ZigzagStructure C]
    [DaggerCategory.{v} D] [ZigzagStructure D]
    [DaggerCategory.{v} E] [ZigzagStructure E]
    (F : C ⥤ D) (G : D ⥤ E) [F.IsDagger] [PreservesZig F] [G.IsDagger] [PreservesZig G] :
    homOfFunctor (F ⋙ G) = homOfFunctor F ≫ homOfFunctor G := by rfl

/-- Equivalence between zigzag dagger functors `C ⥤ D` and `of C ⟶ of D` in `ZZDaggerCat`. -/
def equivZZDaggerCatHom (C D : Type u) [DaggerCategory.{v} C] [ZigzagStructure C]
    [DaggerCategory.{v} D] [ZigzagStructure D] :
    { F : C ⥤ D // F.IsDagger ∧ PreservesZig F } ≃ (of C ⟶ of D) :=
  ⟨fun F ↦ let _ := F.2.1; let _ := F.2.2; homOfFunctor F.1,
    fun G ↦ ⟨G.toFunctor, G.isDagger, G.preservesZig⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `ZZDaggerCat.equivZZDaggerCatHom`. -/
@[simp] theorem equivZZDaggerCatHom_apply {C D : Type u}
    [DaggerCategory.{v} C] [ZigzagStructure C]
    [DaggerCategory.{v} D] [ZigzagStructure D]
    (F : { F : C ⥤ D // F.IsDagger ∧ PreservesZig F }) :
    (equivZZDaggerCatHom C D F).toFunctor = F.1 := by rfl

/-- Inverse evaluation of `ZZDaggerCat.equivZZDaggerCatHom`. -/
@[simp] theorem equivZZDaggerCatHom_symm_apply {C D : Type u}
    [DaggerCategory.{v} C] [ZigzagStructure C]
    [DaggerCategory.{v} D] [ZigzagStructure D] (G : of C ⟶ of D) :
    ((equivZZDaggerCatHom C D).symm G).1 = G.toFunctor := by rfl

/-- Forgetful functor `ZZDAG ⥤ DAG` forgetting the zigzag structure. -/
@[expose]
def forgetToDaggerCat : ZZDaggerCat.{v, u} ⥤ DaggerCat.{v, u} :=
  { obj := fun D ↦ DaggerCat.of D, map := fun F ↦ ⟨F.toFunctor, F.isDagger⟩ }

/-- Object action of `ZZDaggerCat.forgetToDaggerCat`. -/
@[simp] theorem forgetToDaggerCat_obj (D : ZZDaggerCat.{v, u}) :
    forgetToDaggerCat.obj D = DaggerCat.of D := by rfl

/-- Morphism action of `ZZDaggerCat.forgetToDaggerCat`. -/
@[simp] theorem forgetToDaggerCat_map {C D : ZZDaggerCat.{v, u}} (F : C ⟶ D) :
    (forgetToDaggerCat.map F).toFunctor = F.toFunctor := by rfl

/-- `ZZDaggerCat.forgetToDaggerCat` is faithful. -/
instance forgetToDaggerCat_faithful : forgetToDaggerCat.{v, u}.Faithful where
  map_injective h := ext (congrArg DaggerCat.Hom.toFunctor h)

end ZZDaggerCat

/-- coEilenberg-Moore category `Z-COALG` of coalgebras for `DaggerCat.freeComonad` on
`DaggerCat.{u, u}`. -/
abbrev ZCoalgDaggerCat : Type (u + 1) := DaggerCat.freeComonad.{u}.Coalgebra

/-- Predicate stating that `str : D ⥤ ZigzagDagger D` equips `(D, †)` with a
`DaggerCat.freeComonad`-coalgebra structure: `str` is a dagger functor satisfying the counit law
`str ⋙ ZigzagDagger.lift (𝟭 D) = 𝟭 D` and the coassociativity law
`str ⋙ ZigzagDagger.map (ZigzagDagger.incl D) = str ⋙ ZigzagDagger.map str`. -/
def IsZCoalgStr {D : Type u} [DaggerCategory.{u} D] (str : D ⥤ ZigzagDagger D) : Prop :=
  str.IsDagger ∧ str ⋙ ZigzagDagger.lift (𝟭 D) = 𝟭 D ∧
    str ⋙ ZigzagDagger.map (ZigzagDagger.incl D) = str ⋙ ZigzagDagger.map str

/-- Definitional formula for `IsZCoalgStr`. -/
theorem isZCoalgStr_def {D : Type u} [DaggerCategory.{u} D] (str : D ⥤ ZigzagDagger D) :
    IsZCoalgStr str = (str.IsDagger ∧ str ⋙ ZigzagDagger.lift (𝟭 D) = 𝟭 D ∧
      str ⋙ ZigzagDagger.map (ZigzagDagger.incl D) = str ⋙ ZigzagDagger.map str) := by rfl

/-- Characterization of `IsZCoalgStr`. -/
theorem isZCoalgStr_iff {D : Type u} [DaggerCategory.{u} D] {str : D ⥤ ZigzagDagger D} :
    IsZCoalgStr str ↔ str.IsDagger ∧ str ⋙ ZigzagDagger.lift (𝟭 D) = 𝟭 D ∧
      str ⋙ ZigzagDagger.map (ZigzagDagger.incl D) = str ⋙ ZigzagDagger.map str := by
  exact Iff.rfl

/-- A small dagger category `(D, †)` admits a `Z`-coalgebra structure if there exists a functor
`str : D ⥤ ZigzagDagger D` satisfying `IsZCoalgStr str`. -/
def IsZCoalg (D : Type u) [DaggerCategory.{u} D] : Prop :=
  ∃ str : D ⥤ ZigzagDagger D, IsZCoalgStr str

/-- Definitional formula for `IsZCoalg`. -/
theorem isZCoalg_def (D : Type u) [DaggerCategory.{u} D] :
    IsZCoalg D = ∃ str : D ⥤ ZigzagDagger D, IsZCoalgStr str := by rfl

/-- Characterization of `IsZCoalg`. -/
theorem isZCoalg_iff {D : Type u} [DaggerCategory.{u} D] :
    IsZCoalg D ↔ ∃ str : D ⥤ ZigzagDagger D, IsZCoalgStr str := by exact Iff.rfl

namespace ZCoalgDaggerCat

/-- Construct a `ZCoalgDaggerCat` object over `DaggerCat.of D` from `IsZCoalgStr str`. -/
@[expose]
def mkOfIsZCoalgStr {D : Type u} [DaggerCategory.{u} D]
    (str : D ⥤ ZigzagDagger D) (hstr : IsZCoalgStr str) : ZCoalgDaggerCat.{u} :=
  let h := isZCoalgStr_iff.mp hstr
  ⟨DaggerCat.of D, ⟨str, h.1⟩, DaggerCat.ext h.2.1, DaggerCat.ext h.2.2⟩

/-- Underlying `DaggerCat` object of `ZCoalgDaggerCat.mkOfIsZCoalgStr`. -/
@[simp] theorem mkOfIsZCoalgStr_A {D : Type u} [DaggerCategory.{u} D]
    (str : D ⥤ ZigzagDagger D) (hstr : IsZCoalgStr str) :
    (mkOfIsZCoalgStr str hstr).A = DaggerCat.of D := by rfl

/-- Underlying structure functor of `ZCoalgDaggerCat.mkOfIsZCoalgStr`. -/
@[simp] theorem mkOfIsZCoalgStr_a_toFunctor {D : Type u} [DaggerCategory.{u} D]
    (str : D ⥤ ZigzagDagger D) (hstr : IsZCoalgStr str) :
    (mkOfIsZCoalgStr str hstr).a.toFunctor = str := by rfl

/-- The structure functor of any `A : ZCoalgDaggerCat` satisfies `IsZCoalgStr`. -/
theorem isZCoalgStr_a (A : ZCoalgDaggerCat.{u}) : IsZCoalgStr (D := A.A) A.a.toFunctor :=
  ⟨A.a.isDagger, congrArg DaggerCat.Hom.toFunctor A.counit,
    congrArg DaggerCat.Hom.toFunctor A.coassoc⟩

/-- The counit law of a `Z`-coalgebra `A` forces `A.a.toFunctor.obj X = ⟨X⟩`. -/
@[simp] theorem counit_obj_eq (A : ZCoalgDaggerCat.{u}) (X : A.A) :
    A.a.toFunctor.obj X = ⟨X⟩ :=
  ZigzagDagger.ext (Functor.congr_obj (congrArg DaggerCat.Hom.toFunctor A.counit) X)

end ZCoalgDaggerCat

/-! ### 3. Canonical Zigzag Structure on `ZigzagDagger B` and Non-Degenerate Witness -/

section ZigzagInstance
variable {B : Type u} [Category.{v} B]

/-- Canonical class `Zig_B` of zig morphisms in `ZigzagDagger B`: images under
`ZigzagDagger.incl B`. -/
def zigzagDaggerZig : MorphismProperty (ZigzagDagger B) :=
  fun X Y φ ↦ ∃ f : X.as ⟶ Y.as, φ = (ZigzagDagger.incl B).map f

/-- Definitional formula for `zigzagDaggerZig`. -/
theorem zigzagDaggerZig_def {X Y : ZigzagDagger B} (φ : X ⟶ Y) :
    zigzagDaggerZig φ = ∃ f : X.as ⟶ Y.as, φ = (ZigzagDagger.incl B).map f := by rfl

/-- Characterization of `zigzagDaggerZig`. -/
theorem zigzagDaggerZig_iff {X Y : ZigzagDagger B} {φ : X ⟶ Y} :
    zigzagDaggerZig φ ↔ ∃ f : X.as ⟶ Y.as, φ = (ZigzagDagger.incl B).map f := by exact Iff.rfl

/-- Every morphism in the image of `ZigzagDagger.incl B` is a zig in `ZigzagDagger B`. -/
theorem zigzagDaggerZig_incl_map {X Y : B} (f : X ⟶ Y) :
    zigzagDaggerZig ((ZigzagDagger.incl B).map f) := ⟨f, rfl⟩

/-- `ZigzagDagger.homMk (PreZigzag.single f (𝟙 Y))` is a zig in `ZigzagDagger B`. -/
@[simp] theorem zigzagDaggerZig_homMk_single_id {X Y : B} (f : X ⟶ Y) :
    zigzagDaggerZig (ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single f (𝟙 Y))) := ⟨f, rfl⟩

/-- Identity morphisms in `ZigzagDagger B` satisfy `zigzagDaggerZig`. -/
theorem zigzagDaggerZig_id_obj (X : ZigzagDagger B) : zigzagDaggerZig (𝟙 X) :=
  ⟨𝟙 X.as, ((ZigzagDagger.incl B).map_id X.as).symm⟩

/-- `ZigzagDagger.homMk (PreZigzag.single (𝟙 Y) g)` is a zig iff `ZigzagDagger.IsIdHom g`. -/
@[simp] theorem zigzagDaggerZig_homMk_id_single_iff {X Y : B} (g : X ⟶ Y) :
    zigzagDaggerZig (ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single (𝟙 Y) g)) ↔
      ZigzagDagger.IsIdHom g := by
  constructor
  · rintro ⟨h, hh⟩
    have hnorm : (ZigzagDagger.PreZigzag.single (𝟙 Y) g).norm =
        (ZigzagDagger.PreZigzag.single h (𝟙 X)).norm :=
      (ZigzagDagger.homMk_eq_iff _ _).mp (hh.trans (ZigzagDagger.incl_map h))
    simp only [ZigzagDagger.PreZigzag.norm_single] at hnorm
    cases hnorm
    exact ZigzagDagger.isIdHom_id X
  · intro hg
    rw [ZigzagDagger.isIdHom_iff] at hg
    rcases hg with ⟨rfl, rfl⟩
    exact ⟨𝟙 X, by simp⟩

/-- `((ZigzagDagger.incl B).map g)†` is a zig in `ZigzagDagger B` iff `IsIdHom g`. -/
theorem zigzagDaggerZig_dagger_incl_map_iff {X Y : B} (g : X ⟶ Y) :
    zigzagDaggerZig (((ZigzagDagger.incl B).map g)†) ↔ ZigzagDagger.IsIdHom g := by
  change zigzagDaggerZig ((ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single g (𝟙 Y)))†) ↔
    ZigzagDagger.IsIdHom g
  rw [ZigzagDagger.homMk_rev, ZigzagDagger.PreZigzag.rev_single,
    zigzagDaggerZig_homMk_id_single_iff]

/-- Convert a `ZigzagDagger.PreZigzag B X Y` into an
`AltZigzag (ZigzagDagger B) (mk X) (mk Y)`. -/
def preZigzagToAltZigzag :
    ∀ {X Y : B}, ZigzagDagger.PreZigzag B X Y →
      AltZigzag (ZigzagDagger B) (ZigzagDagger.mk X) (ZigzagDagger.mk Y)
  | _, _, .single f g =>
      .single ((ZigzagDagger.incl B).map f) (((ZigzagDagger.incl B).map g)†)
  | _, _, .cons f g rest =>
      .cons ((ZigzagDagger.incl B).map f) (((ZigzagDagger.incl B).map g)†)
        (preZigzagToAltZigzag rest)

/-- `compVal` of `preZigzagToAltZigzag p` equals `ZigzagDagger.homMk p`. -/
@[simp] theorem compVal_preZigzagToAltZigzag {X Y : B} (p : ZigzagDagger.PreZigzag B X Y) :
    (preZigzagToAltZigzag p).compVal = ZigzagDagger.homMk p := by
  induction p with
  | single f g =>
    change ZigzagDagger.homMk (.single f (𝟙 _)) ≫
        (ZigzagDagger.homMk (.single g (𝟙 _)))† = ZigzagDagger.homMk (.single f g)
    exact (ZigzagDagger.homMk_single f g).symm
  | cons f g rest ih =>
    change (ZigzagDagger.homMk (.single f (𝟙 _)) ≫ (ZigzagDagger.homMk (.single g (𝟙 _)))†) ≫
        (preZigzagToAltZigzag rest).compVal = ZigzagDagger.homMk (.cons f g rest)
    rw [ih, ← ZigzagDagger.homMk_single, ← ZigzagDagger.homMk_append,
      ZigzagDagger.PreZigzag.append_single]

/-- `HeadTrueZig` on `preZigzagToAltZigzag p` holds iff `¬ p.headIsId`. -/
@[simp] theorem headTrueZig_preZigzagToAltZigzag {X Y : B} (p : ZigzagDagger.PreZigzag B X Y) :
    (preZigzagToAltZigzag p).HeadTrueZig zigzagDaggerZig ↔ ¬ p.headIsId := by
  cases p with
  | single f g =>
    change (AltZigzag.single (ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single f (𝟙 _)))
      ((ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single g (𝟙 _)))†)).HeadTrueZig
      zigzagDaggerZig ↔ ¬ (ZigzagDagger.PreZigzag.single f g).headIsId
    simp
  | cons f g rest =>
    change (AltZigzag.cons (ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single f (𝟙 _)))
      ((ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single g (𝟙 _)))†)
      (preZigzagToAltZigzag rest)).HeadTrueZig zigzagDaggerZig ↔
      ¬ (ZigzagDagger.PreZigzag.cons f g rest).headIsId
    simp

/-- `IsZigzagDecomp` on `preZigzagToAltZigzag p` holds iff `p.IsNormal`. -/
@[simp] theorem isZigzagDecomp_preZigzagToAltZigzag {X Y : B} (p : ZigzagDagger.PreZigzag B X Y) :
    (preZigzagToAltZigzag p).IsZigzagDecomp zigzagDaggerZig ↔ p.IsNormal := by
  induction p with
  | single f g =>
    change (AltZigzag.single (ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single f (𝟙 _)))
      ((ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single g (𝟙 _)))†)).IsZigzagDecomp
      zigzagDaggerZig ↔ (ZigzagDagger.PreZigzag.single f g).IsNormal
    simp
  | cons f g rest ih =>
    change (AltZigzag.cons (ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single f (𝟙 _)))
      ((ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single g (𝟙 _)))†)
      (preZigzagToAltZigzag rest)).IsZigzagDecomp zigzagDaggerZig ↔
      (ZigzagDagger.PreZigzag.cons f g rest).IsNormal
    simp [ih]

/-- Every valid zigzag decomposition in `ZigzagDagger B` arises from a `PreZigzag` in `B`. -/
theorem exists_preZigzag_of_isZigzagDecomp {X Y : ZigzagDagger B}
    {q : AltZigzag (ZigzagDagger B) X Y} (hq : q.IsZigzagDecomp zigzagDaggerZig) :
    ∃ p : ZigzagDagger.PreZigzag B X.as Y.as, preZigzagToAltZigzag p = q := by
  induction q with
  | @single X M Y z w =>
    rcases X with ⟨X⟩; rcases M with ⟨M⟩; rcases Y with ⟨Y⟩
    rcases hq with ⟨⟨f, rfl⟩, ⟨g, hg⟩⟩
    have hw : w = ((ZigzagDagger.incl B).map g)† :=
      (DaggerCategory.dagger_dagger w).symm.trans (congrArg DaggerCategory.dagger hg)
    subst hw; exact ⟨.single f g, rfl⟩
  | @cons X M Z Y z w rest ih =>
    rcases X with ⟨X⟩; rcases M with ⟨M⟩; rcases Z with ⟨Z⟩; rcases Y with ⟨Y⟩
    rcases hq with ⟨⟨f, rfl⟩, ⟨⟨g, hg⟩, _⟩, _, hrest⟩
    have hw : w = ((ZigzagDagger.incl B).map g)† :=
      (DaggerCategory.dagger_dagger w).symm.trans (congrArg DaggerCategory.dagger hg)
    subst hw; obtain ⟨p_rest, rfl⟩ := ih hrest; exact ⟨.cons f g p_rest, rfl⟩

end ZigzagInstance

/-- Canonical zigzag dagger category structure on `ZigzagDagger B`. -/
instance instZigzagStructureZigzagDagger (B : Type u) [Category.{v} B] :
    ZigzagStructure (ZigzagDagger B) where
  zig := zigzagDaggerZig
  zig_id X := zigzagDaggerZig_id_obj X
  zig_comp := by
    rintro X Y Z _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f ≫ g, ((ZigzagDagger.incl B).map_comp f g).symm⟩
  existsUnique_decomp := by
    rintro ⟨X⟩ ⟨Y⟩ φ
    refine ⟨preZigzagToAltZigzag (ZigzagDagger.normalForm φ).1, ⟨?_, ?_⟩, ?_⟩
    · exact (isZigzagDecomp_preZigzagToAltZigzag _).mpr (ZigzagDagger.normalForm φ).2
    · simp
    · rintro q ⟨hq, hc⟩
      obtain ⟨p, rfl⟩ := exists_preZigzag_of_isZigzagDecomp hq
      have hp_norm : p.IsNormal := (isZigzagDecomp_preZigzagToAltZigzag p).mp hq
      have hφ : φ = ZigzagDagger.homMk p := by simpa using hc.symm
      have hnf : ZigzagDagger.normalForm φ = ZigzagDagger.normalForm (ZigzagDagger.homMk p) :=
        (ZigzagDagger.normalForm_eq_iff φ (ZigzagDagger.homMk p)).mpr hφ
      have hp_eq : (ZigzagDagger.normalForm φ).1 = p := by
        have h1 : (ZigzagDagger.normalForm φ).1 = p.norm := by
          simpa [ZigzagDagger.normalForm_homMk] using congrArg Subtype.val hnf
        exact h1.trans (ZigzagDagger.PreZigzag.norm_eq_self_of_isNormal hp_norm)
      exact congrArg preZigzagToAltZigzag hp_eq.symm

/-- `ZigzagStructure.zig` on `ZigzagDagger B` agrees with `zigzagDaggerZig`. -/
@[simp, grind =] theorem zigzagDagger_zigzagStructure_zig_eq {B : Type u} [Category.{v} B]
    {X Y : ZigzagDagger B} (φ : X ⟶ Y) : ZigzagStructure.zig φ = zigzagDaggerZig φ := by rfl

/-- `ZigzagDagger.map F` preserves zig morphisms for any functor `F : B₁ ⥤ B₂`. -/
instance instPreservesZigZigzagDaggerMap {B₁ : Type u₁} [Category.{v₁} B₁]
    {B₂ : Type u₂} [Category.{v₂} B₂] (F : B₁ ⥤ B₂) :
    PreservesZig (ZigzagDagger.map F) where
  map_zig := by
    rintro X Y _ ⟨f, rfl⟩
    rw [zigzagDagger_zigzagStructure_zig_eq]
    refine ⟨F.map f, ?_⟩
    change (ZigzagDagger.map F).map (ZigzagDagger.homMk (.single f (𝟙 Y.as))) =
      ZigzagDagger.homMk (.single (F.map f) (𝟙 (F.obj Y.as)))
    rw [ZigzagDagger.map_homMk, ZigzagDagger.PreZigzag.map_single, F.map_id]

/-- Concrete bundled `ZZDaggerCat` witness over `SingleObj (Multiplicative ℤ)`. -/
def zigzagIntZZDaggerCat : ZZDaggerCat.{0, 0} :=
  ZZDaggerCat.of (ZigzagDagger (SingleObj (Multiplicative ℤ)))

/-- Definitional formula for `zigzagIntZZDaggerCat`. -/
theorem zigzagIntZZDaggerCat_def :
    zigzagIntZZDaggerCat = ZZDaggerCat.of (ZigzagDagger (SingleObj (Multiplicative ℤ))) := by rfl

/-- Non-degeneracy witness for `zigzagIntZZDaggerCat`: the image of generator `1 ∈ ℤ` is a
true zig (a zig whose dagger is not a zig). -/
theorem zigzagInt_exists_isTrueZig :
    ∃ (X : zigzagIntZZDaggerCat) (φ : X ⟶ X), ZigzagStructure.IsTrueZig φ := by
  let x₀ : SingleObj (Multiplicative ℤ) := SingleObj.star (Multiplicative ℤ)
  let a : x₀ ⟶ x₀ := Multiplicative.ofAdd (1 : ℤ)
  let X : zigzagIntZZDaggerCat := ZigzagDagger.mk x₀
  let φ : X ⟶ X := (ZigzagDagger.incl _).map a
  refine ⟨X, φ, zigzagDaggerZig_incl_map a, ?_⟩
  change ¬ zigzagDaggerZig (((ZigzagDagger.incl _).map a)†)
  rw [zigzagDaggerZig_dagger_incl_map_iff, ZigzagDagger.isIdHom_iff_eq_id]
  intro ha
  have h0 : (a : Multiplicative ℤ) = (1 : Multiplicative ℤ) := ha
  have h1 : Multiplicative.toAdd (a : Multiplicative ℤ) = 0 :=
    congrArg Multiplicative.toAdd h0
  simp [a] at h1

end Papers.arxiv_2609_14285
