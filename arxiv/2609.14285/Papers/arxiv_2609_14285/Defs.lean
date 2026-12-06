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

public import PaperLib.CategoryTheory.Dagger.Cofree
public import PaperLib.CategoryTheory.Dagger.Free

import Mathlib.CategoryTheory.Category.ULift

/-!
# Core Universal-Property Definitions for Cofree and Free Dagger Categories

This module introduces the universe-polymorphic universal properties for cofree and free dagger
categories together with universe-level transfer theorems, canonical strict dagger isomorphisms
with `CofreeDagger B` and `ZigzagDagger B`, and the unique universal lifts `cofreeLift` and
`freeExtend`, following Pacaud Lemay (*Characterizing (Co)Free Dagger Categories*,
`arXiv:2609.14285`).

## Main declarations

- `Papers.arxiv_2609_14285.IsCofreeOverAt`, `Papers.arxiv_2609_14285.IsCofreeOver`,
  `Papers.arxiv_2609_14285.IsCofree`: universal property of a cofree dagger category.
- `Papers.arxiv_2609_14285.exists_cofreeIso_inv`,
  `Papers.arxiv_2609_14285.strictDaggerIsoOfIsCofreeOver`,
  `Papers.arxiv_2609_14285.isCofreeOverAt_of_isCofreeOver`,
  `Papers.arxiv_2609_14285.cofreeLift`: canonical strict dagger isomorphism to `CofreeDagger B`,
  universe transfer, and unique cofree lift.
- `Papers.arxiv_2609_14285.IsFreeOverAt`, `Papers.arxiv_2609_14285.IsFreeOver`,
  `Papers.arxiv_2609_14285.IsFree`: universal property of a free dagger category.
- `Papers.arxiv_2609_14285.exists_freeIso_hom`,
  `Papers.arxiv_2609_14285.strictDaggerIsoOfIsFreeOver`,
  `Papers.arxiv_2609_14285.isFreeOverAt_of_isFreeOver`,
  `Papers.arxiv_2609_14285.freeExtend`: canonical strict dagger isomorphism to `ZigzagDagger B`,
  universe transfer, and unique free dagger extension.

## Source correspondence

Formalizes the universal-property definitions and canonical isomorphism bridges of Sections 3 and 4
of Pacaud Lemay, *Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`:
- Section 3:
  `IsCofreeOverAt`, `IsCofreeOver`, `IsCofree`, `strictDaggerIsoOfIsCofreeOver`, `cofreeLift`.
- Section 4:
  `IsFreeOverAt`, `IsFreeOver`, `IsFree`, `strictDaggerIsoOfIsFreeOver`, `freeExtend`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Universe-Polymorphic Universal Properties for Cofree and Free Dagger Categories -/

/-- Universal property stating that `(D, †, E)` is cofree over `B` with respect to test dagger
categories in universe levels `vC` and `uC`: every functor `F : C ⥤ B` from a dagger category `C`
lifts uniquely to a dagger functor `Fflat : C ⥤ D` satisfying `Fflat ⋙ E = F`. -/
def IsCofreeOverAt.{vC, uC, vD, vB, uD, uB}
    {D : Type uD} [DaggerCategory.{vD} D] {B : Type uB} [Category.{vB} B] (E : D ⥤ B) : Prop :=
  ∀ (C : Type uC) [DaggerCategory.{vC} C] (F : C ⥤ B),
    ∃! (Fflat : C ⥤ D), Fflat.IsDagger ∧ Fflat ⋙ E = F

/-- Definitional formula for `IsCofreeOverAt`. -/
theorem isCofreeOverAt_def.{vC, uC, vD, vB, uD, uB}
    {D : Type uD} [DaggerCategory.{vD} D] {B : Type uB} [Category.{vB} B] (E : D ⥤ B) :
    IsCofreeOverAt.{vC, uC} E = ∀ (C : Type uC) [DaggerCategory.{vC} C] (F : C ⥤ B),
      ∃! (Fflat : C ⥤ D), Fflat.IsDagger ∧ Fflat ⋙ E = F := by rfl

/-- Characterization of `IsCofreeOverAt`. -/
theorem isCofreeOverAt_iff.{vC, uC, vD, vB, uD, uB}
    {D : Type uD} [DaggerCategory.{vD} D] {B : Type uB} [Category.{vB} B] {E : D ⥤ B} :
    IsCofreeOverAt.{vC, uC} E ↔ ∀ (C : Type uC) [DaggerCategory.{vC} C] (F : C ⥤ B),
      ∃! (Fflat : C ⥤ D), Fflat.IsDagger ∧ Fflat ⋙ E = F := by exact Iff.rfl

/-- `(D, †, E)` is a cofree dagger category over `B`, tested at the combined universe levels
`max v₁ v₂` and `max u₁ u₂` (implying all universe levels via `isCofreeOverAt_of_isCofreeOver`). -/
def IsCofreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] (E : D ⥤ B) : Prop :=
  IsCofreeOverAt.{max v₁ v₂, max u₁ u₂} E

/-- Definitional formula for `IsCofreeOver`. -/
theorem isCofreeOver_def {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] (E : D ⥤ B) :
    IsCofreeOver E = IsCofreeOverAt.{max v₁ v₂, max u₁ u₂} E := by rfl

/-- Characterization of `IsCofreeOver` in terms of `IsCofreeOverAt`. -/
theorem isCofreeOver_iff {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} :
    IsCofreeOver E ↔ IsCofreeOverAt.{max v₁ v₂, max u₁ u₂} E := by exact Iff.rfl

/-- A dagger category `(D, †)` is cofree if there exist a category `B` (in the same universes as
`D`) and a functor `E : D ⥤ B` such that `IsCofreeOver E` holds. -/
def IsCofree (D : Type u) [DaggerCategory.{v} D] : Prop :=
  ∃ (B : Type u) (_ : Category.{v} B) (E : D ⥤ B), IsCofreeOver E

/-- Definitional formula for `IsCofree`. -/
theorem isCofree_def (D : Type u) [DaggerCategory.{v} D] :
    IsCofree D = ∃ (B : Type u) (_ : Category.{v} B) (E : D ⥤ B), IsCofreeOver E := by rfl

/-- Characterization of `IsCofree`. -/
theorem isCofree_iff {D : Type u} [DaggerCategory.{v} D] :
    IsCofree D ↔ ∃ (B : Type u) (_ : Category.{v} B) (E : D ⥤ B), IsCofreeOver E := by
  exact Iff.rfl

/-- Universal property stating that `(D, †, N)` is free over `B` with respect to test dagger
categories in universe levels `vC` and `uC`: every functor `F : B ⥤ C` into a dagger category `C`
extends uniquely to a dagger functor `Fsharp : D ⥤ C` satisfying `N ⋙ Fsharp = F`. -/
def IsFreeOverAt.{vC, uC, vD, vB, uD, uB}
    {D : Type uD} [DaggerCategory.{vD} D] {B : Type uB} [Category.{vB} B] (N : B ⥤ D) : Prop :=
  ∀ (C : Type uC) [DaggerCategory.{vC} C] (F : B ⥤ C),
    ∃! (Fsharp : D ⥤ C), Fsharp.IsDagger ∧ N ⋙ Fsharp = F

/-- Definitional formula for `IsFreeOverAt`. -/
theorem isFreeOverAt_def.{vC, uC, vD, vB, uD, uB}
    {D : Type uD} [DaggerCategory.{vD} D] {B : Type uB} [Category.{vB} B] (N : B ⥤ D) :
    IsFreeOverAt.{vC, uC} N = ∀ (C : Type uC) [DaggerCategory.{vC} C] (F : B ⥤ C),
      ∃! (Fsharp : D ⥤ C), Fsharp.IsDagger ∧ N ⋙ Fsharp = F := by rfl

/-- Characterization of `IsFreeOverAt`. -/
theorem isFreeOverAt_iff.{vC, uC, vD, vB, uD, uB}
    {D : Type uD} [DaggerCategory.{vD} D] {B : Type uB} [Category.{vB} B] {N : B ⥤ D} :
    IsFreeOverAt.{vC, uC} N ↔ ∀ (C : Type uC) [DaggerCategory.{vC} C] (F : B ⥤ C),
      ∃! (Fsharp : D ⥤ C), Fsharp.IsDagger ∧ N ⋙ Fsharp = F := by exact Iff.rfl

/-- `(D, †, N)` is a free dagger category over `B`, tested at the combined universe levels
`max v₁ v₂ u₂` and `max u₁ u₂` (implying all universe levels via `isFreeOverAt_of_isFreeOver`). -/
def IsFreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] (N : B ⥤ D) : Prop :=
  IsFreeOverAt.{max v₁ v₂ u₂, max u₁ u₂} N

/-- Definitional formula for `IsFreeOver`. -/
theorem isFreeOver_def {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] (N : B ⥤ D) :
    IsFreeOver N = IsFreeOverAt.{max v₁ v₂ u₂, max u₁ u₂} N := by rfl

/-- Characterization of `IsFreeOver` in terms of `IsFreeOverAt`. -/
theorem isFreeOver_iff {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} :
    IsFreeOver N ↔ IsFreeOverAt.{max v₁ v₂ u₂, max u₁ u₂} N := by exact Iff.rfl

/-- A dagger category `(D, †)` is free if there exist a category `B` (in the same universes as `D`)
and a functor `N : B ⥤ D` such that `IsFreeOver N` holds. -/
def IsFree (D : Type u) [DaggerCategory.{v} D] : Prop :=
  ∃ (B : Type u) (_ : Category.{v} B) (N : B ⥤ D), IsFreeOver N

/-- Definitional formula for `IsFree`. -/
theorem isFree_def (D : Type u) [DaggerCategory.{v} D] :
    IsFree D = ∃ (B : Type u) (_ : Category.{v} B) (N : B ⥤ D), IsFreeOver N := by rfl

/-- Characterization of `IsFree`. -/
theorem isFree_iff {D : Type u} [DaggerCategory.{v} D] :
    IsFree D ↔ ∃ (B : Type u) (_ : Category.{v} B) (N : B ⥤ D), IsFreeOver N := by exact Iff.rfl

/-! ### 2. Universe-Transfer Infrastructure and Canonical Strict Isomorphisms -/

section ULiftTransfer

attribute [local instance] CategoryTheory.uliftCategory

private instance instDaggerCategoryULift {C : Type u₁} [DaggerCategory.{v₁} C] :
    DaggerCategory.{v₁} (ULift.{u₂} C) where
  dagger {X Y} f := DaggerCategory.dagger (C := C) (X := X.down) (Y := Y.down) f
  dagger_id X := DaggerCategory.dagger_id (C := C) X.down
  dagger_comp f g := DaggerCategory.dagger_comp (C := C) f g
  dagger_dagger f := DaggerCategory.dagger_dagger (C := C) f

private instance instIsDaggerULiftUpFunctor {C : Type u₁} [DaggerCategory.{v₁} C] :
    (ULift.upFunctor : C ⥤ ULift.{u₂} C).IsDagger where map_dagger _ := rfl

private def strictDaggerIsoULift.{u', v₀, u₀} (C : Type u₀) [DaggerCategory.{v₀} C] :
    StrictDaggerIso C (ULift.{u'} C) :=
  ⟨ULift.upFunctor, ULift.downFunctor, rfl, rfl, inferInstance⟩

private instance instDaggerCategoryULiftHom {C : Type u₁} [DaggerCategory.{v₁} C] :
    DaggerCategory.{max v₁ v₂} (ULiftHom.{v₂} C) where
  dagger {X Y} f := ⟨DaggerCategory.dagger (C := C) (X := X.objDown) (Y := Y.objDown) f.down⟩
  dagger_id X := ULift.ext (DaggerCategory.dagger_id (C := C) X.objDown)
  dagger_comp f g := ULift.ext (DaggerCategory.dagger_comp (C := C) f.down g.down)
  dagger_dagger f := ULift.ext (DaggerCategory.dagger_dagger (C := C) f.down)

private instance instIsDaggerULiftHomUp {C : Type u₁} [DaggerCategory.{v₁} C] :
    (ULiftHom.up : C ⥤ ULiftHom.{v₂} C).IsDagger where map_dagger _ := rfl

private def strictDaggerIsoULiftHom.{w, v₀, u₀} (C : Type u₀) [DaggerCategory.{v₀} C] :
    StrictDaggerIso C (ULiftHom.{w} C) :=
  ⟨ULiftHom.up, ULiftHom.down, rfl, rfl, inferInstance⟩

private def strictDaggerIsoULiftBoth.{w, u', v₀, u₀} (C : Type u₀) [DaggerCategory.{v₀} C] :
    StrictDaggerIso C (ULift.{u'} (ULiftHom.{w} C)) :=
  (strictDaggerIsoULiftHom.{w, v₀, u₀} C).trans
    (strictDaggerIsoULift.{u', max w v₀, u₀} (ULiftHom.{w} C))

/-- Existence of the strict dagger inverse `CofreeDagger B ⥤ D` to `CofreeDagger.lift E` when
`(D, †, E)` is cofree over `B`. -/
theorem exists_cofreeIso_inv {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    ∃ G : CofreeDagger B ⥤ D,
      CofreeDagger.lift E ⋙ G = 𝟭 D ∧ G ⋙ CofreeDagger.lift E = 𝟭 (CofreeDagger B) := by
  let eCB := strictDaggerIsoULiftBoth.{v₁, u₁} (CofreeDagger B)
  have hEx := hE (ULift.{u₁} (ULiftHom.{v₁} (CofreeDagger B))) (eCB.inv ⋙ CofreeDagger.proj B)
  let G_lift : ULift.{u₁} (ULiftHom.{v₁} (CofreeDagger B)) ⥤ D := Classical.choose hEx.exists
  have hG_lift_dag : G_lift.IsDagger := (Classical.choose_spec hEx.exists).1
  have hG_lift_eq : G_lift ⋙ E = eCB.inv ⋙ CofreeDagger.proj B :=
    (Classical.choose_spec hEx.exists).2
  let G : CofreeDagger B ⥤ D := eCB.hom ⋙ G_lift
  have hG_dag : G.IsDagger := by
    have : eCB.hom.IsDagger := eCB.isDagger_hom
    exact Functor.IsDagger.comp eCB.hom G_lift
  have hGE : G ⋙ E = CofreeDagger.proj B := by
    rw [Functor.assoc, hG_lift_eq, ← Functor.assoc, eCB.hom_inv_id, Functor.id_comp]
  have h_inv_hom : G ⋙ CofreeDagger.lift E = 𝟭 (CofreeDagger B) := by
    have hcomp_dag : (G ⋙ CofreeDagger.lift E).IsDagger :=
      Functor.IsDagger.comp G (CofreeDagger.lift E)
    exact (CofreeDagger.lift_unique (G ⋙ CofreeDagger.lift E)
      (by rw [Functor.assoc, CofreeDagger.lift_spec, hGE])).trans
      (CofreeDagger.lift_unique (𝟭 (CofreeDagger B)) (Functor.id_comp _)).symm
  have h_hom_inv : CofreeDagger.lift E ⋙ G = 𝟭 D := by
    let eD := strictDaggerIsoULiftBoth.{v₂, u₂} D
    have hExD := hE (ULift.{u₂} (ULiftHom.{v₂} D)) (eD.inv ⋙ E)
    have heD_inv_dag : eD.inv.IsDagger := eD.inv_isDagger
    have h1_dag : (eD.inv ⋙ (CofreeDagger.lift E ⋙ G)).IsDagger :=
      Functor.IsDagger.comp eD.inv (CofreeDagger.lift E ⋙ G)
    have h1_eq : (eD.inv ⋙ (CofreeDagger.lift E ⋙ G)) ⋙ E = eD.inv ⋙ E := by
      rw [Functor.assoc, Functor.assoc, hGE, CofreeDagger.lift_spec]
    have h_eq_lift : eD.inv ⋙ (CofreeDagger.lift E ⋙ G) = eD.inv :=
      hExD.unique ⟨h1_dag, h1_eq⟩ ⟨heD_inv_dag, rfl⟩
    calc
      CofreeDagger.lift E ⋙ G = 𝟭 D ⋙ (CofreeDagger.lift E ⋙ G) := (Functor.id_comp _).symm
      _ = (eD.hom ⋙ eD.inv) ⋙ (CofreeDagger.lift E ⋙ G) := by rw [eD.hom_inv_id]
      _ = eD.hom ⋙ (eD.inv ⋙ (CofreeDagger.lift E ⋙ G)) := Functor.assoc _ _ _
      _ = eD.hom ⋙ eD.inv := by rw [h_eq_lift]
      _ = 𝟭 D := eD.hom_inv_id
  exact ⟨G, h_hom_inv, h_inv_hom⟩

/-- Any cofree dagger category `(D, †, E)` over `B` is strictly dagger-isomorphic to
`CofreeDagger B`, with forward functor `CofreeDagger.lift E`. -/
noncomputable def strictDaggerIsoOfIsCofreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    StrictDaggerIso D (CofreeDagger B) where
  hom := CofreeDagger.lift E
  inv := Classical.choose (exists_cofreeIso_inv hE)
  hom_inv_id := (Classical.choose_spec (exists_cofreeIso_inv hE)).1
  inv_hom_id := (Classical.choose_spec (exists_cofreeIso_inv hE)).2
  isDagger_hom := CofreeDagger.lift_isDagger E

/-- The forward functor of `strictDaggerIsoOfIsCofreeOver hE` is `CofreeDagger.lift E`. -/
@[simp] theorem strictDaggerIsoOfIsCofreeOver_hom {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    (strictDaggerIsoOfIsCofreeOver hE).hom = CofreeDagger.lift E := by rfl

/-- Composing `(strictDaggerIsoOfIsCofreeOver hE).inv` with `E` yields `CofreeDagger.proj B`. -/
theorem strictDaggerIsoOfIsCofreeOver_inv_comp {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    (strictDaggerIsoOfIsCofreeOver hE).inv ⋙ E = CofreeDagger.proj B := by
  calc
    (strictDaggerIsoOfIsCofreeOver hE).inv ⋙ E =
        (strictDaggerIsoOfIsCofreeOver hE).inv ⋙ (CofreeDagger.lift E ⋙ CofreeDagger.proj B) := by
      rw [CofreeDagger.lift_spec]
    _ = ((strictDaggerIsoOfIsCofreeOver hE).inv ⋙ (strictDaggerIsoOfIsCofreeOver hE).hom) ⋙
        CofreeDagger.proj B := by rw [strictDaggerIsoOfIsCofreeOver_hom, Functor.assoc]
    _ = 𝟭 (CofreeDagger B) ⋙ CofreeDagger.proj B := by
      rw [(strictDaggerIsoOfIsCofreeOver hE).inv_hom_id]
    _ = CofreeDagger.proj B := Functor.id_comp _

/-- `IsCofreeOver E` implies `IsCofreeOverAt.{v₃, u₃} E` at arbitrary universes `v₃` and `u₃`. -/
theorem isCofreeOverAt_of_isCofreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    IsCofreeOverAt.{v₃, u₃} E := by
  intro C _ F
  let e := strictDaggerIsoOfIsCofreeOver hE
  have he_inv_dag : e.inv.IsDagger := e.inv_isDagger
  have he_hom_dag : e.hom.IsDagger := e.isDagger_hom
  refine ⟨CofreeDagger.lift F ⋙ e.inv, ⟨inferInstance, ?_⟩, ?_⟩
  · rw [Functor.assoc, strictDaggerIsoOfIsCofreeOver_inv_comp hE, CofreeDagger.lift_spec]
  · rintro G ⟨hG_dag, hGE⟩
    have h_hom : G ⋙ e.hom = CofreeDagger.lift F := by
      apply CofreeDagger.lift_unique
      rw [Functor.assoc, strictDaggerIsoOfIsCofreeOver_hom, CofreeDagger.lift_spec, hGE]
    calc
      G = G ⋙ 𝟭 D := (Functor.comp_id G).symm
      _ = G ⋙ (e.hom ⋙ e.inv) := by rw [e.hom_inv_id]
      _ = (G ⋙ e.hom) ⋙ e.inv := (Functor.assoc G e.hom e.inv).symm
      _ = CofreeDagger.lift F ⋙ e.inv := by rw [h_hom]

/-- The unique cofree lift `F^♭ : C ⥤ D` of `F : C ⥤ B` along `E : D ⥤ B`. -/
noncomputable def cofreeLift {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E)
    {C : Type u₃} [DaggerCategory.{v₃} C] (F : C ⥤ B) : C ⥤ D :=
  Classical.choose ((isCofreeOverAt_of_isCofreeOver hE C F).exists)

/-- `cofreeLift hE F` is a dagger functor. -/
instance cofreeLift_isDagger {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E)
    {C : Type u₃} [DaggerCategory.{v₃} C] (F : C ⥤ B) : (cofreeLift hE F).IsDagger :=
  (Classical.choose_spec ((isCofreeOverAt_of_isCofreeOver hE C F).exists)).1

/-- `cofreeLift hE F` factors `F` through `E`. -/
@[simp] theorem cofreeLift_spec {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E)
    {C : Type u₃} [DaggerCategory.{v₃} C] (F : C ⥤ B) : cofreeLift hE F ⋙ E = F :=
  (Classical.choose_spec ((isCofreeOverAt_of_isCofreeOver hE C F).exists)).2

/-- Uniqueness of `cofreeLift hE F`: any dagger functor `G : C ⥤ D` with `G ⋙ E = F` equals it. -/
theorem cofreeLift_unique {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E)
    {C : Type u₃} [DaggerCategory.{v₃} C] {F : C ⥤ B}
    (G : C ⥤ D) [hG : G.IsDagger] (hGE : G ⋙ E = F) : G = cofreeLift hE F :=
  (isCofreeOverAt_of_isCofreeOver hE C F).unique ⟨hG, hGE⟩
    ⟨cofreeLift_isDagger hE F, cofreeLift_spec hE F⟩

/-- Existence of the strict dagger isomorphism functor `D ⥤ ZigzagDagger B` inverse to
`ZigzagDagger.lift N` when `(D, †, N)` is free over `B`. -/
theorem exists_freeIso_hom {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    ∃ H : D ⥤ ZigzagDagger B, H.IsDagger ∧
      H ⋙ ZigzagDagger.lift N = 𝟭 D ∧ ZigzagDagger.lift N ⋙ H = 𝟭 (ZigzagDagger B) := by
  let eZB := strictDaggerIsoULiftBoth.{v₁, u₁} (ZigzagDagger B)
  have hEx := hN (ULift.{u₁} (ULiftHom.{v₁} (ZigzagDagger B))) (ZigzagDagger.incl B ⋙ eZB.hom)
  let H_lift : D ⥤ ULift.{u₁} (ULiftHom.{v₁} (ZigzagDagger B)) := Classical.choose hEx.exists
  have hH_lift_dag : H_lift.IsDagger := (Classical.choose_spec hEx.exists).1
  have hH_lift_eq : N ⋙ H_lift = ZigzagDagger.incl B ⋙ eZB.hom :=
    (Classical.choose_spec hEx.exists).2
  let H : D ⥤ ZigzagDagger B := H_lift ⋙ eZB.inv
  have hH_dag : H.IsDagger := by
    have : eZB.inv.IsDagger := eZB.inv_isDagger
    exact Functor.IsDagger.comp H_lift eZB.inv
  have hNH : N ⋙ H = ZigzagDagger.incl B := by
    calc
      N ⋙ (H_lift ⋙ eZB.inv) = (N ⋙ H_lift) ⋙ eZB.inv := (Functor.assoc _ _ _).symm
      _ = (ZigzagDagger.incl B ⋙ eZB.hom) ⋙ eZB.inv := by rw [hH_lift_eq]
      _ = ZigzagDagger.incl B ⋙ (eZB.hom ⋙ eZB.inv) := Functor.assoc _ _ _
      _ = ZigzagDagger.incl B ⋙ 𝟭 (ZigzagDagger B) := by rw [eZB.hom_inv_id]
      _ = ZigzagDagger.incl B := Functor.comp_id _
  have h_inv_hom : ZigzagDagger.lift N ⋙ H = 𝟭 (ZigzagDagger B) := by
    have hcomp_dag : (ZigzagDagger.lift N ⋙ H).IsDagger :=
      Functor.IsDagger.comp (ZigzagDagger.lift N) H
    exact (ZigzagDagger.lift_unique (ZigzagDagger.lift N ⋙ H)
      (by rw [← Functor.assoc, ZigzagDagger.lift_spec, hNH])).trans
      (ZigzagDagger.lift_unique (𝟭 (ZigzagDagger B)) (Functor.comp_id _)).symm
  have h_hom_inv : H ⋙ ZigzagDagger.lift N = 𝟭 D := by
    let eD := strictDaggerIsoULiftBoth.{max v₂ u₂, u₂} D
    have hExD := hN (ULift.{u₂} (ULiftHom.{max v₂ u₂} D)) (N ⋙ eD.hom)
    have heD_hom_dag : eD.hom.IsDagger := eD.isDagger_hom
    have h1_dag : ((H ⋙ ZigzagDagger.lift N) ⋙ eD.hom).IsDagger :=
      Functor.IsDagger.comp (H ⋙ ZigzagDagger.lift N) eD.hom
    have h1_eq : N ⋙ ((H ⋙ ZigzagDagger.lift N) ⋙ eD.hom) = N ⋙ eD.hom := by
      rw [← Functor.assoc N, ← Functor.assoc N, hNH, Functor.assoc,
        ← Functor.assoc (ZigzagDagger.incl B), ZigzagDagger.lift_spec]
    have h_eq_lift : (H ⋙ ZigzagDagger.lift N) ⋙ eD.hom = eD.hom :=
      hExD.unique ⟨h1_dag, h1_eq⟩ ⟨heD_hom_dag, rfl⟩
    calc
      H ⋙ ZigzagDagger.lift N = (H ⋙ ZigzagDagger.lift N) ⋙ 𝟭 D := (Functor.comp_id _).symm
      _ = (H ⋙ ZigzagDagger.lift N) ⋙ (eD.hom ⋙ eD.inv) := by rw [eD.hom_inv_id]
      _ = ((H ⋙ ZigzagDagger.lift N) ⋙ eD.hom) ⋙ eD.inv := (Functor.assoc _ _ _).symm
      _ = eD.hom ⋙ eD.inv := by rw [h_eq_lift]
      _ = 𝟭 D := eD.hom_inv_id
  exact ⟨H, hH_dag, h_hom_inv, h_inv_hom⟩

/-- Any free dagger category `(D, †, N)` over `B` is strictly dagger-isomorphic to
`ZigzagDagger B`, with inverse functor `ZigzagDagger.lift N`. -/
noncomputable def strictDaggerIsoOfIsFreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    StrictDaggerIso D (ZigzagDagger B) where
  hom := Classical.choose (exists_freeIso_hom hN)
  inv := ZigzagDagger.lift N
  hom_inv_id := (Classical.choose_spec (exists_freeIso_hom hN)).2.1
  inv_hom_id := (Classical.choose_spec (exists_freeIso_hom hN)).2.2
  isDagger_hom := (Classical.choose_spec (exists_freeIso_hom hN)).1

/-- The inverse functor of `strictDaggerIsoOfIsFreeOver hN` is `ZigzagDagger.lift N`. -/
@[simp] theorem strictDaggerIsoOfIsFreeOver_inv {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    (strictDaggerIsoOfIsFreeOver hN).inv = ZigzagDagger.lift N := by rfl

/-- Precomposing `(strictDaggerIsoOfIsFreeOver hN).hom` with `N` yields `ZigzagDagger.incl B`. -/
@[simp] theorem comp_strictDaggerIsoOfIsFreeOver_hom {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    N ⋙ (strictDaggerIsoOfIsFreeOver hN).hom = ZigzagDagger.incl B := by
  calc
    N ⋙ (strictDaggerIsoOfIsFreeOver hN).hom =
        (ZigzagDagger.incl B ⋙ ZigzagDagger.lift N) ⋙ (strictDaggerIsoOfIsFreeOver hN).hom := by
      rw [ZigzagDagger.lift_spec]
    _ = ZigzagDagger.incl B ⋙
        ((strictDaggerIsoOfIsFreeOver hN).inv ⋙ (strictDaggerIsoOfIsFreeOver hN).hom) := by
      rw [strictDaggerIsoOfIsFreeOver_inv, Functor.assoc]
    _ = ZigzagDagger.incl B ⋙ 𝟭 (ZigzagDagger B) := by
      rw [(strictDaggerIsoOfIsFreeOver hN).inv_hom_id]
    _ = ZigzagDagger.incl B := Functor.comp_id _

/-- `IsFreeOver N` implies `IsFreeOverAt.{v₃, u₃} N` at arbitrary universes `v₃` and `u₃`. -/
theorem isFreeOverAt_of_isFreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    IsFreeOverAt.{v₃, u₃} N := by
  intro C _ F
  let e := strictDaggerIsoOfIsFreeOver hN
  have he_hom_dag : e.hom.IsDagger := e.isDagger_hom
  have he_inv_dag : e.inv.IsDagger := e.inv_isDagger
  refine ⟨e.hom ⋙ ZigzagDagger.lift F, ⟨inferInstance, ?_⟩, ?_⟩
  · rw [← Functor.assoc, comp_strictDaggerIsoOfIsFreeOver_hom hN, ZigzagDagger.lift_spec]
  · rintro G ⟨hG_dag, hNG⟩
    have h_inv : e.inv ⋙ G = ZigzagDagger.lift F := by
      apply ZigzagDagger.lift_unique
      rw [← Functor.assoc, strictDaggerIsoOfIsFreeOver_inv, ZigzagDagger.lift_spec, hNG]
    calc
      G = 𝟭 D ⋙ G := (Functor.id_comp G).symm
      _ = (e.hom ⋙ e.inv) ⋙ G := by rw [e.hom_inv_id]
      _ = e.hom ⋙ (e.inv ⋙ G) := Functor.assoc e.hom e.inv G
      _ = e.hom ⋙ ZigzagDagger.lift F := by rw [h_inv]

/-- The unique free dagger extension `F^♯ : D ⥤ C` of `F : B ⥤ C` along `N : B ⥤ D`. -/
noncomputable def freeExtend {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N)
    {C : Type u₃} [DaggerCategory.{v₃} C] (F : B ⥤ C) : D ⥤ C :=
  Classical.choose ((isFreeOverAt_of_isFreeOver hN C F).exists)

/-- `freeExtend hN F` is a dagger functor. -/
instance freeExtend_isDagger {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N)
    {C : Type u₃} [DaggerCategory.{v₃} C] (F : B ⥤ C) : (freeExtend hN F).IsDagger :=
  (Classical.choose_spec ((isFreeOverAt_of_isFreeOver hN C F).exists)).1

/-- `freeExtend hN F` extends `F` along `N`. -/
@[simp] theorem freeExtend_spec {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N)
    {C : Type u₃} [DaggerCategory.{v₃} C] (F : B ⥤ C) : N ⋙ freeExtend hN F = F :=
  (Classical.choose_spec ((isFreeOverAt_of_isFreeOver hN C F).exists)).2

/-- Uniqueness of `freeExtend hN F`: any dagger functor `G : D ⥤ C` with `N ⋙ G = F` equals it. -/
theorem freeExtend_unique {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N)
    {C : Type u₃} [DaggerCategory.{v₃} C] {F : B ⥤ C}
    (G : D ⥤ C) [hG : G.IsDagger] (hNG : N ⋙ G = F) : G = freeExtend hN F :=
  (isFreeOverAt_of_isFreeOver hN C F).unique ⟨hG, hNG⟩
    ⟨freeExtend_isDagger hN F, freeExtend_spec hN F⟩

end ULiftTransfer

end Papers.arxiv_2609_14285
