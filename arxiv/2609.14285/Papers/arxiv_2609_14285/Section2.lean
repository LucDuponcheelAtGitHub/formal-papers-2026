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

/-!
# Sections 2 and 3.1: Dagger Isomorphisms, Cofree Universal Properties, and Canonical Construction

This module formalizes Section 2 (strict dagger inverse closure) and Section 3 through
Section 3.1 (basic properties of cofree dagger categories, opposite and image base changes, the
canonical construction `CofreeDagger B`, object bijections, and identification of the image
category of `CofreeDagger.proj B`) of Pacaud Lemay (*Characterizing (Co)Free Dagger Categories*,
`arXiv:2609.14285`).

## Main declarations

- `Papers.arxiv_2609_14285.isDagger_inv_of_strictCatIso`,
  `Papers.arxiv_2609_14285.strictDaggerIsoOfStrictCatIso`: inverse closure of dagger functors
  under strict categorical isomorphisms and promotion of `StrictCatIso` to `StrictDaggerIso`.
- `Papers.arxiv_2609_14285.cofreeUniqueDaggerIso`,
  `Papers.arxiv_2609_14285.existsUnique_strictDaggerIso_of_isCofreeOver`: uniqueness up to unique
  strict dagger isomorphism of cofree dagger categories over a fixed base category.
- `Papers.arxiv_2609_14285.isCofreeOver_of_strictDaggerIso`,
  `Papers.arxiv_2609_14285.isCofreeOver_comp_strictCatIso`: invariance of cofreeness under
  strict dagger isomorphisms and base category strict isomorphisms.
- `Papers.arxiv_2609_14285.isCofreeOver_daggerToOp`: a cofree dagger category over `B` is also
  cofree over `Bᵒᵖ` via `Functor.daggerToOp`.
- `Papers.arxiv_2609_14285.bijective_obj_of_isCofreeOver`,
  `Papers.arxiv_2609_14285.bijectiveObj_of_isCofreeOver`,
  `Papers.arxiv_2609_14285.isCofreeOver_imageFactor`: object bijectivity of cofree projections
  and cofreeness over the image category `E.ImageCategory`.
- `Papers.arxiv_2609_14285.isCofreeOver_cofreeDaggerProj`,
  `Papers.arxiv_2609_14285.cofreeLift_cofreeDaggerProj`,
  `Papers.arxiv_2609_14285.cofreeLift_cofreeDaggerProj_obj`,
  `Papers.arxiv_2609_14285.cofreeLift_cofreeDaggerProj_map`: universal property of
  `CofreeDagger B`.
- `Papers.arxiv_2609_14285.strictDaggerIsoOfIsCofreeOver_inv_eq`,
  `Papers.arxiv_2609_14285.strictDaggerIsoOfIsCofreeOver_eq_cofreeUniqueDaggerIso`,
  `Papers.arxiv_2609_14285.isCofree_iff_exists_strictDaggerIso`: strict dagger isomorphism of
  every cofree dagger category with `CofreeDagger B` and characterization of `IsCofree D`.
- `Papers.arxiv_2609_14285.cofreeObjEquiv`, `Papers.arxiv_2609_14285.cofreeBaseObjEquiv`,
  `Papers.arxiv_2609_14285.nonempty_objEquiv_of_isCofreeOver`,
  `Papers.arxiv_2609_14285.nonempty_equiv_of_isCofreeOver`: object equivalences `D ≃ B` and
  `B₁ ≃ B₂`.
- `Papers.arxiv_2609_14285.instBijectiveObjCofreeDaggerProj`,
  `Papers.arxiv_2609_14285.imageMorphism_cofreeDaggerProj_iff`,
  `Papers.arxiv_2609_14285.imageCategoryCofreeDaggerProjHomEquiv`,
  `Papers.arxiv_2609_14285.isEmpty_imageCategory_cofreeDaggerProj_hom`,
  `Papers.arxiv_2609_14285.imageCategoryCofreeDaggerProjHomEquivOfNonempty`,
  `Papers.arxiv_2609_14285.isCofreeOver_cofreeDaggerProj_imageFactor`,
  `Papers.arxiv_2609_14285.strictDaggerIsoCofreeDaggerImageCategory`: explicit hom-set
  description of `Functor.ImageCategory (CofreeDagger.proj B)` and strict dagger isomorphism
  between `CofreeDagger B` and `CofreeDagger (Functor.ImageCategory (CofreeDagger.proj B))`.

## Source correspondence

Formalizes Sections 2 and 3.1 of Pacaud Lemay, *Characterizing (Co)Free Dagger Categories*,
`arXiv:2609.14285`:
- Section 2: `isDagger_inv_of_strictCatIso`,
  `strictDaggerIsoOfStrictCatIso`.
- Section 3 intro (`\label{lemma:cofree-iso}` (i)–(iii)): `cofreeUniqueDaggerIso`,
  `existsUnique_strictDaggerIso_of_isCofreeOver`, `isCofreeOver_of_strictDaggerIso`,
  `isCofreeOver_comp_strictCatIso`, `isCofreeOver_daggerToOp`, `bijective_obj_of_isCofreeOver`,
  `bijectiveObj_of_isCofreeOver`, `isCofreeOver_imageFactor`.
- Section 3.1:
  `isCofreeOver_cofreeDaggerProj`, `cofreeLift_cofreeDaggerProj`,
  `cofreeLift_cofreeDaggerProj_obj`, `cofreeLift_cofreeDaggerProj_map`,
  `strictDaggerIsoOfIsCofreeOver_inv_eq`,
  `strictDaggerIsoOfIsCofreeOver_eq_cofreeUniqueDaggerIso`,
  `cofreeDagger_lift_comp_cofreeLift_proj`, `cofreeLift_proj_comp_cofreeDagger_lift`,
  `exists_strictDaggerIso_cofreeDagger_of_isCofreeOver`, `isCofree_iff_exists_strictDaggerIso`,
  `cofreeObjEquiv`, `cofreeBaseObjEquiv`, `nonempty_objEquiv_of_isCofreeOver`,
  `nonempty_equiv_of_isCofreeOver`, `instBijectiveObjCofreeDaggerProj`,
  `imageMorphism_cofreeDaggerProj_iff`, `imageCategoryCofreeDaggerProjHomEquiv`,
  `isEmpty_imageCategory_cofreeDaggerProj_hom`, `imageCategoryCofreeDaggerProjHomEquivOfNonempty`,
  `isCofreeOver_cofreeDaggerProj_imageFactor`, `strictDaggerIsoCofreeDaggerImageCategory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Section 2: Strict Dagger Isomorphisms and Inverse Closure -/

/-- If a strict categorical isomorphism `e : StrictCatIso D₁ D₂` between dagger categories has a
dagger forward functor `e.hom`, then its inverse `e.inv` is automatically a dagger functor. -/
theorem isDagger_inv_of_strictCatIso {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictCatIso D₁ D₂) [e.hom.IsDagger] :
    e.inv.IsDagger :=
  Functor.IsDagger.of_inverse e.hom_inv_id e.inv_hom_id

/-- Promote a `StrictCatIso D₁ D₂` between dagger categories whose forward functor preserves `(·†)`
to a `StrictDaggerIso D₁ D₂`. -/
def strictDaggerIsoOfStrictCatIso {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictCatIso D₁ D₂)
    [he : e.hom.IsDagger] : StrictDaggerIso D₁ D₂ where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id
  isDagger_hom := he

/-- Forward functor of `strictDaggerIsoOfStrictCatIso`. -/
@[simp]
theorem strictDaggerIsoOfStrictCatIso_hom {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictCatIso D₁ D₂) [e.hom.IsDagger] :
    (strictDaggerIsoOfStrictCatIso e).hom = e.hom := by rfl

/-- Inverse functor of `strictDaggerIsoOfStrictCatIso`. -/
@[simp]
theorem strictDaggerIsoOfStrictCatIso_inv {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictCatIso D₁ D₂) [e.hom.IsDagger] :
    (strictDaggerIsoOfStrictCatIso e).inv = e.inv := by rfl

/-- Recovering `e` via `toStrictCatIso` from `strictDaggerIsoOfStrictCatIso e`. -/
@[simp]
theorem strictDaggerIsoOfStrictCatIso_toStrictCatIso {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictCatIso D₁ D₂) [e.hom.IsDagger] :
    (strictDaggerIsoOfStrictCatIso e).toStrictCatIso = e := by ext <;> simp

/-! ### 2. Section 3 Intro: Uniqueness, Invariance, Opposite Base, and Image Base -/

/-- Canonical strict dagger isomorphism between two cofree dagger categories `(D₁, †, E₁)` and
`(D₂, †, E₂)` over the same base category `B`. -/
noncomputable def cofreeUniqueDaggerIso {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] {B : Type u₃} [Category.{v₃} B]
    {E₁ : D₁ ⥤ B} (hE₁ : IsCofreeOver E₁) {E₂ : D₂ ⥤ B} (hE₂ : IsCofreeOver E₂) :
    StrictDaggerIso D₁ D₂ where
  hom := cofreeLift hE₂ E₁
  inv := cofreeLift hE₁ E₂
  hom_inv_id := by
    have h1 : cofreeLift hE₂ E₁ ⋙ cofreeLift hE₁ E₂ = cofreeLift hE₁ E₁ := by
      apply cofreeLift_unique
      rw [Functor.assoc, cofreeLift_spec, cofreeLift_spec]
    have h2 : (𝟭 D₁ : D₁ ⥤ D₁) = cofreeLift hE₁ E₁ :=
      cofreeLift_unique hE₁ (𝟭 D₁) (Functor.id_comp E₁)
    exact h1.trans h2.symm
  inv_hom_id := by
    have h1 : cofreeLift hE₁ E₂ ⋙ cofreeLift hE₂ E₁ = cofreeLift hE₂ E₂ := by
      apply cofreeLift_unique
      rw [Functor.assoc, cofreeLift_spec, cofreeLift_spec]
    have h2 : (𝟭 D₂ : D₂ ⥤ D₂) = cofreeLift hE₂ E₂ :=
      cofreeLift_unique hE₂ (𝟭 D₂) (Functor.id_comp E₂)
    exact h1.trans h2.symm
  isDagger_hom := cofreeLift_isDagger hE₂ E₁

/-- Forward functor of `cofreeUniqueDaggerIso`. -/
@[simp]
theorem cofreeUniqueDaggerIso_hom {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] {B : Type u₃} [Category.{v₃} B]
    {E₁ : D₁ ⥤ B} (hE₁ : IsCofreeOver E₁) {E₂ : D₂ ⥤ B} (hE₂ : IsCofreeOver E₂) :
    (cofreeUniqueDaggerIso hE₁ hE₂).hom = cofreeLift hE₂ E₁ := by rfl

/-- Inverse functor of `cofreeUniqueDaggerIso`. -/
@[simp]
theorem cofreeUniqueDaggerIso_inv {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] {B : Type u₃} [Category.{v₃} B]
    {E₁ : D₁ ⥤ B} (hE₁ : IsCofreeOver E₁) {E₂ : D₂ ⥤ B} (hE₂ : IsCofreeOver E₂) :
    (cofreeUniqueDaggerIso hE₁ hE₂).inv = cofreeLift hE₁ E₂ := by rfl

/-- Compatibility of `cofreeUniqueDaggerIso` with the cofree projections to `B`. -/
theorem cofreeUniqueDaggerIso_hom_comp {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] {B : Type u₃} [Category.{v₃} B]
    {E₁ : D₁ ⥤ B} (hE₁ : IsCofreeOver E₁) {E₂ : D₂ ⥤ B} (hE₂ : IsCofreeOver E₂) :
    (cofreeUniqueDaggerIso hE₁ hE₂).hom ⋙ E₂ = E₁ :=
  cofreeLift_spec hE₂ E₁

/-- Given two cofree dagger categories `(D₁, †, E₁)` and `(D₂, †, E₂)` over `B`, there exists a
unique strict dagger isomorphism `e : StrictDaggerIso D₁ D₂` satisfying `e.hom ⋙ E₂ = E₁`. -/
theorem existsUnique_strictDaggerIso_of_isCofreeOver
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] {B : Type u₃} [Category.{v₃} B]
    {E₁ : D₁ ⥤ B} (hE₁ : IsCofreeOver E₁) {E₂ : D₂ ⥤ B} (hE₂ : IsCofreeOver E₂) :
    ∃! e : StrictDaggerIso D₁ D₂, e.hom ⋙ E₂ = E₁ := by
  refine ⟨cofreeUniqueDaggerIso hE₁ hE₂, cofreeLift_spec hE₂ E₁, ?_⟩
  rintro e he
  have he_hom_dag : e.hom.IsDagger := e.isDagger_hom
  have he_inv_dag : e.inv.IsDagger := e.inv_isDagger
  have h_hom : e.hom = cofreeLift hE₂ E₁ := cofreeLift_unique hE₂ e.hom he
  have he_inv : e.inv ⋙ E₁ = E₂ := by
    rw [← he, ← Functor.assoc, e.inv_hom_id, Functor.id_comp]
  have h_inv : e.inv = cofreeLift hE₁ E₂ := cofreeLift_unique hE₁ e.inv he_inv
  exact StrictDaggerIso.ext h_hom h_inv

/-- If `(D₁, †, E₁)` is cofree over `B` and `e : StrictDaggerIso D₁ D₂`, then `(D₂, †, e.inv ⋙ E₁)`
is cofree over `B`. -/
theorem isCofreeOver_of_strictDaggerIso {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] {B : Type u₃} [Category.{v₃} B]
    {E₁ : D₁ ⥤ B} (hE₁ : IsCofreeOver E₁) (e : StrictDaggerIso D₁ D₂) :
    IsCofreeOver (e.inv ⋙ E₁) := by
  rw [isCofreeOver_iff, isCofreeOverAt_iff]
  intro C _ F
  have he_hom_dag : e.hom.IsDagger := e.isDagger_hom
  have he_inv_dag : e.inv.IsDagger := e.inv_isDagger
  refine ⟨cofreeLift hE₁ F ⋙ e.hom, ⟨inferInstance, ?_⟩, ?_⟩
  · rw [Functor.assoc, ← Functor.assoc e.hom, e.hom_inv_id, Functor.id_comp, cofreeLift_spec]
  · rintro G ⟨hG_dag, hGE⟩
    have h_inv : G ⋙ e.inv = cofreeLift hE₁ F :=
      cofreeLift_unique hE₁ (G ⋙ e.inv) (by rw [Functor.assoc, hGE])
    calc
      G = G ⋙ 𝟭 D₂ := (Functor.comp_id G).symm
      _ = G ⋙ (e.inv ⋙ e.hom) := by rw [e.inv_hom_id]
      _ = (G ⋙ e.inv) ⋙ e.hom := (Functor.assoc G e.inv e.hom).symm
      _ = cofreeLift hE₁ F ⋙ e.hom := by rw [h_inv]

/-- If `(D, †, E)` is cofree over `B` and `e : StrictCatIso B B₂`, then `(D, †, E ⋙ e.hom)` is
cofree over `B₂`. -/
theorem isCofreeOver_comp_strictCatIso {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {B₂ : Type u₃} [Category.{v₃} B₂]
    {E : D ⥤ B} (hE : IsCofreeOver E) (e : StrictCatIso B B₂) :
    IsCofreeOver (E ⋙ e.hom) := by
  rw [isCofreeOver_iff, isCofreeOverAt_iff]
  intro C _ F
  refine ⟨cofreeLift hE (F ⋙ e.inv), ⟨cofreeLift_isDagger hE (F ⋙ e.inv), ?_⟩, ?_⟩
  · rw [← Functor.assoc, cofreeLift_spec, Functor.assoc, e.inv_hom_id, Functor.comp_id]
  · rintro G ⟨hG_dag, hGE⟩
    apply cofreeLift_unique hE G
    calc
      G ⋙ E = G ⋙ (E ⋙ 𝟭 B) := by rw [Functor.comp_id]
      _ = G ⋙ (E ⋙ (e.hom ⋙ e.inv)) := by rw [e.hom_inv_id]
      _ = (G ⋙ (E ⋙ e.hom)) ⋙ e.inv := by rw [Functor.assoc, Functor.assoc]
      _ = F ⋙ e.inv := by rw [hGE]

/-- If `(D, †, E)` is cofree over `B`, then `(D, †, E.daggerToOp)` is cofree over `Bᵒᵖ`. -/
theorem isCofreeOver_daggerToOp {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    IsCofreeOver E.daggerToOp := by
  rw [isCofreeOver_iff, isCofreeOverAt_iff]
  intro C _ F
  refine ⟨DaggerCategory.daggerFunctor C ⋙ cofreeLift hE F.leftOp, ⟨inferInstance, ?_⟩, ?_⟩
  · exact Functor.comp_daggerToOp_leftOp (cofreeLift_spec hE F.leftOp)
  · rintro G ⟨hG_dag, hGE⟩
    have hcomp_eq : (DaggerCategory.daggerOppositeFunctor C ⋙ G) ⋙ E = F.leftOp := by
      have hleft : (G ⋙ E.daggerToOp).leftOp = F.leftOp := congrArg Functor.leftOp hGE
      refine Eq.trans ?_ hleft
      refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq <| by
        change E.map (G.map f.unop†) = (E.map (G.map f.unop)†).op.unop
        rw [hG_dag.map_dagger]
        rfl
    have h_lift : DaggerCategory.daggerOppositeFunctor C ⋙ G = cofreeLift hE F.leftOp :=
      cofreeLift_unique hE (DaggerCategory.daggerOppositeFunctor C ⋙ G) hcomp_eq
    calc
      G = 𝟭 C ⋙ G := (Functor.id_comp G).symm
      _ = (DaggerCategory.daggerFunctor C ⋙ DaggerCategory.daggerOppositeFunctor C) ⋙ G := by
        rw [DaggerCategory.daggerFunctor_comp_daggerOppositeFunctor]
      _ = DaggerCategory.daggerFunctor C ⋙ (DaggerCategory.daggerOppositeFunctor C ⋙ G) :=
        Functor.assoc _ _ _
      _ = DaggerCategory.daggerFunctor C ⋙ cofreeLift hE F.leftOp := by rw [h_lift]

/-- If `(D, †, E)` is a cofree dagger category over `B`, then `E` is bijective on objects. -/
theorem bijective_obj_of_isCofreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    Function.Bijective E.obj := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b ↦ (strictDaggerIsoOfIsCofreeOver hE).inv.obj ⟨b⟩, fun X ↦ ?_, fun b ↦ ?_⟩
  · dsimp only
    have hhom : (strictDaggerIsoOfIsCofreeOver hE).hom.obj X = ⟨E.obj X⟩ := by
      rw [strictDaggerIsoOfIsCofreeOver_hom, CofreeDagger.lift_obj]
    rw [← hhom]
    exact (strictDaggerIsoOfIsCofreeOver hE).inv_hom_obj X
  · have hcomp := Functor.congr_obj (strictDaggerIsoOfIsCofreeOver_inv_comp hE) ⟨b⟩
    exact hcomp.trans (CofreeDagger.proj_obj ⟨b⟩)

/-- A cofree projection functor `E : D ⥤ B` satisfies `Functor.BijectiveObj`. -/
theorem bijectiveObj_of_isCofreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    E.BijectiveObj :=
  ⟨bijective_obj_of_isCofreeOver hE⟩

/-- If `(D, †, E)` is cofree over `B`, then `(D, †, E.imageFactor)` is cofree over
`E.ImageCategory`. -/
theorem isCofreeOver_imageFactor {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ : E.BijectiveObj := bijectiveObj_of_isCofreeOver hE
    IsCofreeOver E.imageFactor := by
  intro _
  rw [isCofreeOver_iff, isCofreeOverAt_iff]
  intro C _ F
  refine ⟨cofreeLift hE (F ⋙ E.imageIncl), ⟨cofreeLift_isDagger hE (F ⋙ E.imageIncl), ?_⟩, ?_⟩
  · have hGE : cofreeLift hE (F ⋙ E.imageIncl) ⋙ E = F ⋙ E.imageIncl :=
      cofreeLift_spec hE (F ⋙ E.imageIncl)
    refine CategoryTheory.Functor.ext (fun X ↦ WideSubcategory.ext ?_) fun X Y f ↦
        WideSubcategory.hom_ext E.imageMorphism ?_
    · simpa only [Functor.comp_obj, Functor.imageFactor_obj, Functor.imageIncl_obj] using
        Functor.congr_obj hGE X
    · have hmap := Functor.congr_hom hGE f
      have heq_hom : ∀ {A B' : E.ImageCategory} (h : A = B'),
          (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := fun h ↦ by
        cases h; rfl
      simp only [Functor.comp_obj, Functor.comp_map, Functor.imageIncl_map] at hmap
      rw [Functor.comp_map, Functor.imageFactor_map_hom, WideSubcategory.comp_def,
        WideSubcategory.comp_def, heq_hom, heq_hom]
      exact hmap
  · rintro G ⟨hG_dag, hGF⟩
    apply cofreeLift_unique hE G
    calc
      G ⋙ E = G ⋙ (E.imageFactor ⋙ E.imageIncl) := by
        rw [Functor.imageFactor_comp_imageIncl]
      _ = (G ⋙ E.imageFactor) ⋙ E.imageIncl := (Functor.assoc _ _ _).symm
      _ = F ⋙ E.imageIncl := by rw [hGF]

/-! ### 3. Section 3.1: Canonical Construction and Object/Image Lemmas -/

/-- `(CofreeDagger B, †, CofreeDagger.proj B)` is a cofree dagger category over `B`. -/
theorem isCofreeOver_cofreeDaggerProj (B : Type u) [Category.{v} B] :
    IsCofreeOver (CofreeDagger.proj B) := by
  rw [isCofreeOver_iff, isCofreeOverAt_iff]
  intro C _ F
  exact ⟨CofreeDagger.lift F, ⟨CofreeDagger.lift_isDagger F, CofreeDagger.lift_spec F⟩,
    fun G ⟨hG_dag, hGE⟩ ↦ CofreeDagger.lift_unique G hGE⟩

/-- The abstract cofree lift along `CofreeDagger.proj B` agrees with `CofreeDagger.lift`. -/
@[simp]
theorem cofreeLift_cofreeDaggerProj {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ B) :
    cofreeLift (isCofreeOver_cofreeDaggerProj B) F = CofreeDagger.lift F :=
  CofreeDagger.lift_unique (cofreeLift (isCofreeOver_cofreeDaggerProj B) F)
    (cofreeLift_spec (isCofreeOver_cofreeDaggerProj B) F)

/-- Object action of the canonical cofree lift along `CofreeDagger.proj B`. -/
theorem cofreeLift_cofreeDaggerProj_obj {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ B) (X : C) :
    (cofreeLift (isCofreeOver_cofreeDaggerProj B) F).obj X = ⟨F.obj X⟩ := by
  simp

/-- Morphism action of the canonical cofree lift along `CofreeDagger.proj B`, sending `f` to the
pair `(F.map f, F.map f†)` up to object transport. -/
theorem cofreeLift_cofreeDaggerProj_map {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ B) {X Y : C} (f : X ⟶ Y) :
    (cofreeLift (isCofreeOver_cofreeDaggerProj B) F).map f =
      eqToHom (cofreeLift_cofreeDaggerProj_obj F X) ≫
        (⟨F.map f, F.map f†⟩ : (⟨F.obj X⟩ : CofreeDagger B) ⟶ ⟨F.obj Y⟩) ≫
        eqToHom (cofreeLift_cofreeDaggerProj_obj F Y).symm := by
  rw [Functor.congr_hom (cofreeLift_cofreeDaggerProj F) f]
  rfl

/-- The inverse functor of `strictDaggerIsoOfIsCofreeOver hE` is
`cofreeLift hE (CofreeDagger.proj B)`. -/
@[simp]
theorem strictDaggerIsoOfIsCofreeOver_inv_eq {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    (strictDaggerIsoOfIsCofreeOver hE).inv = cofreeLift hE (CofreeDagger.proj B) := by
  have hinv_dag : (strictDaggerIsoOfIsCofreeOver hE).inv.IsDagger :=
    (strictDaggerIsoOfIsCofreeOver hE).inv_isDagger
  exact cofreeLift_unique hE (strictDaggerIsoOfIsCofreeOver hE).inv
    (strictDaggerIsoOfIsCofreeOver_inv_comp hE)

/-- `strictDaggerIsoOfIsCofreeOver hE` coincides with the canonical uniqueness isomorphism
`cofreeUniqueDaggerIso hE (isCofreeOver_cofreeDaggerProj B)`. -/
theorem strictDaggerIsoOfIsCofreeOver_eq_cofreeUniqueDaggerIso
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    strictDaggerIsoOfIsCofreeOver hE =
      cofreeUniqueDaggerIso hE (isCofreeOver_cofreeDaggerProj B) := by
  ext <;> simp

/-- Explicit left inverse identity `CofreeDagger.lift E ⋙ cofreeLift hE (CofreeDagger.proj B) =
𝟭 D` for a cofree dagger category `(D, †, E)` over `B`. -/
theorem cofreeDagger_lift_comp_cofreeLift_proj {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    CofreeDagger.lift E ⋙ cofreeLift hE (CofreeDagger.proj B) = 𝟭 D := by
  rw [← strictDaggerIsoOfIsCofreeOver_hom hE, ← strictDaggerIsoOfIsCofreeOver_inv_eq hE]
  exact (strictDaggerIsoOfIsCofreeOver hE).hom_inv_id

/-- Explicit right inverse identity `cofreeLift hE (CofreeDagger.proj B) ⋙ CofreeDagger.lift E =
𝟭 (CofreeDagger B)` for a cofree dagger category `(D, †, E)` over `B`. -/
theorem cofreeLift_proj_comp_cofreeDagger_lift {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    cofreeLift hE (CofreeDagger.proj B) ⋙ CofreeDagger.lift E = 𝟭 (CofreeDagger B) := by
  rw [← strictDaggerIsoOfIsCofreeOver_hom hE, ← strictDaggerIsoOfIsCofreeOver_inv_eq hE]
  exact (strictDaggerIsoOfIsCofreeOver hE).inv_hom_id

/-- Explicit strict dagger isomorphism `(D, †) ≅ (CofreeDagger B, †)` with forward functor
`CofreeDagger.lift E` and inverse functor `cofreeLift hE (CofreeDagger.proj B)`. -/
theorem exists_strictDaggerIso_cofreeDagger_of_isCofreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    ∃ e : StrictDaggerIso D (CofreeDagger B),
      e.hom = CofreeDagger.lift E ∧ e.inv = cofreeLift hE (CofreeDagger.proj B) :=
  ⟨strictDaggerIsoOfIsCofreeOver hE, strictDaggerIsoOfIsCofreeOver_hom hE,
    strictDaggerIsoOfIsCofreeOver_inv_eq hE⟩

/-- A dagger category `(D, †)` is cofree if and only if it is strictly dagger isomorphic to
`CofreeDagger B` for some category `B`. -/
theorem isCofree_iff_exists_strictDaggerIso {D : Type u} [DaggerCategory.{v} D] :
    IsCofree D ↔
      ∃ (B : Type u) (_ : Category.{v} B), Nonempty (StrictDaggerIso D (CofreeDagger B)) := by
  rw [isCofree_iff]
  constructor
  · rintro ⟨B, _, E, hE⟩
    exact ⟨B, _, ⟨strictDaggerIsoOfIsCofreeOver hE⟩⟩
  · rintro ⟨B, _, ⟨e⟩⟩
    exact ⟨B, _, e.symm.inv ⋙ CofreeDagger.proj B,
      isCofreeOver_of_strictDaggerIso (isCofreeOver_cofreeDaggerProj B) e.symm⟩

/-- Object-level equivalence `D ≃ B` induced by a cofree projection `E : D ⥤ B`. -/
noncomputable def cofreeObjEquiv {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) : D ≃ B where
  toFun := E.obj
  invFun b := (strictDaggerIsoOfIsCofreeOver hE).inv.obj ⟨b⟩
  left_inv X := by
    dsimp only
    have hhom : (strictDaggerIsoOfIsCofreeOver hE).hom.obj X = ⟨E.obj X⟩ := by
      rw [strictDaggerIsoOfIsCofreeOver_hom, CofreeDagger.lift_obj]
    rw [← hhom]
    exact (strictDaggerIsoOfIsCofreeOver hE).inv_hom_obj X
  right_inv b := by
    have hcomp := Functor.congr_obj (strictDaggerIsoOfIsCofreeOver_inv_comp hE) ⟨b⟩
    exact hcomp.trans (CofreeDagger.proj_obj ⟨b⟩)

/-- Forward evaluation of `cofreeObjEquiv`. -/
@[simp, grind =]
theorem cofreeObjEquiv_apply {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) (X : D) :
    cofreeObjEquiv hE X = E.obj X := by rfl

/-- Inverse evaluation of `cofreeObjEquiv`. -/
@[simp, grind =]
theorem cofreeObjEquiv_symm_apply {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) (b : B) :
    (cofreeObjEquiv hE).symm b = (strictDaggerIsoOfIsCofreeOver hE).inv.obj ⟨b⟩ := by rfl

/-- Object-level equivalence `D ≃ B` witness for any cofree dagger category `(D, †, E)` over
`B`. -/
theorem nonempty_objEquiv_of_isCofreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {E : D ⥤ B} (hE : IsCofreeOver E) :
    Nonempty (D ≃ B) :=
  ⟨cofreeObjEquiv hE⟩

/-- Object-level equivalence `B₁ ≃ B₂` between any two base categories over which `(D, †)` is
cofree. -/
noncomputable def cofreeBaseObjEquiv {D : Type u₁} [DaggerCategory.{v₁} D]
    {B₁ : Type u₂} [Category.{v₂} B₁] {E₁ : D ⥤ B₁} (hE₁ : IsCofreeOver E₁)
    {B₂ : Type u₃} [Category.{v₃} B₂] {E₂ : D ⥤ B₂} (hE₂ : IsCofreeOver E₂) : B₁ ≃ B₂ :=
  (cofreeObjEquiv hE₁).symm.trans (cofreeObjEquiv hE₂)

/-- Forward evaluation of `cofreeBaseObjEquiv`. -/
@[simp]
theorem cofreeBaseObjEquiv_apply {D : Type u₁} [DaggerCategory.{v₁} D]
    {B₁ : Type u₂} [Category.{v₂} B₁] {E₁ : D ⥤ B₁} (hE₁ : IsCofreeOver E₁)
    {B₂ : Type u₃} [Category.{v₃} B₂] {E₂ : D ⥤ B₂} (hE₂ : IsCofreeOver E₂) (b : B₁) :
    cofreeBaseObjEquiv hE₁ hE₂ b = cofreeObjEquiv hE₂ ((cofreeObjEquiv hE₁).symm b) := by rfl

/-- Inverse evaluation of `cofreeBaseObjEquiv`. -/
@[simp]
theorem cofreeBaseObjEquiv_symm_apply {D : Type u₁} [DaggerCategory.{v₁} D]
    {B₁ : Type u₂} [Category.{v₂} B₁] {E₁ : D ⥤ B₁} (hE₁ : IsCofreeOver E₁)
    {B₂ : Type u₃} [Category.{v₃} B₂] {E₂ : D ⥤ B₂} (hE₂ : IsCofreeOver E₂) (b : B₂) :
    (cofreeBaseObjEquiv hE₁ hE₂).symm b =
      cofreeObjEquiv hE₁ ((cofreeObjEquiv hE₂).symm b) := by rfl

/-- Existence of an object-level equivalence `B₁ ≃ B₂` whenever `(D, †)` is cofree over both
`B₁` and `B₂`. -/
theorem nonempty_equiv_of_isCofreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B₁ : Type u₂} [Category.{v₂} B₁] {E₁ : D ⥤ B₁} (hE₁ : IsCofreeOver E₁)
    {B₂ : Type u₃} [Category.{v₃} B₂] {E₂ : D ⥤ B₂} (hE₂ : IsCofreeOver E₂) :
    Nonempty (B₁ ≃ B₂) :=
  ⟨cofreeBaseObjEquiv hE₁ hE₂⟩

/-- `CofreeDagger.proj B` is bijective on objects. -/
scoped instance instBijectiveObjCofreeDaggerProj (B : Type u) [Category.{v} B] :
    (CofreeDagger.proj B).BijectiveObj where
  bijective_obj :=
    Function.bijective_iff_has_inverse.mpr
      ⟨CofreeDagger.mk, fun ⟨x⟩ ↦ congrArg CofreeDagger.mk (CofreeDagger.proj_obj ⟨x⟩),
        fun x ↦ CofreeDagger.proj_obj ⟨x⟩⟩

/-- A morphism `f : X ⟶ Y` in `B` lies in the image of `CofreeDagger.proj B` if and only if
there exists a backward morphism `Y ⟶ X`. -/
@[simp]
theorem imageMorphism_cofreeDaggerProj_iff {B : Type u} [Category.{v} B] {X Y : B}
    (f : X ⟶ Y) :
    (CofreeDagger.proj B).imageMorphism f ↔ Nonempty (Y ⟶ X) := by
  refine (Functor.imageMorphism_iff_of_bijective (CofreeDagger.proj B) (X' := ⟨X⟩)
    (Y' := ⟨Y⟩) (g := f)).trans ?_
  constructor
  · rintro ⟨p, _⟩
    exact ⟨p.snd⟩
  · rintro ⟨g⟩
    exact ⟨⟨f, g⟩, rfl⟩

/-- Explicit equivalence between morphisms `(⟨A⟩ ⟶ ⟨B'⟩)` in `Im[CofreeDagger.proj B]` and
morphisms `f : A ⟶ B'` for which `B' ⟶ A` is nonempty. -/
def imageCategoryCofreeDaggerProjHomEquiv {B : Type u} [Category.{v} B] (A B' : B) :
    ((⟨A⟩ : Functor.ImageCategory (CofreeDagger.proj B)) ⟶ ⟨B'⟩) ≃
      Subtype (Function.const (A ⟶ B') (Nonempty (B' ⟶ A))) where
  toFun f := ⟨f.hom, (imageMorphism_cofreeDaggerProj_iff f.hom).mp f.property⟩
  invFun f := ⟨f.1, (imageMorphism_cofreeDaggerProj_iff f.1).mpr f.2⟩
  left_inv _ := WideSubcategory.hom_ext (CofreeDagger.proj B).imageMorphism rfl
  right_inv _ := Subtype.ext rfl

/-- Underlying morphism of `imageCategoryCofreeDaggerProjHomEquiv A B' f`. -/
@[simp, grind =]
theorem imageCategoryCofreeDaggerProjHomEquiv_coe {B : Type u} [Category.{v} B] (A B' : B)
    (f : (⟨A⟩ : Functor.ImageCategory (CofreeDagger.proj B)) ⟶ ⟨B'⟩) :
    ((imageCategoryCofreeDaggerProjHomEquiv A B' f :
      Subtype (Function.const (A ⟶ B') (Nonempty (B' ⟶ A)))) : A ⟶ B') = f.hom := by rfl

/-- Underlying morphism of `(imageCategoryCofreeDaggerProjHomEquiv A B').symm f`. -/
@[simp, grind =]
theorem imageCategoryCofreeDaggerProjHomEquiv_symm_hom {B : Type u} [Category.{v} B]
    (A B' : B) (f : Subtype (Function.const (A ⟶ B') (Nonempty (B' ⟶ A)))) :
    ((imageCategoryCofreeDaggerProjHomEquiv A B').symm f).hom = f.1 := by rfl

/-- When `B' ⟶ A` is empty, the hom-set `(⟨A⟩ ⟶ ⟨B'⟩)` in `Im[CofreeDagger.proj B]` is
empty. -/
theorem isEmpty_imageCategory_cofreeDaggerProj_hom {B : Type u} [Category.{v} B] (A B' : B)
    (h : IsEmpty (B' ⟶ A)) :
    IsEmpty ((⟨A⟩ : Functor.ImageCategory (CofreeDagger.proj B)) ⟶ ⟨B'⟩) :=
  ⟨fun f ↦ (imageMorphism_cofreeDaggerProj_iff f.hom).mp f.property |>.elim h.false⟩

/-- When `B' ⟶ A` is nonempty, morphisms `(⟨A⟩ ⟶ ⟨B'⟩)` in `Im[CofreeDagger.proj B]` are
in bijection with `A ⟶ B'`. -/
def imageCategoryCofreeDaggerProjHomEquivOfNonempty {B : Type u} [Category.{v} B]
    (A B' : B) (h : Nonempty (B' ⟶ A)) :
    ((⟨A⟩ : Functor.ImageCategory (CofreeDagger.proj B)) ⟶ ⟨B'⟩) ≃ (A ⟶ B') where
  toFun f := f.hom
  invFun f := ⟨f, (imageMorphism_cofreeDaggerProj_iff f).mpr h⟩
  left_inv _ := WideSubcategory.hom_ext (CofreeDagger.proj B).imageMorphism rfl
  right_inv _ := rfl

/-- Forward evaluation of `imageCategoryCofreeDaggerProjHomEquivOfNonempty`. -/
@[simp, grind =]
theorem imageCategoryCofreeDaggerProjHomEquivOfNonempty_apply {B : Type u} [Category.{v} B]
    (A B' : B) (h : Nonempty (B' ⟶ A))
    (f : (⟨A⟩ : Functor.ImageCategory (CofreeDagger.proj B)) ⟶ ⟨B'⟩) :
    imageCategoryCofreeDaggerProjHomEquivOfNonempty A B' h f = f.hom := by rfl

/-- Inverse evaluation of `imageCategoryCofreeDaggerProjHomEquivOfNonempty`. -/
@[simp, grind =]
theorem imageCategoryCofreeDaggerProjHomEquivOfNonempty_symm_hom {B : Type u} [Category.{v} B]
    (A B' : B) (h : Nonempty (B' ⟶ A)) (f : A ⟶ B') :
    ((imageCategoryCofreeDaggerProjHomEquivOfNonempty A B' h).symm f).hom = f := by rfl

/-- `(CofreeDagger B, †)` is cofree over `Functor.ImageCategory (CofreeDagger.proj B)` via
`(CofreeDagger.proj B).imageFactor`. -/
theorem isCofreeOver_cofreeDaggerProj_imageFactor (B : Type u) [Category.{v} B] :
    IsCofreeOver (CofreeDagger.proj B).imageFactor :=
  isCofreeOver_imageFactor (isCofreeOver_cofreeDaggerProj B)

/-- Explicit strict dagger isomorphism `(CofreeDagger B, †) ≅ (CofreeDagger Im[proj B], †)`
identifying `⟨a⟩ ↔ ⟨⟨a⟩⟩` on objects and preserving forward/backward morphism pairs. -/
@[expose]
def strictDaggerIsoCofreeDaggerImageCategory (B : Type u) [Category.{v} B] :
    StrictDaggerIso (CofreeDagger B)
      (CofreeDagger (Functor.ImageCategory (CofreeDagger.proj B))) where
  hom := CofreeDagger.lift (CofreeDagger.proj B).imageFactor
  inv := CofreeDagger.map (CofreeDagger.proj B).imageIncl
  hom_inv_id := Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq <| by
    apply CofreeDagger.hom_ext <;> rfl
  inv_hom_id := Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq <| by
    apply CofreeDagger.hom_ext <;>
      apply WideSubcategory.hom_ext (CofreeDagger.proj B).imageMorphism <;> rfl
  isDagger_hom := CofreeDagger.lift_isDagger (CofreeDagger.proj B).imageFactor

/-- Forward functor of `strictDaggerIsoCofreeDaggerImageCategory`. -/
@[simp]
theorem strictDaggerIsoCofreeDaggerImageCategory_hom (B : Type u) [Category.{v} B] :
    (strictDaggerIsoCofreeDaggerImageCategory B).hom =
      CofreeDagger.lift (CofreeDagger.proj B).imageFactor := by rfl

/-- Inverse functor of `strictDaggerIsoCofreeDaggerImageCategory`. -/
@[simp]
theorem strictDaggerIsoCofreeDaggerImageCategory_inv (B : Type u) [Category.{v} B] :
    (strictDaggerIsoCofreeDaggerImageCategory B).inv =
      CofreeDagger.map (CofreeDagger.proj B).imageIncl := by rfl

/-- Forward object action of `strictDaggerIsoCofreeDaggerImageCategory` sends `⟨a⟩` to
`⟨⟨a⟩⟩`. -/
theorem strictDaggerIsoCofreeDaggerImageCategory_hom_obj {B : Type u} [Category.{v} B] (a : B) :
    (strictDaggerIsoCofreeDaggerImageCategory B).hom.obj ⟨a⟩ = ⟨⟨a⟩⟩ := by rfl

/-- Inverse object action of `strictDaggerIsoCofreeDaggerImageCategory` sends `⟨⟨a⟩⟩` to
`⟨a⟩`. -/
theorem strictDaggerIsoCofreeDaggerImageCategory_inv_obj {B : Type u} [Category.{v} B] (a : B) :
    (strictDaggerIsoCofreeDaggerImageCategory B).inv.obj ⟨⟨a⟩⟩ = ⟨a⟩ := by rfl

/-- Forward morphism action of `strictDaggerIsoCofreeDaggerImageCategory` preserves the
forward component of a pair. -/
theorem strictDaggerIsoCofreeDaggerImageCategory_hom_map_fst {B : Type u} [Category.{v} B]
    {X Y : CofreeDagger B} (p : X ⟶ Y) :
    ((strictDaggerIsoCofreeDaggerImageCategory B).hom.map p).fst.hom = p.fst := by rfl

/-- Forward morphism action of `strictDaggerIsoCofreeDaggerImageCategory` preserves the
backward component of a pair. -/
theorem strictDaggerIsoCofreeDaggerImageCategory_hom_map_snd {B : Type u} [Category.{v} B]
    {X Y : CofreeDagger B} (p : X ⟶ Y) :
    ((strictDaggerIsoCofreeDaggerImageCategory B).hom.map p).snd.hom = p.snd := by rfl

/-- Inverse morphism action of `strictDaggerIsoCofreeDaggerImageCategory` extracts the
forward component of a pair. -/
theorem strictDaggerIsoCofreeDaggerImageCategory_inv_map_fst {B : Type u} [Category.{v} B]
    {X Y : CofreeDagger (Functor.ImageCategory (CofreeDagger.proj B))} (q : X ⟶ Y) :
    ((strictDaggerIsoCofreeDaggerImageCategory B).inv.map q).fst = q.fst.hom := by rfl

/-- Inverse morphism action of `strictDaggerIsoCofreeDaggerImageCategory` extracts the
backward component of a pair. -/
theorem strictDaggerIsoCofreeDaggerImageCategory_inv_map_snd {B : Type u} [Category.{v} B]
    {X Y : CofreeDagger (Functor.ImageCategory (CofreeDagger.proj B))} (q : X ⟶ Y) :
    ((strictDaggerIsoCofreeDaggerImageCategory B).inv.map q).snd = q.snd.hom := by rfl

end Papers.arxiv_2609_14285
