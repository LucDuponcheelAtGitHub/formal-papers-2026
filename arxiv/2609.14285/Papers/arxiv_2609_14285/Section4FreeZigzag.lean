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
# Section 4.1: Free Dagger Categories and Canonical ZigZag Construction

This module formalizes the Section 4 introduction and Section 4.1 of Pacaud Lemay,
*Characterizing (Co)Free Dagger Categories* (`arXiv:2609.14285`), establishing uniqueness and
invariance properties of free dagger categories, canonical zigzag normal forms, object bijections,
faithfulness of base functors, and freeness over the image subcategory.

## Main declarations

* **Uniqueness, transfer, and opposite-base invariance**:
  - `Papers.arxiv_2609_14285.freeUniqueDaggerIso`,
    `Papers.arxiv_2609_14285.comp_freeUniqueDaggerIso_hom`,
    `Papers.arxiv_2609_14285.existsUnique_strictDaggerIso_of_isFreeOver`: uniqueness up to unique
    strict dagger isomorphism of free dagger categories over a fixed base.
  - `Papers.arxiv_2609_14285.isFreeOver_of_strictDaggerIso`,
    `Papers.arxiv_2609_14285.isFreeOver_strictCatIso_inv_comp`,
    `Papers.arxiv_2609_14285.isFreeOver_daggerFromOp`: invariance under strict dagger
    isomorphism, base isomorphism, and opposite base twisting.
* **Canonical zigzag construction, object bijections, normal forms, and image subcategories**:
  - `Papers.arxiv_2609_14285.isFreeOver_zigzagDaggerIncl`,
    `Papers.arxiv_2609_14285.freeExtend_zigzagDaggerIncl`,
    `Papers.arxiv_2609_14285.freeExtend_zigzagDaggerIncl_obj`,
    `Papers.arxiv_2609_14285.freeExtend_zigzagDaggerIncl_map_homMk`,
    `Papers.arxiv_2609_14285.strictDaggerIsoOfIsFreeOver_hom_eq`,
    `Papers.arxiv_2609_14285.strictDaggerIsoOfIsFreeOver_eq_freeUniqueDaggerIso`,
    `Papers.arxiv_2609_14285.isFree_iff_exists_strictDaggerIso`: canonical freeness of
    `ZigzagDagger B` and characterization of freeness via strict dagger isomorphism with
    `ZigzagDagger B`.
  - `Papers.arxiv_2609_14285.bijective_obj_of_isFreeOver`,
    `Papers.arxiv_2609_14285.bijectiveObj_of_isFreeOver`,
    `Papers.arxiv_2609_14285.freeObjEquiv`,
    `Papers.arxiv_2609_14285.freeBaseObjEquiv`,
    `Papers.arxiv_2609_14285.nonempty_equiv_of_isFreeOver`,
    `Papers.arxiv_2609_14285.nonempty_objEquiv_of_isFreeOver`: object bijections between a
    free dagger category and any of its bases.
  - `Papers.arxiv_2609_14285.preZigzag_isNormal_of_norm_length_eq`,
    `Papers.arxiv_2609_14285.zigzagDagger_existsUnique_normalForm`,
    `Papers.arxiv_2609_14285.preZigzag_length_le_of_homMk_eq_of_isNormal`,
    `Papers.arxiv_2609_14285.preZigzag_eq_of_homMk_eq_of_length_eq_of_isNormal`: uniqueness and
    minimal-length characterization of normal forms in `ZigzagDagger B`.
  - `Papers.arxiv_2609_14285.faithful_of_isFreeOver`,
    `Papers.arxiv_2609_14285.imageFactorStrictCatIsoOfIsFreeOver`,
    `Papers.arxiv_2609_14285.isFreeOver_imageIncl_of_isFreeOver`,
    `Papers.arxiv_2609_14285.instBijectiveObjZigzagDaggerIncl`,
    `Papers.arxiv_2609_14285.imageMorphism_zigzagDaggerIncl_iff`,
    `Papers.arxiv_2609_14285.imageFactorZigzagStrictCatIso`,
    `Papers.arxiv_2609_14285.zigzagDaggerStrictDaggerIsoImageIncl`: faithfulness of the base
    functor, strict isomorphism `B ≅ N.ImageCategory`, and freeness over the image subcategory.

## Source correspondence

Formalizes Section 4 (introduction and Section 4.1) of Pacaud Lemay,
*Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`:
- Section 4 intro: `freeUniqueDaggerIso`, `comp_freeUniqueDaggerIso_hom`,
  `existsUnique_strictDaggerIso_of_isFreeOver`, `isFreeOver_of_strictDaggerIso`,
  `isFreeOver_strictCatIso_inv_comp`, `isFreeOver_daggerFromOp`.
- Section 4.1 (`\label{sec:free-canonical}`, and image
  factorization at `main.tex:921–929`): `isFreeOver_zigzagDaggerIncl`,
  `freeExtend_zigzagDaggerIncl`, `freeExtend_zigzagDaggerIncl_obj`,
  `freeExtend_zigzagDaggerIncl_map_homMk`, `strictDaggerIsoOfIsFreeOver_hom_eq`,
  `strictDaggerIsoOfIsFreeOver_eq_freeUniqueDaggerIso`,
  `freeExtend_incl_comp_zigzagDagger_lift`, `zigzagDagger_lift_comp_freeExtend_incl`,
  `exists_strictDaggerIso_zigzagDagger_of_isFreeOver`, `isFree_iff_exists_strictDaggerIso`,
  `bijective_obj_of_isFreeOver`, `bijectiveObj_of_isFreeOver`, `freeObjEquiv`,
  `freeBaseObjEquiv`, `nonempty_equiv_of_isFreeOver`, `nonempty_objEquiv_of_isFreeOver`,
  `preZigzag_isNormal_of_norm_length_eq`, `zigzagDagger_existsUnique_normalForm`,
  `preZigzag_length_le_of_homMk_eq_of_isNormal`,
  `preZigzag_eq_of_homMk_eq_of_length_eq_of_isNormal`, `faithful_of_isFreeOver`,
  `imageFactorStrictCatIsoOfIsFreeOver`, `isFreeOver_imageIncl_of_isFreeOver`,
  `instBijectiveObjZigzagDaggerIncl`, `imageMorphism_zigzagDaggerIncl_iff`,
  `imageFactorZigzagStrictCatIso`, `zigzagDaggerStrictDaggerIsoImageIncl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Uniqueness and Base-Change Lemmas for Free Dagger Categories -/

section FreeInvariance

/-- Any two free dagger categories `(D₁, †, N₁)` and `(D₂, †, N₂)` over the same base `B` are
canonically strictly dagger-isomorphic via `freeExtend hN₁ N₂`. -/
noncomputable def freeUniqueDaggerIso
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂]
    {B : Type u₃} [Category.{v₃} B]
    {N₁ : B ⥤ D₁} {N₂ : B ⥤ D₂}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) :
    StrictDaggerIso D₁ D₂ where
  hom := freeExtend hN₁ N₂
  inv := freeExtend hN₂ N₁
  hom_inv_id := by
    have hcomp_dag : (freeExtend hN₁ N₂ ⋙ freeExtend hN₂ N₁).IsDagger :=
      Functor.IsDagger.comp (freeExtend hN₁ N₂) (freeExtend hN₂ N₁)
    have h₁ : freeExtend hN₁ N₂ ⋙ freeExtend hN₂ N₁ = freeExtend hN₁ N₁ := by
      apply freeExtend_unique hN₁
      rw [← Functor.assoc, freeExtend_spec, freeExtend_spec]
    have h₂ : 𝟭 D₁ = freeExtend hN₁ N₁ :=
      freeExtend_unique hN₁ (𝟭 D₁) (Functor.comp_id N₁)
    exact h₁.trans h₂.symm
  inv_hom_id := by
    have hcomp_dag : (freeExtend hN₂ N₁ ⋙ freeExtend hN₁ N₂).IsDagger :=
      Functor.IsDagger.comp (freeExtend hN₂ N₁) (freeExtend hN₁ N₂)
    have h₁ : freeExtend hN₂ N₁ ⋙ freeExtend hN₁ N₂ = freeExtend hN₂ N₂ := by
      apply freeExtend_unique hN₂
      rw [← Functor.assoc, freeExtend_spec, freeExtend_spec]
    have h₂ : 𝟭 D₂ = freeExtend hN₂ N₂ :=
      freeExtend_unique hN₂ (𝟭 D₂) (Functor.comp_id N₂)
    exact h₁.trans h₂.symm
  isDagger_hom := freeExtend_isDagger hN₁ N₂

/-- Forward functor of `freeUniqueDaggerIso`. -/
@[simp] theorem freeUniqueDaggerIso_hom
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂]
    {B : Type u₃} [Category.{v₃} B]
    {N₁ : B ⥤ D₁} {N₂ : B ⥤ D₂}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) :
    (freeUniqueDaggerIso hN₁ hN₂).hom = freeExtend hN₁ N₂ := by rfl

/-- Inverse functor of `freeUniqueDaggerIso`. -/
@[simp] theorem freeUniqueDaggerIso_inv
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂]
    {B : Type u₃} [Category.{v₃} B]
    {N₁ : B ⥤ D₁} {N₂ : B ⥤ D₂}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) :
    (freeUniqueDaggerIso hN₁ hN₂).inv = freeExtend hN₂ N₁ := by rfl

/-- Compatibility of `freeUniqueDaggerIso` with the base inclusions from `B`. -/
theorem comp_freeUniqueDaggerIso_hom
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂]
    {B : Type u₃} [Category.{v₃} B]
    {N₁ : B ⥤ D₁} {N₂ : B ⥤ D₂}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) :
    N₁ ⋙ (freeUniqueDaggerIso hN₁ hN₂).hom = N₂ :=
  freeExtend_spec hN₁ N₂

/-- Existence and uniqueness of the strict dagger isomorphism commuting with the base functors of
two free dagger categories over `B`. -/
theorem existsUnique_strictDaggerIso_of_isFreeOver
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂]
    {B : Type u₃} [Category.{v₃} B]
    {N₁ : B ⥤ D₁} {N₂ : B ⥤ D₂}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) :
    ∃! e : StrictDaggerIso D₁ D₂, N₁ ⋙ e.hom = N₂ := by
  refine ⟨freeUniqueDaggerIso hN₁ hN₂, freeExtend_spec hN₁ N₂, fun e he ↦ ?_⟩
  have he_hom_dag : e.hom.IsDagger := e.isDagger_hom
  have he_inv_dag : e.inv.IsDagger := e.inv_isDagger
  have hhom : e.hom = freeExtend hN₁ N₂ := freeExtend_unique hN₁ e.hom he
  have hinv_eq : N₂ ⋙ e.inv = N₁ := by
    rw [← he, Functor.assoc, e.hom_inv_id, Functor.comp_id]
  have hinv : e.inv = freeExtend hN₂ N₁ := freeExtend_unique hN₂ e.inv hinv_eq
  exact StrictDaggerIso.ext hhom hinv

/-- Being free over `B` is preserved by postcomposing the base functor with a strict dagger
isomorphism `e : StrictDaggerIso D₁ D₂`. -/
theorem isFreeOver_of_strictDaggerIso
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂]
    {B : Type u₃} [Category.{v₃} B]
    {N₁ : B ⥤ D₁} (hN₁ : IsFreeOver N₁) (e : StrictDaggerIso D₁ D₂) :
    IsFreeOver (N₁ ⋙ e.hom) := by
  rw [isFreeOver_iff, isFreeOverAt_iff]
  intro C _ F
  have he_hom_dag : e.hom.IsDagger := e.isDagger_hom
  have he_inv_dag : e.inv.IsDagger := e.inv_isDagger
  refine ⟨e.inv ⋙ freeExtend hN₁ F, ⟨inferInstance, ?_⟩, ?_⟩
  · rw [Functor.assoc, ← Functor.assoc e.hom, e.hom_inv_id, Functor.id_comp, freeExtend_spec]
  · rintro G ⟨hG_dag, hG_eq⟩
    have hcomp_dag : (e.hom ⋙ G).IsDagger := Functor.IsDagger.comp e.hom G
    have hcomp_eq : N₁ ⋙ (e.hom ⋙ G) = F := by rwa [← Functor.assoc]
    have huniq := freeExtend_unique hN₁ (e.hom ⋙ G) hcomp_eq
    calc
      G = 𝟭 D₂ ⋙ G := (Functor.comp_id G).symm
      _ = (e.inv ⋙ e.hom) ⋙ G := by rw [e.inv_hom_id]
      _ = e.inv ⋙ (e.hom ⋙ G) := Functor.assoc e.inv e.hom G
      _ = e.inv ⋙ freeExtend hN₁ F := by rw [huniq]

/-- Being free is preserved under precomposing the base functor with the inverse of a strict
category isomorphism `e : StrictCatIso B B₂`. -/
theorem isFreeOver_strictCatIso_inv_comp
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B]
    {B₂ : Type u₃} [Category.{v₃} B₂]
    {N : B ⥤ D} (hN : IsFreeOver N) (e : StrictCatIso B B₂) :
    IsFreeOver (e.inv ⋙ N) := by
  rw [isFreeOver_iff, isFreeOverAt_iff]
  intro C _ F
  refine ⟨freeExtend hN (e.hom ⋙ F), ⟨inferInstance, ?_⟩, ?_⟩
  · rw [Functor.assoc, freeExtend_spec, ← Functor.assoc, e.inv_hom_id, Functor.id_comp]
  · rintro G ⟨hG_dag, hG_eq⟩
    refine freeExtend_unique hN G ?_
    calc
      N ⋙ G = 𝟭 B ⋙ (N ⋙ G) := (Functor.id_comp _).symm
      _ = (e.hom ⋙ e.inv) ⋙ (N ⋙ G) := by rw [e.hom_inv_id]
      _ = e.hom ⋙ ((e.inv ⋙ N) ⋙ G) := by simp only [Functor.assoc]
      _ = e.hom ⋙ F := by rw [hG_eq]

/-- A free dagger category `(D, †, N)` over `B` is also free over `Bᵒᵖ` via `N.daggerFromOp`. -/
theorem isFreeOver_daggerFromOp
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    IsFreeOver N.daggerFromOp := by
  rw [isFreeOver_iff, isFreeOverAt_iff]
  intro C _ F
  let H : D ⥤ Cᵒᵖ := freeExtend hN F.rightOp
  have hH_dag : H.IsDagger := freeExtend_isDagger hN F.rightOp
  have hH_eq : N ⋙ H = F.rightOp := freeExtend_spec hN F.rightOp
  refine ⟨H ⋙ DaggerCategory.daggerOppositeFunctor C, ⟨inferInstance, ?_⟩, ?_⟩
  · exact Functor.comp_daggerFromOp_rightOp hH_eq
  · rintro G ⟨hG_dag, hG_eq⟩
    have hcomp_dag : (G ⋙ DaggerCategory.daggerFunctor C).IsDagger :=
      Functor.IsDagger.comp G (DaggerCategory.daggerFunctor C)
    have hcomp_eq : N ⋙ (G ⋙ DaggerCategory.daggerFunctor C) = F.rightOp := by
      rw [← hG_eq]
      refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq <| by
        change ((G.map (N.map f))†).op = (G.map (N.map f)†).op
        rw [hG_dag.map_dagger]
    have huniq : G ⋙ DaggerCategory.daggerFunctor C = H :=
      freeExtend_unique hN (G ⋙ DaggerCategory.daggerFunctor C) hcomp_eq
    calc
      G = G ⋙ 𝟭 C := (Functor.comp_id G).symm
      _ = G ⋙ (DaggerCategory.daggerFunctor C ⋙ DaggerCategory.daggerOppositeFunctor C) := by
        rw [DaggerCategory.daggerFunctor_comp_daggerOppositeFunctor]
      _ = (G ⋙ DaggerCategory.daggerFunctor C) ⋙ DaggerCategory.daggerOppositeFunctor C :=
        (Functor.assoc _ _ _).symm
      _ = H ⋙ DaggerCategory.daggerOppositeFunctor C := by rw [huniq]

end FreeInvariance

/-! ### 2. Canonical Free Zigzag Category and Object Bijections -/

section CanonicalFreeAndObjects

/-- The canonical zigzag dagger category `(ZigzagDagger B, †, ZigzagDagger.incl B)` is free over
`B`. -/
theorem isFreeOver_zigzagDaggerIncl (B : Type u) [Category.{v} B] :
    IsFreeOver (ZigzagDagger.incl B) := by
  rw [isFreeOver_iff, isFreeOverAt_iff]
  intro C _ F
  exact ⟨ZigzagDagger.lift F, ⟨ZigzagDagger.lift_isDagger F, ZigzagDagger.lift_spec F⟩,
    fun G ⟨hG_dag, hG_eq⟩ ↦ ZigzagDagger.lift_unique G hG_eq⟩

/-- The universal dagger extension along `ZigzagDagger.incl B` coincides with
`ZigzagDagger.lift F`. -/
@[simp] theorem freeExtend_zigzagDaggerIncl {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : B ⥤ C) :
    freeExtend (isFreeOver_zigzagDaggerIncl B) F = ZigzagDagger.lift F :=
  (freeExtend_unique (isFreeOver_zigzagDaggerIncl B) (ZigzagDagger.lift F)
    (ZigzagDagger.lift_spec F)).symm

/-- Object action of the canonical universal extension along `ZigzagDagger.incl B`. -/
theorem freeExtend_zigzagDaggerIncl_obj {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : B ⥤ C) (X : ZigzagDagger B) :
    (freeExtend (isFreeOver_zigzagDaggerIncl B) F).obj X = F.obj X.as := by
  simp

/-- Morphism action of the canonical universal extension along `ZigzagDagger.incl B` on a
quotient pre-zigzag `homMk p`, evaluating `p` in `C` along `F`. -/
theorem freeExtend_zigzagDaggerIncl_map_homMk {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : B ⥤ C) {X Y : B}
    (p : ZigzagDagger.PreZigzag B X Y) :
    (freeExtend (isFreeOver_zigzagDaggerIncl B) F).map (ZigzagDagger.homMk p) =
      eqToHom (freeExtend_zigzagDaggerIncl_obj F ⟨X⟩) ≫ p.eval F ≫
        eqToHom (freeExtend_zigzagDaggerIncl_obj F ⟨Y⟩).symm := by
  rw [Functor.congr_hom (freeExtend_zigzagDaggerIncl F) (ZigzagDagger.homMk p),
    ZigzagDagger.lift_map_homMk]
  rfl

/-- The forward functor of `strictDaggerIsoOfIsFreeOver hN` equals
`freeExtend hN (ZigzagDagger.incl B)`. -/
theorem strictDaggerIsoOfIsFreeOver_hom_eq {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    (strictDaggerIsoOfIsFreeOver hN).hom = freeExtend hN (ZigzagDagger.incl B) :=
  have : (strictDaggerIsoOfIsFreeOver hN).hom.IsDagger :=
    (strictDaggerIsoOfIsFreeOver hN).isDagger_hom
  freeExtend_unique hN (strictDaggerIsoOfIsFreeOver hN).hom
    (comp_strictDaggerIsoOfIsFreeOver_hom hN)

/-- `strictDaggerIsoOfIsFreeOver hN` coincides with the canonical uniqueness isomorphism
`freeUniqueDaggerIso hN (isFreeOver_zigzagDaggerIncl B)`. -/
theorem strictDaggerIsoOfIsFreeOver_eq_freeUniqueDaggerIso
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    strictDaggerIsoOfIsFreeOver hN =
      freeUniqueDaggerIso hN (isFreeOver_zigzagDaggerIncl B) := by
  ext <;> simp [strictDaggerIsoOfIsFreeOver_hom_eq]

/-- Explicit left inverse identity
`freeExtend hN (ZigzagDagger.incl B) ⋙ ZigzagDagger.lift N = 𝟭 D` for a free dagger category
`(D, †, N)` over `B`. -/
theorem freeExtend_incl_comp_zigzagDagger_lift {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    freeExtend hN (ZigzagDagger.incl B) ⋙ ZigzagDagger.lift N = 𝟭 D := by
  rw [← strictDaggerIsoOfIsFreeOver_hom_eq hN, ← strictDaggerIsoOfIsFreeOver_inv hN]
  exact (strictDaggerIsoOfIsFreeOver hN).hom_inv_id

/-- Explicit right inverse identity
`ZigzagDagger.lift N ⋙ freeExtend hN (ZigzagDagger.incl B) = 𝟭 (ZigzagDagger B)` for a free
dagger category `(D, †, N)` over `B`. -/
theorem zigzagDagger_lift_comp_freeExtend_incl {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    ZigzagDagger.lift N ⋙ freeExtend hN (ZigzagDagger.incl B) = 𝟭 (ZigzagDagger B) := by
  rw [← strictDaggerIsoOfIsFreeOver_hom_eq hN, ← strictDaggerIsoOfIsFreeOver_inv hN]
  exact (strictDaggerIsoOfIsFreeOver hN).inv_hom_id

/-- Explicit strict dagger isomorphism `(D, †) ≅ (ZigzagDagger B, †)` with forward functor
`freeExtend hN (ZigzagDagger.incl B)` and inverse functor `ZigzagDagger.lift N`. -/
theorem exists_strictDaggerIso_zigzagDagger_of_isFreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    ∃ e : StrictDaggerIso D (ZigzagDagger B),
      e.hom = freeExtend hN (ZigzagDagger.incl B) ∧ e.inv = ZigzagDagger.lift N :=
  ⟨strictDaggerIsoOfIsFreeOver hN, strictDaggerIsoOfIsFreeOver_hom_eq hN,
    strictDaggerIsoOfIsFreeOver_inv hN⟩

/-- A dagger category `(D, †)` is free iff there exists a category `B` (in the same universes as
`D`) with a strict dagger isomorphism `D ≅ ZigzagDagger B`. -/
theorem isFree_iff_exists_strictDaggerIso (D : Type u) [DaggerCategory.{v} D] :
    IsFree D ↔
      ∃ (B : Type u) (_ : Category.{v} B), Nonempty (StrictDaggerIso D (ZigzagDagger B)) := by
  rw [isFree_iff]
  constructor
  · rintro ⟨B, instB, N, hN⟩
    exact ⟨B, instB, ⟨strictDaggerIsoOfIsFreeOver hN⟩⟩
  · rintro ⟨B, instB, ⟨e⟩⟩
    exact ⟨B, instB, ZigzagDagger.incl B ⋙ e.symm.hom,
      isFreeOver_of_strictDaggerIso (isFreeOver_zigzagDaggerIncl B) e.symm⟩

/-- Object-level equivalence `B ≃ D` associated with a free dagger category `(D, †, N)` over
`B`. -/
noncomputable def freeObjEquiv {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) : B ≃ D where
  toFun := N.obj
  invFun Y := ((strictDaggerIsoOfIsFreeOver hN).hom.obj Y).as
  left_inv X := by
    change ((N ⋙ (strictDaggerIsoOfIsFreeOver hN).hom).obj X).as = X
    rw [comp_strictDaggerIsoOfIsFreeOver_hom hN, ZigzagDagger.incl_obj]
  right_inv Y := by
    have hinv := (strictDaggerIsoOfIsFreeOver hN).inv_hom_obj Y
    rw [strictDaggerIsoOfIsFreeOver_inv, ZigzagDagger.lift_obj] at hinv
    exact hinv

/-- Forward evaluation of `freeObjEquiv`. -/
@[simp, grind =]
theorem freeObjEquiv_apply {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) (X : B) :
    freeObjEquiv hN X = N.obj X := by rfl

/-- Inverse evaluation of `freeObjEquiv`. -/
@[simp, grind =]
theorem freeObjEquiv_symm_apply {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) (Y : D) :
    (freeObjEquiv hN).symm Y = ((strictDaggerIsoOfIsFreeOver hN).hom.obj Y).as := by rfl

/-- The base functor `N : B ⥤ D` of any free dagger category `(D, †, N)` over `B` is bijective on
objects. -/
theorem bijective_obj_of_isFreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    Function.Bijective N.obj :=
  (freeObjEquiv hN).bijective

/-- Typeclass witness `N.BijectiveObj` for any free dagger category `(D, †, N)` over `B`. -/
theorem bijectiveObj_of_isFreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    N.BijectiveObj :=
  ⟨bijective_obj_of_isFreeOver hN⟩

/-- Any two base categories `B₁` and `B₂` over which `(D, †)` is free have equivalent object types
`B₁ ≃ B₂`. -/
noncomputable def freeBaseObjEquiv
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B₁ : Type u₂} [Category.{v₂} B₁] {N₁ : B₁ ⥤ D}
    {B₂ : Type u₃} [Category.{v₃} B₂] {N₂ : B₂ ⥤ D}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) : B₁ ≃ B₂ :=
  (freeObjEquiv hN₁).symm.symm.trans (freeObjEquiv hN₂).symm

/-- Forward evaluation of `freeBaseObjEquiv`. -/
@[simp]
theorem freeBaseObjEquiv_apply
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B₁ : Type u₂} [Category.{v₂} B₁] {N₁ : B₁ ⥤ D}
    {B₂ : Type u₃} [Category.{v₃} B₂] {N₂ : B₂ ⥤ D}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) (b : B₁) :
    freeBaseObjEquiv hN₁ hN₂ b = (freeObjEquiv hN₂).symm (freeObjEquiv hN₁ b) := by rfl

/-- Inverse evaluation of `freeBaseObjEquiv`. -/
@[simp]
theorem freeBaseObjEquiv_symm_apply
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B₁ : Type u₂} [Category.{v₂} B₁] {N₁ : B₁ ⥤ D}
    {B₂ : Type u₃} [Category.{v₃} B₂] {N₂ : B₂ ⥤ D}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) (b : B₂) :
    (freeBaseObjEquiv hN₁ hN₂).symm b = (freeObjEquiv hN₁).symm (freeObjEquiv hN₂ b) := by rfl

/-- Nonemptiness of the object equivalence `B₁ ≃ B₂` between any two base categories of a free
dagger category `(D, †)`. -/
theorem nonempty_equiv_of_isFreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B₁ : Type u₂} [Category.{v₂} B₁] {N₁ : B₁ ⥤ D}
    {B₂ : Type u₃} [Category.{v₃} B₂] {N₂ : B₂ ⥤ D}
    (hN₁ : IsFreeOver N₁) (hN₂ : IsFreeOver N₂) : Nonempty (B₁ ≃ B₂) :=
  ⟨freeBaseObjEquiv hN₁ hN₂⟩

/-- Nonemptiness of the object equivalence `B ≃ D` between a free dagger category `(D, †)` and its
base `B`. -/
theorem nonempty_objEquiv_of_isFreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    Nonempty (B ≃ D) :=
  ⟨freeObjEquiv hN⟩

end CanonicalFreeAndObjects

/-! ### 3. Normal Forms in `ZigzagDagger B` -/

section NormalForms

open ZigzagDagger ZigzagDagger.PreZigzag

private theorem preZigzag_norm_length_lt_cons_of_isIdHom_right {B : Type u} [Category.{v} B]
    {X M Y Z : B} {f : X ⟶ M} {g : Y ⟶ M} (hg : IsIdHom g) (rest : PreZigzag B Y Z) :
    (cons f g rest).norm.length < (cons f g rest).length := by
  rw [isIdHom_iff] at hg
  obtain ⟨h, rfl⟩ := hg
  have hstep : ZigzagStep (cons f (eqToHom h) rest) (rest.prependLeft (f ≫ eqToHom h.symm)) :=
    ZigzagStep.cancelMidRight f rest
  rw [norm_eq_of_zigzagStep hstep]
  calc
    (rest.prependLeft (f ≫ eqToHom h.symm)).norm.length ≤
        (rest.prependLeft (f ≫ eqToHom h.symm)).length := norm_length_le _
    _ = rest.length := length_prependLeft _ _
    _ < rest.length + 1 := Nat.lt_succ_self _
    _ = (cons f (eqToHom h) rest).length := (length_cons _ _ _).symm

private theorem preZigzag_norm_length_lt_cons_of_headIsId {B : Type u} [Category.{v} B]
    {X M Y Z : B} (f : X ⟶ M) (g : Y ⟶ M) {rest : PreZigzag B Y Z} (hr : rest.headIsId) :
    (cons f g rest).norm.length < (cons f g rest).length := by
  cases rest with
  | single f' g' =>
    rw [headIsId_single, isIdHom_iff] at hr
    obtain ⟨h, rfl⟩ := hr
    have hstep : ZigzagStep (cons f g (single (eqToHom h) g'))
        (single f (g' ≫ eqToHom h.symm ≫ g)) := ZigzagStep.cancelMidLeftSingle f g g'
    rw [norm_eq_of_zigzagStep hstep, norm_single, length_single]
    simp
  | cons f' g' rest' =>
    rw [headIsId_cons, isIdHom_iff] at hr
    obtain ⟨h, rfl⟩ := hr
    have hstep : ZigzagStep (cons f g (cons (eqToHom h) g' rest'))
        (cons f (g' ≫ eqToHom h.symm ≫ g) rest') :=
      ZigzagStep.cancelMidLeftCons f g g' rest'
    rw [norm_eq_of_zigzagStep hstep]
    calc
      (cons f (g' ≫ eqToHom h.symm ≫ g) rest').norm.length ≤
          (cons f (g' ≫ eqToHom h.symm ≫ g) rest').length := norm_length_le _
      _ = rest'.length + 1 := length_cons _ _ _
      _ < rest'.length + 2 := Nat.lt_succ_self _
      _ = (cons f g (cons (eqToHom h) g' rest')).length := by simp

/-- A pre-zigzag whose normal form has the same length as itself is already in normal form. -/
theorem preZigzag_isNormal_of_norm_length_eq {B : Type u} [Category.{v} B] {X Y : B}
    {p : PreZigzag B X Y} (hlen : p.norm.length = p.length) : p.IsNormal := by
  induction p with
  | single _ _ => exact (isNormal_single _ _).mpr trivial
  | cons f g rest ih =>
    by_cases hg : IsIdHom g
    · exact absurd hlen (Nat.ne_of_lt (preZigzag_norm_length_lt_cons_of_isIdHom_right hg rest))
    · by_cases hr : rest.headIsId
      · exact absurd hlen (Nat.ne_of_lt (preZigzag_norm_length_lt_cons_of_headIsId f g hr))
      · have hle : (cons f g rest).norm.length ≤ rest.norm.length + 1 := by
          rw [norm_cons]
          exact normCons_length_le f g rest.norm
        have hrest_le : rest.norm.length ≤ rest.length := norm_length_le rest
        have hrest_len : rest.norm.length = rest.length := by
          rw [length_cons] at hlen
          omega
        exact (isNormal_cons f g rest).mpr ⟨hg, hr, ih hrest_len⟩

/-- Every normal pre-zigzag `p` has minimal length among all pre-zigzags representing `homMk p`.
-/
theorem preZigzag_length_le_of_homMk_eq_of_isNormal {B : Type u} [Category.{v} B] {X Y : B}
    {p q : PreZigzag B X Y} (hp : p.IsNormal) (h : homMk q = homMk p) :
    p.length ≤ q.length :=
  length_le_of_zigzagRel_of_isNormal hp ((homMk_eq_iff_zigzagRel p q).mp h.symm)

/-- Any pre-zigzag `q` representing the same morphism as a normal pre-zigzag `p` with the same
length coincides with `p`. -/
theorem preZigzag_eq_of_homMk_eq_of_length_eq_of_isNormal {B : Type u} [Category.{v} B] {X Y : B}
    {p q : PreZigzag B X Y} (hp : p.IsNormal) (h : homMk q = homMk p)
    (hlen : q.length = p.length) : q = p := by
  have hnorm : q.norm = p := by
    rw [homMk_eq_iff] at h
    exact h.trans (norm_eq_self_of_isNormal hp)
  have hq_norm : q.IsNormal := preZigzag_isNormal_of_norm_length_eq (by rw [hnorm, hlen])
  rw [← norm_eq_self_of_isNormal hq_norm]
  exact hnorm

/-- Every morphism in `ZigzagDagger B` admits a unique normal-form representative `p` with
`homMk p = φ`. -/
theorem zigzagDagger_existsUnique_normalForm {B : Type u} [Category.{v} B] {X Y : B}
    (φ : mk X ⟶ mk Y) : ∃! p : PreZigzag B X Y, p.IsNormal ∧ homMk p = φ := by
  refine ⟨(normalForm φ).1, ⟨(normalForm φ).2, homMk_normalForm φ⟩, ?_⟩
  rintro p ⟨hp, rfl⟩
  have hval : (normalForm (homMk p)).1 = p :=
    (congrArg Subtype.val (normalForm_homMk p)).trans (norm_eq_self_of_isNormal hp)
  exact hval.symm

end NormalForms

/-! ### 4. Faithfulness and Image Subcategory of a Free Base Functor -/

section FaithfulAndImage

/-- The base functor `N : B ⥤ D` of any free dagger category `(D, †, N)` over `B` is faithful. -/
theorem faithful_of_isFreeOver {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    N.Faithful :=
  Functor.Faithful.of_comp_iso (G := (strictDaggerIsoOfIsFreeOver hN).hom)
    (H := ZigzagDagger.incl B) (eqToIso (comp_strictDaggerIsoOfIsFreeOver_hom hN))

/-- For a free dagger category `(D, †, N)` over `B`, the image factorization `N.imageFactor : B ⥤
N.ImageCategory` is a strict isomorphism of categories. -/
noncomputable def imageFactorStrictCatIsoOfIsFreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    let _ : N.BijectiveObj := bijectiveObj_of_isFreeOver hN
    StrictCatIso B N.ImageCategory :=
  let _ : N.BijectiveObj := bijectiveObj_of_isFreeOver hN
  have : N.Faithful := faithful_of_isFreeOver hN
  Functor.imageStrictIso N

/-- Forward functor of `imageFactorStrictCatIsoOfIsFreeOver` is `N.imageFactor`. -/
@[simp] theorem imageFactorStrictCatIsoOfIsFreeOver_hom
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    let _ : N.BijectiveObj := bijectiveObj_of_isFreeOver hN
    (imageFactorStrictCatIsoOfIsFreeOver hN).hom = N.imageFactor := by
  intro _
  have : N.Faithful := faithful_of_isFreeOver hN
  exact Functor.imageStrictIso_hom N

/-- A free dagger category `(D, †, N)` over `B` is also free over the image subcategory
`N.ImageCategory` via the inclusion `N.imageIncl`. (Note: `main.tex:921` writes
`\overline{\mathcal{N}}` in place of the inclusion `\mathcal{I}_{\mathcal{N}}`.) -/
theorem isFreeOver_imageIncl_of_isFreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D]
    {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D} (hN : IsFreeOver N) :
    let _ : N.BijectiveObj := bijectiveObj_of_isFreeOver hN
    IsFreeOver N.imageIncl := by
  intro _
  have : N.Faithful := faithful_of_isFreeOver hN
  let e : StrictCatIso B N.ImageCategory := imageFactorStrictCatIsoOfIsFreeOver hN
  have he_hom : e.hom = N.imageFactor := imageFactorStrictCatIsoOfIsFreeOver_hom hN
  have hcomp : e.inv ⋙ N = N.imageIncl := by
    calc
      e.inv ⋙ N = e.inv ⋙ (N.imageFactor ⋙ N.imageIncl) := by
        rw [Functor.imageFactor_comp_imageIncl]
      _ = (e.inv ⋙ e.hom) ⋙ N.imageIncl := by rw [he_hom, Functor.assoc]
      _ = 𝟭 N.ImageCategory ⋙ N.imageIncl := by rw [e.inv_hom_id]
      _ = N.imageIncl := Functor.id_comp _
  simpa only [hcomp] using isFreeOver_strictCatIso_inv_comp hN e

/-- `ZigzagDagger.incl B` is bijective on objects. -/
scoped instance instBijectiveObjZigzagDaggerIncl (B : Type u) [Category.{v} B] :
    (ZigzagDagger.incl B).BijectiveObj :=
  bijectiveObj_of_isFreeOver (isFreeOver_zigzagDaggerIncl B)

/-- A morphism `φ : mk X ⟶ mk Y` in `ZigzagDagger B` lies in the image of
`ZigzagDagger.incl B` if and only if it is of the form `homMk (PreZigzag.single f (𝟙 Y))` for
some `f : X ⟶ Y` in `B`. -/
theorem imageMorphism_zigzagDaggerIncl_iff {B : Type u} [Category.{v} B] {X Y : B}
    (φ : ZigzagDagger.mk X ⟶ ZigzagDagger.mk Y) :
    (ZigzagDagger.incl B).imageMorphism φ ↔
      ∃ f : X ⟶ Y, φ = ZigzagDagger.homMk (ZigzagDagger.PreZigzag.single f (𝟙 Y)) :=
  Functor.imageMorphism_iff_of_bijective (ZigzagDagger.incl B) (X' := X) (Y' := Y) (g := φ)

/-- Canonical strict isomorphism `B ≅ Im[ZigzagDagger.incl B]`. -/
noncomputable def imageFactorZigzagStrictCatIso (B : Type u) [Category.{v} B] :
    StrictCatIso B (ZigzagDagger.incl B).ImageCategory :=
  imageFactorStrictCatIsoOfIsFreeOver (isFreeOver_zigzagDaggerIncl B)

/-- Forward functor of `imageFactorZigzagStrictCatIso` is `(ZigzagDagger.incl B).imageFactor`. -/
@[simp] theorem imageFactorZigzagStrictCatIso_hom (B : Type u) [Category.{v} B] :
    (imageFactorZigzagStrictCatIso B).hom = (ZigzagDagger.incl B).imageFactor :=
  imageFactorStrictCatIsoOfIsFreeOver_hom (isFreeOver_zigzagDaggerIncl B)

/-- Canonical strict dagger isomorphism `(ZigzagDagger B, †) ≅ (ZigzagDagger (Im[ZigzagDagger.incl
B]), †)`. -/
noncomputable def zigzagDaggerStrictDaggerIsoImageIncl (B : Type u) [Category.{v} B] :
    StrictDaggerIso (ZigzagDagger B) (ZigzagDagger (ZigzagDagger.incl B).ImageCategory) :=
  strictDaggerIsoOfIsFreeOver
    (isFreeOver_imageIncl_of_isFreeOver (isFreeOver_zigzagDaggerIncl B))

end FaithfulAndImage

end Papers.arxiv_2609_14285
