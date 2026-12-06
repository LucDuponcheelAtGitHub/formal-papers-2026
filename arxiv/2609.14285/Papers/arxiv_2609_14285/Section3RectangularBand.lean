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

public import Papers.arxiv_2609_14285.CofreeDefs
public import Papers.arxiv_2609_14285.Section2

/-!
# Section 3.2: Cofree Dagger Categories via Rectangular Bands

This module formalizes Section 3.2 (*Cofree Dagger Categories Via Rectangular Bands*) of Pacaud
Lemay (*Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`), establishing the
base-independent equivalence between cofree dagger categories and rectangular banded dagger
categories (`isCofree_iff_nonempty_rectangularBanded`), strict dagger isomorphism transfer,
canonical round-trip identities, and the identification of the band quotient `BandQuot D` with the
image subcategory `E.ImageCategory`.

## Main declarations

- `Papers.arxiv_2609_14285.exists_rectangularBanded_op`,
  `Papers.arxiv_2609_14285.rectangularBanded_op_ne_inst_cofreeInt`: opposite rectangular banded
  structure and distinctness witness over `SingleObj (Multiplicative ℤ)`.
- `Papers.arxiv_2609_14285.bandQuotLift`,
  `Papers.arxiv_2609_14285.isCofreeOver_bandQuotProj`,
  `Papers.arxiv_2609_14285.cofreeLift_bandQuotProj_eq`: cofreeness of `(D, †, BandQuot.proj D)`
  over `BandQuot D` for every rectangular banded dagger category `D`.
- `Papers.arxiv_2609_14285.rectangularBandedOfStrictDaggerIso`,
  `Papers.arxiv_2609_14285.preservesHomMul_hom_of_strictDaggerIso`,
  `Papers.arxiv_2609_14285.preservesHomMul_inv_of_strictDaggerIso`: transport of rectangular
  banded structures along strict dagger isomorphisms.
- `Papers.arxiv_2609_14285.rectangularBandedOfIsCofreeOver`,
  `Papers.arxiv_2609_14285.rectangularBandedOfIsCofreeOver_cofreeDaggerProj`: induced rectangular
  banded structure on any cofree dagger category and recovery of `instRectangularBandedCofreeDagger`
  on `CofreeDagger B`.
- `Papers.arxiv_2609_14285.isCofree_iff_nonempty_rectangularBanded`,
  `Papers.arxiv_2609_14285.rectangularBandedOfIsCofreeOver_bandQuotProj`: base-independent
  characterization `IsCofree D ↔ Nonempty (RectangularBanded D)` and round-trip recovery.
- `Papers.arxiv_2609_14285.bandQuotRel_ofIsCofreeOver_iff`,
  `Papers.arxiv_2609_14285.bandQuotStrictCatIsoImageCategory`,
  `Papers.arxiv_2609_14285.bandQuotToBase`,
  `Papers.arxiv_2609_14285.existsUnique_bandQuot_factor_of_isCofreeOver`: strict isomorphism
  between `BandQuot D` and `E.ImageCategory` and unique faithful factorization to `B`.
- `Papers.arxiv_2609_14285.rectangularBandedOfIsCofreeOver_imageFactor_eq`,
  `Papers.arxiv_2609_14285.rectangularBandedOfIsCofreeOver_bandQuotProj_ofIsCofreeOver_eq`,
  `Papers.arxiv_2609_14285.rectangularBandedOfIsCofreeOver_cofreeDaggerProj_imageFactor_eq`:
  coincidence of the three induced rectangular banded structures and canonical specialization.

## Source correspondence

Formalizes Section 3.2 of Pacaud Lemay, *Characterizing (Co)Free Dagger Categories*,
`arXiv:2609.14285` (building on `CofreeDefs.lean` for `\label{def:rect-band-dagger-cat}`, and
`\label{prop:cofree-canon-band}`):
- Opposite band lemma (`main.tex:374`, `main.tex:372–379`): `exists_rectangularBanded_op`,
  `rectangularBanded_op_op`, `rectangularBanded_op_ne_inst_cofreeInt`,
  `exists_distinct_rectangularBanded_cofreeInt`.
- Interchange law: `RectangularBanded.homMul_comp_homMul` in `CofreeDefs`.
- Quotient category & projection: `BandQuot.instCategory`, `BandQuot.proj` in
  `CofreeDefs`.
- Proposition `\label{prop:rect-to-cofree}`:
  `bandQuotLift_wellDefined`, `bandQuotLift`, `bandQuotLift_obj`, `bandQuotLift_map_eq`,
  `bandQuotLift_isDagger`, `bandQuotLift_comp_proj`, `bandQuotLift_unique`,
  `isCofreeOver_bandQuotProj`, `cofreeLift_bandQuotProj_eq`.
- Proposition `\label{prop:cofree-canon-band}`: `instRectangularBandedCofreeDagger` in `CofreeDefs`.
- Lemma `\label{lemma:band-dag-iso}`: `rectangularBandedOfStrictDaggerIso`,
  `rectangularBandedOfStrictDaggerIso_homMul`, `preservesHomMul_hom_of_strictDaggerIso`,
  `preservesHomMul_inv_of_strictDaggerIso`.
- Proposition `\label{prop:cofree-to-band}`:
  `rectangularBandedOfIsCofreeOver`, `cofreeLift_proj_obj_eq`,
  `rectangularBandedOfIsCofreeOver_homMul`, `map_rectangularBandedOfIsCofreeOver_homMul`.
- Canonical recovery corollary (`main.tex:523–530`):
  `rectangularBandedOfIsCofreeOver_cofreeDaggerProj`.
- Theorem `\label{thm:cofree=rect}`: `isCofree_iff_nonempty_rectangularBanded`.
- Proposition `\label{prop:asE=ast}`: `rectangularBandedOfIsCofreeOver_bandQuotProj`.
- Proposition `\label{prop:imE=ast}`:
  `bandQuotRel_ofIsCofreeOver_iff`, `bandQuotHomMk_eq_iff_ofIsCofreeOver`, `bandQuotToImage`,
  `bandQuotStrictCatIsoImageCategory`, `bandQuotToBase`, `bandQuotToBase_faithful`,
  `proj_comp_bandQuotToBase`, `bandQuot_factor_unique`,
  `existsUnique_bandQuot_factor_of_isCofreeOver`.
- Corollaries `\label{cor:astE=3}` and `\label{cor:astE=3-canon}`:
  `rectangularBandedOfIsCofreeOver_comp_strictCatIso`,
  `rectangularBandedOfIsCofreeOver_imageFactor_eq`,
  `rectangularBandedOfIsCofreeOver_bandQuotProj_ofIsCofreeOver_eq`,
  `rectangularBandedOfIsCofreeOver_cofreeDaggerProj_imageFactor_eq`.
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Opposite Rectangular Banded Structure and Non-Uniqueness -/

/-- Every rectangular banded dagger category `(D, †, *)` carries an opposite rectangular banded
structure `(D, †, *^{op})` given by `RectangularBanded.op D`, whose multiplication satisfies
`f *^{op} g = g * f`. -/
theorem exists_rectangularBanded_op (D : Type u) [DaggerCategory.{v} D] [r : RectangularBanded D] :
    ∃ opR : RectangularBanded D, ∀ {X Y : D} (f g : X ⟶ Y),
      opR.homMul f g = r.homMul g f :=
  ⟨@RectangularBanded.op D _ r, fun f g ↦ @RectangularBanded.op_homMul D _ r _ _ f g⟩

/-- Taking the opposite rectangular banded structure twice recovers the original structure. -/
@[simp]
theorem rectangularBanded_op_op (D : Type u) [DaggerCategory.{v} D] [r : RectangularBanded D] :
    @RectangularBanded.op D _ (@RectangularBanded.op D _ r) = r := by
  refine RectangularBanded.ext fun {X Y} f g ↦ ?_
  rw [@RectangularBanded.op_homMul D _ (@RectangularBanded.op D _ r),
    @RectangularBanded.op_homMul D _ r]

/-- On `CofreeDagger (SingleObj (Multiplicative ℤ))`, the opposite rectangular banded structure
differs from the canonical one, witnessing that rectangular bandedness is extra structure. -/
theorem rectangularBanded_op_ne_inst_cofreeInt :
    RectangularBanded.op (CofreeDagger (SingleObj (Multiplicative ℤ))) ≠
      instRectangularBandedCofreeDagger (SingleObj (Multiplicative ℤ)) := by
  intro h
  have hnc0 := cofreeInt_homMul_noncomm
  rw [cofreeIntRBDaggerCat_def] at hnc0
  obtain ⟨X, f, g, _, _, hnc⟩ := hnc0
  have hmul :
      (RectangularBanded.op (CofreeDagger (SingleObj (Multiplicative ℤ)))).homMul f g =
        (instRectangularBandedCofreeDagger (SingleObj (Multiplicative ℤ))).homMul f g := by
    rw [h]
  rw [RectangularBanded.op_homMul] at hmul
  exact hnc hmul.symm

/-- There exist two distinct `RectangularBanded` structures on
`CofreeDagger (SingleObj (Multiplicative ℤ))`. -/
theorem exists_distinct_rectangularBanded_cofreeInt :
    ∃ r₁ r₂ : RectangularBanded (CofreeDagger (SingleObj (Multiplicative ℤ))), r₁ ≠ r₂ :=
  ⟨RectangularBanded.op _, instRectangularBandedCofreeDagger _,
    rectangularBanded_op_ne_inst_cofreeInt⟩

/-! ### 2. Cofreeness of a Rectangular Banded Dagger Category over its Quotient Base -/

/-- Well-definedness of `homMul g (h†)` across `BandQuot.rel`-equivalence classes: if
`BandQuot.rel g₁ g₂` and `BandQuot.rel h₁ h₂`, then `g₁ * h₁† = g₂ * h₂†`. -/
theorem bandQuotLift_wellDefined {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]
    {X Y : D} {g₁ g₂ : X ⟶ Y} {h₁ h₂ : Y ⟶ X}
    (hg : BandQuot.rel g₁ g₂) (hh : BandQuot.rel h₁ h₂) :
    RectangularBanded.homMul g₁ (h₁†) = RectangularBanded.homMul g₂ (h₂†) := by
  have hg' : RectangularBanded.homMul g₂ g₁ = g₁ :=
    BandQuot.rel_iff.mp (BandQuot.rel_equivalence.symm hg)
  have hh' : RectangularBanded.homMul h₂ h₁ = h₁ :=
    BandQuot.rel_iff.mp (BandQuot.rel_equivalence.symm hh)
  calc
    RectangularBanded.homMul g₁ (h₁†) =
        RectangularBanded.homMul (RectangularBanded.homMul g₂ g₁)
          ((RectangularBanded.homMul h₂ h₁)†) := by rw [hg', hh']
    _ = RectangularBanded.homMul (RectangularBanded.homMul g₂ g₁)
          (RectangularBanded.homMul (h₁†) (h₂†)) := by
      rw [RectangularBanded.dagger_homMul_eq]
    _ = RectangularBanded.homMul g₂ (RectangularBanded.homMul (h₁†) (h₂†)) := by
      rw [RectangularBanded.homMul_middle_eq]
    _ = RectangularBanded.homMul g₂ (h₂†) := by
      rw [RectangularBanded.homMul_middle_right_eq]

private theorem bandQuot_exists_rep {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]
    {X Y : BandQuot D} (φ : X ⟶ Y) : ∃ f : X.as ⟶ Y.as, BandQuot.homMk f = φ := by
  induction φ using BandQuot.hom_induction with
  | homMk f => exact ⟨f, rfl⟩

/-- Canonical dagger lift `F^♭ : C ⥤ D` of `F : C ⥤ BandQuot D` sending `f` to `g * h†` for any
representatives `g` of `F.map f` and `h` of `F.map f†`. -/
def bandQuotLift {D : Type u₁} [DaggerCategory.{v₁} D] [RectangularBanded D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ BandQuot D) : C ⥤ D where
  obj X := (F.obj X).as
  map {X Y} f :=
    _root_.Quotient.lift₂ (fun g h ↦ RectangularBanded.homMul g (h†))
      (fun _ _ _ _ hg hh ↦ bandQuotLift_wellDefined hg hh) (F.map f) (F.map f†)
  map_id X := by
    have h₁ : F.map (𝟙 X) = BandQuot.homMk (𝟙 (F.obj X).as) :=
      (F.map_id X).trans (BandQuot.homMk_id (F.obj X).as).symm
    have h₂ : F.map (𝟙 X)† = BandQuot.homMk (𝟙 (F.obj X).as) := by
      rw [DaggerCategory.dagger_id, h₁]
    rw [h₁, h₂, BandQuot.homMk_def]
    change RectangularBanded.homMul (𝟙 _) ((𝟙 _)†) = 𝟙 _
    rw [DaggerCategory.dagger_id, RectangularBanded.homMul_idem_eq]
  map_comp {X Y Z} f₁ f₂ := by
    obtain ⟨g₁, hφ₁⟩ := bandQuot_exists_rep (F.map f₁)
    obtain ⟨h₁, hψ₁⟩ := bandQuot_exists_rep (F.map f₁†)
    obtain ⟨g₂, hφ₂⟩ := bandQuot_exists_rep (F.map f₂)
    obtain ⟨h₂, hψ₂⟩ := bandQuot_exists_rep (F.map f₂†)
    have hc₁ : F.map (f₁ ≫ f₂) = BandQuot.homMk (g₁ ≫ g₂) := by
      rw [F.map_comp, ← hφ₁, ← hφ₂, BandQuot.homMk_comp]
    have hc₂ : F.map (f₁ ≫ f₂)† = BandQuot.homMk (h₂ ≫ h₁) := by
      rw [DaggerCategory.dagger_comp, F.map_comp, ← hψ₂, ← hψ₁, BandQuot.homMk_comp]
    rw [hc₁, hc₂, ← hφ₁, ← hψ₁, ← hφ₂, ← hψ₂]
    simp only [BandQuot.homMk_def]
    change RectangularBanded.homMul (g₁ ≫ g₂) ((h₂ ≫ h₁)†) =
      RectangularBanded.homMul g₁ (h₁†) ≫ RectangularBanded.homMul g₂ (h₂†)
    rw [DaggerCategory.dagger_comp, RectangularBanded.homMul_comp_homMul]

/-- Object action of `bandQuotLift F`. -/
@[simp, grind =]
theorem bandQuotLift_obj {D : Type u₁} [DaggerCategory.{v₁} D] [RectangularBanded D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ BandQuot D) (X : C) :
    (bandQuotLift F).obj X = (F.obj X).as := by rfl

/-- Morphism evaluation of `bandQuotLift F` in terms of representatives `g` of `F.map f` and `h`
of `F.map f†`. -/
theorem bandQuotLift_map_eq {D : Type u₁} [DaggerCategory.{v₁} D] [RectangularBanded D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ BandQuot D)
    {X Y : C} {f : X ⟶ Y} {g : (F.obj X).as ⟶ (F.obj Y).as}
    {h : (F.obj Y).as ⟶ (F.obj X).as}
    (hg : F.map f = BandQuot.homMk g) (hh : F.map f† = BandQuot.homMk h) :
    (bandQuotLift F).map f =
      eqToHom (bandQuotLift_obj F X) ≫ RectangularBanded.homMul g (h†) ≫
        eqToHom (bandQuotLift_obj F Y).symm := by
  have h1 : (bandQuotLift F).map f = RectangularBanded.homMul g (h†) := by
    dsimp only [bandQuotLift]
    rw [hg, hh]
    simp only [BandQuot.homMk_def]
    rfl
  exact (conj_eqToHom_iff_heq ((bandQuotLift F).map f) (RectangularBanded.homMul g (h†))
    (bandQuotLift_obj F X) (bandQuotLift_obj F Y)).2 (heq_of_eq h1)

/-- `bandQuotLift F` is a dagger functor. -/
instance bandQuotLift_isDagger {D : Type u₁} [DaggerCategory.{v₁} D] [RectangularBanded D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ BandQuot D) :
    (bandQuotLift F).IsDagger where
  map_dagger {X Y} f := by
    obtain ⟨g, hg⟩ := bandQuot_exists_rep (F.map f)
    obtain ⟨h, hh⟩ := bandQuot_exists_rep (F.map f†)
    have hg' : F.map f = BandQuot.homMk g := hg.symm
    have hh' : F.map f† = BandQuot.homMk h := hh.symm
    have hgg : F.map f†† = BandQuot.homMk g := by rw [DaggerCategory.dagger_dagger, hg']
    rw [bandQuotLift_map_eq F hh' hgg, bandQuotLift_map_eq F hg' hh']
    simp [RectangularBanded.dagger_homMul_eq, DaggerCategory.dagger_dagger]

/-- Composing `bandQuotLift F` with `BandQuot.proj D` recovers `F` strictly. -/
@[simp]
theorem bandQuotLift_comp_proj {D : Type u₁} [DaggerCategory.{v₁} D] [RectangularBanded D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ BandQuot D) :
    bandQuotLift F ⋙ BandQuot.proj D = F := by
  refine Functor.hext (fun X ↦ rfl) fun X Y f ↦ ?_
  obtain ⟨g, hg⟩ := bandQuot_exists_rep (F.map f)
  obtain ⟨h, hh⟩ := bandQuot_exists_rep (F.map f†)
  have hg' : F.map f = BandQuot.homMk g := hg.symm
  have hh' : F.map f† = BandQuot.homMk h := hh.symm
  have hm : (bandQuotLift F).map f = RectangularBanded.homMul g (h†) := by
    dsimp only [bandQuotLift]
    rw [hg', hh']
    simp only [BandQuot.homMk_def]
    rfl
  refine heq_of_eq ?_
  rw [Functor.comp_map, BandQuot.proj_map, hm, hg']
  exact BandQuot.homMk_eq_iff.mpr ((RectangularBanded.homMul_middle_eq g (h†) g).trans
    (RectangularBanded.homMul_idem_eq g))

/-- Any dagger functor `G : C ⥤ D` satisfying `G ⋙ BandQuot.proj D = F` coincides with
`bandQuotLift F`. -/
theorem bandQuotLift_unique {D : Type u₁} [DaggerCategory.{v₁} D] [RectangularBanded D]
    {C : Type u₂} [DaggerCategory.{v₂} C] {F : C ⥤ BandQuot D}
    (G : C ⥤ D) [G.IsDagger] (hG : G ⋙ BandQuot.proj D = F) :
    G = bandQuotLift F := by
  have hobj : ∀ X : C, G.obj X = (bandQuotLift F).obj X :=
    fun X ↦ (congrArg BandQuot.as (Functor.congr_obj hG X)).trans (bandQuotLift_obj F X).symm
  refine Functor.hext hobj fun X Y f ↦
    (conj_eqToHom_iff_heq (G.map f) ((bandQuotLift F).map f) (hobj X) (hobj Y)).1 ?_
  have hproj_eq : ∀ {A B' : C} (k : A ⟶ B'),
      F.map k = BandQuot.homMk
        (eqToHom (bandQuotLift_obj F A).symm ≫ eqToHom (hobj A).symm ≫ G.map k ≫
          eqToHom (hobj B') ≫ eqToHom (bandQuotLift_obj F B')) := by
    intro A B' k
    have hmap := Functor.congr_hom hG k
    simp only [Functor.comp_obj, Functor.comp_map, BandQuot.proj_map] at hmap
    rw [← BandQuot.proj_map, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map,
      BandQuot.proj_map, hmap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    change F.map k = eqToHom rfl ≫ F.map k ≫ eqToHom rfl
    simp
  have h1 := hproj_eq f
  have h2 := hproj_eq f†
  have hd :
      (eqToHom (bandQuotLift_obj F Y).symm ≫ eqToHom (hobj Y).symm ≫ G.map f† ≫
          eqToHom (hobj X) ≫ eqToHom (bandQuotLift_obj F X))† =
        eqToHom (bandQuotLift_obj F X).symm ≫ eqToHom (hobj X).symm ≫ G.map f ≫
          eqToHom (hobj Y) ≫ eqToHom (bandQuotLift_obj F Y) := by
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_eqToHom,
      Functor.IsDagger.map_dagger, DaggerCategory.dagger_dagger, Category.assoc]
  rw [bandQuotLift_map_eq F h1 h2, hd, RectangularBanded.homMul_idem_eq]
  simp [Category.assoc]

/-- Every rectangular banded dagger category `(D, †, *)` is cofree over its quotient category
`BandQuot D` via `BandQuot.proj D`. -/
theorem isCofreeOver_bandQuotProj (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] :
    IsCofreeOver (BandQuot.proj D) := by
  rw [isCofreeOver_iff, isCofreeOverAt_iff]
  intro C _ F
  exact ⟨bandQuotLift F, ⟨inferInstance, bandQuotLift_comp_proj F⟩,
    fun G ⟨hG, hGF⟩ ↦ bandQuotLift_unique G hGF⟩

/-- The abstract cofree lift along `BandQuot.proj D` agrees strictly with `bandQuotLift`. -/
@[simp]
theorem cofreeLift_bandQuotProj_eq {D : Type u₁} [DaggerCategory.{v₁} D] [RectangularBanded D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : C ⥤ BandQuot D) :
    cofreeLift (isCofreeOver_bandQuotProj D) F = bandQuotLift F :=
  (cofreeLift_unique (isCofreeOver_bandQuotProj D) (bandQuotLift F)
    (bandQuotLift_comp_proj F)).symm

/-! ### 3. Transport of Rectangular Banded Structures Along Strict Dagger Isomorphisms -/

section StrictDaggerIsoTransfer

private def isoHomLift {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂)
    {X Y : D₂} (k : e.inv.obj X ⟶ e.inv.obj Y) : X ⟶ Y :=
  eqToHom (e.hom_inv_obj X).symm ≫ e.hom.map k ≫ eqToHom (e.hom_inv_obj Y)

private theorem isoHomLift_inv_map {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂)
    {X Y : D₂} (f : X ⟶ Y) : isoHomLift e (e.inv.map f) = f := by
  have h := Functor.congr_hom e.inv_hom_id f
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
  simp only [isoHomLift, h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]

private theorem inv_map_isoHomLift {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂)
    {X Y : D₂} (k : e.inv.obj X ⟶ e.inv.obj Y) :
    e.inv.map (isoHomLift e k) = k := by
  have h := Functor.congr_hom e.hom_inv_id k
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
  simp only [isoHomLift, Functor.map_comp, eqToHom_map, h, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]

private theorem isoHomLift_comp {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂)
    {W X Y Z : D₂} (f : W ⟶ X) (p : e.inv.obj X ⟶ e.inv.obj Y) (k : Y ⟶ Z) :
    f ≫ isoHomLift e p ≫ k = isoHomLift e (e.inv.map f ≫ p ≫ e.inv.map k) := by
  have hf := Functor.congr_hom e.inv_hom_id f
  have hk := Functor.congr_hom e.inv_hom_id k
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hf hk
  simp only [isoHomLift, Functor.map_comp, hf, hk, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem isoHomLift_dagger {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂)
    {X Y : D₂} (p : e.inv.obj X ⟶ e.inv.obj Y) :
    (isoHomLift e p)† = isoHomLift e (p†) := by
  have _ := e.isDagger_hom
  simp only [isoHomLift, DaggerCategory.dagger_comp, DaggerCategory.dagger_eqToHom,
    Functor.IsDagger.map_dagger, Category.assoc]

end StrictDaggerIsoTransfer

/-- Transfer a `RectangularBanded` structure along a strict dagger isomorphism
`e : StrictDaggerIso D₁ D₂` (non-global). -/
@[instance_reducible]
def rectangularBandedOfStrictDaggerIso
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁] [RectangularBanded D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂) :
    RectangularBanded D₂ where
  homMul f g := isoHomLift e (RectangularBanded.homMul (e.inv.map f) (e.inv.map g))
  homMul_assoc f g h := by
    simp only [inv_map_isoHomLift, RectangularBanded.homMul_assoc]
  homMul_idem f := by
    simp only [RectangularBanded.homMul_idem_eq, isoHomLift_inv_map]
  homMul_middle f g h := by
    simp only [inv_map_isoHomLift, RectangularBanded.homMul_middle_eq]
  comp_homMul f g h k := by
    rw [isoHomLift_comp, RectangularBanded.comp_homMul]
    simp only [Functor.map_comp]
  dagger_homMul f g := by
    have _ := e.inv_isDagger
    rw [isoHomLift_dagger, RectangularBanded.dagger_homMul_eq, Functor.IsDagger.map_dagger,
      Functor.IsDagger.map_dagger]

/-- Evaluation formula for `homMul` in `rectangularBandedOfStrictDaggerIso e`. -/
@[simp]
theorem rectangularBandedOfStrictDaggerIso_homMul
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁] [RectangularBanded D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂)
    {X Y : D₂} (f g : X ⟶ Y) :
    (rectangularBandedOfStrictDaggerIso e).homMul f g =
      eqToHom (e.hom_inv_obj X).symm ≫
        e.hom.map (RectangularBanded.homMul (e.inv.map f) (e.inv.map g)) ≫
        eqToHom (e.hom_inv_obj Y) := by rfl

/-- The forward functor `e.hom` of a strict dagger isomorphism preserves `homMul` with respect to
`rectangularBandedOfStrictDaggerIso e`. -/
theorem preservesHomMul_hom_of_strictDaggerIso
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁] [RectangularBanded D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂) :
    let _ := rectangularBandedOfStrictDaggerIso e
    PreservesHomMul e.hom := by
  let _ := rectangularBandedOfStrictDaggerIso e
  refine ⟨fun {X Y} f g ↦ ?_⟩
  have hinvf := Functor.congr_hom e.hom_inv_id f
  have hinvg := Functor.congr_hom e.hom_inv_id g
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hinvf hinvg
  rw [rectangularBandedOfStrictDaggerIso_homMul, hinvf, hinvg,
    ← RectangularBanded.comp_homMul, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]

/-- The inverse functor `e.inv` of a strict dagger isomorphism preserves `homMul` with respect to
`rectangularBandedOfStrictDaggerIso e`. -/
theorem preservesHomMul_inv_of_strictDaggerIso
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁] [RectangularBanded D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (e : StrictDaggerIso D₁ D₂) :
    let _ := rectangularBandedOfStrictDaggerIso e
    PreservesHomMul e.inv := by
  let _ := rectangularBandedOfStrictDaggerIso e
  refine ⟨fun f g ↦ inv_map_isoHomLift e _⟩

/-! ### 4. Rectangular Banded Structure on Cofree Dagger Categories and Equivalence -/

/-- The rectangular banded structure induced on a cofree dagger category `(D, †, E)` over `B`
by transporting the canonical structure on `CofreeDagger B` along `strictDaggerIsoOfIsCofreeOver`.
-/
@[instance_reducible]
noncomputable def rectangularBandedOfIsCofreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) : RectangularBanded D :=
  rectangularBandedOfStrictDaggerIso (strictDaggerIsoOfIsCofreeOver hE).symm

/-- Object round-trip identity `(cofreeLift hE (CofreeDagger.proj B)).obj ⟨E.obj X⟩ = X`. -/
theorem cofreeLift_proj_obj_eq
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) (X : D) :
    (cofreeLift hE (CofreeDagger.proj B)).obj ⟨E.obj X⟩ = X := by
  calc
    (cofreeLift hE (CofreeDagger.proj B)).obj ⟨E.obj X⟩ =
        (strictDaggerIsoOfIsCofreeOver hE).inv.obj ⟨E.obj X⟩ := by
      rw [← strictDaggerIsoOfIsCofreeOver_inv_eq hE]
    _ = (strictDaggerIsoOfIsCofreeOver hE).inv.obj ((CofreeDagger.lift E).obj X) := by
      rw [CofreeDagger.lift_obj]
    _ = (strictDaggerIsoOfIsCofreeOver hE).inv.obj
          ((strictDaggerIsoOfIsCofreeOver hE).hom.obj X) := by
      rw [← strictDaggerIsoOfIsCofreeOver_hom hE]
    _ = X := (strictDaggerIsoOfIsCofreeOver hE).inv_hom_obj X

/-- Explicit formula for `homMul` in `rectangularBandedOfIsCofreeOver hE`:
`f *_E g = (cofreeLift hE (CofreeDagger.proj B)).map ⟨E.map f, E.map g†⟩` up to object transport.
-/
theorem rectangularBandedOfIsCofreeOver_homMul
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) {X Y : D} (f g : X ⟶ Y) :
    (rectangularBandedOfIsCofreeOver hE).homMul f g =
      eqToHom (cofreeLift_proj_obj_eq hE X).symm ≫
        (cofreeLift hE (CofreeDagger.proj B)).map
          (⟨E.map f, E.map g†⟩ : (⟨E.obj X⟩ : CofreeDagger B) ⟶ ⟨E.obj Y⟩) ≫
        eqToHom (cofreeLift_proj_obj_eq hE Y) := by
  let e := strictDaggerIsoOfIsCofreeOver hE
  have hspec : e.symm.inv ⋙ CofreeDagger.proj B = E := by
    rw [StrictDaggerIso.symm_inv, strictDaggerIsoOfIsCofreeOver_hom, CofreeDagger.lift_spec]
  have hobj (Z : D) : e.symm.inv.obj Z = ⟨E.obj Z⟩ :=
    CofreeDagger.ext (Functor.congr_obj hspec Z)
  have hmul :
      CofreeDagger.homMul (e.symm.inv.map f) (e.symm.inv.map g) =
        eqToHom (hobj X) ≫
          (⟨E.map f, E.map g†⟩ : (⟨E.obj X⟩ : CofreeDagger B) ⟶ ⟨E.obj Y⟩) ≫
          eqToHom (hobj Y).symm := by
    refine CofreeDagger.hom_ext ?_ ?_
    · have hf := Functor.congr_hom hspec f
      simp only [Functor.comp_obj, Functor.comp_map, CofreeDagger.proj_map] at hf
      rw [CofreeDagger.homMul_fst, hf, CofreeDagger.comp_fst, CofreeDagger.comp_fst,
        CofreeDagger.eqToHom_fst, CofreeDagger.eqToHom_fst]
      rfl
    · have hg := Functor.congr_hom hspec (g†)
      simp only [Functor.comp_obj, Functor.comp_map, CofreeDagger.proj_map] at hg
      have _ : e.symm.inv.IsDagger := e.symm.inv_isDagger
      have hgsnd : (e.symm.inv.map g).snd = (e.symm.inv.map (g†)).fst := by
        rw [← CofreeDagger.dagger_fst, ← Functor.IsDagger.map_dagger]
      rw [CofreeDagger.homMul_snd, hgsnd, hg, CofreeDagger.comp_snd, CofreeDagger.comp_snd,
        CofreeDagger.eqToHom_snd, CofreeDagger.eqToHom_snd]
      simp only [Category.assoc]
      rfl
  rw [rectangularBandedOfIsCofreeOver, rectangularBandedOfStrictDaggerIso_homMul,
    cofreeDagger_rectangularBanded_homMul_eq]
  change eqToHom (e.symm.hom_inv_obj X).symm ≫
      e.symm.hom.map (CofreeDagger.homMul (e.symm.inv.map f) (e.symm.inv.map g)) ≫
      eqToHom (e.symm.hom_inv_obj Y) = _
  rw [hmul, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  have hhom := Functor.congr_hom ((StrictDaggerIso.symm_hom e).trans
    (strictDaggerIsoOfIsCofreeOver_inv_eq hE))
    (⟨E.map f, E.map g†⟩ : (⟨E.obj X⟩ : CofreeDagger B) ⟶ ⟨E.obj Y⟩)
  rw [hhom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Applying `E.map` to `(rectangularBandedOfIsCofreeOver hE).homMul f g` recovers `E.map f`. -/
@[grind =]
theorem map_rectangularBandedOfIsCofreeOver_homMul
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) {X Y : D} (f g : X ⟶ Y) :
    E.map ((rectangularBandedOfIsCofreeOver hE).homMul f g) = E.map f := by
  rw [rectangularBandedOfIsCofreeOver_homMul, Functor.map_comp, Functor.map_comp]
  let p : (⟨E.obj X⟩ : CofreeDagger B) ⟶ ⟨E.obj Y⟩ := ⟨E.map f, E.map g†⟩
  have h1 : HEq
      (E.map (eqToHom (cofreeLift_proj_obj_eq hE X).symm) ≫
        E.map ((cofreeLift hE (CofreeDagger.proj B)).map p) ≫
        E.map (eqToHom (cofreeLift_proj_obj_eq hE Y)))
      (E.map ((cofreeLift hE (CofreeDagger.proj B)).map p)) := by
    rw [eqToHom_map, eqToHom_map]
    exact (conj_eqToHom_iff_heq _ _
      (congrArg E.obj (cofreeLift_proj_obj_eq hE X).symm)
      (congrArg E.obj (cofreeLift_proj_obj_eq hE Y).symm)).1 rfl
  have hspec := Functor.congr_hom (cofreeLift_spec hE (CofreeDagger.proj B)) p
  have h2 : HEq (E.map ((cofreeLift hE (CofreeDagger.proj B)).map p)) (E.map f) :=
    (conj_eqToHom_iff_heq _ _
      (Functor.congr_obj (cofreeLift_spec hE (CofreeDagger.proj B)) ⟨E.obj X⟩)
      (Functor.congr_obj (cofreeLift_spec hE (CofreeDagger.proj B)) ⟨E.obj Y⟩)).1
      (by simpa only [Functor.comp_map, CofreeDagger.proj_map] using hspec)
  exact eq_of_heq (h1.trans h2)

/-- `CofreeDagger.lift E` preserves `homMul` with respect to
`rectangularBandedOfIsCofreeOver hE`. -/
theorem preservesHomMul_cofreeDaggerLift_of_isCofreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    PreservesHomMul (CofreeDagger.lift E) := by
  let _ := rectangularBandedOfIsCofreeOver hE
  refine ⟨fun {X Y} f g ↦ ?_⟩
  refine CofreeDagger.hom_ext ?_ ?_
  · rw [CofreeDagger.lift_map_fst, cofreeDagger_rectangularBanded_homMul_eq,
      CofreeDagger.homMul_fst, CofreeDagger.lift_map_fst,
      map_rectangularBandedOfIsCofreeOver_homMul]
  · rw [CofreeDagger.lift_map_snd, cofreeDagger_rectangularBanded_homMul_eq,
      CofreeDagger.homMul_snd, CofreeDagger.lift_map_snd,
      RectangularBanded.dagger_homMul_eq, map_rectangularBandedOfIsCofreeOver_homMul]

/-- Applying `rectangularBandedOfIsCofreeOver` to the canonical cofree dagger category
`(CofreeDagger B, †, CofreeDagger.proj B)` recovers `instRectangularBandedCofreeDagger B`. -/
theorem rectangularBandedOfIsCofreeOver_cofreeDaggerProj (B : Type u) [Category.{v} B] :
    rectangularBandedOfIsCofreeOver (isCofreeOver_cofreeDaggerProj B) =
      instRectangularBandedCofreeDagger B := by
  refine RectangularBanded.ext fun {X Y} f g ↦ ?_
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  rw [rectangularBandedOfIsCofreeOver_homMul]
  have hid : cofreeLift (isCofreeOver_cofreeDaggerProj B) (CofreeDagger.proj B) =
      𝟭 (CofreeDagger B) := by
    rw [cofreeLift_cofreeDaggerProj]
    exact (CofreeDagger.lift_unique (𝟭 (CofreeDagger B)) rfl).symm
  rw [Functor.congr_hom hid]
  simp only [Functor.id_obj, Functor.id_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  refine CofreeDagger.hom_ext ?_ ?_
  · simp only [CofreeDagger.comp_fst, CofreeDagger.eqToHom_fst,
      cofreeDagger_rectangularBanded_homMul_eq, CofreeDagger.homMul_fst, CofreeDagger.proj_map]
    change eqToHom rfl ≫ f.fst ≫ eqToHom rfl = f.fst
    simp
  · simp only [CofreeDagger.comp_snd, CofreeDagger.eqToHom_snd,
      cofreeDagger_rectangularBanded_homMul_eq, CofreeDagger.homMul_snd, CofreeDagger.proj_map]
    change (eqToHom rfl ≫ g.snd) ≫ eqToHom rfl = g.snd
    simp

/-- A dagger category `(D, †)` is cofree if and only if it admits a rectangular banded
structure. -/
theorem isCofree_iff_nonempty_rectangularBanded {D : Type u} [DaggerCategory.{v} D] :
    IsCofree D ↔ Nonempty (RectangularBanded D) := by
  rw [isCofree_iff]
  constructor
  · rintro ⟨B, _, E, hE⟩
    exact ⟨rectangularBandedOfIsCofreeOver hE⟩
  · rintro ⟨r⟩
    let _ := r
    exact ⟨BandQuot D, BandQuot.instCategory D, BandQuot.proj D, isCofreeOver_bandQuotProj D⟩

private theorem bandQuot_homMk_conj {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]
    {X Y X' Y' : D} (hX : X' = X) (hY : Y' = Y) (f : X ⟶ Y) :
    HEq (BandQuot.homMk (eqToHom hX ≫ f ≫ eqToHom hY.symm)) (BandQuot.homMk f) := by
  subst hX hY
  simp

/-- Starting with a rectangular banded dagger category `(D, †, r)`, passing to `BandQuot D`, and
taking the induced rectangular banded structure recovers `r`. -/
theorem rectangularBandedOfIsCofreeOver_bandQuotProj
    (D : Type u) [DaggerCategory.{v} D] [r : RectangularBanded D] :
    rectangularBandedOfIsCofreeOver (isCofreeOver_bandQuotProj D) = r := by
  refine RectangularBanded.ext fun {X Y} f g ↦ ?_
  rw [rectangularBandedOfIsCofreeOver_homMul]
  rw [Functor.congr_hom (cofreeLift_bandQuotProj_eq (D := D) (CofreeDagger.proj (BandQuot D)))]
  have hX : ((CofreeDagger.proj (BandQuot D)).obj ⟨(BandQuot.proj D).obj X⟩).as = X := by
    rw [CofreeDagger.proj_obj, BandQuot.proj_obj]
  have hY : ((CofreeDagger.proj (BandQuot D)).obj ⟨(BandQuot.proj D).obj Y⟩).as = Y := by
    rw [CofreeDagger.proj_obj, BandQuot.proj_obj]
  let p : (⟨(BandQuot.proj D).obj X⟩ : CofreeDagger (BandQuot D)) ⟶
      ⟨(BandQuot.proj D).obj Y⟩ :=
    ⟨(BandQuot.proj D).map f, (BandQuot.proj D).map g†⟩
  have h1 : (CofreeDagger.proj (BandQuot D)).map p =
      BandQuot.homMk (eqToHom hX ≫ f ≫ eqToHom hY.symm) := by
    rw [CofreeDagger.proj_map]
    exact eq_of_heq (bandQuot_homMk_conj hX hY f).symm
  have h2 : (CofreeDagger.proj (BandQuot D)).map p† =
      BandQuot.homMk (eqToHom hY ≫ g† ≫ eqToHom hX.symm) := by
    rw [CofreeDagger.proj_map]
    exact eq_of_heq (bandQuot_homMk_conj hY hX (g†)).symm
  rw [bandQuotLift_map_eq (CofreeDagger.proj (BandQuot D)) h1 h2]
  simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_eqToHom,
    DaggerCategory.dagger_dagger, Category.assoc]
  rw [← RectangularBanded.comp_homMul]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]

/-! ### 5. Identification of `BandQuot D` with `E.ImageCategory` and Three-Way Equality -/

/-- For a cofree dagger category `(D, †, E)`, two parallel morphisms in `D` are related by
Green's $\mathcal{R}$-relation under `rectangularBandedOfIsCofreeOver hE` iff `E.map f = E.map g`.
-/
theorem bandQuotRel_ofIsCofreeOver_iff
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) {X Y : D} (f g : X ⟶ Y) :
    @BandQuot.rel D _ (rectangularBandedOfIsCofreeOver hE) X Y f g ↔ E.map f = E.map g := by
  let _ := rectangularBandedOfIsCofreeOver hE
  rw [BandQuot.rel_iff]
  constructor
  · intro h
    rw [← h]
    exact (map_rectangularBandedOfIsCofreeOver_homMul hE f g).symm
  · intro h
    rw [rectangularBandedOfIsCofreeOver_homMul]
    have hpair : (⟨E.map f, E.map g†⟩ : (⟨E.obj X⟩ : CofreeDagger B) ⟶ ⟨E.obj Y⟩) =
        ⟨E.map g, E.map g†⟩ := by
      rw [h]
    rw [hpair, ← rectangularBandedOfIsCofreeOver_homMul hE g g]
    exact RectangularBanded.homMul_idem_eq g

/-- Equivalence classes in `BandQuot D` (under `rectangularBandedOfIsCofreeOver hE`) coincide iff
their images under `E` coincide. -/
theorem bandQuotHomMk_eq_iff_ofIsCofreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) {X Y : D} (f g : X ⟶ Y) :
    @BandQuot.homMk D _ (rectangularBandedOfIsCofreeOver hE) X Y f =
      @BandQuot.homMk D _ (rectangularBandedOfIsCofreeOver hE) X Y g ↔ E.map f = E.map g := by
  let _ := rectangularBandedOfIsCofreeOver hE
  exact BandQuot.homMk_eq_iff.trans ((BandQuot.rel_iff).symm.trans
    (bandQuotRel_ofIsCofreeOver_iff hE f g))

/-- Canonical functor `E^\natural : BandQuot D ⥤ E.ImageCategory` sending `[f]` to `E.map f`. -/
noncomputable def bandQuotToImage
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    BandQuot D ⥤ E.ImageCategory :=
  let _ := rectangularBandedOfIsCofreeOver hE
  let _ := bijectiveObj_of_isCofreeOver hE
  { obj := fun X ↦ ⟨E.obj X.as⟩
    map := fun {X Y} φ ↦
      _root_.Quotient.liftOn φ (fun f ↦ ⟨E.map f, E.imageMorphism_map f⟩)
        fun f g h ↦ WideSubcategory.hom_ext E.imageMorphism
          ((bandQuotRel_ofIsCofreeOver_iff hE f g).mp h)
    map_id := fun X ↦ WideSubcategory.hom_ext E.imageMorphism (E.map_id X.as)
    map_comp := fun {X Y Z} φ ψ ↦ by
      refine _root_.Quotient.inductionOn φ fun f ↦ ?_
      refine _root_.Quotient.inductionOn ψ fun g ↦ ?_
      exact WideSubcategory.hom_ext E.imageMorphism (E.map_comp f g) }

/-- Object action of `bandQuotToImage`. -/
@[simp]
theorem bandQuotToImage_obj
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) (X : BandQuot D) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotToImage hE).obj X = ⟨E.obj X.as⟩ := by rfl

/-- Morphism action of `bandQuotToImage` on quotient classes `BandQuot.homMk f`. -/
@[simp]
theorem bandQuotToImage_map_homMk
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) {X Y : D} (f : X ⟶ Y) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotToImage hE).map (BandQuot.homMk f) =
      eqToHom (bandQuotToImage_obj hE (BandQuot.mk X)) ≫
        ⟨E.map f, E.imageMorphism_map f⟩ ≫
        eqToHom (bandQuotToImage_obj hE (BandQuot.mk Y)).symm := by
  intro _ _
  have h1 : (bandQuotToImage hE).map (BandQuot.homMk f) = ⟨E.map f, E.imageMorphism_map f⟩ := by
    rw [BandQuot.homMk_def]
    rfl
  exact (conj_eqToHom_iff_heq ((bandQuotToImage hE).map (BandQuot.homMk f))
    (⟨E.map f, E.imageMorphism_map f⟩ : (⟨E.obj X⟩ : E.ImageCategory) ⟶ ⟨E.obj Y⟩)
    (bandQuotToImage_obj hE (BandQuot.mk X))
    (bandQuotToImage_obj hE (BandQuot.mk Y))).2 (heq_of_eq h1)

private theorem bandQuotToImage_full
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotToImage hE).Full := by
  intro _ _
  refine ⟨fun {X Y} g ↦ ?_⟩
  have hgprop : E.imageMorphism
      (eqToHom (congrArg WideSubcategory.obj (bandQuotToImage_obj hE X)).symm ≫
        g.hom ≫ eqToHom (congrArg WideSubcategory.obj (bandQuotToImage_obj hE Y))) := by
    have heq1 : eqToHom (congrArg WideSubcategory.obj (bandQuotToImage_obj hE X)).symm =
        (eqToHom (bandQuotToImage_obj hE X).symm).hom := by
      cases bandQuotToImage_obj hE X; rfl
    have heq2 : eqToHom (congrArg WideSubcategory.obj (bandQuotToImage_obj hE Y)) =
        (eqToHom (bandQuotToImage_obj hE Y)).hom := by
      cases bandQuotToImage_obj hE Y; rfl
    rw [heq1, heq2]
    exact ((eqToHom (bandQuotToImage_obj hE X).symm ≫ g ≫
      eqToHom (bandQuotToImage_obj hE Y)) : ⟨E.obj X.as⟩ ⟶ ⟨E.obj Y.as⟩).property
  obtain ⟨f, hf⟩ := (E.imageMorphism_iff_of_bijective).mp hgprop
  refine ⟨BandQuot.homMk f, ?_⟩
  rw [bandQuotToImage_map_homMk]
  apply WideSubcategory.hom_ext E.imageMorphism
  simp only [WideSubcategory.comp_def]
  rw [← hf]
  have heqX : (eqToHom (bandQuotToImage_obj hE X)).hom =
      eqToHom (congrArg WideSubcategory.obj (bandQuotToImage_obj hE X)) := by
    cases bandQuotToImage_obj hE X; rfl
  have heqY : (eqToHom (bandQuotToImage_obj hE Y).symm).hom =
      eqToHom (congrArg WideSubcategory.obj (bandQuotToImage_obj hE Y).symm) := by
    cases bandQuotToImage_obj hE Y; rfl
  rw [heqX, heqY]
  simp [Category.assoc]

private theorem bandQuotToImage_faithful
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotToImage hE).Faithful := by
  intro _ _
  refine ⟨fun {X Y} φ₁ φ₂ h ↦ ?_⟩
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  obtain ⟨f, rfl⟩ := @bandQuot_exists_rep D _ (rectangularBandedOfIsCofreeOver hE) ⟨X⟩ ⟨Y⟩ φ₁
  obtain ⟨g, rfl⟩ := @bandQuot_exists_rep D _ (rectangularBandedOfIsCofreeOver hE) ⟨X⟩ ⟨Y⟩ φ₂
  rw [bandQuotToImage_map_homMk, bandQuotToImage_map_homMk] at h
  have h' := congrArg (fun k ↦ (eqToHom (bandQuotToImage_obj hE (BandQuot.mk X)).symm ≫ k ≫
    eqToHom (bandQuotToImage_obj hE (BandQuot.mk Y))).hom) h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id] at h'
  exact (bandQuotHomMk_eq_iff_ofIsCofreeOver hE f g).mpr h'

private theorem bandQuotToImage_bijective_obj
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    Function.Bijective (bandQuotToImage hE).obj := by
  intro _ _
  refine ⟨fun X Y h ↦ ?_, fun Y ↦ ?_⟩
  · rw [bandQuotToImage_obj, bandQuotToImage_obj] at h
    exact BandQuot.ext ((bijective_obj_of_isCofreeOver hE).injective
      (congrArg WideSubcategory.obj h))
  · obtain ⟨X, hX⟩ := (bijective_obj_of_isCofreeOver hE).surjective Y.obj
    refine ⟨BandQuot.mk X, ?_⟩
    rw [bandQuotToImage_obj]
    exact WideSubcategory.ext hX

/-- Strict isomorphism of categories `BandQuot D ≅ E.ImageCategory` under the induced rectangular
banded structure `rectangularBandedOfIsCofreeOver hE`. -/
noncomputable def bandQuotStrictCatIsoImageCategory
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    StrictCatIso (BandQuot D) E.ImageCategory :=
  let _ := rectangularBandedOfIsCofreeOver hE
  let _ := bijectiveObj_of_isCofreeOver hE
  let _ := bandQuotToImage_full hE
  let _ := bandQuotToImage_faithful hE
  StrictCatIso.ofBijective (bandQuotToImage hE) (bandQuotToImage_bijective_obj hE)

/-- The forward functor of `bandQuotStrictCatIsoImageCategory` is `bandQuotToImage hE`. -/
@[simp]
theorem bandQuotStrictCatIsoImageCategory_hom
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotStrictCatIsoImageCategory hE).hom = bandQuotToImage hE := by
  intro _ _
  let _ := bandQuotToImage_full hE
  let _ := bandQuotToImage_faithful hE
  exact StrictCatIso.ofBijective_hom (bandQuotToImage hE) (bandQuotToImage_bijective_obj hE)

/-- Forward object evaluation of `bandQuotStrictCatIsoImageCategory`. -/
theorem bandQuotStrictCatIsoImageCategory_hom_obj
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) (X : BandQuot D) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotStrictCatIsoImageCategory hE).hom.obj X = ⟨E.obj X.as⟩ := by
  intro _ _
  rw [bandQuotStrictCatIsoImageCategory_hom, bandQuotToImage_obj]

/-- Forward morphism evaluation of `bandQuotStrictCatIsoImageCategory` on `BandQuot.homMk f`. -/
@[simp]
theorem bandQuotStrictCatIsoImageCategory_hom_map_homMk
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) {X Y : D} (f : X ⟶ Y) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotStrictCatIsoImageCategory hE).hom.map (BandQuot.homMk f) =
      eqToHom (bandQuotStrictCatIsoImageCategory_hom_obj hE (BandQuot.mk X)) ≫
        ⟨E.map f, E.imageMorphism_map f⟩ ≫
        eqToHom (bandQuotStrictCatIsoImageCategory_hom_obj hE (BandQuot.mk Y)).symm := by
  intro _ _
  have h := Functor.congr_hom (bandQuotStrictCatIsoImageCategory_hom hE) (BandQuot.homMk f)
  rw [h, bandQuotToImage_map_homMk]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Inverse object evaluation of `bandQuotStrictCatIsoImageCategory` at `⟨E.obj X⟩`. -/
@[simp]
theorem bandQuotStrictCatIsoImageCategory_inv_obj
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) (X : D) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotStrictCatIsoImageCategory hE).inv.obj ⟨E.obj X⟩ = BandQuot.mk X := by
  intro _ _
  rw [← bandQuotStrictCatIsoImageCategory_hom_obj hE (BandQuot.mk X)]
  exact (bandQuotStrictCatIsoImageCategory hE).inv_hom_obj (BandQuot.mk X)

/-- Inverse morphism evaluation of `bandQuotStrictCatIsoImageCategory` on `E.imageFactor.map f`.
-/
theorem bandQuotStrictCatIsoImageCategory_inv_map
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) {X Y : D} (f : X ⟶ Y) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    (bandQuotStrictCatIsoImageCategory hE).inv.map (E.imageFactor.map f) =
      eqToHom (bandQuotStrictCatIsoImageCategory_inv_obj hE X) ≫
        BandQuot.homMk f ≫
        eqToHom (bandQuotStrictCatIsoImageCategory_inv_obj hE Y).symm := by
  intro _ _
  let e := bandQuotStrictCatIsoImageCategory hE
  have h1 : e.hom = bandQuotToImage hE := bandQuotStrictCatIsoImageCategory_hom hE
  have hobjX : E.imageFactor.obj X = e.hom.obj (BandQuot.mk X) := by
    rw [h1, bandQuotToImage_obj]
    exact WideSubcategory.ext (E.imageFactor_obj X)
  have hobjY : E.imageFactor.obj Y = e.hom.obj (BandQuot.mk Y) := by
    rw [h1, bandQuotToImage_obj]
    exact WideSubcategory.ext (E.imageFactor_obj Y)
  have heq : ∀ {A B' : E.ImageCategory} (p : A = B'),
      (eqToHom p).hom = eqToHom (congrArg WideSubcategory.obj p) := by
    intro A B' p; cases p; rfl
  have hmap : E.imageFactor.map f =
      eqToHom hobjX ≫ e.hom.map (BandQuot.homMk f) ≫ eqToHom hobjY.symm := by
    have hc := Functor.congr_hom h1 (BandQuot.homMk f)
    apply WideSubcategory.hom_ext E.imageMorphism
    simp only [WideSubcategory.comp_def, Functor.imageFactor_map_hom]
    rw [hc, bandQuotToImage_map_homMk]
    simp only [WideSubcategory.comp_def, heq, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]
    change E.map f = eqToHom rfl ≫ E.map f ≫ eqToHom rfl
    simp
  have h2 := Functor.congr_hom e.hom_inv_id (BandQuot.homMk f)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h2
  rw [hmap, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, h2]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

/-- The composite functor `I_E ∘ E^\natural : BandQuot D ⥤ B` factoring `E` through
`BandQuot.proj D`. -/
noncomputable def bandQuotToBase
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    BandQuot D ⥤ B :=
  let _ := rectangularBandedOfIsCofreeOver hE
  let _ := bijectiveObj_of_isCofreeOver hE
  (bandQuotStrictCatIsoImageCategory hE).hom ⋙ E.imageIncl

/-- Definitional formula for `bandQuotToBase`. -/
theorem bandQuotToBase_def
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    let _ := bijectiveObj_of_isCofreeOver hE
    bandQuotToBase hE = (bandQuotStrictCatIsoImageCategory hE).hom ⋙ E.imageIncl := by
  rfl

/-- Object action of `bandQuotToBase`. -/
@[simp]
theorem bandQuotToBase_obj
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) (X : BandQuot D) :
    let _ := rectangularBandedOfIsCofreeOver hE
    (bandQuotToBase hE).obj X = E.obj X.as := by
  intro _
  let _ := bijectiveObj_of_isCofreeOver hE
  rw [bandQuotToBase_def, Functor.comp_obj, bandQuotStrictCatIsoImageCategory_hom_obj]
  rfl

/-- Morphism action of `bandQuotToBase` on quotient classes `BandQuot.homMk f`. -/
@[simp]
theorem bandQuotToBase_map_homMk
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) {X Y : D} (f : X ⟶ Y) :
    let _ := rectangularBandedOfIsCofreeOver hE
    (bandQuotToBase hE).map (BandQuot.homMk f) =
      eqToHom (bandQuotToBase_obj hE (BandQuot.mk X)) ≫ E.map f ≫
        eqToHom (bandQuotToBase_obj hE (BandQuot.mk Y)).symm := by
  intro _
  let _ := bijectiveObj_of_isCofreeOver hE
  have hm := bandQuotStrictCatIsoImageCategory_hom_map_homMk hE f
  dsimp only at hm
  have h1 : (bandQuotToBase hE).map (BandQuot.homMk f) =
      E.imageIncl.map ((bandQuotStrictCatIsoImageCategory hE).hom.map (BandQuot.homMk f)) := rfl
  rw [h1, hm]
  have heq : ∀ {A B' : E.ImageCategory} (p : A = B'),
      (eqToHom p).hom = eqToHom (congrArg WideSubcategory.obj p) := by
    intro A B' p; cases p; rfl
  simp only [E.imageIncl.map_comp, Functor.imageIncl_map, heq]
  rfl

/-- `bandQuotToBase hE : BandQuot D ⥤ B` is faithful. -/
theorem bandQuotToBase_faithful
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    (bandQuotToBase hE).Faithful := by
  intro _
  refine ⟨fun {X Y} φ₁ φ₂ h ↦ ?_⟩
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  obtain ⟨f, rfl⟩ := @bandQuot_exists_rep D _ (rectangularBandedOfIsCofreeOver hE) ⟨X⟩ ⟨Y⟩ φ₁
  obtain ⟨g, rfl⟩ := @bandQuot_exists_rep D _ (rectangularBandedOfIsCofreeOver hE) ⟨X⟩ ⟨Y⟩ φ₂
  have hf := bandQuotToBase_map_homMk hE f
  have hg := bandQuotToBase_map_homMk hE g
  dsimp only at hf hg
  rw [hf, hg] at h
  have h' := congrArg (fun k ↦ eqToHom (bandQuotToBase_obj hE (BandQuot.mk X)).symm ≫ k ≫
    eqToHom (bandQuotToBase_obj hE (BandQuot.mk Y))) h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id] at h'
  exact (bandQuotHomMk_eq_iff_ofIsCofreeOver hE f g).mpr h'

/-- `BandQuot.proj D ⋙ bandQuotToBase hE = E`. -/
@[simp]
theorem proj_comp_bandQuotToBase
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    BandQuot.proj D ⋙ bandQuotToBase hE = E := by
  intro _
  refine Functor.hext (fun X ↦ bandQuotToBase_obj hE (BandQuot.mk X)) fun X Y f ↦ ?_
  refine (conj_eqToHom_iff_heq _ _ (bandQuotToBase_obj hE (BandQuot.mk X))
    (bandQuotToBase_obj hE (BandQuot.mk Y))).1 ?_
  have hm := bandQuotToBase_map_homMk hE f
  dsimp only at hm
  simp only [Functor.comp_map, BandQuot.proj_map]
  exact hm

/-- Uniqueness of the factorization `BandQuot.proj D ⋙ K = E`. -/
theorem bandQuot_factor_unique
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    ∀ K : BandQuot D ⥤ B, BandQuot.proj D ⋙ K = E → K = bandQuotToBase hE := by
  intro _ K hK
  have hobj : ∀ X : BandQuot D, K.obj X = (bandQuotToBase hE).obj X := fun X ↦ by
    rw [bandQuotToBase_obj]
    exact Functor.congr_obj hK X.as
  refine Functor.hext hobj fun X Y φ ↦ ?_
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  obtain ⟨f, rfl⟩ := @bandQuot_exists_rep D _ (rectangularBandedOfIsCofreeOver hE) ⟨X⟩ ⟨Y⟩ φ
  have hKmap : K.map (BandQuot.homMk f) =
      eqToHom (Functor.congr_obj hK X) ≫ E.map f ≫ eqToHom (Functor.congr_obj hK Y).symm :=
    Functor.congr_hom hK f
  have h1 : HEq (K.map (BandQuot.homMk f)) (E.map f) :=
    (conj_eqToHom_iff_heq _ _ (Functor.congr_obj hK X) (Functor.congr_obj hK Y)).1 hKmap
  have hm := bandQuotToBase_map_homMk hE f
  dsimp only at hm
  have h2 : HEq (E.map f) ((bandQuotToBase hE).map (BandQuot.homMk f)) :=
    ((conj_eqToHom_iff_heq _ _ (bandQuotToBase_obj hE (BandQuot.mk X))
      (bandQuotToBase_obj hE (BandQuot.mk Y))).1 hm).symm
  exact h1.trans h2

/-- Existence and uniqueness of the functor `K : BandQuot D ⥤ B` satisfying
`BandQuot.proj D ⋙ K = E`. -/
theorem existsUnique_bandQuot_factor_of_isCofreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    ∃! K : BandQuot D ⥤ B, BandQuot.proj D ⋙ K = E :=
  ⟨bandQuotToBase hE, proj_comp_bandQuotToBase hE, bandQuot_factor_unique hE⟩

private theorem rectangularBandedOfIsCofreeOver_eq_of_functor_eq
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E₁ E₂ : D ⥤ B} (hE₁ : IsCofreeOver E₁) (hE₂ : IsCofreeOver E₂) (hEq : E₁ = E₂) :
    rectangularBandedOfIsCofreeOver hE₁ = rectangularBandedOfIsCofreeOver hE₂ := by
  subst hEq
  rfl

/-- Composing a cofree projection `E : D ⥤ B` with a strict category isomorphism
`e : StrictCatIso B B₂` induces the same rectangular banded structure on `D`. -/
theorem rectangularBandedOfIsCofreeOver_comp_strictCatIso
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {B₂ : Type u₃} [Category.{v₃} B₂] {E : D ⥤ B} (hE : IsCofreeOver E)
    (e : StrictCatIso B B₂) :
    rectangularBandedOfIsCofreeOver (isCofreeOver_comp_strictCatIso hE e) =
      rectangularBandedOfIsCofreeOver hE := by
  refine RectangularBanded.ext fun {X Y} f g ↦ ?_
  rw [rectangularBandedOfIsCofreeOver_homMul, rectangularBandedOfIsCofreeOver_homMul]
  have hcomp : CofreeDagger.map e.hom ⋙
      cofreeLift (isCofreeOver_comp_strictCatIso hE e) (CofreeDagger.proj B₂) =
      cofreeLift hE (CofreeDagger.proj B) := by
    apply cofreeLift_unique hE
    calc
      (CofreeDagger.map e.hom ⋙
          cofreeLift (isCofreeOver_comp_strictCatIso hE e) (CofreeDagger.proj B₂)) ⋙ E =
          (CofreeDagger.map e.hom ⋙
              cofreeLift (isCofreeOver_comp_strictCatIso hE e) (CofreeDagger.proj B₂)) ⋙
            (E ⋙ (e.hom ⋙ e.inv)) := by
        rw [e.hom_inv_id, Functor.comp_id]
      _ = (CofreeDagger.map e.hom ⋙
            (cofreeLift (isCofreeOver_comp_strictCatIso hE e) (CofreeDagger.proj B₂) ⋙
              (E ⋙ e.hom))) ⋙ e.inv := by
        simp only [Functor.assoc]
      _ = (CofreeDagger.map e.hom ⋙ CofreeDagger.proj B₂) ⋙ e.inv := by
        rw [cofreeLift_spec]
      _ = (CofreeDagger.proj B ⋙ e.hom) ⋙ e.inv := by
        rw [CofreeDagger.map_comp_proj]
      _ = CofreeDagger.proj B := by
        rw [Functor.assoc, e.hom_inv_id, Functor.comp_id]
  let L1 := cofreeLift (isCofreeOver_comp_strictCatIso hE e) (CofreeDagger.proj B₂)
  let L2 := cofreeLift hE (CofreeDagger.proj B)
  let p : (⟨E.obj X⟩ : CofreeDagger B) ⟶ ⟨E.obj Y⟩ := ⟨E.map f, E.map g†⟩
  have hpair :
      (⟨(E ⋙ e.hom).map f, (E ⋙ e.hom).map g†⟩ :
        (⟨(E ⋙ e.hom).obj X⟩ : CofreeDagger B₂) ⟶ ⟨(E ⋙ e.hom).obj Y⟩) =
      (CofreeDagger.map e.hom).map p := rfl
  rw [hpair]
  have h1 : HEq
      (eqToHom (cofreeLift_proj_obj_eq (isCofreeOver_comp_strictCatIso hE e) X).symm ≫
        L1.map ((CofreeDagger.map e.hom).map p) ≫
        eqToHom (cofreeLift_proj_obj_eq (isCofreeOver_comp_strictCatIso hE e) Y))
      ((CofreeDagger.map e.hom ⋙ L1).map p) :=
    (conj_eqToHom_iff_heq _ ((CofreeDagger.map e.hom ⋙ L1).map p)
      (cofreeLift_proj_obj_eq (isCofreeOver_comp_strictCatIso hE e) X).symm
      (cofreeLift_proj_obj_eq (isCofreeOver_comp_strictCatIso hE e) Y).symm).1 rfl
  have h2 : HEq ((CofreeDagger.map e.hom ⋙ L1).map p) (L2.map p) :=
    (conj_eqToHom_iff_heq _ _ (Functor.congr_obj hcomp ⟨E.obj X⟩)
      (Functor.congr_obj hcomp ⟨E.obj Y⟩)).1 (Functor.congr_hom hcomp p)
  have h3 : HEq (L2.map p)
      (eqToHom (cofreeLift_proj_obj_eq hE X).symm ≫ L2.map p ≫
        eqToHom (cofreeLift_proj_obj_eq hE Y)) :=
    ((conj_eqToHom_iff_heq _ (L2.map p)
      (cofreeLift_proj_obj_eq hE X).symm (cofreeLift_proj_obj_eq hE Y).symm).1 rfl).symm
  exact eq_of_heq ((h1.trans h2).trans h3)

/-- The rectangular banded structure induced by `E.imageFactor` coincides with that induced by
`E`. -/
theorem rectangularBandedOfIsCofreeOver_imageFactor_eq
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ : E.BijectiveObj := bijectiveObj_of_isCofreeOver hE
    rectangularBandedOfIsCofreeOver (isCofreeOver_imageFactor hE) =
      rectangularBandedOfIsCofreeOver hE := by
  intro _
  let _ := rectangularBandedOfIsCofreeOver hE
  have hfac : BandQuot.proj D ⋙ (bandQuotStrictCatIsoImageCategory hE).hom = E.imageFactor := by
    refine Functor.hext (fun X ↦
        (bandQuotStrictCatIsoImageCategory_hom_obj hE (BandQuot.mk X)).trans
          (WideSubcategory.ext (E.imageFactor_obj X)).symm) fun X Y f ↦ ?_
    have hm := bandQuotStrictCatIsoImageCategory_hom_map_homMk hE f
    dsimp only at hm
    have h1 : HEq ((BandQuot.proj D ⋙ (bandQuotStrictCatIsoImageCategory hE).hom).map f)
        (⟨E.map f, E.imageMorphism_map f⟩ : (⟨E.obj X⟩ : E.ImageCategory) ⟶ ⟨E.obj Y⟩) :=
      (conj_eqToHom_iff_heq _ _
        (bandQuotStrictCatIsoImageCategory_hom_obj hE (BandQuot.mk X))
        (bandQuotStrictCatIsoImageCategory_hom_obj hE (BandQuot.mk Y))).1 hm
    have heq : ∀ {A B' : E.ImageCategory} (p : A = B'),
        (eqToHom p).hom = eqToHom (congrArg WideSubcategory.obj p) := by
      intro A B' p; cases p; rfl
    have h2 : HEq (⟨E.map f, E.imageMorphism_map f⟩ :
          (⟨E.obj X⟩ : E.ImageCategory) ⟶ ⟨E.obj Y⟩) (E.imageFactor.map f) :=
      ((conj_eqToHom_iff_heq (E.imageFactor.map f)
        (⟨E.map f, E.imageMorphism_map f⟩ : (⟨E.obj X⟩ : E.ImageCategory) ⟶ ⟨E.obj Y⟩)
        (WideSubcategory.ext (E.imageFactor_obj X))
        (WideSubcategory.ext (E.imageFactor_obj Y))).1 (by
          apply WideSubcategory.hom_ext E.imageMorphism
          simp only [WideSubcategory.comp_def, Functor.imageFactor_map_hom, heq]
          change E.map f = eqToHom rfl ≫ E.map f ≫ eqToHom rfl
          simp)).symm
    exact h1.trans h2
  calc
    rectangularBandedOfIsCofreeOver (isCofreeOver_imageFactor hE) =
        rectangularBandedOfIsCofreeOver
          (isCofreeOver_comp_strictCatIso (isCofreeOver_bandQuotProj D)
            (bandQuotStrictCatIsoImageCategory hE)) :=
      rectangularBandedOfIsCofreeOver_eq_of_functor_eq (isCofreeOver_imageFactor hE)
        (isCofreeOver_comp_strictCatIso (isCofreeOver_bandQuotProj D)
          (bandQuotStrictCatIsoImageCategory hE)) hfac.symm
    _ = rectangularBandedOfIsCofreeOver (isCofreeOver_bandQuotProj D) :=
      rectangularBandedOfIsCofreeOver_comp_strictCatIso (isCofreeOver_bandQuotProj D)
        (bandQuotStrictCatIsoImageCategory hE)
    _ = rectangularBandedOfIsCofreeOver hE :=
      rectangularBandedOfIsCofreeOver_bandQuotProj D

/-- The rectangular banded structure induced by `BandQuot.proj D` under `*_E` equals `*_E`. -/
theorem rectangularBandedOfIsCofreeOver_bandQuotProj_ofIsCofreeOver_eq
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    rectangularBandedOfIsCofreeOver (isCofreeOver_bandQuotProj D) =
      rectangularBandedOfIsCofreeOver hE := by
  let _ := rectangularBandedOfIsCofreeOver hE
  exact rectangularBandedOfIsCofreeOver_bandQuotProj D

/-- For a category `B`, the rectangular banded structure induced on `CofreeDagger B` by
`(CofreeDagger.proj B).imageFactor` agrees with `instRectangularBandedCofreeDagger B`. -/
theorem rectangularBandedOfIsCofreeOver_cofreeDaggerProj_imageFactor_eq
    (B : Type u) [Category.{v} B] :
    rectangularBandedOfIsCofreeOver (isCofreeOver_cofreeDaggerProj_imageFactor B) =
      instRectangularBandedCofreeDagger B :=
  (rectangularBandedOfIsCofreeOver_imageFactor_eq
    (isCofreeOver_cofreeDaggerProj B)).trans
    (rectangularBandedOfIsCofreeOver_cofreeDaggerProj B)

end Papers.arxiv_2609_14285
