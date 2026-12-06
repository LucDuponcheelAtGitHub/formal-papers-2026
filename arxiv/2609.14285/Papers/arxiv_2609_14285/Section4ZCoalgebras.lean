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

public import Papers.arxiv_2609_14285.Section4ZigzagDecomp
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Data.List.TFAE

/-!
# Section 4.3: Free Dagger Categories as Coalgebras

This module formalizes Section 4.3 ("Free Dagger Categories as Coalgebras",
`main.tex` lines 1133–1328) of Pacaud Lemay (*Characterizing
(Co)Free Dagger Categories*, `arXiv:2609.14285`), establishing the bijective correspondence between
zigzag structures and `DaggerCat.freeComonad`-coalgebra structures, the three-way equivalence
between free dagger categories, zigzag dagger categories, and `Z`-coalgebras, the strict category
isomorphism `ZZDaggerCat ≅ ZCoalgDaggerCat`, and the comonadicity of `Cat.freeDagger`, all proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14285.PreZigzagAllEntries`, `Papers.arxiv_2609_14285.IsZCoalgStr.obj_eq`,
  `Papers.arxiv_2609_14285.IsZCoalgStr.mapHom`,
  `Papers.arxiv_2609_14285.IsZCoalgStr.eval_normalForm`,
  `Papers.arxiv_2609_14285.IsZCoalgStr.allEntries_normalForm`: unpacking a `Z`-coalgebra.
- `Papers.arxiv_2609_14285.zCoalgFunctorOfIsFreeOver`,
  `Papers.arxiv_2609_14285.isZCoalgStr_zCoalgFunctorOfIsFreeOver`,
  `Papers.arxiv_2609_14285.zCoalgFunctorOfIsFreeOver_zigzagDaggerIncl`,
  `Papers.arxiv_2609_14285.isZCoalgStr_zigzagDaggerMap_incl`: free and canonical coalgebras.
- `Papers.arxiv_2609_14285.altZigzagToPreZigzagDagger`,
  `Papers.arxiv_2609_14285.preZigzagDaggerToAltZigzag`,
  `Papers.arxiv_2609_14285.zCoalgFunctorOfZigzag`,
  `Papers.arxiv_2609_14285.isZCoalgStr_zCoalgFunctorOfZigzag`,
  `Papers.arxiv_2609_14285.zigzagStructureOfIsZCoalgStr`,
  `Papers.arxiv_2609_14285.isFree_of_isZCoalg`,
  `Papers.arxiv_2609_14285.zigzagStructureEquivIsZCoalgStr`,
  `Papers.arxiv_2609_14285.isFree_tfae`, `Papers.arxiv_2609_14285.isFree_iff_isZCoalg`:
  bijection between zigzag structures and `Z`-coalgebra structures, canonical recovery, and TFAE.
- `Papers.arxiv_2609_14285.zCoalgFunctorOfZigzag_comp_map`,
  `Papers.arxiv_2609_14285.zCoalgHomOfZZDaggerHom`,
  `Papers.arxiv_2609_14285.preservesZig_of_zCoalgHom`,
  `Papers.arxiv_2609_14285.zzDaggerCatStrictIsoZCoalgDaggerCat`,
  `Papers.arxiv_2609_14285.zzDaggerCatEquivZCoalgDaggerCat`: strict isomorphism
  `ZZDaggerCat ≅ ZCoalgDaggerCat`.
- `Papers.arxiv_2609_14285.comparison_freeAdjForget_faithful`,
  `Papers.arxiv_2609_14285.comparison_freeAdjForget_full`,
  `Papers.arxiv_2609_14285.comparison_freeAdjForget_essSurj`,
  `Papers.arxiv_2609_14285.isEquivalence_comparison_freeAdjForget`,
  `Papers.arxiv_2609_14285.catEquivZCoalgDaggerCat`,
  `Papers.arxiv_2609_14285.zCoalgDaggerCatEquivCat`,
  `Papers.arxiv_2609_14285.zzDaggerCatEquivCat`,
  `Papers.arxiv_2609_14285.comonadicLeftAdjoint_freeDagger`: comonadicity of `Cat.freeDagger`.

## Source correspondence

Formalizes Section 4.3 (`\label{sec:coalg}`, `main.tex:1133–1328`) of Pacaud Lemay,
*Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`:
- Unpacking (`\label{eq:W-comp}`, `main.tex:1167–1185`): `IsZCoalgStr.obj_eq`,
  `IsZCoalgStr.eval_normalForm`, `IsZCoalgStr.allEntries_normalForm`.
- Lemma `\label{lemma:free-coalgebra}` & Corollary `\label{cor:free-canon-coalgebra}`
  (`main.tex:1189–1201`): `zCoalgFunctorOfIsFreeOver`, `isZCoalgStr_zCoalgFunctorOfIsFreeOver`,
  `zCoalgFunctorOfIsFreeOver_zigzagDaggerIncl`, `isZCoalgStr_zigzagDaggerMap_incl`.
- Propositions `\label{prop:zigzag-zalg}` & `\label{prop:zalg-zigzag}` (`\label{eq:Wzig-f}`,
  `main.tex:1205–1232`): `zCoalgFunctorOfZigzag`,
  `zCoalgFunctorOfZigzag_eq_zCoalgFunctorOfIsFreeOver`, `isZCoalgStr_zCoalgFunctorOfZigzag`,
  `zigzagStructureOfIsZCoalgStr`, `isFree_of_isZCoalg`.
- Theorem `\label{thm:coag=zigzag}`, Corollaries `\label{cor:Wzig=}` & `main.tex:1259–1262`,
  Theorem `\label{thm:full-free}` (`main.tex:1236–1272`):
  `zigzagStructureOfIsZCoalgStr_zCoalgFunctorOfZigzag`,
  `zCoalgFunctorOfZigzag_zigzagStructureOfIsZCoalgStr`, `zigzagStructureEquivIsZCoalgStr`,
  `zCoalgFunctorOfIsFreeOver_eq_zCoalgFunctorOfZigzag`,
  `zigzagStructureOfIsZCoalgStr_zCoalgFunctorOfIsFreeOver`,
  `zCoalgFunctorOfIsFreeOver_zigzagDaggerIncl_eq_zCoalgFunctorOfZigzag`, `isFree_tfae`,
  `isFree_iff_isZCoalg`.
- Lemmas & Theorem `\label{thm:zzdag=coalg}` (`main.tex:1287–1313`):
  `zCoalgFunctorOfZigzag_comp_map`, `zCoalgHomOfZZDaggerHom`, `preservesZig_of_zCoalgHom`,
  `zzDaggerCatStrictIsoZCoalgDaggerCat`, `zzDaggerCatEquivZCoalgDaggerCat`.
- Comonadicity theorem (`main.tex:1317–1322`): `comparison_freeAdjForget_faithful`,
  `comparison_freeAdjForget_full`, `comparison_freeAdjForget_essSurj`,
  `isEquivalence_comparison_freeAdjForget`, `catEquivZCoalgDaggerCat`, `zCoalgDaggerCatEquivCat`,
  `zzDaggerCatEquivCat`, `comonadicLeftAdjoint_freeDagger`.

## Formalization Notes

- In the proof of the lemma at `main.tex:1287–1299`, the intermediate claim (`\label{eq:ZF=FZ}`,
  `main.tex:1291`) that any zigzag dagger functor preserves zigzag decompositions entrywise fails
  for non-faithful zigzag dagger functors (for example, the unique functor into a terminal dagger
  category collapses a length-2 decomposition to length 1). The lemma itself holds and is proved
  directly via the universal property of `inclZig D₁` in `zCoalgFunctorOfZigzag_comp_map`.
- Minor typographical slips in `main.tex`: line 1146 swaps `\mathcal{N}` and `\mathcal{E}` in
  `\label{diag:VE}`; line 1160 writes `(\mathsf{Z}[\mathbb{D}], \dagger)` at the top-left of the
  coassociativity diagram instead of `(\mathbb{D}, \dagger)`; lines 1173 and 1224 omit `\dagger`
  on `{}_1\mathcal{W}(f)`; and line 1321 writes
  `\mathsf{Z}[\mathcal{G} \circ \mathbb{N}_{\mathbb{B}_1}]` (with `\mathbb{N}` instead of
  `\mathcal{N}`) without explicitly factoring `\mathcal{G} \circ \mathcal{N}_{\mathbb{B}_1}`
  through the zig inclusion `\mathcal{N}_{\mathbb{B}_2}` (handled via
  `preservesZig_of_zCoalgHom`).
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Unpacking a `Z`-Coalgebra Structure -/

section UnpackingZCoalg

/-- Predicate asserting that every morphism entry of a `PreZigzag` satisfies a morphism property.
-/
def PreZigzagAllEntries {B : Type u} [Category.{v} B] (P : MorphismProperty B) :
    ∀ {X Y : B}, ZigzagDagger.PreZigzag B X Y → Prop
  | _, _, .single f g => P f ∧ P g
  | _, _, .cons f g rest => P f ∧ P g ∧ PreZigzagAllEntries P rest

/-- Characterization of `PreZigzagAllEntries` on `PreZigzag.single`. -/
@[simp, grind =]
theorem preZigzagAllEntries_single {B : Type u} [Category.{v} B] (P : MorphismProperty B)
    {X M Y : B} (f : X ⟶ M) (g : Y ⟶ M) :
    PreZigzagAllEntries P (.single f g) ↔ P f ∧ P g := by exact Iff.rfl

/-- Characterization of `PreZigzagAllEntries` on `PreZigzag.cons`. -/
@[simp, grind =]
theorem preZigzagAllEntries_cons {B : Type u} [Category.{v} B] (P : MorphismProperty B)
    {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) (rest : ZigzagDagger.PreZigzag B Z Y) :
    PreZigzagAllEntries P (.cons f g rest) ↔ P f ∧ P g ∧ PreZigzagAllEntries P rest := by
  exact Iff.rfl

private theorem eqToHom_comp_comp_heq {C : Type u} [Category.{v} C]
    {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) :
    HEq (eqToHom hX.symm ≫ f ≫ eqToHom hY) f := by
  subst hX; subst hY; simp

private theorem preZigzag_single_eq_iff {B : Type u} [Category.{v} B] {X M₁ M₂ Y : B}
    {f₁ : X ⟶ M₁} {g₁ : Y ⟶ M₁} {f₂ : X ⟶ M₂} {g₂ : Y ⟶ M₂} :
    ZigzagDagger.PreZigzag.single f₁ g₁ = .single f₂ g₂ ↔
      M₁ = M₂ ∧ HEq f₁ f₂ ∧ HEq g₁ g₂ := by
  refine ⟨fun h ↦ by cases h; exact ⟨rfl, .rfl, .rfl⟩, ?_⟩
  rintro ⟨rfl, hf, hg⟩; cases eq_of_heq hf; cases eq_of_heq hg; rfl

private theorem preZigzag_cons_eq_iff {B : Type u} [Category.{v} B] {X M₁ M₂ Z₁ Z₂ Y : B}
    {f₁ : X ⟶ M₁} {g₁ : Z₁ ⟶ M₁} {r₁ : ZigzagDagger.PreZigzag B Z₁ Y}
    {f₂ : X ⟶ M₂} {g₂ : Z₂ ⟶ M₂} {r₂ : ZigzagDagger.PreZigzag B Z₂ Y} :
    ZigzagDagger.PreZigzag.cons f₁ g₁ r₁ = .cons f₂ g₂ r₂ ↔
      M₁ = M₂ ∧ Z₁ = Z₂ ∧ HEq f₁ f₂ ∧ HEq g₁ g₂ ∧ HEq r₁ r₂ := by
  refine ⟨fun h ↦ by cases h; exact ⟨rfl, rfl, .rfl, .rfl, .rfl⟩, ?_⟩
  rintro ⟨rfl, rfl, hf, hg, hr⟩
  cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hr; rfl

private theorem isIdHom_map_iff_of_faithful_obj_inj
    {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) [F.Faithful] (hobj : Function.Injective F.obj)
    {X Y : B₁} (u : X ⟶ Y) :
    ZigzagDagger.IsIdHom (F.map u) ↔ ZigzagDagger.IsIdHom u := by
  constructor
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨hFX, hmap⟩
    have hXY : X = Y := hobj hFX
    subst hXY
    have hu : u = 𝟙 X := F.map_injective (by simpa using hmap)
    subst hu
    exact ZigzagDagger.isIdHom_id X
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨rfl, rfl⟩
    exact (ZigzagDagger.isIdHom_iff _).mpr ⟨rfl, by simp⟩

private theorem preZigzag_isNormal_map_incl {B : Type u} [Category.{v} B]
    {X Y : B} {p : ZigzagDagger.PreZigzag B X Y} (hp : p.IsNormal) :
    (p.map (ZigzagDagger.incl B)).IsNormal := by
  have hobj : Function.Injective (ZigzagDagger.incl B).obj :=
    fun _ _ h ↦ congrArg ZigzagDagger.as h
  have hhead : ∀ {A C : B} (q : ZigzagDagger.PreZigzag B A C),
      (q.map (ZigzagDagger.incl B)).headIsId ↔ q.headIsId := fun q ↦ by
    cases q with
    | single f g =>
      rw [ZigzagDagger.PreZigzag.map_single, ZigzagDagger.PreZigzag.headIsId_single,
        ZigzagDagger.PreZigzag.headIsId_single]
      exact isIdHom_map_iff_of_faithful_obj_inj (ZigzagDagger.incl B) hobj f
    | cons f g rest =>
      rw [ZigzagDagger.PreZigzag.map_cons, ZigzagDagger.PreZigzag.headIsId_cons,
        ZigzagDagger.PreZigzag.headIsId_cons]
      exact isIdHom_map_iff_of_faithful_obj_inj (ZigzagDagger.incl B) hobj f
  induction p with
  | single f g =>
    rw [ZigzagDagger.PreZigzag.map_single, ZigzagDagger.PreZigzag.isNormal_single]
    trivial
  | cons f g rest ih =>
    simp only [ZigzagDagger.PreZigzag.map_cons, ZigzagDagger.PreZigzag.isNormal_cons,
      isIdHom_map_iff_of_faithful_obj_inj (ZigzagDagger.incl B) hobj, hhead] at hp ⊢
    exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

namespace IsZCoalgStr

variable {D : Type u} [DaggerCategory.{u} D] {W : D ⥤ ZigzagDagger D}

/-- A `Z`-coalgebra structure functor is a dagger functor. -/
theorem isDagger (hW : IsZCoalgStr W) : W.IsDagger := (isZCoalgStr_iff.mp hW).1

/-- The counit law `W ⋙ ZigzagDagger.lift (𝟭 D) = 𝟭 D` of a `Z`-coalgebra structure. -/
theorem counit (hW : IsZCoalgStr W) : W ⋙ ZigzagDagger.lift (𝟭 D) = 𝟭 D :=
  (isZCoalgStr_iff.mp hW).2.1

/-- The coassociativity law `W ⋙ ZigzagDagger.map (ZigzagDagger.incl D) = W ⋙ ZigzagDagger.map W`
of a `Z`-coalgebra structure. -/
theorem coassoc (hW : IsZCoalgStr W) :
    W ⋙ ZigzagDagger.map (ZigzagDagger.incl D) = W ⋙ ZigzagDagger.map W :=
  (isZCoalgStr_iff.mp hW).2.2

/-- A `Z`-coalgebra structure functor acts as `X ↦ ZigzagDagger.mk X` on objects. -/
theorem obj_eq (hW : IsZCoalgStr W) (X : D) : W.obj X = ZigzagDagger.mk X :=
  ZigzagDagger.ext (Functor.congr_obj hW.counit X)

/-- A `Z`-coalgebra structure functor is faithful. -/
theorem faithful (hW : IsZCoalgStr W) : W.Faithful :=
  Functor.Faithful.of_comp_iso (G := ZigzagDagger.lift (𝟭 D)) (H := 𝟭 D) (eqToIso hW.counit)

/-- Reindex `W.map f : W.obj X ⟶ W.obj Y` into `ZigzagDagger.mk X ⟶ ZigzagDagger.mk Y` using the
object identity `hW.obj_eq`. -/
def mapHom (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    ZigzagDagger.mk X ⟶ ZigzagDagger.mk Y :=
  eqToHom (hW.obj_eq X).symm ≫ W.map f ≫ eqToHom (hW.obj_eq Y)

/-- Definitional formula for `IsZCoalgStr.mapHom`. -/
theorem mapHom_def (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    hW.mapHom f = eqToHom (hW.obj_eq X).symm ≫ W.map f ≫ eqToHom (hW.obj_eq Y) := by rfl

/-- `IsZCoalgStr.mapHom` preserves identity morphisms. -/
@[simp] theorem mapHom_id (hW : IsZCoalgStr W) (X : D) :
    hW.mapHom (𝟙 X) = 𝟙 (ZigzagDagger.mk X) := by
  rw [mapHom, W.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- `IsZCoalgStr.mapHom` preserves composition. -/
@[simp] theorem mapHom_comp (hW : IsZCoalgStr W) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    hW.mapHom (f ≫ g) = hW.mapHom f ≫ hW.mapHom g := by
  simp only [mapHom, W.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- `IsZCoalgStr.mapHom` preserves the dagger operation. -/
@[simp] theorem mapHom_dagger (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    hW.mapHom (f†) = (hW.mapHom f)† := by
  have _ : W.IsDagger := hW.isDagger
  simp only [mapHom, Functor.IsDagger.map_dagger, DaggerCategory.dagger_comp,
    DaggerCategory.dagger_eqToHom, Category.assoc]

/-- Equality `hW.mapHom f = ZigzagDagger.homMk (.single f (𝟙 Y))` is equivalent to heterogeneous
equality between `W.map f` and `(ZigzagDagger.incl D).map f`. -/
theorem mapHom_eq_single_iff_heq (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    hW.mapHom f = ZigzagDagger.homMk (.single f (𝟙 Y)) ↔
      HEq (W.map f) ((ZigzagDagger.incl D).map f) := by
  have hheq := eqToHom_comp_comp_heq (hW.obj_eq X) (hW.obj_eq Y) (W.map f)
  have hincl : HEq (ZigzagDagger.homMk (.single f (𝟙 Y))) ((ZigzagDagger.incl D).map f) :=
    heq_of_eq (ZigzagDagger.incl_map f).symm
  exact ⟨fun h ↦ hheq.symm.trans ((heq_of_eq h).trans hincl),
    fun h ↦ eq_of_heq (hheq.trans (h.trans hincl.symm))⟩

private def strictFunctor (hW : IsZCoalgStr W) : D ⥤ ZigzagDagger D where
  obj X := ZigzagDagger.mk X
  map f := hW.mapHom f
  map_id X := hW.mapHom_id X
  map_comp f g := hW.mapHom_comp f g

private theorem strictFunctor_eq (hW : IsZCoalgStr W) : hW.strictFunctor = W :=
  Functor.hext (fun X ↦ (hW.obj_eq X).symm)
    fun X Y f ↦ eqToHom_comp_comp_heq (hW.obj_eq X) (hW.obj_eq Y) (W.map f)

/-- Canonical normal-form pre-zigzag representing `hW.mapHom f`. -/
noncomputable def normalForm (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    { p : ZigzagDagger.PreZigzag D X Y // p.IsNormal } :=
  ZigzagDagger.normalForm (hW.mapHom f)

/-- Quotienting `(hW.normalForm f).1` recovers `hW.mapHom f`. -/
@[simp] theorem homMk_normalForm (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    ZigzagDagger.homMk (hW.normalForm f).1 = hW.mapHom f :=
  ZigzagDagger.homMk_normalForm (hW.mapHom f)

/-- Evaluating the normal form of `W(f)` in `D` recovers `f`. -/
theorem eval_normalForm (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    (hW.normalForm f).1.eval (𝟭 D) = f := by
  have hcounit : hW.strictFunctor ⋙ ZigzagDagger.lift (𝟭 D) = 𝟭 D := by
    rw [hW.strictFunctor_eq]; exact hW.counit
  have hhom := Functor.congr_hom hcounit f
  have h1 : (hW.strictFunctor ⋙ ZigzagDagger.lift (𝟭 D)).map f =
      (hW.normalForm f).1.eval (𝟭 D) := by
    change (ZigzagDagger.lift (𝟭 D)).map (hW.mapHom f) = _
    rw [← hW.homMk_normalForm f, ZigzagDagger.lift_map_homMk]
  rw [h1] at hhom
  change (hW.normalForm f).1.eval (𝟭 D) = eqToHom rfl ≫ f ≫ eqToHom rfl at hhom
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hhom

private theorem allEntries_mapHom_eq_single_of_map_eq (hW : IsZCoalgStr W) {X Y : D}
    (p : ZigzagDagger.PreZigzag D X Y)
    (h : p.map hW.strictFunctor = p.map (ZigzagDagger.incl D)) :
    PreZigzagAllEntries (fun _ _ u ↦ hW.mapHom u = ZigzagDagger.homMk (.single u (𝟙 _))) p := by
  induction p with
  | single f g =>
    simp only [ZigzagDagger.PreZigzag.map_single] at h
    obtain ⟨_, hf, hg⟩ := preZigzag_single_eq_iff.mp h
    exact ⟨(eq_of_heq hf).trans (ZigzagDagger.incl_map f),
      (eq_of_heq hg).trans (ZigzagDagger.incl_map g)⟩
  | cons f g rest ih =>
    simp only [ZigzagDagger.PreZigzag.map_cons] at h
    obtain ⟨_, _, hf, hg, hrest⟩ := preZigzag_cons_eq_iff.mp h
    exact ⟨(eq_of_heq hf).trans (ZigzagDagger.incl_map f),
      (eq_of_heq hg).trans (ZigzagDagger.incl_map g), ih (eq_of_heq hrest)⟩

/-- Every entry `u` of the normal form of `W(f)` satisfies
`hW.mapHom u = ZigzagDagger.homMk (.single u (𝟙 _))`. -/
theorem allEntries_normalForm (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    PreZigzagAllEntries (fun _ _ u ↦ hW.mapHom u = ZigzagDagger.homMk (.single u (𝟙 _)))
      (hW.normalForm f).1 := by
  have hcoassoc : hW.strictFunctor ⋙ ZigzagDagger.map (ZigzagDagger.incl D) =
      hW.strictFunctor ⋙ ZigzagDagger.map hW.strictFunctor := by
    rw [hW.strictFunctor_eq]; exact hW.coassoc
  have hhom := Functor.congr_hom hcoassoc f
  let p := (hW.normalForm f).1
  have hL : (hW.strictFunctor ⋙ ZigzagDagger.map (ZigzagDagger.incl D)).map f =
      ZigzagDagger.homMk (p.map (ZigzagDagger.incl D)) := by
    change (ZigzagDagger.map (ZigzagDagger.incl D)).map (hW.mapHom f) = _
    rw [← hW.homMk_normalForm f, ZigzagDagger.map_homMk]
  have hR : (hW.strictFunctor ⋙ ZigzagDagger.map hW.strictFunctor).map f =
      ZigzagDagger.homMk (p.map hW.strictFunctor) := by
    change (ZigzagDagger.map hW.strictFunctor).map (hW.mapHom f) = _
    rw [← hW.homMk_normalForm f, ZigzagDagger.map_homMk]
  rw [hL, hR] at hhom
  change ZigzagDagger.homMk (p.map (ZigzagDagger.incl D)) =
    eqToHom rfl ≫ ZigzagDagger.homMk (p.map hW.strictFunctor) ≫ eqToHom rfl at hhom
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hhom
  have hlen : (p.map hW.strictFunctor).length = (p.map (ZigzagDagger.incl D)).length :=
    (ZigzagDagger.PreZigzag.length_map hW.strictFunctor p).trans
      (ZigzagDagger.PreZigzag.length_map (ZigzagDagger.incl D) p).symm
  have hpeq : p.map hW.strictFunctor = p.map (ZigzagDagger.incl D) :=
    preZigzag_eq_of_homMk_eq_of_length_eq_of_isNormal
      (preZigzag_isNormal_map_incl (hW.normalForm f).2) hhom.symm hlen
  exact hW.allEntries_mapHom_eq_single_of_map_eq p hpeq

end IsZCoalgStr

end UnpackingZCoalg

/-! ### 2. Induced `Z`-Coalgebra Structure on Free and Canonical Dagger Categories -/

section FreeCoalgebra

variable {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B] {N : B ⥤ D}

/-- Unique dagger functor `W_N : D ⥤ ZigzagDagger D` extending `N ⋙ ZigzagDagger.incl D` for a
free dagger category `(D, †, N)` over `B`. -/
noncomputable def zCoalgFunctorOfIsFreeOver (hN : IsFreeOver N) : D ⥤ ZigzagDagger D :=
  freeExtend hN (N ⋙ ZigzagDagger.incl D)

/-- Definitional formula for `zCoalgFunctorOfIsFreeOver`. -/
theorem zCoalgFunctorOfIsFreeOver_def (hN : IsFreeOver N) :
    zCoalgFunctorOfIsFreeOver hN = freeExtend hN (N ⋙ ZigzagDagger.incl D) := by rfl

/-- `zCoalgFunctorOfIsFreeOver hN` is a dagger functor. -/
instance isDagger_zCoalgFunctorOfIsFreeOver (hN : IsFreeOver N) :
    (zCoalgFunctorOfIsFreeOver hN).IsDagger :=
  freeExtend_isDagger hN (N ⋙ ZigzagDagger.incl D)

/-- Defining commutativity `N ⋙ zCoalgFunctorOfIsFreeOver hN = N ⋙ ZigzagDagger.incl D`. -/
@[simp] theorem comp_zCoalgFunctorOfIsFreeOver (hN : IsFreeOver N) :
    N ⋙ zCoalgFunctorOfIsFreeOver hN = N ⋙ ZigzagDagger.incl D :=
  freeExtend_spec hN (N ⋙ ZigzagDagger.incl D)

/-- Uniqueness of `zCoalgFunctorOfIsFreeOver hN` among dagger functors `D ⥤ ZigzagDagger D`. -/
theorem zCoalgFunctorOfIsFreeOver_unique (hN : IsFreeOver N) (G : D ⥤ ZigzagDagger D) [G.IsDagger]
    (hG : N ⋙ G = N ⋙ ZigzagDagger.incl D) : G = zCoalgFunctorOfIsFreeOver hN :=
  freeExtend_unique hN G hG

/-- Counit law for `zCoalgFunctorOfIsFreeOver hN` at arbitrary universes. -/
theorem zCoalgFunctorOfIsFreeOver_comp_lift_id (hN : IsFreeOver N) :
    zCoalgFunctorOfIsFreeOver hN ⋙ ZigzagDagger.lift (𝟭 D) = 𝟭 D := by
  have _ : (zCoalgFunctorOfIsFreeOver hN ⋙ ZigzagDagger.lift (𝟭 D)).IsDagger :=
    Functor.IsDagger.comp (zCoalgFunctorOfIsFreeOver hN) (ZigzagDagger.lift (𝟭 D))
  have h1 : N ⋙ (zCoalgFunctorOfIsFreeOver hN ⋙ ZigzagDagger.lift (𝟭 D)) = N := by
    rw [← Functor.assoc, comp_zCoalgFunctorOfIsFreeOver, Functor.assoc, ZigzagDagger.lift_spec,
      Functor.comp_id]
  exact (freeExtend_unique hN _ h1).trans (freeExtend_unique hN (𝟭 D) (Functor.comp_id N)).symm

/-- Coassociativity law for `zCoalgFunctorOfIsFreeOver hN` at arbitrary universes. -/
theorem zCoalgFunctorOfIsFreeOver_coassoc (hN : IsFreeOver N) :
    zCoalgFunctorOfIsFreeOver hN ⋙ ZigzagDagger.map (ZigzagDagger.incl D) =
      zCoalgFunctorOfIsFreeOver hN ⋙ ZigzagDagger.map (zCoalgFunctorOfIsFreeOver hN) := by
  have _ : (zCoalgFunctorOfIsFreeOver hN ⋙ ZigzagDagger.map (ZigzagDagger.incl D)).IsDagger :=
    Functor.IsDagger.comp (zCoalgFunctorOfIsFreeOver hN) (ZigzagDagger.map (ZigzagDagger.incl D))
  have _ : (zCoalgFunctorOfIsFreeOver hN ⋙
      ZigzagDagger.map (zCoalgFunctorOfIsFreeOver hN)).IsDagger :=
    Functor.IsDagger.comp (zCoalgFunctorOfIsFreeOver hN)
      (ZigzagDagger.map (zCoalgFunctorOfIsFreeOver hN))
  have hL : N ⋙ (zCoalgFunctorOfIsFreeOver hN ⋙ ZigzagDagger.map (ZigzagDagger.incl D)) =
      N ⋙ ZigzagDagger.incl D ⋙ ZigzagDagger.incl (ZigzagDagger D) := by
    rw [← Functor.assoc, comp_zCoalgFunctorOfIsFreeOver, Functor.assoc,
      ZigzagDagger.incl_comp_map]
  have hR : N ⋙ (zCoalgFunctorOfIsFreeOver hN ⋙
      ZigzagDagger.map (zCoalgFunctorOfIsFreeOver hN)) =
      N ⋙ ZigzagDagger.incl D ⋙ ZigzagDagger.incl (ZigzagDagger D) := by
    rw [← Functor.assoc, comp_zCoalgFunctorOfIsFreeOver, Functor.assoc,
      ZigzagDagger.incl_comp_map, ← Functor.assoc, comp_zCoalgFunctorOfIsFreeOver, Functor.assoc]
  exact (freeExtend_unique hN _ hL).trans (freeExtend_unique hN _ hR).symm

/-- Every free small dagger category carries the `Z`-coalgebra structure
`zCoalgFunctorOfIsFreeOver hN`. -/
theorem isZCoalgStr_zCoalgFunctorOfIsFreeOver {D : Type u} [DaggerCategory.{u} D]
    {N : B ⥤ D} (hN : IsFreeOver N) : IsZCoalgStr (zCoalgFunctorOfIsFreeOver hN) :=
  isZCoalgStr_iff.mpr ⟨inferInstance, zCoalgFunctorOfIsFreeOver_comp_lift_id hN,
    zCoalgFunctorOfIsFreeOver_coassoc hN⟩

/-- For any category `B`, the induced coalgebra functor on `ZigzagDagger B` equals
`ZigzagDagger.map (ZigzagDagger.incl B)`. -/
theorem zCoalgFunctorOfIsFreeOver_zigzagDaggerIncl (B : Type u) [Category.{v} B] :
    zCoalgFunctorOfIsFreeOver (isFreeOver_zigzagDaggerIncl B) =
      ZigzagDagger.map (ZigzagDagger.incl B) :=
  (zCoalgFunctorOfIsFreeOver_unique (isFreeOver_zigzagDaggerIncl B)
    (ZigzagDagger.map (ZigzagDagger.incl B))
    (ZigzagDagger.incl_comp_map (ZigzagDagger.incl B))).symm

/-- For any small category `B`, `ZigzagDagger.map (ZigzagDagger.incl B)` is a `Z`-coalgebra
structure on `ZigzagDagger B`. -/
theorem isZCoalgStr_zigzagDaggerMap_incl (B : Type u) [Category.{u} B] :
    IsZCoalgStr (ZigzagDagger.map (ZigzagDagger.incl B)) := by
  rw [← zCoalgFunctorOfIsFreeOver_zigzagDaggerIncl B]
  exact isZCoalgStr_zCoalgFunctorOfIsFreeOver (isFreeOver_zigzagDaggerIncl B)

end FreeCoalgebra

/-! ### 3. From Zigzag Structures to `Z`-Coalgebras and Back -/

section ZigzagAndCoalg

/-- Convert an `AltZigzag D X Y` into a `ZigzagDagger.PreZigzag D X Y` by taking daggers of the
zag entries. -/
def altZigzagToPreZigzagDagger {D : Type u} [DaggerCategory.{v} D] :
    ∀ {X Y : D}, AltZigzag D X Y → ZigzagDagger.PreZigzag D X Y
  | _, _, .single z w => .single z (w†)
  | _, _, .cons z w rest => .cons z (w†) (altZigzagToPreZigzagDagger rest)

/-- Action of `altZigzagToPreZigzagDagger` on `AltZigzag.single`. -/
@[simp, grind =]
theorem altZigzagToPreZigzagDagger_single {D : Type u} [DaggerCategory.{v} D]
    {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y) :
    altZigzagToPreZigzagDagger (AltZigzag.single z w) = .single z (w†) := by rfl

/-- Action of `altZigzagToPreZigzagDagger` on `AltZigzag.cons`. -/
@[simp, grind =]
theorem altZigzagToPreZigzagDagger_cons {D : Type u} [DaggerCategory.{v} D]
    {X M Z Y : D} (z : X ⟶ M) (w : M ⟶ Z) (rest : AltZigzag D Z Y) :
    altZigzagToPreZigzagDagger (AltZigzag.cons z w rest) =
      .cons z (w†) (altZigzagToPreZigzagDagger rest) := by rfl

/-- Convert a `ZigzagDagger.PreZigzag D X Y` into an `AltZigzag D X Y` by taking daggers of the
second entries. -/
def preZigzagDaggerToAltZigzag {D : Type u} [DaggerCategory.{v} D] :
    ∀ {X Y : D}, ZigzagDagger.PreZigzag D X Y → AltZigzag D X Y
  | _, _, .single u v => .single u (v†)
  | _, _, .cons u v rest => .cons u (v†) (preZigzagDaggerToAltZigzag rest)

/-- Action of `preZigzagDaggerToAltZigzag` on `PreZigzag.single`. -/
@[simp, grind =]
theorem preZigzagDaggerToAltZigzag_single {D : Type u} [DaggerCategory.{v} D]
    {X M Y : D} (u : X ⟶ M) (v : Y ⟶ M) :
    preZigzagDaggerToAltZigzag (ZigzagDagger.PreZigzag.single u v) = .single u (v†) := by rfl

/-- Action of `preZigzagDaggerToAltZigzag` on `PreZigzag.cons`. -/
@[simp, grind =]
theorem preZigzagDaggerToAltZigzag_cons {D : Type u} [DaggerCategory.{v} D]
    {X M Z Y : D} (u : X ⟶ M) (v : Z ⟶ M) (rest : ZigzagDagger.PreZigzag D Z Y) :
    preZigzagDaggerToAltZigzag (ZigzagDagger.PreZigzag.cons u v rest) =
      .cons u (v†) (preZigzagDaggerToAltZigzag rest) := by rfl

/-- Round-trip identity `altZigzagToPreZigzagDagger (preZigzagDaggerToAltZigzag p) = p`. -/
@[simp] theorem altZigzagToPreZigzagDagger_preZigzagDaggerToAltZigzag
    {D : Type u} [DaggerCategory.{v} D] {X Y : D} (p : ZigzagDagger.PreZigzag D X Y) :
    altZigzagToPreZigzagDagger (preZigzagDaggerToAltZigzag p) = p := by
  induction p with | single _ _ => simp | cons _ _ _ ih => simp [ih]

/-- Round-trip identity `preZigzagDaggerToAltZigzag (altZigzagToPreZigzagDagger q) = q`. -/
@[simp] theorem preZigzagDaggerToAltZigzag_altZigzagToPreZigzagDagger
    {D : Type u} [DaggerCategory.{v} D] {X Y : D} (q : AltZigzag D X Y) :
    preZigzagDaggerToAltZigzag (altZigzagToPreZigzagDagger q) = q := by
  induction q with | single _ _ => simp | cons _ _ _ ih => simp [ih]

/-- Composing `preZigzagDaggerToAltZigzag p` equals `p.eval (𝟭 D)`. -/
@[simp] theorem compVal_preZigzagDaggerToAltZigzag {D : Type u} [DaggerCategory.{v} D]
    {X Y : D} (p : ZigzagDagger.PreZigzag D X Y) :
    (preZigzagDaggerToAltZigzag p).compVal = p.eval (𝟭 D) := by
  induction p with | single _ _ => simp | cons _ _ _ ih => simp [ih]

private theorem evalZig_inclZig_comp_incl {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {X Y : D} (q : AltZigzag D X Y) (hq : q.IsZigzagDecomp ZigzagStructure.zig) :
    q.evalZig (inclZig D ⋙ ZigzagDagger.incl D) hq =
      ZigzagDagger.homMk (altZigzagToPreZigzagDagger q) := by
  induction q with
  | single z w =>
    rw [AltZigzag.evalZig_single]
    change (ZigzagDagger.incl D).map z ≫ ((ZigzagDagger.incl D).map (w†))† = _
    rw [ZigzagDagger.incl_map, ZigzagDagger.incl_map, altZigzagToPreZigzagDagger_single]
    exact (ZigzagDagger.homMk_single z (w†)).symm
  | cons z w rest ih =>
    rw [AltZigzag.evalZig_cons]
    change ((ZigzagDagger.incl D).map z ≫ ((ZigzagDagger.incl D).map (w†))†) ≫
        rest.evalZig (inclZig D ⋙ ZigzagDagger.incl D) _ = _
    rw [ZigzagDagger.incl_map, ZigzagDagger.incl_map, ih]
    change (ZigzagDagger.homMk (.single z (𝟙 _)) ≫ (ZigzagDagger.homMk (.single (w†) (𝟙 _)))†) ≫
        ZigzagDagger.homMk (altZigzagToPreZigzagDagger rest) = _
    rw [← ZigzagDagger.homMk_single z (w†), ← ZigzagDagger.homMk_append,
      ZigzagDagger.PreZigzag.append_single, altZigzagToPreZigzagDagger_cons]

private theorem zCoalgFunctorOfIsFreeOver_inclZig_obj (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] (X : D) :
    (zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D)).obj X = ZigzagDagger.mk X :=
  freeExtend_inclZig_obj (inclZig D ⋙ ZigzagDagger.incl D) X

private theorem homMk_altZigzagToPreZigzagDagger_decomp_eq (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] {A B : D} (f : A ⟶ B) :
    ZigzagDagger.homMk (altZigzagToPreZigzagDagger (ZigzagStructure.decomp f)) =
      eqToHom (zCoalgFunctorOfIsFreeOver_inclZig_obj D A).symm ≫
        (zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D)).map f ≫
        eqToHom (zCoalgFunctorOfIsFreeOver_inclZig_obj D B) := by
  have hmap := freeExtend_inclZig_map (inclZig D ⋙ ZigzagDagger.incl D) f
  rw [evalZig_inclZig_comp_incl] at hmap
  have hmap' : (zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D)).map f =
      eqToHom (zCoalgFunctorOfIsFreeOver_inclZig_obj D A) ≫
        ZigzagDagger.homMk (altZigzagToPreZigzagDagger (ZigzagStructure.decomp f)) ≫
        eqToHom (zCoalgFunctorOfIsFreeOver_inclZig_obj D B).symm := hmap
  rw [hmap']
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Explicit `Z`-coalgebra functor `W_Zig : D ⥤ ZigzagDagger D` associated to a zigzag dagger
category `(D, †, Zig)`, sending `A` to `mk A` and `f` to the pre-zigzag obtained by taking
daggers of the zag components of `ZigzagStructure.decomp f`. -/
@[expose]
noncomputable def zCoalgFunctorOfZigzag (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D] :
    D ⥤ ZigzagDagger D where
  obj X := ZigzagDagger.mk X
  map f := ZigzagDagger.homMk (altZigzagToPreZigzagDagger (ZigzagStructure.decomp f))
  map_id X := by
    rw [homMk_altZigzagToPreZigzagDagger_decomp_eq D (𝟙 X),
      (zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D)).map_id, Category.id_comp, eqToHom_trans,
      eqToHom_refl]
  map_comp f g := by
    rw [homMk_altZigzagToPreZigzagDagger_decomp_eq D (f ≫ g),
      homMk_altZigzagToPreZigzagDagger_decomp_eq D f,
      homMk_altZigzagToPreZigzagDagger_decomp_eq D g,
      (zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D)).map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Object action of `zCoalgFunctorOfZigzag D`. -/
@[simp] theorem zCoalgFunctorOfZigzag_obj (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D]
    (X : D) : (zCoalgFunctorOfZigzag D).obj X = ZigzagDagger.mk X := by rfl

/-- Morphism action of `zCoalgFunctorOfZigzag D`. -/
@[simp] theorem zCoalgFunctorOfZigzag_map (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D]
    {X Y : D} (f : X ⟶ Y) :
    (zCoalgFunctorOfZigzag D).map f =
      ZigzagDagger.homMk (altZigzagToPreZigzagDagger (ZigzagStructure.decomp f)) := by rfl

/-- On any zig morphism `f`, `zCoalgFunctorOfZigzag D` coincides with `ZigzagDagger.incl D`. -/
theorem zCoalgFunctorOfZigzag_map_of_zig {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {X Y : D} {f : X ⟶ Y} (hf : ZigzagStructure.zig f) :
    (zCoalgFunctorOfZigzag D).map f = (ZigzagDagger.incl D).map f := by
  rw [zCoalgFunctorOfZigzag_map, (zig_iff_decomp_eq f).mp hf, altZigzagToPreZigzagDagger_single,
    DaggerCategory.dagger_id, ZigzagDagger.incl_map]

/-- `zCoalgFunctorOfZigzag D` agrees with the canonical free-category coalgebra functor
`zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D)`. -/
theorem zCoalgFunctorOfZigzag_eq_zCoalgFunctorOfIsFreeOver (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] :
    zCoalgFunctorOfZigzag D = zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D) := by
  refine Functor.hext (fun X ↦ (zCoalgFunctorOfIsFreeOver_inclZig_obj D X).symm) fun X Y f ↦ ?_
  rw [zCoalgFunctorOfZigzag_map, homMk_altZigzagToPreZigzagDagger_decomp_eq D f]
  exact eqToHom_comp_comp_heq (zCoalgFunctorOfIsFreeOver_inclZig_obj D X)
    (zCoalgFunctorOfIsFreeOver_inclZig_obj D Y) _

/-- `zCoalgFunctorOfZigzag D` is a dagger functor. -/
instance isDagger_zCoalgFunctorOfZigzag (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D] :
    (zCoalgFunctorOfZigzag D).IsDagger := by
  rw [zCoalgFunctorOfZigzag_eq_zCoalgFunctorOfIsFreeOver D]
  exact isDagger_zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D)

/-- Every zigzag small dagger category carries the `Z`-coalgebra structure
`zCoalgFunctorOfZigzag D`. -/
theorem isZCoalgStr_zCoalgFunctorOfZigzag (D : Type u) [DaggerCategory.{u} D] [ZigzagStructure D] :
    IsZCoalgStr (zCoalgFunctorOfZigzag D) := by
  rw [zCoalgFunctorOfZigzag_eq_zCoalgFunctorOfIsFreeOver D]
  exact isZCoalgStr_zCoalgFunctorOfIsFreeOver (isFreeOver_inclZig D)

section ZCoalgToZigzag

variable {D : Type u} [DaggerCategory.{u} D] {W : D ⥤ ZigzagDagger D}

private theorem isIdHom_of_zig_and_zig_dagger_of_isZCoalgStr (hW : IsZCoalgStr W)
    {X Y : D} {u : X ⟶ Y}
    (hu : hW.mapHom u = ZigzagDagger.homMk (.single u (𝟙 Y)))
    (hud : hW.mapHom (u†) = ZigzagDagger.homMk (.single (u†) (𝟙 X))) :
    ZigzagDagger.IsIdHom u := by
  have heq : (ZigzagDagger.homMk (.single u (𝟙 Y)))† = ZigzagDagger.homMk (.single (u†) (𝟙 X)) := by
    rw [← hu, ← hW.mapHom_dagger, hud]
  have hzig : zigzagDaggerZig (((ZigzagDagger.incl D).map u)†) := by
    change zigzagDaggerZig ((ZigzagDagger.homMk (.single u (𝟙 Y)))†)
    rw [heq]
    exact zigzagDaggerZig_homMk_single_id (u†)
  exact (zigzagDaggerZig_dagger_incl_map_iff u).mp hzig

private theorem mapHom_eq_single_of_isIdHom (hW : IsZCoalgStr W) {X Y : D} {u : X ⟶ Y}
    (hu : ZigzagDagger.IsIdHom u) : hW.mapHom u = ZigzagDagger.homMk (.single u (𝟙 Y)) := by
  rw [ZigzagDagger.isIdHom_iff] at hu
  rcases hu with ⟨rfl, rfl⟩
  rw [eqToHom_refl, hW.mapHom_id, ZigzagDagger.id_eq_homMk]

private theorem isIdHom_dagger_iff_local {C : Type u₁} [DaggerCategory.{v₁} C] {X Y : C}
    (f : X ⟶ Y) : ZigzagDagger.IsIdHom (f†) ↔ ZigzagDagger.IsIdHom f := by
  constructor
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨h, hdag⟩
    exact (ZigzagDagger.isIdHom_iff f).mpr
      ⟨h.symm, by simpa using congrArg DaggerCategory.dagger hdag⟩
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨h, rfl⟩
    exact (ZigzagDagger.isIdHom_iff _).mpr ⟨h.symm, by simp [DaggerCategory.dagger_eqToHom]⟩

private def zigProp (hW : IsZCoalgStr W) : MorphismProperty D :=
  fun _ _ u ↦ hW.mapHom u = ZigzagDagger.homMk (.single u (𝟙 _))

private theorem headTrueZig_preZigzagDaggerToAltZigzag_of_isZCoalgStr (hW : IsZCoalgStr W)
    {X Y : D} (p : ZigzagDagger.PreZigzag D X Y)
    (hall : PreZigzagAllEntries (zigProp hW) p) (hhead : ¬ p.headIsId) :
    (preZigzagDaggerToAltZigzag p).HeadTrueZig (zigProp hW) := by
  cases p with
  | single u v =>
    rw [preZigzagAllEntries_single] at hall
    rw [ZigzagDagger.PreZigzag.headIsId_single] at hhead
    rw [preZigzagDaggerToAltZigzag_single, AltZigzag.headTrueZig_single]
    exact ⟨hall.1, fun hud ↦ hhead (isIdHom_of_zig_and_zig_dagger_of_isZCoalgStr hW hall.1 hud)⟩
  | cons u v rest =>
    rw [preZigzagAllEntries_cons] at hall
    rw [ZigzagDagger.PreZigzag.headIsId_cons] at hhead
    rw [preZigzagDaggerToAltZigzag_cons, AltZigzag.headTrueZig_cons]
    exact ⟨hall.1, fun hud ↦ hhead (isIdHom_of_zig_and_zig_dagger_of_isZCoalgStr hW hall.1 hud)⟩

private theorem isZigzagDecomp_preZigzagDaggerToAltZigzag_of_isZCoalgStr (hW : IsZCoalgStr W)
    {X Y : D} (p : ZigzagDagger.PreZigzag D X Y)
    (hall : PreZigzagAllEntries (zigProp hW) p) (hnorm : p.IsNormal) :
    (preZigzagDaggerToAltZigzag p).IsZigzagDecomp (zigProp hW) := by
  induction p with
  | single u v =>
    rw [preZigzagAllEntries_single] at hall
    simp only [preZigzagDaggerToAltZigzag_single, AltZigzag.isZigzagDecomp_single,
      DaggerCategory.dagger_dagger]
    exact hall
  | cons u v rest ih =>
    rw [preZigzagAllEntries_cons] at hall
    rw [ZigzagDagger.PreZigzag.isNormal_cons] at hnorm
    simp only [preZigzagDaggerToAltZigzag_cons, AltZigzag.isZigzagDecomp_cons,
      DaggerCategory.dagger_dagger]
    refine ⟨hall.1, ⟨hall.2.1, fun hvd ↦ hnorm.1
      (isIdHom_of_zig_and_zig_dagger_of_isZCoalgStr hW hall.2.1 hvd)⟩,
      headTrueZig_preZigzagDaggerToAltZigzag_of_isZCoalgStr hW rest hall.2.2 hnorm.2.1,
      ih hall.2.2 hnorm.2.2⟩

private theorem mapHom_compVal_of_isZigzagDecomp (hW : IsZCoalgStr W) {X Y : D}
    (q : AltZigzag D X Y) (hq : q.IsZigzagDecomp (zigProp hW)) :
    hW.mapHom q.compVal = ZigzagDagger.homMk (altZigzagToPreZigzagDagger q) := by
  induction q with
  | single z w =>
    rw [AltZigzag.isZigzagDecomp_single] at hq
    rw [AltZigzag.compVal_single, hW.mapHom_comp, hq.1, ← DaggerCategory.dagger_dagger w,
      hW.mapHom_dagger, hq.2, DaggerCategory.dagger_dagger w, altZigzagToPreZigzagDagger_single]
    exact (ZigzagDagger.homMk_single z (w†)).symm
  | cons z w rest ih =>
    rw [AltZigzag.isZigzagDecomp_cons] at hq
    rw [AltZigzag.compVal_cons, hW.mapHom_comp, hW.mapHom_comp, hq.1,
      ← DaggerCategory.dagger_dagger w, hW.mapHom_dagger, hq.2.1.1, DaggerCategory.dagger_dagger w,
      ih hq.2.2.2, altZigzagToPreZigzagDagger_cons, ← ZigzagDagger.homMk_single z (w†),
      ← ZigzagDagger.homMk_append, ZigzagDagger.PreZigzag.append_single]

private theorem isNormal_altZigzagToPreZigzagDagger_of_isZigzagDecomp (hW : IsZCoalgStr W)
    {X Y : D} (q : AltZigzag D X Y) (hq : q.IsZigzagDecomp (zigProp hW)) :
    (altZigzagToPreZigzagDagger q).IsNormal := by
  induction q with
  | single z w => simp
  | cons z w rest ih =>
    rw [AltZigzag.isZigzagDecomp_cons] at hq
    rw [altZigzagToPreZigzagDagger_cons, ZigzagDagger.PreZigzag.isNormal_cons]
    refine ⟨fun hid ↦ hq.2.1.2 (mapHom_eq_single_of_isIdHom hW
      ((isIdHom_dagger_iff_local w).mp hid)), ?_, ih hq.2.2.2⟩
    cases rest with
    | single z' w' =>
      rw [AltZigzag.headTrueZig_single] at hq
      rw [altZigzagToPreZigzagDagger_single, ZigzagDagger.PreZigzag.headIsId_single]
      exact fun hid ↦
        hq.2.2.1.2 (mapHom_eq_single_of_isIdHom hW ((isIdHom_dagger_iff_local z').mpr hid))
    | cons z' w' rest' =>
      rw [AltZigzag.headTrueZig_cons] at hq
      rw [altZigzagToPreZigzagDagger_cons, ZigzagDagger.PreZigzag.headIsId_cons]
      exact fun hid ↦
        hq.2.2.1.2 (mapHom_eq_single_of_isIdHom hW ((isIdHom_dagger_iff_local z').mpr hid))

/-- Zigzag structure `Zig_W` induced by a `Z`-coalgebra structure `hW : IsZCoalgStr W`, whose zig
morphisms are those `f` with `hW.mapHom f = ZigzagDagger.homMk (.single f (𝟙 _))`. Declared as a
non-global `def` to avoid instance diamonds. -/
@[instance_reducible]
noncomputable def zigzagStructureOfIsZCoalgStr (hW : IsZCoalgStr W) : ZigzagStructure D where
  zig := zigProp hW
  zig_id X := by rw [zigProp, hW.mapHom_id, ZigzagDagger.id_eq_homMk]
  zig_comp {X Y Z} f g hf hg := by
    rw [zigProp, hW.mapHom_comp, hf, hg]
    exact ((ZigzagDagger.incl D).map_comp f g).symm
  existsUnique_decomp {X Y} f := by
    let p₀ := (hW.normalForm f).1
    have hp₀_norm : p₀.IsNormal := (hW.normalForm f).2
    refine ⟨preZigzagDaggerToAltZigzag p₀,
      ⟨isZigzagDecomp_preZigzagDaggerToAltZigzag_of_isZCoalgStr hW p₀
        (hW.allEntries_normalForm f) hp₀_norm,
        (compVal_preZigzagDaggerToAltZigzag p₀).trans (hW.eval_normalForm f)⟩, ?_⟩
    rintro q ⟨hqDec, hqVal⟩
    have hmk : ZigzagDagger.homMk (altZigzagToPreZigzagDagger q) = hW.mapHom f := by
      rw [← hqVal, mapHom_compVal_of_isZigzagDecomp hW q hqDec]
    have hp_eq : altZigzagToPreZigzagDagger q = p₀ :=
      (zigzagDagger_existsUnique_normalForm (hW.mapHom f)).unique
        ⟨isNormal_altZigzagToPreZigzagDagger_of_isZigzagDecomp hW q hqDec, hmk⟩
        ⟨hp₀_norm, hW.homMk_normalForm f⟩
    calc
      q = preZigzagDaggerToAltZigzag (altZigzagToPreZigzagDagger q) :=
        (preZigzagDaggerToAltZigzag_altZigzagToPreZigzagDagger q).symm
      _ = preZigzagDaggerToAltZigzag p₀ := congrArg preZigzagDaggerToAltZigzag hp_eq

/-- Characterization of zig morphisms in `zigzagStructureOfIsZCoalgStr hW`. -/
@[simp] theorem zigzagStructureOfIsZCoalgStr_zig_iff (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    (zigzagStructureOfIsZCoalgStr hW).zig f ↔
      hW.mapHom f = ZigzagDagger.homMk (.single f (𝟙 Y)) := by
  exact Iff.rfl

/-- Heterogeneous-equality characterization of zig morphisms in `zigzagStructureOfIsZCoalgStr hW`.
-/
theorem zigzagStructureOfIsZCoalgStr_zig_iff_heq (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    (zigzagStructureOfIsZCoalgStr hW).zig f ↔ HEq (W.map f) ((ZigzagDagger.incl D).map f) :=
  hW.mapHom_eq_single_iff_heq f

/-- Explicit formula for `ZigzagStructure.decomp f` under `zigzagStructureOfIsZCoalgStr hW`. -/
theorem zigzagStructureOfIsZCoalgStr_decomp (hW : IsZCoalgStr W) {X Y : D} (f : X ⟶ Y) :
    (let _ := zigzagStructureOfIsZCoalgStr hW; ZigzagStructure.decomp f) =
      preZigzagDaggerToAltZigzag (hW.normalForm f).1 := by
  let _ := zigzagStructureOfIsZCoalgStr hW
  symm
  refine ZigzagStructure.decomp_unique ?_ ?_
  · exact isZigzagDecomp_preZigzagDaggerToAltZigzag_of_isZCoalgStr hW (hW.normalForm f).1
      (hW.allEntries_normalForm f) (hW.normalForm f).2
  · exact (compVal_preZigzagDaggerToAltZigzag _).trans (hW.eval_normalForm f)

/-- Every small dagger category admitting a `Z`-coalgebra structure is free. -/
theorem isFree_of_isZCoalg (h : IsZCoalg D) : IsFree D := by
  rcases isZCoalg_iff.mp h with ⟨W, hW⟩
  exact isFree_iff_nonempty_zigzagStructure.mpr ⟨zigzagStructureOfIsZCoalgStr hW⟩

end ZCoalgToZigzag

end ZigzagAndCoalg

/-! ### 4. Bijection of Structures, Canonical Recovery, and Three-Way Characterization -/

section BijectionAndTFAE

private theorem isNormal_altZigzagToPreZigzagDagger_of_zigzagStructure
    {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D] {X Y : D} (q : AltZigzag D X Y)
    (hq : q.IsZigzagDecomp ZigzagStructure.zig) :
    (altZigzagToPreZigzagDagger q).IsNormal := by
  induction q with
  | single z w => simp
  | cons z w rest ih =>
    rw [AltZigzag.isZigzagDecomp_cons] at hq
    rw [altZigzagToPreZigzagDagger_cons, ZigzagDagger.PreZigzag.isNormal_cons]
    have hw_not_id : ¬ ZigzagDagger.IsIdHom (w†) := by
      rw [isIdHom_dagger_iff_local]
      exact ((isTrueZag_iff_not_isIdHom w).mp (ZigzagStructure.isTrueZag_iff.mpr hq.2.1)).2
    refine ⟨hw_not_id, ?_, ih hq.2.2.2⟩
    cases rest with
    | single z' w' =>
      rw [AltZigzag.headTrueZig_single] at hq
      rw [altZigzagToPreZigzagDagger_single, ZigzagDagger.PreZigzag.headIsId_single]
      exact ((isTrueZig_iff_not_isIdHom z').mp (ZigzagStructure.isTrueZig_iff.mpr hq.2.2.1)).2
    | cons z' w' rest' =>
      rw [AltZigzag.headTrueZig_cons] at hq
      rw [altZigzagToPreZigzagDagger_cons, ZigzagDagger.PreZigzag.headIsId_cons]
      exact ((isTrueZig_iff_not_isIdHom z').mp (ZigzagStructure.isTrueZig_iff.mpr hq.2.2.1)).2

private theorem zigzagStructureOfIsZCoalgStr_congr {D : Type u} [DaggerCategory.{u} D]
    {W₁ W₂ : D ⥤ ZigzagDagger D} (hW₁ : IsZCoalgStr W₁) (hW₂ : IsZCoalgStr W₂) (h : W₁ = W₂) :
    zigzagStructureOfIsZCoalgStr hW₁ = zigzagStructureOfIsZCoalgStr hW₂ := by
  subst h; rfl

/-- Round-trip identity (i): passing from a zigzag structure `z` to `zCoalgFunctorOfZigzag D` and
back via `zigzagStructureOfIsZCoalgStr` recovers `z`. -/
theorem zigzagStructureOfIsZCoalgStr_zCoalgFunctorOfZigzag (D : Type u) [DaggerCategory.{u} D]
    [z : ZigzagStructure D] :
    zigzagStructureOfIsZCoalgStr (isZCoalgStr_zCoalgFunctorOfZigzag D) = z := by
  apply ZigzagStructure.ext
  intro X Y f
  rw [zigzagStructureOfIsZCoalgStr_zig_iff]
  have hmap : (isZCoalgStr_zCoalgFunctorOfZigzag D).mapHom f =
      ZigzagDagger.homMk (altZigzagToPreZigzagDagger (ZigzagStructure.decomp f)) := by
    rw [IsZCoalgStr.mapHom_def, zCoalgFunctorOfZigzag_map]
    exact (Category.id_comp _).trans (Category.comp_id _)
  rw [hmap]
  constructor
  · intro h
    have hnorm := isNormal_altZigzagToPreZigzagDagger_of_zigzagStructure
      (ZigzagStructure.decomp f) (ZigzagStructure.isZigzagDecomp_decomp f)
    have hp : altZigzagToPreZigzagDagger (ZigzagStructure.decomp f) =
        ZigzagDagger.PreZigzag.single f (𝟙 Y) :=
      (zigzagDagger_existsUnique_normalForm (ZigzagDagger.homMk (.single f (𝟙 Y)))).unique
        ⟨hnorm, h⟩ ⟨(ZigzagDagger.PreZigzag.isNormal_single f (𝟙 Y)).mpr trivial, rfl⟩
    have hdec : ZigzagStructure.decomp f = AltZigzag.single f (𝟙 Y) := by
      calc
        ZigzagStructure.decomp f =
            preZigzagDaggerToAltZigzag (altZigzagToPreZigzagDagger (ZigzagStructure.decomp f)) :=
          (preZigzagDaggerToAltZigzag_altZigzagToPreZigzagDagger _).symm
        _ = preZigzagDaggerToAltZigzag (.single f (𝟙 Y)) :=
          congrArg preZigzagDaggerToAltZigzag hp
        _ = AltZigzag.single f (𝟙 Y) := by simp
    exact (zig_iff_decomp_eq f).mpr hdec
  · intro hf
    exact (zCoalgFunctorOfZigzag_map_of_zig hf).trans (ZigzagDagger.incl_map f)

/-- Round-trip identity (ii): passing from a `Z`-coalgebra structure `hW` to
`zigzagStructureOfIsZCoalgStr hW` and back via `zCoalgFunctorOfZigzag D` recovers `W`. -/
theorem zCoalgFunctorOfZigzag_zigzagStructureOfIsZCoalgStr
    {D : Type u} [DaggerCategory.{u} D] {W : D ⥤ ZigzagDagger D} (hW : IsZCoalgStr W) :
    (let _ := zigzagStructureOfIsZCoalgStr hW; zCoalgFunctorOfZigzag D) = W := by
  let _ := zigzagStructureOfIsZCoalgStr hW
  refine Functor.hext (fun X ↦ (hW.obj_eq X).symm) fun X Y f ↦ ?_
  rw [zCoalgFunctorOfZigzag_map, zigzagStructureOfIsZCoalgStr_decomp hW f,
    altZigzagToPreZigzagDagger_preZigzagDaggerToAltZigzag, hW.homMk_normalForm f]
  exact eqToHom_comp_comp_heq (hW.obj_eq X) (hW.obj_eq Y) (W.map f)

/-- Bijective correspondence between zigzag structures and `Z`-coalgebra structures on a small
dagger category `(D, †)`. -/
noncomputable def zigzagStructureEquivIsZCoalgStr (D : Type u) [DaggerCategory.{u} D] :
    ZigzagStructure D ≃ { W : D ⥤ ZigzagDagger D // IsZCoalgStr W } where
  toFun z := let _ := z; ⟨zCoalgFunctorOfZigzag D, isZCoalgStr_zCoalgFunctorOfZigzag D⟩
  invFun W := zigzagStructureOfIsZCoalgStr W.2
  left_inv z := let _ := z; zigzagStructureOfIsZCoalgStr_zCoalgFunctorOfZigzag D
  right_inv W := Subtype.ext (zCoalgFunctorOfZigzag_zigzagStructureOfIsZCoalgStr W.2)

/-- Forward evaluation of `zigzagStructureEquivIsZCoalgStr`. -/
@[simp] theorem zigzagStructureEquivIsZCoalgStr_apply (D : Type u) [DaggerCategory.{u} D]
    (z : ZigzagStructure D) :
    (zigzagStructureEquivIsZCoalgStr D z).1 = (let _ := z; zCoalgFunctorOfZigzag D) := by rfl

/-- Inverse evaluation of `zigzagStructureEquivIsZCoalgStr`. -/
@[simp] theorem zigzagStructureEquivIsZCoalgStr_symm_apply (D : Type u) [DaggerCategory.{u} D]
    (W : { W : D ⥤ ZigzagDagger D // IsZCoalgStr W }) :
    (zigzagStructureEquivIsZCoalgStr D).symm W = zigzagStructureOfIsZCoalgStr W.2 := by rfl

/-- For any free dagger category `(D, †, N)`, `zCoalgFunctorOfIsFreeOver hN` coincides with the
coalgebra functor associated to `zigzagStructureOfIsFreeOver hN`. -/
theorem zCoalgFunctorOfIsFreeOver_eq_zCoalgFunctorOfZigzag
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    zCoalgFunctorOfIsFreeOver hN =
      (let _ := zigzagStructureOfIsFreeOver hN; zCoalgFunctorOfZigzag D) := by
  let _ := zigzagStructureOfIsFreeOver hN
  symm
  refine zCoalgFunctorOfIsFreeOver_unique hN (zCoalgFunctorOfZigzag D) ?_
  refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  exact zCoalgFunctorOfZigzag_map_of_zig
    (by rw [zigzagStructureOfIsFreeOver_zig]; exact Functor.imageMorphism_map N f)

/-- For any free small dagger category `(D, †, N)`, the zigzag structure induced by
`zCoalgFunctorOfIsFreeOver hN` recovers `zigzagStructureOfIsFreeOver hN`. -/
theorem zigzagStructureOfIsZCoalgStr_zCoalgFunctorOfIsFreeOver
    {D : Type u} [DaggerCategory.{u} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    zigzagStructureOfIsZCoalgStr (isZCoalgStr_zCoalgFunctorOfIsFreeOver hN) =
      zigzagStructureOfIsFreeOver hN := by
  let _ := zigzagStructureOfIsFreeOver hN
  exact (zigzagStructureOfIsZCoalgStr_congr _ (isZCoalgStr_zCoalgFunctorOfZigzag D)
    (zCoalgFunctorOfIsFreeOver_eq_zCoalgFunctorOfZigzag hN)).trans
    (zigzagStructureOfIsZCoalgStr_zCoalgFunctorOfZigzag D)

/-- For any category `B`, the free coalgebra functor on `ZigzagDagger B` equals
`zCoalgFunctorOfZigzag (ZigzagDagger B)`. -/
theorem zCoalgFunctorOfIsFreeOver_zigzagDaggerIncl_eq_zCoalgFunctorOfZigzag
    (B : Type u) [Category.{v} B] :
    zCoalgFunctorOfIsFreeOver (isFreeOver_zigzagDaggerIncl B) =
      zCoalgFunctorOfZigzag (ZigzagDagger B) := by
  rw [zCoalgFunctorOfIsFreeOver_eq_zCoalgFunctorOfZigzag (isFreeOver_zigzagDaggerIncl B)]
  exact congrArg (fun zz ↦ @zCoalgFunctorOfZigzag (ZigzagDagger B) _ zz)
    (zigzagStructureOfIsFreeOver_zigzagDaggerIncl B)

/-- For any category `B`, `ZigzagDagger.map (ZigzagDagger.incl B)` equals
`zCoalgFunctorOfZigzag (ZigzagDagger B)`. -/
theorem zigzagDaggerMap_incl_eq_zCoalgFunctorOfZigzag (B : Type u) [Category.{v} B] :
    ZigzagDagger.map (ZigzagDagger.incl B) = zCoalgFunctorOfZigzag (ZigzagDagger B) :=
  (zCoalgFunctorOfIsFreeOver_zigzagDaggerIncl B).symm.trans
    (zCoalgFunctorOfIsFreeOver_zigzagDaggerIncl_eq_zCoalgFunctorOfZigzag B)

/-- Three-way characterization of free small dagger categories: `(D, †)` is free iff it admits a
`ZigzagStructure` iff it admits a `Z`-coalgebra structure. -/
theorem isFree_tfae (D : Type u) [DaggerCategory.{u} D] :
    List.TFAE [IsFree D, Nonempty (ZigzagStructure D), IsZCoalg D] := by
  tfae_have 1 ↔ 2 := isFree_iff_nonempty_zigzagStructure
  tfae_have 2 → 3 := fun ⟨z⟩ ↦ let _ := z; isZCoalg_iff.mpr
    ⟨zCoalgFunctorOfZigzag D, isZCoalgStr_zCoalgFunctorOfZigzag D⟩
  tfae_have 3 → 1 := isFree_of_isZCoalg
  tfae_finish

/-- A small dagger category `(D, †)` is free if and only if it is a `Z`-coalgebra. -/
theorem isFree_iff_isZCoalg (D : Type u) [DaggerCategory.{u} D] :
    IsFree D ↔ IsZCoalg D :=
  (isFree_tfae D).out 1 3

end BijectionAndTFAE

/-! ### 5. Strict Isomorphism Between `ZZDaggerCat` and `ZCoalgDaggerCat` -/

section ZZDaggerCatIsoZCoalg

/-- Every zig-preserving dagger functor `F : D₁ ⥤ D₂` intertwines `zCoalgFunctorOfZigzag D₁` and
`zCoalgFunctorOfZigzag D₂`. -/
theorem zCoalgFunctorOfZigzag_comp_map
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁] [ZigzagStructure D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] [ZigzagStructure D₂]
    (F : D₁ ⥤ D₂) [F.IsDagger] [PreservesZig F] :
    zCoalgFunctorOfZigzag D₁ ⋙ ZigzagDagger.map F = F ⋙ zCoalgFunctorOfZigzag D₂ := by
  have _ : (zCoalgFunctorOfZigzag D₁ ⋙ ZigzagDagger.map F).IsDagger :=
    Functor.IsDagger.comp (zCoalgFunctorOfZigzag D₁) (ZigzagDagger.map F)
  have _ : (F ⋙ zCoalgFunctorOfZigzag D₂).IsDagger :=
    Functor.IsDagger.comp F (zCoalgFunctorOfZigzag D₂)
  have hL : inclZig D₁ ⋙ (zCoalgFunctorOfZigzag D₁ ⋙ ZigzagDagger.map F) =
      inclZig D₁ ⋙ F ⋙ ZigzagDagger.incl D₂ := by
    rw [← Functor.assoc, zCoalgFunctorOfZigzag_eq_zCoalgFunctorOfIsFreeOver,
      comp_zCoalgFunctorOfIsFreeOver, Functor.assoc, ZigzagDagger.incl_comp_map]
  have hR : inclZig D₁ ⋙ (F ⋙ zCoalgFunctorOfZigzag D₂) =
      inclZig D₁ ⋙ F ⋙ ZigzagDagger.incl D₂ := by
    refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
    exact zCoalgFunctorOfZigzag_map_of_zig (map_zig_of_zig F f.property)
  exact (freeExtend_unique (isFreeOver_inclZig D₁) _ hL).trans
    (freeExtend_unique (isFreeOver_inclZig D₁) _ hR).symm

/-- A morphism `F : D₁ ⟶ D₂` in `ZZDaggerCat.{u, u}` induces a morphism of `Z`-coalgebras in
`ZCoalgDaggerCat.{u}`. -/
noncomputable def zCoalgHomOfZZDaggerHom {D₁ D₂ : ZZDaggerCat.{u, u}} (F : D₁ ⟶ D₂) :
    ZCoalgDaggerCat.mkOfIsZCoalgStr (zCoalgFunctorOfZigzag D₁)
        (isZCoalgStr_zCoalgFunctorOfZigzag D₁) ⟶
      ZCoalgDaggerCat.mkOfIsZCoalgStr (zCoalgFunctorOfZigzag D₂)
        (isZCoalgStr_zCoalgFunctorOfZigzag D₂) where
  f := DaggerCat.homOfFunctor F.toFunctor
  h := DaggerCat.ext (zCoalgFunctorOfZigzag_comp_map F.toFunctor)

/-- Underlying `DaggerCat` morphism of `zCoalgHomOfZZDaggerHom F`. -/
@[simp] theorem zCoalgHomOfZZDaggerHom_f {D₁ D₂ : ZZDaggerCat.{u, u}} (F : D₁ ⟶ D₂) :
    (zCoalgHomOfZZDaggerHom F).f = DaggerCat.homOfFunctor F.toFunctor := by rfl

/-- Every `Z`-coalgebra morphism `F : A₁ ⟶ A₂` preserves zig morphisms with respect to the induced
zigzag structures `zigzagStructureOfIsZCoalgStr`. -/
theorem preservesZig_of_zCoalgHom {A₁ A₂ : ZCoalgDaggerCat.{u}} (F : A₁ ⟶ A₂) :
    let _ := zigzagStructureOfIsZCoalgStr (ZCoalgDaggerCat.isZCoalgStr_a A₁)
    let _ := zigzagStructureOfIsZCoalgStr (ZCoalgDaggerCat.isZCoalgStr_a A₂)
    PreservesZig F.f.toFunctor := by
  let W₁ : A₁.A ⥤ ZigzagDagger A₁.A := A₁.a.toFunctor
  let W₂ : A₂.A ⥤ ZigzagDagger A₂.A := A₂.a.toFunctor
  let hW₁ : IsZCoalgStr W₁ := ZCoalgDaggerCat.isZCoalgStr_a A₁
  let hW₂ : IsZCoalgStr W₂ := ZCoalgDaggerCat.isZCoalgStr_a A₂
  let _ := zigzagStructureOfIsZCoalgStr hW₁
  let _ := zigzagStructureOfIsZCoalgStr hW₂
  let G : A₁.A ⥤ A₂.A := F.f.toFunctor
  refine ⟨fun {X Y} {f} hf ↦ ?_⟩
  have hf' : hW₁.mapHom f = ZigzagDagger.homMk (.single f (𝟙 Y)) := hf
  change hW₂.mapHom (G.map f) = ZigzagDagger.homMk (.single (G.map f) (𝟙 (G.obj Y)))
  have hcomm : W₁ ⋙ ZigzagDagger.map G = G ⋙ W₂ := congrArg DaggerCat.Hom.toFunctor F.h
  have hmap := Functor.congr_hom hcomm f
  have hstep1 : (ZigzagDagger.map G).map (hW₁.mapHom f) =
      ZigzagDagger.homMk (.single (G.map f) (𝟙 (G.obj Y))) := by
    rw [hf', ZigzagDagger.map_homMk, ZigzagDagger.PreZigzag.map_single, G.map_id]
  have hstep2 : (ZigzagDagger.map G).map (hW₁.mapHom f) = hW₂.mapHom (G.map f) := by
    rw [IsZCoalgStr.mapHom_def, IsZCoalgStr.mapHom_def]
    simp only [(ZigzagDagger.map G).map_comp, eqToHom_map]
    change eqToHom _ ≫ (W₁ ⋙ ZigzagDagger.map G).map f ≫ eqToHom _ = _
    rw [hmap]
    simp only [Functor.comp_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  exact hstep2.symm.trans hstep1

/-- Functor `ZZDaggerCat.{u, u} ⥤ ZCoalgDaggerCat.{u}` equipping a zigzag dagger category with
`zCoalgFunctorOfZigzag`. -/
noncomputable def zzDaggerCatToZCoalg : ZZDaggerCat.{u, u} ⥤ ZCoalgDaggerCat.{u} where
  obj D := ZCoalgDaggerCat.mkOfIsZCoalgStr (zCoalgFunctorOfZigzag D)
    (isZCoalgStr_zCoalgFunctorOfZigzag D)
  map F := zCoalgHomOfZZDaggerHom F
  map_id _ := Comonad.Coalgebra.Hom.ext (DaggerCat.ext rfl)
  map_comp _ _ := Comonad.Coalgebra.Hom.ext (DaggerCat.ext rfl)

/-- Functor `ZCoalgDaggerCat.{u} ⥤ ZZDaggerCat.{u, u}` equipping a `Z`-coalgebra with
`zigzagStructureOfIsZCoalgStr`. -/
noncomputable def zCoalgToZZDaggerCat : ZCoalgDaggerCat.{u} ⥤ ZZDaggerCat.{u, u} where
  obj A := @ZZDaggerCat.of A.A A.A.str
    (zigzagStructureOfIsZCoalgStr (ZCoalgDaggerCat.isZCoalgStr_a A))
  map F :=
    { toFunctor := F.f.toFunctor
      isDagger := F.f.isDagger
      preservesZig := preservesZig_of_zCoalgHom F }
  map_id _ := ZZDaggerCat.ext rfl
  map_comp _ _ := ZZDaggerCat.ext rfl

private theorem zzDaggerCat_ext {C D : ZZDaggerCat.{v, u}}
    (hα : C.α = D.α) (hstr : HEq C.str D.str) (hzz : HEq C.zzStr D.zzStr) : C = D := by
  cases C; cases D; cases hα; cases hstr; cases hzz; rfl

private theorem zzDaggerHom_heq {C₁ C₂ D₁ D₂ : ZZDaggerCat.{v, u}}
    (hC : C₁ = C₂) (hD : D₁ = D₂) {F : C₁ ⟶ D₁} {G : C₂ ⟶ D₂}
    (hf : HEq F.toFunctor G.toFunctor) : HEq F G := by
  subst hC; subst hD; exact heq_of_eq (ZZDaggerCat.ext (eq_of_heq hf))

private theorem zCoalg_ext {A B : ZCoalgDaggerCat.{u}}
    (hA : A.A = B.A) (ha : HEq A.a B.a) : A = B := by
  cases A; cases B; cases hA; cases ha; rfl

private theorem zCoalgHom_heq {A₁ A₂ B₁ B₂ : ZCoalgDaggerCat.{u}}
    (hA : A₁ = A₂) (hB : B₁ = B₂) {F : A₁ ⟶ B₁} {G : A₂ ⟶ B₂}
    (hf : HEq F.f G.f) : HEq F G := by
  subst hA; subst hB; exact heq_of_eq (Comonad.Coalgebra.Hom.ext (eq_of_heq hf))

private theorem zzDaggerCatToZCoalg_comp_zCoalgToZZDaggerCat :
    zzDaggerCatToZCoalg.{u} ⋙ zCoalgToZZDaggerCat.{u} = 𝟭 ZZDaggerCat.{u, u} := by
  have hobj : ∀ D : ZZDaggerCat.{u, u},
      (zzDaggerCatToZCoalg.{u} ⋙ zCoalgToZZDaggerCat.{u}).obj D = D := fun D ↦
    zzDaggerCat_ext rfl .rfl (heq_of_eq (zigzagStructureOfIsZCoalgStr_zCoalgFunctorOfZigzag D))
  exact Functor.hext hobj fun C D F ↦ zzDaggerHom_heq (hobj C) (hobj D) .rfl

private theorem zCoalgToZZDaggerCat_comp_zzDaggerCatToZCoalg :
    zCoalgToZZDaggerCat.{u} ⋙ zzDaggerCatToZCoalg.{u} = 𝟭 ZCoalgDaggerCat.{u} := by
  have hobj : ∀ A : ZCoalgDaggerCat.{u},
      (zCoalgToZZDaggerCat.{u} ⋙ zzDaggerCatToZCoalg.{u}).obj A = A := fun A ↦
    zCoalg_ext rfl (heq_of_eq (DaggerCat.ext
      (zCoalgFunctorOfZigzag_zigzagStructureOfIsZCoalgStr (ZCoalgDaggerCat.isZCoalgStr_a A))))
  exact Functor.hext hobj fun A B F ↦ zCoalgHom_heq (hobj A) (hobj B) .rfl

/-- Strict isomorphism of large categories `ZZDaggerCat.{u, u} ≅ ZCoalgDaggerCat.{u}`. -/
noncomputable def zzDaggerCatStrictIsoZCoalgDaggerCat :
    StrictCatIso ZZDaggerCat.{u, u} ZCoalgDaggerCat.{u} where
  hom := zzDaggerCatToZCoalg.{u}
  inv := zCoalgToZZDaggerCat.{u}
  hom_inv_id := zzDaggerCatToZCoalg_comp_zCoalgToZZDaggerCat.{u}
  inv_hom_id := zCoalgToZZDaggerCat_comp_zzDaggerCatToZCoalg.{u}

/-- Forward functor of `zzDaggerCatStrictIsoZCoalgDaggerCat`. -/
@[simp] theorem zzDaggerCatStrictIsoZCoalgDaggerCat_hom :
    zzDaggerCatStrictIsoZCoalgDaggerCat.{u}.hom = zzDaggerCatToZCoalg.{u} := by rfl

/-- Inverse functor of `zzDaggerCatStrictIsoZCoalgDaggerCat`. -/
@[simp] theorem zzDaggerCatStrictIsoZCoalgDaggerCat_inv :
    zzDaggerCatStrictIsoZCoalgDaggerCat.{u}.inv = zCoalgToZZDaggerCat.{u} := by rfl

/-- Equivalence of large categories `ZZDaggerCat.{u, u} ≌ ZCoalgDaggerCat.{u}`. -/
noncomputable def zzDaggerCatEquivZCoalgDaggerCat :
    ZZDaggerCat.{u, u} ≌ ZCoalgDaggerCat.{u} :=
  zzDaggerCatStrictIsoZCoalgDaggerCat.{u}.toEquivalence

end ZZDaggerCatIsoZCoalg

/-! ### 6. Comonadicity of the Free Dagger Category Functor -/

section Comonadicity

/-- The comonad comparison functor `Cat.{u, u} ⥤ ZCoalgDaggerCat.{u}` of
`DaggerCat.freeAdjForget.{u}` is faithful. -/
theorem comparison_freeAdjForget_faithful :
    (Comonad.comparison DaggerCat.freeAdjForget.{u}).Faithful where
  map_injective {B₁ B₂} F₁ F₂ h := by
    have hfun : ZigzagDagger.map F₁.toFunctor = ZigzagDagger.map F₂.toFunctor :=
      congrArg (fun k ↦ k.f.toFunctor) h
    have hobj : ∀ X : B₁, F₁.toFunctor.obj X = F₂.toFunctor.obj X := fun X ↦
      congrArg ZigzagDagger.as (Functor.congr_obj hfun (ZigzagDagger.mk X))
    refine Cat.ext (Functor.hext hobj fun X Y f ↦ ?_)
    have hhom := Functor.congr_hom hfun (ZigzagDagger.homMk (.single f (𝟙 Y)))
    have hL : (ZigzagDagger.map F₁.toFunctor).map (ZigzagDagger.homMk (.single f (𝟙 Y))) =
        (ZigzagDagger.incl B₂).map (F₁.toFunctor.map f) := by
      rw [ZigzagDagger.map_homMk, ZigzagDagger.PreZigzag.map_single, F₁.toFunctor.map_id,
        ZigzagDagger.incl_map]
    have hR : (ZigzagDagger.map F₂.toFunctor).map (ZigzagDagger.homMk (.single f (𝟙 Y))) =
        (ZigzagDagger.incl B₂).map (F₂.toFunctor.map f) := by
      rw [ZigzagDagger.map_homMk, ZigzagDagger.PreZigzag.map_single, F₂.toFunctor.map_id,
        ZigzagDagger.incl_map]
    rw [hL, hR] at hhom
    have heq_incl : (ZigzagDagger.incl B₂).map (F₁.toFunctor.map f) =
        (ZigzagDagger.incl B₂).map
          (eqToHom (hobj X) ≫ F₂.toFunctor.map f ≫ eqToHom (hobj Y).symm) := by
      simp only [(ZigzagDagger.incl B₂).map_comp, eqToHom_map]
      exact hhom
    have hmap_eq : F₁.toFunctor.map f =
        eqToHom (hobj X) ≫ F₂.toFunctor.map f ≫ eqToHom (hobj Y).symm :=
      (ZigzagDagger.incl B₂).map_injective heq_incl
    rw [hmap_eq]
    exact eqToHom_comp_comp_heq (hobj X).symm (hobj Y).symm (F₂.toFunctor.map f)

private theorem zigzagStructureOfIsZCoalgStr_comparison_obj (B : Cat.{u, u}) :
    let A : ZCoalgDaggerCat.{u} := (Comonad.comparison DaggerCat.freeAdjForget.{u}).obj B
    zigzagStructureOfIsZCoalgStr (D := ZigzagDagger B)
        (ZCoalgDaggerCat.isZCoalgStr_a A) =
      instZigzagStructureZigzagDagger B := by
  let A : ZCoalgDaggerCat.{u} := (Comonad.comparison DaggerCat.freeAdjForget.{u}).obj B
  exact (zigzagStructureOfIsZCoalgStr_congr
    (W₁ := A.a.toFunctor) (W₂ := zCoalgFunctorOfZigzag (ZigzagDagger B))
    (ZCoalgDaggerCat.isZCoalgStr_a A) (isZCoalgStr_zCoalgFunctorOfZigzag (ZigzagDagger B))
    (zigzagDaggerMap_incl_eq_zCoalgFunctorOfZigzag B)).trans
    (zigzagStructureOfIsZCoalgStr_zCoalgFunctorOfZigzag (ZigzagDagger B))

/-- The comonad comparison functor `Cat.{u, u} ⥤ ZCoalgDaggerCat.{u}` of
`DaggerCat.freeAdjForget.{u}` is full. -/
theorem comparison_freeAdjForget_full :
    (Comonad.comparison DaggerCat.freeAdjForget.{u}).Full where
  map_surjective {B₁ B₂} G := by
    let A₁ : ZCoalgDaggerCat.{u} := (Comonad.comparison DaggerCat.freeAdjForget.{u}).obj B₁
    let A₂ : ZCoalgDaggerCat.{u} := (Comonad.comparison DaggerCat.freeAdjForget.{u}).obj B₂
    let Gc : A₁ ⟶ A₂ := G
    let Gfun : ZigzagDagger B₁ ⥤ ZigzagDagger B₂ := Gc.f.toFunctor
    have _ : Gfun.IsDagger := Gc.f.isDagger
    have hzigG := preservesZig_of_zCoalgHom Gc
    have hzz₁ := zigzagStructureOfIsZCoalgStr_comparison_obj B₁
    have hzz₂ := zigzagStructureOfIsZCoalgStr_comparison_obj B₂
    have hpres : ∀ {X Y : B₁} (f : X ⟶ Y),
        ∃ u : (Gfun.obj (ZigzagDagger.mk X)).as ⟶ (Gfun.obj (ZigzagDagger.mk Y)).as,
          Gfun.map (ZigzagDagger.homMk (.single f (𝟙 Y))) =
            ZigzagDagger.homMk (.single u (𝟙 (Gfun.obj (ZigzagDagger.mk Y)).as)) := by
      intro X Y f
      have hf₁ : (zigzagStructureOfIsZCoalgStr (D := ZigzagDagger B₁)
          (ZCoalgDaggerCat.isZCoalgStr_a A₁)).zig
          (ZigzagDagger.homMk (.single f (𝟙 Y))) := by
        rw [hzz₁]; exact zigzagDaggerZig_homMk_single_id f
      have hf₂ : (zigzagStructureOfIsZCoalgStr (D := ZigzagDagger B₂)
          (ZCoalgDaggerCat.isZCoalgStr_a A₂)).zig
          (Gfun.map (ZigzagDagger.homMk (.single f (𝟙 Y)))) := hzigG.map_zig hf₁
      rw [hzz₂] at hf₂
      exact zigzagDaggerZig_iff.mp hf₂
    let F : B₁ ⥤ B₂ :=
      { obj := fun X ↦ (Gfun.obj (ZigzagDagger.mk X)).as
        map := fun f ↦ Classical.choose (hpres f)
        map_id := fun X ↦ (ZigzagDagger.incl B₂).map_injective <| by
          rw [ZigzagDagger.incl_map, ← Classical.choose_spec (hpres (𝟙 X)),
            ← ZigzagDagger.id_eq_homMk, Gfun.map_id, (ZigzagDagger.incl B₂).map_id]; rfl
        map_comp := fun f g ↦ (ZigzagDagger.incl B₂).map_injective <| by
          have hfg : ZigzagDagger.homMk (.single (f ≫ g) (𝟙 _)) =
              ZigzagDagger.homMk (.single f (𝟙 _)) ≫ ZigzagDagger.homMk (.single g (𝟙 _)) :=
            (ZigzagDagger.incl B₁).map_comp f g
          have h1 : (ZigzagDagger.incl B₂).map (Classical.choose (hpres (f ≫ g))) =
              Gfun.map (ZigzagDagger.homMk (.single (f ≫ g) (𝟙 _))) :=
            (ZigzagDagger.incl_map _).trans (Classical.choose_spec (hpres (f ≫ g))).symm
          have h2 : Gfun.map (ZigzagDagger.homMk (.single (f ≫ g) (𝟙 _))) =
              Gfun.map (ZigzagDagger.homMk (.single f (𝟙 _))) ≫
                Gfun.map (ZigzagDagger.homMk (.single g (𝟙 _))) := by
            rw [hfg, Gfun.map_comp]
          have h3 : Gfun.map (ZigzagDagger.homMk (.single f (𝟙 _))) ≫
                Gfun.map (ZigzagDagger.homMk (.single g (𝟙 _))) =
              (ZigzagDagger.incl B₂).map
                (Classical.choose (hpres f) ≫ Classical.choose (hpres g)) := by
            have ha := (Classical.choose_spec (hpres f)).trans (ZigzagDagger.incl_map _).symm
            have hb := (Classical.choose_spec (hpres g)).trans (ZigzagDagger.incl_map _).symm
            exact (congrArg₂ (· ≫ ·) ha hb).trans ((ZigzagDagger.incl B₂).map_comp _ _).symm
          exact h1.trans (h2.trans h3) }
    refine ⟨F.toCatHom, Comonad.Coalgebra.Hom.ext (DaggerCat.ext ?_)⟩
    change ZigzagDagger.map F = Gfun
    have hcomp : ZigzagDagger.incl B₁ ⋙ Gfun = F ⋙ ZigzagDagger.incl B₂ := by
      refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
      exact Classical.choose_spec (hpres f)
    rw [ZigzagDagger.lift_unique Gfun hcomp, ← ZigzagDagger.map_eq_lift F]

/-- The comonad comparison functor `Cat.{u, u} ⥤ ZCoalgDaggerCat.{u}` of
`DaggerCat.freeAdjForget.{u}` is essentially surjective. -/
theorem comparison_freeAdjForget_essSurj :
    (Comonad.comparison DaggerCat.freeAdjForget.{u}).EssSurj where
  mem_essImage A := by
    let Ac : ZCoalgDaggerCat.{u} := A
    let hW := ZCoalgDaggerCat.isZCoalgStr_a Ac
    let _ := zigzagStructureOfIsZCoalgStr hW
    let B : Cat.{u, u} := Cat.of (ZigCat Ac.A)
    let KB : ZCoalgDaggerCat.{u} := (Comonad.comparison DaggerCat.freeAdjForget.{u}).obj B
    let e : StrictDaggerIso (ZigzagDagger B) Ac.A := strictDaggerIsoZigzagDaggerZigCat Ac.A
    have _ : e.hom.IsDagger := e.isDagger_hom
    have _ : PreservesZig e.hom := ⟨fun {X Y} {φ} hφ ↦ by
      rcases zigzagDaggerZig_iff.mp hφ with ⟨u, rfl⟩
      rw [strictDaggerIsoZigzagDaggerZigCat_hom]
      change ZigzagStructure.zig ((ZigzagDagger.incl (ZigCat Ac.A) ⋙
        ZigzagDagger.lift (inclZig Ac.A)).map u)
      rw [ZigzagDagger.lift_spec]
      exact u.property⟩
    let eDag : KB.A ≅ Ac.A := DaggerCat.ofStrictDaggerIso e
    have hhom : KB.a ≫ DaggerCat.freeComonad.map eDag.hom = eDag.hom ≫ Ac.a := by
      apply DaggerCat.ext
      rw [DaggerCat.comp_toFunctor, DaggerCat.comp_toFunctor,
        DaggerCat.freeComonad_map_toFunctor, DaggerCat.ofStrictDaggerIso_hom_toFunctor,
        (zCoalgFunctorOfZigzag_zigzagStructureOfIsZCoalgStr hW).symm]
      change (ZigzagDagger.map (ZigzagDagger.incl B)) ⋙ ZigzagDagger.map e.hom = _
      rw [zigzagDaggerMap_incl_eq_zCoalgFunctorOfZigzag B]
      exact zCoalgFunctorOfZigzag_comp_map e.hom
    have hinv : Ac.a ≫ DaggerCat.freeComonad.map eDag.inv = eDag.inv ≫ KB.a := by
      calc
        Ac.a ≫ DaggerCat.freeComonad.map eDag.inv =
            (eDag.inv ≫ eDag.hom) ≫ Ac.a ≫ DaggerCat.freeComonad.map eDag.inv := by
          rw [eDag.inv_hom_id, Category.id_comp]
        _ = eDag.inv ≫ (eDag.hom ≫ Ac.a) ≫ DaggerCat.freeComonad.map eDag.inv := by
          simp only [Category.assoc]
        _ = eDag.inv ≫ (KB.a ≫ DaggerCat.freeComonad.map eDag.hom) ≫
            DaggerCat.freeComonad.map eDag.inv := by rw [← hhom]
        _ = eDag.inv ≫ KB.a ≫ DaggerCat.freeComonad.map (eDag.hom ≫ eDag.inv) := by
          simp only [Category.assoc, ← DaggerCat.freeComonad.map_comp]
        _ = eDag.inv ≫ KB.a := by
          rw [eDag.hom_inv_id, DaggerCat.freeComonad.map_id, Category.comp_id]
    refine ⟨B, ⟨{
      hom := ⟨eDag.hom, hhom⟩
      inv := ⟨eDag.inv, hinv⟩
      hom_inv_id := Comonad.Coalgebra.Hom.ext eDag.hom_inv_id
      inv_hom_id := Comonad.Coalgebra.Hom.ext eDag.inv_hom_id }⟩⟩

/-- The comonad comparison functor `Cat.{u, u} ⥤ ZCoalgDaggerCat.{u}` of
`DaggerCat.freeAdjForget.{u}` is an equivalence of categories. -/
theorem isEquivalence_comparison_freeAdjForget :
    (Comonad.comparison DaggerCat.freeAdjForget.{u}).IsEquivalence :=
  Functor.IsEquivalence.mk comparison_freeAdjForget_faithful comparison_freeAdjForget_full
    comparison_freeAdjForget_essSurj

/-- Equivalence of large categories `Cat.{u, u} ≌ ZCoalgDaggerCat.{u}` induced by the comonad
comparison functor. -/
noncomputable def catEquivZCoalgDaggerCat : Cat.{u, u} ≌ ZCoalgDaggerCat.{u} :=
  let _ := isEquivalence_comparison_freeAdjForget.{u}
  (Comonad.comparison DaggerCat.freeAdjForget.{u}).asEquivalence

/-- Equivalence of large categories `ZCoalgDaggerCat.{u} ≌ Cat.{u, u}`. -/
noncomputable def zCoalgDaggerCatEquivCat : ZCoalgDaggerCat.{u} ≌ Cat.{u, u} :=
  catEquivZCoalgDaggerCat.{u}.symm

/-- Equivalence of large categories `ZZDaggerCat.{u, u} ≌ Cat.{u, u}`. -/
noncomputable def zzDaggerCatEquivCat : ZZDaggerCat.{u, u} ≌ Cat.{u, u} :=
  zzDaggerCatEquivZCoalgDaggerCat.{u}.trans zCoalgDaggerCatEquivCat.{u}

/-- The free dagger category functor `Cat.freeDagger.{u, u} : Cat.{u, u} ⥤ DaggerCat.{u, u}` is
comonadic. -/
@[instance_reducible]
noncomputable def comonadicLeftAdjoint_freeDagger :
    ComonadicLeftAdjoint Cat.freeDagger.{u, u} where
  R := DaggerCat.forgetToCat.{u, u}
  adj := DaggerCat.freeAdjForget.{u}
  eqv := isEquivalence_comparison_freeAdjForget.{u}

end Comonadicity

end Papers.arxiv_2609_14285
