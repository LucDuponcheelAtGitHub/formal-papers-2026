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

public import Papers.arxiv_2609_14285.Section3RectangularBand
public import Papers.arxiv_2609_14285.Errata
public import Mathlib.Data.List.TFAE

/-!
# Section 3.3: Cofree Dagger Categories as Algebras

This module formalizes Section 3.3 (*Cofree Dagger Categories as Algebras*) of Pacaud Lemay
(*Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`), all proved under standard Lean
axioms. It unpacks the Eilenberg–Moore algebra laws for the cofree dagger monad
`DaggerCat.cofreeMonad`, establishes the bijective correspondence between rectangular banded
structures and `C`-algebra structures (`rectangularBandedEquivIsCAlgebraStr`), proves the three-way
characterization of cofree dagger categories (`isCofree_tfae`), lifts the correspondence to a
strict isomorphism and equivalence between `RBDaggerCat` and `CAlgDaggerCat` (and
`DaggerCat.cofreeMonad.Algebra`), and proves essential surjectivity and non-monadicity of the
comparison functor `cofreeComparison`.

## Main declarations

- `Papers.arxiv_2609_14285.cofreeMonad_map_unique`,
  `Papers.arxiv_2609_14285.cofreeMonad_η_unique`,
  `Papers.arxiv_2609_14285.cofreeMonad_μ_unique`: universal uniqueness characterizations of
  `C[F]`, `N_D`, and `M_D` for `DaggerCat.cofreeMonad`.
- `Papers.arxiv_2609_14285.isCAlgebraStr_iff_eqs`,
  `Papers.arxiv_2609_14285.isCAlgebraStr_iff_of_obj_eq`: explicit equational characterization
  of `C`-algebra structures `str : CofreeDagger D ⥤ D`.
- `Papers.arxiv_2609_14285.cAlgFunctorOfIsCofreeOver`,
  `Papers.arxiv_2609_14285.isCAlgebraStr_cAlgFunctorOfIsCofreeOver`,
  `Papers.arxiv_2609_14285.cAlgFunctorOfIsCofreeOver_cofreeDaggerProj`: `C`-algebra structure
  induced by cofreeness over a base category and canonical specialization to `CofreeDagger B`.
- `Papers.arxiv_2609_14285.cAlgFunctorOfRectangularBanded`,
  `Papers.arxiv_2609_14285.isCAlgebraStr_cAlgFunctorOfRectangularBanded`,
  `Papers.arxiv_2609_14285.rectangularBandedOfIsCAlgebraStr`,
  `Papers.arxiv_2609_14285.isCofree_of_isCAlgebra`: mutual constructions between
  `RectangularBanded D` and `IsCAlgebraStr str`.
- `Papers.arxiv_2609_14285.rectangularBandedEquivIsCAlgebraStr`,
  `Papers.arxiv_2609_14285.cAlgFunctorOfIsCofreeOver_eq_cAlgFunctorOfRectangularBanded`,
  `Papers.arxiv_2609_14285.rectangularBandedOfIsCAlgebraStr_cAlgFunctorOfIsCofreeOver`,
  `Papers.arxiv_2609_14285.isCofree_tfae`,
  `Papers.arxiv_2609_14285.isCofree_iff_isCAlgebra`: bijection of structures, base-compatibility
  corollaries, and the main three-way equivalence `IsCofree D ↔ Nonempty (RectangularBanded D) ↔
  IsCAlgebra D`.
- `Papers.arxiv_2609_14285.cAlgFunctorOfRectangularBanded_naturality`,
  `Papers.arxiv_2609_14285.cAlgHomOfRBFunctor`,
  `Papers.arxiv_2609_14285.preservesHomMul_of_cAlg_comm`,
  `Papers.arxiv_2609_14285.preservesHomMul_of_cAlgHom`,
  `Papers.arxiv_2609_14285.rbDaggerCatStrictIsoCAlgDaggerCat`,
  `Papers.arxiv_2609_14285.rbDaggerCatEquivCAlgDaggerCat`,
  `Papers.arxiv_2609_14285.rbDaggerCatEquivCofreeMonadAlgebra`: functorial correspondence and
  strict categorical isomorphism `RBDAG ≅ C-ALG ≌ DaggerCat.cofreeMonad.Algebra`.
- `Papers.arxiv_2609_14285.cofreeComparison_essSurj`,
  `Papers.arxiv_2609_14285.not_isEquivalence_cofreeComparison`,
  `Papers.arxiv_2609_14285.not_monadicRightAdjoint_cofreeDagger`,
  `Papers.arxiv_2609_14285.isEmpty_monadicRightAdjoint_cofreeDagger`: essential surjectivity of
  the comparison functor and failure of monadicity of `Cat.cofreeDagger`.

## Source correspondence

Formalizes Section 3.3 (`main.tex:583–788`) of Pacaud Lemay, *Characterizing (Co)Free Dagger
Categories*, `arXiv:2609.14285`:
- Monad uniqueness recall (`\label{def:CF}`, `main.tex:587–606`):
  `cofreeMonad_map_unique`, `cofreeMonad_η_unique`, `cofreeMonad_μ_unique`.
- Lemma `\label{lemma:cofree-Calg}`: `isCAlgebraStr_iff_eqs`, `isCAlgebraStr_iff_of_obj_eq`.
- Lemma (`main.tex:640–645`) and Corollary (`main.tex:647–648`): `cAlgFunctorOfIsCofreeOver`,
  `cAlgFunctorOfIsCofreeOver_unique`, `isCAlgebraStr_cAlgFunctorOfIsCofreeOver`,
  `cAlgFunctorOfIsCofreeOver_cofreeDaggerProj`, `isCAlgebraStr_cofreeDaggerMap_proj`.
- Proposition `\label{prop:rect-calg}` (`main.tex:652–655`): `cAlgFunctorOfRectangularBanded`,
  `cAlgFunctorOfRectangularBanded_eq_cAlgFunctorOfIsCofreeOver`,
  `isCAlgebraStr_cAlgFunctorOfRectangularBanded`.
- Proposition `\label{prop:calg-rest}` (`\label{def:ast-D}`, `main.tex:659–695`):
  `rectangularBandedOfIsCAlgebraStr`, `isCofree_of_isCAlgebra`.
- Theorem `\label{thm:coag=rect}` (`main.tex:699–714`):
  `rectangularBandedOfIsCAlgebraStr_cAlgFunctorOfRectangularBanded`,
  `cAlgFunctorOfRectangularBanded_rectangularBandedOfIsCAlgebraStr`,
  `rectangularBandedEquivIsCAlgebraStr`.
- Corollary `\label{cor:Dast=}` (`main.tex:718–725`) and Corollary (`main.tex:727–730`):
  `cAlgFunctorOfIsCofreeOver_eq_cAlgFunctorOfRectangularBanded`,
  `rectangularBandedOfIsCAlgebraStr_cAlgFunctorOfIsCofreeOver`,
  `cAlgFunctorOfIsCofreeOver_cofreeDaggerProj_eq_cAlgFunctorOfRectangularBanded`.
- Theorem `\label{thm:full-cofree}` (`main.tex:734–740`): `isCofree_tfae`,
  `isCofree_iff_isCAlgebra`.
- Functor lemmas (`main.tex:759–780`) and Theorem (`main.tex:784–785`):
  `cAlgFunctorOfRectangularBanded_naturality`, `cAlgHomOfRBFunctor`,
  `preservesHomMul_of_cAlg_comm`, `preservesHomMul_of_cAlgHom`,
  `rbDaggerCatStrictIsoCAlgDaggerCat`, `rbDaggerCatEquivCAlgDaggerCat`,
  `rbDaggerCatEquivCofreeMonadAlgebra`.
- Closing remark (`main.tex:787`): `cofreeComparison_essSurj`,
  `not_isEquivalence_cofreeComparison`, `not_monadicRightAdjoint_cofreeDagger`,
  `isEmpty_monadicRightAdjoint_cofreeDagger`.

## Formalization Notes

See `Papers/arxiv_2609_14285/Errata.lean` for the two source discrepancies in Section 3.3:
- `main.tex:647` (Corollary): the explicit formula `((f, g), (h, k)) ↦ (f, k)` is repaired to
  `CofreeDagger.map (CofreeDagger.proj B)` sending `((f, g), (h, k)) ↦ (f, h)`.
- `main.tex:787` (closing remark): the comparison functor `CAT → C-ALG` is essentially surjective
  but neither full nor faithful (`erratum_comparison_not_full`, `comparison_not_faithful`), and
  the right adjoint `Cat.cofreeDagger` fails to be monadic (the remark writes "not comonadic"
  when referring to the monad comparison functor `CAT → C-ALG`).
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Universal Characterizations of the Cofree Dagger Monad Operations -/

/-- Uniqueness characterization of `CofreeDagger.map F` as the unique dagger functor lifting
`CofreeDagger.proj D₁ ⋙ F` along `CofreeDagger.proj D₂` (`main.tex:588–594`). -/
theorem cofreeMonad_map_unique {D₁ : Type u₁} [DaggerCategory.{v₁} D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] (F : D₁ ⥤ D₂)
    (G : CofreeDagger D₁ ⥤ CofreeDagger D₂) [G.IsDagger]
    (hG : G ⋙ CofreeDagger.proj D₂ = CofreeDagger.proj D₁ ⋙ F) :
    G = CofreeDagger.map F :=
  (CofreeDagger.lift_unique G hG).trans (CofreeDagger.map_eq_lift F).symm

/-- Uniqueness characterization of the cofree monad unit `CofreeDagger.lift (𝟭 D)` as the unique
dagger section of `CofreeDagger.proj D` (`main.tex:595–606`). -/
theorem cofreeMonad_η_unique {D : Type u} [DaggerCategory.{v} D]
    (G : D ⥤ CofreeDagger D) [G.IsDagger] (hG : G ⋙ CofreeDagger.proj D = 𝟭 D) :
    G = CofreeDagger.lift (𝟭 D) :=
  CofreeDagger.lift_unique G hG

/-- Uniqueness characterization of the cofree monad multiplication
`CofreeDagger.map (CofreeDagger.proj D)` (`main.tex:595–602`). -/
theorem cofreeMonad_μ_unique {D : Type u} [DaggerCategory.{v} D]
    (G : CofreeDagger (CofreeDagger D) ⥤ CofreeDagger D) [G.IsDagger]
    (hG : G ⋙ CofreeDagger.proj D = CofreeDagger.proj (CofreeDagger D) ⋙ CofreeDagger.proj D) :
    G = CofreeDagger.map (CofreeDagger.proj D) :=
  cofreeMonad_map_unique (CofreeDagger.proj D) G hG

/-! ### 2. Equational Characterization of `C`-Algebra Structures -/

/-- Any `C`-algebra structure functor `str : CofreeDagger D ⥤ D` acts as the identity on wrapped
objects: `str.obj ⟨X⟩ = X`. -/
theorem IsCAlgebraStr.obj_eq {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str) (X : D) :
    str.obj ⟨X⟩ = X :=
  Functor.congr_obj (isCAlgebraStr_iff.mp hstr).2.1 X

/-- Any `C`-algebra structure functor `str : CofreeDagger D ⥤ D` is a dagger functor. -/
theorem IsCAlgebraStr.isDagger {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str) : str.IsDagger :=
  (isCAlgebraStr_iff.mp hstr).1

private theorem isDagger_cofreeDagger_iff {D : Type u} [DaggerCategory.{v} D]
    (str : CofreeDagger D ⥤ D) :
    str.IsDagger ↔
      ∀ {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X),
        (str.map (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩))† =
          str.map (⟨g, f⟩ : (⟨Y⟩ : CofreeDagger D) ⟶ ⟨X⟩) := by
  constructor
  · intro hdag X Y f g
    exact (hdag.map_dagger (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩)).symm
  · intro h
    refine ⟨fun {X Y} p ↦ ?_⟩
    rcases X with ⟨X⟩
    rcases Y with ⟨Y⟩
    rcases p with ⟨f, g⟩
    exact (h f g).symm

/-- Equational characterization of `C`-algebra structures: a functor
`str : CofreeDagger D ⥤ D` satisfies `IsCAlgebraStr str` iff `str.obj ⟨X⟩ = X` for all `X` and
equations `(i)` `str(f, f†) = f` (as `HEq`), `(ii)` `str(str(f, g), str(h, k)) = str(f, h)` (as
`HEq`), and `(iii)` `str(f, g)† = str(g, f)` hold. -/
theorem isCAlgebraStr_iff_eqs {D : Type u} [DaggerCategory.{v} D]
    (str : CofreeDagger D ⥤ D) :
    IsCAlgebraStr str ↔
      (∀ X : D, str.obj ⟨X⟩ = X) ∧
      (∀ {X Y : D} (f : X ⟶ Y),
        HEq (str.map (⟨f, f†⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩)) f) ∧
      (∀ {X Y : D} (f : X ⟶ Y) (g h : Y ⟶ X) (k : X ⟶ Y),
        HEq (str.map
              (⟨str.map (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩),
                str.map (⟨h, k⟩ : (⟨Y⟩ : CofreeDagger D) ⟶ ⟨X⟩)⟩ :
                (⟨str.obj ⟨X⟩⟩ : CofreeDagger D) ⟶ ⟨str.obj ⟨Y⟩⟩))
          (str.map (⟨f, h⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩))) ∧
      (∀ {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X),
        (str.map (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩))† =
          str.map (⟨g, f⟩ : (⟨Y⟩ : CofreeDagger D) ⟶ ⟨X⟩)) := by
  rw [isCAlgebraStr_iff, isDagger_cofreeDagger_iff]
  constructor
  · rintro ⟨hdag, hunit, hassoc⟩
    have hobj : ∀ X : D, str.obj ⟨X⟩ = X := fun X ↦ Functor.congr_obj hunit X
    refine ⟨hobj, ?_, ?_, hdag⟩
    · intro X Y f
      exact (conj_eqToHom_iff_heq _ _ (hobj X) (hobj Y)).1 (Functor.congr_hom hunit f)
    · intro X Y f g h k
      let p : (⟨⟨X⟩⟩ : CofreeDagger (CofreeDagger D)) ⟶ ⟨⟨Y⟩⟩ := ⟨⟨f, g⟩, ⟨h, k⟩⟩
      have hm := Functor.congr_hom hassoc p
      have hheq : HEq ((CofreeDagger.map (CofreeDagger.proj D) ⋙ str).map p)
          ((CofreeDagger.map str ⋙ str).map p) :=
        (conj_eqToHom_iff_heq _ _
          (Functor.congr_obj hassoc ⟨⟨X⟩⟩) (Functor.congr_obj hassoc ⟨⟨Y⟩⟩)).1 hm
      exact hheq.symm
  · rintro ⟨hobj, hidem, hcancel, hdag⟩
    refine ⟨hdag, ?_, ?_⟩
    · exact Functor.hext hobj fun X Y f ↦ hidem f
    · refine Functor.hext (fun X ↦ ?_) fun X Y p ↦ ?_
      · rcases X with ⟨⟨X⟩⟩
        exact (hobj (str.obj ⟨X⟩)).symm
      · rcases X with ⟨⟨X⟩⟩
        rcases Y with ⟨⟨Y⟩⟩
        rcases p with ⟨⟨f, g⟩, ⟨h, k⟩⟩
        exact (hcancel f g h k).symm

/-- Equational characterization of `IsCAlgebraStr str` using `eqToHom` transport when
`hobj : ∀ X, str.obj ⟨X⟩ = X` is known. -/
theorem isCAlgebraStr_iff_of_obj_eq {D : Type u} [DaggerCategory.{v} D]
    (str : CofreeDagger D ⥤ D) (hobj : ∀ X : D, str.obj ⟨X⟩ = X) :
    IsCAlgebraStr str ↔
      (∀ {X Y : D} (f : X ⟶ Y),
        eqToHom (hobj X).symm ≫
          str.map (⟨f, f†⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩) ≫ eqToHom (hobj Y) = f) ∧
      (∀ {X Y : D} (f : X ⟶ Y) (g h : Y ⟶ X) (k : X ⟶ Y),
        eqToHom (hobj (str.obj ⟨X⟩)).symm ≫
          str.map
            (⟨str.map (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩),
              str.map (⟨h, k⟩ : (⟨Y⟩ : CofreeDagger D) ⟶ ⟨X⟩)⟩ :
              (⟨str.obj ⟨X⟩⟩ : CofreeDagger D) ⟶ ⟨str.obj ⟨Y⟩⟩) ≫
          eqToHom (hobj (str.obj ⟨Y⟩)) =
          str.map (⟨f, h⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩)) ∧
      (∀ {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X),
        (str.map (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩))† =
          str.map (⟨g, f⟩ : (⟨Y⟩ : CofreeDagger D) ⟶ ⟨X⟩)) := by
  rw [isCAlgebraStr_iff_eqs]
  constructor
  · rintro ⟨_, hidem, hcancel, hdag⟩
    refine ⟨fun f ↦ ?_, fun f g h k ↦ ?_, hdag⟩
    · have h1 := (conj_eqToHom_iff_heq _ _ (hobj _) (hobj _)).2 (hidem f)
      rw [h1]
      simp [Category.assoc]
    · have h1 := (conj_eqToHom_iff_heq _ _ (hobj (str.obj ⟨_⟩)) (hobj (str.obj ⟨_⟩))).2
        (hcancel f g h k)
      rw [h1]
      simp [Category.assoc]
  · rintro ⟨hidem, hcancel, hdag⟩
    refine ⟨hobj, fun f ↦ ?_, fun f g h k ↦ ?_, hdag⟩
    · have h1 := congrArg (fun m ↦ eqToHom (hobj _) ≫ m ≫ eqToHom (hobj _).symm) (hidem f)
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id] at h1
      exact (conj_eqToHom_iff_heq _ _ (hobj _) (hobj _)).1 h1
    · have h1 := congrArg
        (fun m ↦ eqToHom (hobj (str.obj ⟨_⟩)) ≫ m ≫ eqToHom (hobj (str.obj ⟨_⟩)).symm)
        (hcancel f g h k)
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id] at h1
      exact (conj_eqToHom_iff_heq _ _ (hobj (str.obj ⟨_⟩)) (hobj (str.obj ⟨_⟩))).1 h1

/-! ### 3. `C`-Algebra Structure of a Cofree Dagger Category -/

/-- The canonical `C`-algebra structure functor `D_E : CofreeDagger D ⥤ D` associated to a cofree
dagger category `(D, †, E)` over `B`, defined as the unique dagger lift of
`CofreeDagger.proj D ⋙ E` along `E` (`main.tex:640–645`). -/
noncomputable def cAlgFunctorOfIsCofreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) : CofreeDagger D ⥤ D :=
  cofreeLift hE (CofreeDagger.proj D ⋙ E)

/-- Definitional formula for `cAlgFunctorOfIsCofreeOver`. -/
theorem cAlgFunctorOfIsCofreeOver_def
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    cAlgFunctorOfIsCofreeOver hE = cofreeLift hE (CofreeDagger.proj D ⋙ E) := by rfl

/-- `cAlgFunctorOfIsCofreeOver hE` is a dagger functor. -/
instance cAlgFunctorOfIsCofreeOver_isDagger
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) : (cAlgFunctorOfIsCofreeOver hE).IsDagger :=
  cofreeLift_isDagger hE (CofreeDagger.proj D ⋙ E)

/-- Defining commutative square `cAlgFunctorOfIsCofreeOver hE ⋙ E = CofreeDagger.proj D ⋙ E`. -/
@[simp]
theorem cAlgFunctorOfIsCofreeOver_comp
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    cAlgFunctorOfIsCofreeOver hE ⋙ E = CofreeDagger.proj D ⋙ E :=
  cofreeLift_spec hE (CofreeDagger.proj D ⋙ E)

/-- Uniqueness of `cAlgFunctorOfIsCofreeOver hE`: any dagger functor `F : CofreeDagger D ⥤ D`
satisfying `F ⋙ E = CofreeDagger.proj D ⋙ E` coincides with `cAlgFunctorOfIsCofreeOver hE`. -/
theorem cAlgFunctorOfIsCofreeOver_unique
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) (F : CofreeDagger D ⥤ D) [F.IsDagger]
    (hF : F ⋙ E = CofreeDagger.proj D ⋙ E) :
    F = cAlgFunctorOfIsCofreeOver hE :=
  cofreeLift_unique hE F hF

/-- Every cofree dagger category `(D, †, E)` is a `C`-algebra via `cAlgFunctorOfIsCofreeOver hE`
(`main.tex:640–645`). -/
theorem isCAlgebraStr_cAlgFunctorOfIsCofreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    IsCAlgebraStr (cAlgFunctorOfIsCofreeOver hE) := by
  rw [isCAlgebraStr_iff]
  refine ⟨cAlgFunctorOfIsCofreeOver_isDagger hE, ?_, ?_⟩
  · have h1 : CofreeDagger.lift (𝟭 D) ⋙ cAlgFunctorOfIsCofreeOver hE = cofreeLift hE E := by
      apply cofreeLift_unique hE
      rw [Functor.assoc, cAlgFunctorOfIsCofreeOver_comp, ← Functor.assoc, CofreeDagger.lift_spec,
        Functor.id_comp]
    have h2 : 𝟭 D = cofreeLift hE E := cofreeLift_unique hE (𝟭 D) (Functor.id_comp E)
    exact h1.trans h2.symm
  · have h1 :
        CofreeDagger.map (CofreeDagger.proj D) ⋙ cAlgFunctorOfIsCofreeOver hE =
          cofreeLift hE ((CofreeDagger.proj (CofreeDagger D) ⋙ CofreeDagger.proj D) ⋙ E) := by
      apply cofreeLift_unique hE
      rw [Functor.assoc, cAlgFunctorOfIsCofreeOver_comp, ← Functor.assoc,
        CofreeDagger.map_comp_proj]
    have h2 :
        CofreeDagger.map (cAlgFunctorOfIsCofreeOver hE) ⋙ cAlgFunctorOfIsCofreeOver hE =
          cofreeLift hE ((CofreeDagger.proj (CofreeDagger D) ⋙ CofreeDagger.proj D) ⋙ E) := by
      apply cofreeLift_unique hE
      rw [Functor.assoc, cAlgFunctorOfIsCofreeOver_comp, ← Functor.assoc,
        CofreeDagger.map_comp_proj, Functor.assoc, cAlgFunctorOfIsCofreeOver_comp,
        ← Functor.assoc]
    exact h1.trans h2.symm

/-- Canonical specialization (`main.tex:647–648`, sharp repair of the `(f, k)` typo documented in
`Errata.lean`): `cAlgFunctorOfIsCofreeOver` for `(CofreeDagger B, †, CofreeDagger.proj B)` is
`CofreeDagger.map (CofreeDagger.proj B)`, sending `((f, g), (h, k)) ↦ (f, h)`. -/
theorem cAlgFunctorOfIsCofreeOver_cofreeDaggerProj (B : Type u) [Category.{v} B] :
    cAlgFunctorOfIsCofreeOver (isCofreeOver_cofreeDaggerProj B) =
      CofreeDagger.map (CofreeDagger.proj B) :=
  (cAlgFunctorOfIsCofreeOver_unique (isCofreeOver_cofreeDaggerProj B)
    (CofreeDagger.map (CofreeDagger.proj B))
    (CofreeDagger.map_comp_proj (CofreeDagger.proj B))).symm

/-- `CofreeDagger.map (CofreeDagger.proj B)` equips `CofreeDagger B` with a `C`-algebra structure
(`main.tex:647–648`). -/
theorem isCAlgebraStr_cofreeDaggerMap_proj (B : Type u) [Category.{v} B] :
    IsCAlgebraStr (CofreeDagger.map (CofreeDagger.proj B)) :=
  sharpCofreeDBFunctor_isCAlgebraStr B

/-! ### 4. From Rectangular Banded Categories to `C`-Algebras -/

/-- The `C`-algebra structure functor `D_* : CofreeDagger D ⥤ D` associated to a rectangular banded
dagger category `(D, †, *)`, acting by `X ↦ X.as` and `(f, g) ↦ f * g†`. -/
@[expose]
def cAlgFunctorOfRectangularBanded (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] :
    CofreeDagger D ⥤ D where
  obj X := X.as
  map p := RectangularBanded.homMul p.fst (p.snd†)
  map_id X := by
    simp only [CofreeDagger.id_fst, CofreeDagger.id_snd, DaggerCategory.dagger_id,
      RectangularBanded.homMul_idem_eq]
  map_comp p q := by
    simp only [CofreeDagger.comp_fst, CofreeDagger.comp_snd, DaggerCategory.dagger_comp,
      RectangularBanded.homMul_comp_homMul]

/-- Object action of `cAlgFunctorOfRectangularBanded D`. -/
@[simp, grind =]
theorem cAlgFunctorOfRectangularBanded_obj {D : Type u} [DaggerCategory.{v} D]
    [RectangularBanded D] (X : CofreeDagger D) :
    (cAlgFunctorOfRectangularBanded D).obj X = X.as := by rfl

/-- Morphism action of `cAlgFunctorOfRectangularBanded D`: `(f, g) ↦ f * g†`. -/
@[simp, grind =]
theorem cAlgFunctorOfRectangularBanded_map {D : Type u} [DaggerCategory.{v} D]
    [RectangularBanded D] {X Y : CofreeDagger D} (p : X ⟶ Y) :
    (cAlgFunctorOfRectangularBanded D).map p = RectangularBanded.homMul p.fst (p.snd†) := by rfl

/-- `cAlgFunctorOfRectangularBanded D` is a dagger functor. -/
instance cAlgFunctorOfRectangularBanded_isDagger (D : Type u) [DaggerCategory.{v} D]
    [RectangularBanded D] : (cAlgFunctorOfRectangularBanded D).IsDagger where
  map_dagger p := by
    change RectangularBanded.homMul p.snd (p.fst†) = (RectangularBanded.homMul p.fst (p.snd†))†
    rw [RectangularBanded.dagger_homMul_eq, DaggerCategory.dagger_dagger]

/-- `cAlgFunctorOfRectangularBanded D` agrees strictly with the cofree `C`-algebra functor
associated to `BandQuot.proj D`. -/
theorem cAlgFunctorOfRectangularBanded_eq_cAlgFunctorOfIsCofreeOver
    (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] :
    cAlgFunctorOfRectangularBanded D = cAlgFunctorOfIsCofreeOver (isCofreeOver_bandQuotProj D) := by
  apply cAlgFunctorOfIsCofreeOver_unique (isCofreeOver_bandQuotProj D)
  refine Functor.hext (fun _ ↦ rfl) fun X Y p ↦ heq_of_eq ?_
  simp only [Functor.comp_map, cAlgFunctorOfRectangularBanded_map, CofreeDagger.proj_map]
  exact BandQuot.homMk_eq_iff.mpr ((RectangularBanded.homMul_middle_eq p.fst (p.snd†) p.fst).trans
    (RectangularBanded.homMul_idem_eq p.fst))

/-- Every rectangular banded dagger category `(D, †, *)` is a `C`-algebra via
`cAlgFunctorOfRectangularBanded D`. -/
theorem isCAlgebraStr_cAlgFunctorOfRectangularBanded
    (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] :
    IsCAlgebraStr (cAlgFunctorOfRectangularBanded D) := by
  rw [cAlgFunctorOfRectangularBanded_eq_cAlgFunctorOfIsCofreeOver D]
  exact isCAlgebraStr_cAlgFunctorOfIsCofreeOver (isCofreeOver_bandQuotProj D)

/-! ### 5. From `C`-Algebras to Rectangular Banded Categories -/

section CAlgebraToRectangularBanded

private def cAlgEval {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str)
    {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X) : X ⟶ Y :=
  eqToHom (hstr.obj_eq X).symm ≫
    str.map (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩) ≫ eqToHom (hstr.obj_eq Y)

private theorem cAlgEval_idem {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str) {X Y : D} (f : X ⟶ Y) :
    cAlgEval hstr f (f†) = f :=
  ((isCAlgebraStr_iff_of_obj_eq str hstr.obj_eq).mp hstr).1 f

private theorem cAlgEval_dagger {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str)
    {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X) :
    (cAlgEval hstr f g)† = cAlgEval hstr g f := by
  have hdag := ((isCAlgebraStr_iff_of_obj_eq str hstr.obj_eq).mp hstr).2.2 f g
  simp only [cAlgEval, DaggerCategory.dagger_comp, DaggerCategory.dagger_eqToHom, hdag,
    Category.assoc]

private theorem cAlgEval_comp {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str)
    {X Y Z : D} (f₁ : X ⟶ Y) (g₁ : Y ⟶ X) (f₂ : Y ⟶ Z) (g₂ : Z ⟶ Y) :
    cAlgEval hstr f₁ g₁ ≫ cAlgEval hstr f₂ g₂ = cAlgEval hstr (f₁ ≫ f₂) (g₂ ≫ g₁) := by
  simp only [cAlgEval, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc]
  rfl

private theorem cAlgEval_cancel {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str)
    {X Y : D} (f : X ⟶ Y) (g h : Y ⟶ X) (k : X ⟶ Y) :
    cAlgEval hstr (cAlgEval hstr f g) (cAlgEval hstr h k) = cAlgEval hstr f h := by
  have hobj := hstr.obj_eq
  have hcan := ((isCAlgebraStr_iff_of_obj_eq str hobj).mp hstr).2.1 f g h k
  have hpair :
      (⟨cAlgEval hstr f g, cAlgEval hstr h k⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩) =
        eqToHom (congrArg CofreeDagger.mk (hobj X)).symm ≫
          (⟨str.map (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩),
            str.map (⟨h, k⟩ : (⟨Y⟩ : CofreeDagger D) ⟶ ⟨X⟩)⟩ :
            (⟨str.obj ⟨X⟩⟩ : CofreeDagger D) ⟶ ⟨str.obj ⟨Y⟩⟩) ≫
          eqToHom (congrArg CofreeDagger.mk (hobj Y)) := by
    apply CofreeDagger.hom_ext
    · simp only [cAlgEval, CofreeDagger.comp_fst, CofreeDagger.eqToHom_fst]
    · simp only [cAlgEval, CofreeDagger.comp_snd, CofreeDagger.eqToHom_snd, Category.assoc]
  change eqToHom (hobj X).symm ≫
      str.map (⟨cAlgEval hstr f g, cAlgEval hstr h k⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩) ≫
      eqToHom (hobj Y) =
    eqToHom (hobj X).symm ≫ str.map (⟨f, h⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩) ≫ eqToHom (hobj Y)
  rw [hpair]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hcan' :
      str.map
          (⟨str.map (⟨f, g⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩),
            str.map (⟨h, k⟩ : (⟨Y⟩ : CofreeDagger D) ⟶ ⟨X⟩)⟩ :
            (⟨str.obj ⟨X⟩⟩ : CofreeDagger D) ⟶ ⟨str.obj ⟨Y⟩⟩) =
        eqToHom (hobj (str.obj ⟨X⟩)) ≫
          str.map (⟨f, h⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩) ≫
          eqToHom (hobj (str.obj ⟨Y⟩)).symm := by
    have h1 := congrArg
      (fun m ↦ eqToHom (hobj (str.obj ⟨X⟩)) ≫ m ≫ eqToHom (hobj (str.obj ⟨Y⟩)).symm) hcan
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id] using h1
  rw [hcan']
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end CAlgebraToRectangularBanded

/-- Non-global rectangular banded structure `*_D` induced on `(D, †)` by a `C`-algebra structure
`hstr : IsCAlgebraStr str`, with `f *_D g = str(f, g†)` up to object transport. -/
@[instance_reducible]
def rectangularBandedOfIsCAlgebraStr {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str) : RectangularBanded D where
  homMul f g := cAlgEval hstr f (g†)
  homMul_assoc f g h := by
    calc
      cAlgEval hstr (cAlgEval hstr f (g†)) (h†) =
          cAlgEval hstr (cAlgEval hstr f (g†)) (cAlgEval hstr (h†) (h††)) := by
        rw [cAlgEval_idem hstr (h†)]
      _ = cAlgEval hstr f (h†) := cAlgEval_cancel hstr f (g†) (h†) (h††)
      _ = cAlgEval hstr (cAlgEval hstr f (f†)) (cAlgEval hstr (h†) g) :=
        (cAlgEval_cancel hstr f (f†) (h†) g).symm
      _ = cAlgEval hstr f (cAlgEval hstr (h†) g) := by rw [cAlgEval_idem hstr f]
      _ = cAlgEval hstr f ((cAlgEval hstr g (h†))†) := by rw [cAlgEval_dagger hstr g (h†)]
  homMul_idem f := cAlgEval_idem hstr f
  homMul_middle f g h := by
    calc
      cAlgEval hstr (cAlgEval hstr f (g†)) (h†) =
          cAlgEval hstr (cAlgEval hstr f (g†)) (cAlgEval hstr (h†) (h††)) := by
        rw [cAlgEval_idem hstr (h†)]
      _ = cAlgEval hstr f (h†) := cAlgEval_cancel hstr f (g†) (h†) (h††)
  comp_homMul f g h k := by
    calc
      f ≫ cAlgEval hstr g (h†) ≫ k =
          cAlgEval hstr f (f†) ≫ cAlgEval hstr g (h†) ≫ cAlgEval hstr k (k†) := by
        rw [cAlgEval_idem hstr f, cAlgEval_idem hstr k]
      _ = cAlgEval hstr f (f†) ≫ cAlgEval hstr (g ≫ k) (k† ≫ h†) := by
        rw [cAlgEval_comp hstr g (h†) k (k†)]
      _ = cAlgEval hstr (f ≫ g ≫ k) ((k† ≫ h†) ≫ f†) :=
        cAlgEval_comp hstr f (f†) (g ≫ k) (k† ≫ h†)
      _ = cAlgEval hstr (f ≫ g ≫ k) ((f ≫ h ≫ k)†) := by
        simp only [DaggerCategory.dagger_comp, Category.assoc]
  dagger_homMul f g := by
    calc
      (cAlgEval hstr f (g†))† = cAlgEval hstr (g†) f := cAlgEval_dagger hstr f (g†)
      _ = cAlgEval hstr (g†) (f††) := by rw [DaggerCategory.dagger_dagger]

/-- Explicit evaluation of `homMul` in `rectangularBandedOfIsCAlgebraStr hstr`. -/
@[simp]
theorem rectangularBandedOfIsCAlgebraStr_homMul {D : Type u} [DaggerCategory.{v} D]
    {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str) {X Y : D} (f g : X ⟶ Y) :
    (rectangularBandedOfIsCAlgebraStr hstr).homMul f g =
      eqToHom (hstr.obj_eq X).symm ≫
        str.map (⟨f, g†⟩ : (⟨X⟩ : CofreeDagger D) ⟶ ⟨Y⟩) ≫ eqToHom (hstr.obj_eq Y) := by rfl

/-- Every `C`-algebra is a cofree dagger category. -/
theorem isCofree_of_isCAlgebra {D : Type u} [DaggerCategory.{v} D] :
    IsCAlgebra D → IsCofree D := fun h ↦ by
  obtain ⟨_, hstr⟩ := isCAlgebra_iff.mp h
  exact isCofree_iff_nonempty_rectangularBanded.mpr ⟨rectangularBandedOfIsCAlgebraStr hstr⟩

/-! ### 6. Bijection Between Rectangular Banded and `C`-Algebra Structures -/

/-- Round-trip identity `(*_{D_*}) = *` (`\label{thm:coag=rect}` (i)). -/
theorem rectangularBandedOfIsCAlgebraStr_cAlgFunctorOfRectangularBanded
    (D : Type u) [DaggerCategory.{v} D] [r : RectangularBanded D] :
    rectangularBandedOfIsCAlgebraStr (isCAlgebraStr_cAlgFunctorOfRectangularBanded D) = r := by
  refine RectangularBanded.ext fun {X Y} f g ↦ ?_
  rw [rectangularBandedOfIsCAlgebraStr_homMul, cAlgFunctorOfRectangularBanded_map,
    DaggerCategory.dagger_dagger]
  change eqToHom rfl ≫ RectangularBanded.homMul f g ≫ eqToHom rfl = RectangularBanded.homMul f g
  simp

/-- Round-trip identity `D_{*_str} = str` (`\label{thm:coag=rect}` (ii)). -/
theorem cAlgFunctorOfRectangularBanded_rectangularBandedOfIsCAlgebraStr
    {D : Type u} [DaggerCategory.{v} D] {str : CofreeDagger D ⥤ D} (hstr : IsCAlgebraStr str) :
    @cAlgFunctorOfRectangularBanded D _ (rectangularBandedOfIsCAlgebraStr hstr) = str := by
  let _ := rectangularBandedOfIsCAlgebraStr hstr
  refine Functor.hext (fun X ↦ (hstr.obj_eq X.as).symm) fun X Y p ↦ ?_
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  rcases p with ⟨f, g⟩
  refine (conj_eqToHom_iff_heq _ _ (hstr.obj_eq X).symm (hstr.obj_eq Y).symm).1 ?_
  simp only [cAlgFunctorOfRectangularBanded_map, rectangularBandedOfIsCAlgebraStr_homMul,
    DaggerCategory.dagger_dagger]

/-- Explicit bijection between rectangular banded structures and `C`-algebra structures on a
dagger category `(D, †)`. -/
def rectangularBandedEquivIsCAlgebraStr (D : Type u) [DaggerCategory.{v} D] :
    RectangularBanded D ≃ { str : CofreeDagger D ⥤ D // IsCAlgebraStr str } where
  toFun r :=
    ⟨@cAlgFunctorOfRectangularBanded D _ r, @isCAlgebraStr_cAlgFunctorOfRectangularBanded D _ r⟩
  invFun s := rectangularBandedOfIsCAlgebraStr s.2
  left_inv r := @rectangularBandedOfIsCAlgebraStr_cAlgFunctorOfRectangularBanded D _ r
  right_inv s := Subtype.ext (cAlgFunctorOfRectangularBanded_rectangularBandedOfIsCAlgebraStr s.2)

/-- Forward evaluation of `rectangularBandedEquivIsCAlgebraStr`. -/
@[simp]
theorem rectangularBandedEquivIsCAlgebraStr_apply (D : Type u) [DaggerCategory.{v} D]
    (r : RectangularBanded D) :
    (rectangularBandedEquivIsCAlgebraStr D r).1 = @cAlgFunctorOfRectangularBanded D _ r := by rfl

/-- Inverse evaluation of `rectangularBandedEquivIsCAlgebraStr`. -/
@[simp]
theorem rectangularBandedEquivIsCAlgebraStr_symm_apply (D : Type u) [DaggerCategory.{v} D]
    (s : { str : CofreeDagger D ⥤ D // IsCAlgebraStr str }) :
    (rectangularBandedEquivIsCAlgebraStr D).symm s = rectangularBandedOfIsCAlgebraStr s.2 := by
  rfl

/-- For any cofree dagger category `(D, †, E)`, the induced `C`-algebra functor `D_E` agrees with
`D_{*_E}`. -/
theorem cAlgFunctorOfIsCofreeOver_eq_cAlgFunctorOfRectangularBanded
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    let _ := rectangularBandedOfIsCofreeOver hE
    cAlgFunctorOfIsCofreeOver hE = cAlgFunctorOfRectangularBanded D := by
  let _ := rectangularBandedOfIsCofreeOver hE
  refine (cAlgFunctorOfIsCofreeOver_unique hE (cAlgFunctorOfRectangularBanded D) ?_).symm
  refine Functor.hext (fun _ ↦ rfl) fun X Y p ↦ heq_of_eq ?_
  simp only [Functor.comp_map, cAlgFunctorOfRectangularBanded_map, CofreeDagger.proj_map]
  exact map_rectangularBandedOfIsCofreeOver_homMul hE p.fst (p.snd†)

/-- For any cofree dagger category `(D, †, E)`, the rectangular banded structure induced by `D_E`
agrees with `*_E`. -/
theorem rectangularBandedOfIsCAlgebraStr_cAlgFunctorOfIsCofreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {E : D ⥤ B} (hE : IsCofreeOver E) :
    rectangularBandedOfIsCAlgebraStr (isCAlgebraStr_cAlgFunctorOfIsCofreeOver hE) =
      rectangularBandedOfIsCofreeOver hE := by
  let r := rectangularBandedOfIsCofreeOver hE
  have hsub :
      (⟨cAlgFunctorOfIsCofreeOver hE, isCAlgebraStr_cAlgFunctorOfIsCofreeOver hE⟩ :
          { str : CofreeDagger D ⥤ D // IsCAlgebraStr str }) =
        rectangularBandedEquivIsCAlgebraStr D r :=
    Subtype.ext (cAlgFunctorOfIsCofreeOver_eq_cAlgFunctorOfRectangularBanded hE)
  calc
    rectangularBandedOfIsCAlgebraStr (isCAlgebraStr_cAlgFunctorOfIsCofreeOver hE) =
        (rectangularBandedEquivIsCAlgebraStr D).symm
          ⟨cAlgFunctorOfIsCofreeOver hE, isCAlgebraStr_cAlgFunctorOfIsCofreeOver hE⟩ := rfl
    _ = (rectangularBandedEquivIsCAlgebraStr D).symm
          (rectangularBandedEquivIsCAlgebraStr D r) := by rw [hsub]
    _ = r := (rectangularBandedEquivIsCAlgebraStr D).left_inv r

/-- Canonical specialization (`main.tex:727–730`): for any category `B`, the cofree `C`-algebra
functor on `CofreeDagger B` equals `cAlgFunctorOfRectangularBanded (CofreeDagger B)`. -/
theorem cAlgFunctorOfIsCofreeOver_cofreeDaggerProj_eq_cAlgFunctorOfRectangularBanded
    (B : Type u) [Category.{v} B] :
    cAlgFunctorOfIsCofreeOver (isCofreeOver_cofreeDaggerProj B) =
      cAlgFunctorOfRectangularBanded (CofreeDagger B) := by
  have h := cAlgFunctorOfIsCofreeOver_eq_cAlgFunctorOfRectangularBanded
    (isCofreeOver_cofreeDaggerProj B)
  dsimp only at h
  rw [rectangularBandedOfIsCofreeOver_cofreeDaggerProj B] at h
  exact h

/-- Main three-way characterization: a dagger category `(D, †)` is
cofree iff it admits a rectangular banded structure iff it admits a `C`-algebra structure. -/
theorem isCofree_tfae (D : Type u) [DaggerCategory.{v} D] :
    List.TFAE [IsCofree D, Nonempty (RectangularBanded D), IsCAlgebra D] := by
  tfae_have 1 ↔ 2 := isCofree_iff_nonempty_rectangularBanded
  tfae_have 2 → 3 := fun ⟨r⟩ ↦ isCAlgebra_iff.mpr
    ⟨@cAlgFunctorOfRectangularBanded D _ r, @isCAlgebraStr_cAlgFunctorOfRectangularBanded D _ r⟩
  tfae_have 3 → 2 := fun h ↦ by
    obtain ⟨_, hstr⟩ := isCAlgebra_iff.mp h
    exact ⟨rectangularBandedOfIsCAlgebraStr hstr⟩
  tfae_finish

/-- A dagger category `(D, †)` is cofree if and only if it is a `C`-algebra. -/
theorem isCofree_iff_isCAlgebra (D : Type u) [DaggerCategory.{v} D] :
    IsCofree D ↔ IsCAlgebra D :=
  (isCofree_tfae D).out 1 3

/-! ### 7. Isomorphism Between `RBDaggerCat` and `CAlgDaggerCat` -/

/-- A rectangular banded dagger functor `F : D₁ ⥤ D₂` commutes with the induced `C`-algebra
structures (`main.tex:759–767`). -/
theorem cAlgFunctorOfRectangularBanded_naturality
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁] [RectangularBanded D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] [RectangularBanded D₂]
    (F : D₁ ⥤ D₂) [F.IsDagger] [PreservesHomMul F] :
    CofreeDagger.map F ⋙ cAlgFunctorOfRectangularBanded D₂ =
      cAlgFunctorOfRectangularBanded D₁ ⋙ F := by
  refine Functor.hext (fun _ ↦ rfl) fun X Y p ↦ heq_of_eq ?_
  change RectangularBanded.homMul (F.map p.fst) ((F.map p.snd)†) =
    F.map (RectangularBanded.homMul p.fst (p.snd†))
  rw [map_homMul_eq, Functor.IsDagger.map_dagger]

/-- A rectangular banded dagger functor `F : D₁ ⥤ D₂` induces a morphism in `CAlgDaggerCat`
(`main.tex:759–767`). -/
def cAlgHomOfRBFunctor
    {D₁ D₂ : Type u} [DaggerCategory.{v} D₁] [RectangularBanded D₁]
    [DaggerCategory.{v} D₂] [RectangularBanded D₂]
    (F : D₁ ⥤ D₂) [F.IsDagger] [PreservesHomMul F] :
    CAlgDaggerCat.mkOfIsCAlgebraStr (cAlgFunctorOfRectangularBanded D₁)
        (isCAlgebraStr_cAlgFunctorOfRectangularBanded D₁) ⟶
      CAlgDaggerCat.mkOfIsCAlgebraStr (cAlgFunctorOfRectangularBanded D₂)
        (isCAlgebraStr_cAlgFunctorOfRectangularBanded D₂) where
  f := DaggerCat.homOfFunctor F
  h := DaggerCat.ext (cAlgFunctorOfRectangularBanded_naturality F)

/-- Underlying functor of `cAlgHomOfRBFunctor F`. -/
@[simp]
theorem cAlgHomOfRBFunctor_f_toFunctor
    {D₁ D₂ : Type u} [DaggerCategory.{v} D₁] [RectangularBanded D₁]
    [DaggerCategory.{v} D₂] [RectangularBanded D₂]
    (F : D₁ ⥤ D₂) [F.IsDagger] [PreservesHomMul F] :
    (cAlgHomOfRBFunctor F).f.toFunctor = F := by rfl

/-- Any dagger functor `F : D₁ ⥤ D₂` intertwining `C`-algebra structures `str₁` and `str₂`
preserves the induced rectangular band multiplication (`main.tex:769–780`). -/
theorem preservesHomMul_of_cAlg_comm
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁] {str₁ : CofreeDagger D₁ ⥤ D₁}
    (h₁ : IsCAlgebraStr str₁)
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] {str₂ : CofreeDagger D₂ ⥤ D₂}
    (h₂ : IsCAlgebraStr str₂)
    (F : D₁ ⥤ D₂) [F.IsDagger]
    (hcomm : CofreeDagger.map F ⋙ str₂ = str₁ ⋙ F) :
    let _ := rectangularBandedOfIsCAlgebraStr h₁
    let _ := rectangularBandedOfIsCAlgebraStr h₂
    PreservesHomMul F := by
  let _ := rectangularBandedOfIsCAlgebraStr h₁
  let _ := rectangularBandedOfIsCAlgebraStr h₂
  refine ⟨fun {X Y} f g ↦ ?_⟩
  simp only [rectangularBandedOfIsCAlgebraStr_homMul, Functor.map_comp, eqToHom_map]
  let p : (⟨X⟩ : CofreeDagger D₁) ⟶ ⟨Y⟩ := ⟨f, g†⟩
  have hpair :
      (⟨F.map f, (F.map g)†⟩ : (⟨F.obj X⟩ : CofreeDagger D₂) ⟶ ⟨F.obj Y⟩) =
        (CofreeDagger.map F).map p := by
    apply CofreeDagger.hom_ext
    · rfl
    · simp only [CofreeDagger.map_map_snd, p, Functor.IsDagger.map_dagger]
  rw [hpair]
  have h1 : HEq
      (eqToHom (congrArg F.obj (h₁.obj_eq X).symm) ≫ (str₁ ⋙ F).map p ≫
        eqToHom (congrArg F.obj (h₁.obj_eq Y)))
      ((str₁ ⋙ F).map p) :=
    (conj_eqToHom_iff_heq _ ((str₁ ⋙ F).map p)
      (congrArg F.obj (h₁.obj_eq X).symm) (congrArg F.obj (h₁.obj_eq Y).symm)).1 rfl
  have h2 : HEq ((str₁ ⋙ F).map p) ((CofreeDagger.map F ⋙ str₂).map p) :=
    ((conj_eqToHom_iff_heq _ _
      (Functor.congr_obj hcomm ⟨X⟩) (Functor.congr_obj hcomm ⟨Y⟩)).1
      (Functor.congr_hom hcomm p)).symm
  have h3 : HEq ((CofreeDagger.map F ⋙ str₂).map p)
      (eqToHom (h₂.obj_eq (F.obj X)).symm ≫ str₂.map ((CofreeDagger.map F).map p) ≫
        eqToHom (h₂.obj_eq (F.obj Y))) :=
    ((conj_eqToHom_iff_heq _ ((CofreeDagger.map F ⋙ str₂).map p)
      (h₂.obj_eq (F.obj X)).symm (h₂.obj_eq (F.obj Y)).symm).1 rfl).symm
  exact eq_of_heq ((h1.trans h2).trans h3)

/-- Every morphism `F : A₁ ⟶ A₂` in `CAlgDaggerCat` preserves the induced rectangular band
multiplication (`main.tex:769–780`). -/
theorem preservesHomMul_of_cAlgHom {A₁ A₂ : CAlgDaggerCat.{v, u}} (F : A₁ ⟶ A₂) :
    let _ := rectangularBandedOfIsCAlgebraStr (CAlgDaggerCat.isCAlgebraStr_a A₁)
    let _ := rectangularBandedOfIsCAlgebraStr (CAlgDaggerCat.isCAlgebraStr_a A₂)
    PreservesHomMul F.f.toFunctor :=
  preservesHomMul_of_cAlg_comm (CAlgDaggerCat.isCAlgebraStr_a A₁)
    (CAlgDaggerCat.isCAlgebraStr_a A₂) F.f.toFunctor (congrArg DaggerCat.Hom.toFunctor F.h)

/-- Functor `RBDaggerCat.{v, u} ⥤ CAlgDaggerCat.{v, u}` sending `(D, †, *)` to `(D, †, D_*)`. -/
@[expose]
def rbDaggerCatToCAlgDaggerCat : RBDaggerCat.{v, u} ⥤ CAlgDaggerCat.{v, u} where
  obj D :=
    CAlgDaggerCat.mkOfIsCAlgebraStr (cAlgFunctorOfRectangularBanded D)
      (isCAlgebraStr_cAlgFunctorOfRectangularBanded D)
  map F := cAlgHomOfRBFunctor F.toFunctor
  map_id _ := CAlgDaggerCat.hom_ext (DaggerCat.ext (by simp; rfl))
  map_comp _ _ := CAlgDaggerCat.hom_ext (DaggerCat.ext (by simp; rfl))

/-- Object action of `rbDaggerCatToCAlgDaggerCat`. -/
@[simp]
theorem rbDaggerCatToCAlgDaggerCat_obj (D : RBDaggerCat.{v, u}) :
    rbDaggerCatToCAlgDaggerCat.obj D =
      CAlgDaggerCat.mkOfIsCAlgebraStr (cAlgFunctorOfRectangularBanded D)
        (isCAlgebraStr_cAlgFunctorOfRectangularBanded D) := by rfl

/-- Underlying functor of `rbDaggerCatToCAlgDaggerCat.map F`. -/
@[simp]
theorem rbDaggerCatToCAlgDaggerCat_map_f_toFunctor {D₁ D₂ : RBDaggerCat.{v, u}} (F : D₁ ⟶ D₂) :
    (rbDaggerCatToCAlgDaggerCat.map F).f.toFunctor = F.toFunctor :=
  cAlgHomOfRBFunctor_f_toFunctor F.toFunctor

/-- Functor `CAlgDaggerCat.{v, u} ⥤ RBDaggerCat.{v, u}` sending `(D, †, str)` to `(D, †, *_str)`.
-/
@[expose]
def cAlgDaggerCatToRBDaggerCat : CAlgDaggerCat.{v, u} ⥤ RBDaggerCat.{v, u} where
  obj A :=
    @RBDaggerCat.of A.A A.A.str
      (rectangularBandedOfIsCAlgebraStr (CAlgDaggerCat.isCAlgebraStr_a A))
  map F := ⟨F.f.toFunctor, F.f.isDagger, preservesHomMul_of_cAlgHom F⟩
  map_id _ := RBDaggerCat.ext rfl
  map_comp _ _ := RBDaggerCat.ext rfl

/-- Underlying functor of `cAlgDaggerCatToRBDaggerCat.map F`. -/
@[simp]
theorem cAlgDaggerCatToRBDaggerCat_map_toFunctor {A₁ A₂ : CAlgDaggerCat.{v, u}} (F : A₁ ⟶ A₂) :
    (cAlgDaggerCatToRBDaggerCat.map F).toFunctor = F.f.toFunctor := by rfl

private theorem rbDaggerCat_hom_heq {C₁ C₂ D₁ D₂ : RBDaggerCat.{v, u}}
    (hC : C₁ = C₂) (hD : D₁ = D₂) (F : C₁ ⟶ D₁) (G : C₂ ⟶ D₂)
    (hfun : HEq F.toFunctor G.toFunctor) : HEq F G := by
  subst hC hD
  exact heq_of_eq (RBDaggerCat.ext (eq_of_heq hfun))

private theorem cAlgDaggerCat_hom_heq {A₁ A₂ B₁ B₂ : CAlgDaggerCat.{v, u}}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂)
    (hfun : HEq F.f.toFunctor G.f.toFunctor) : HEq F G := by
  subst hA hB
  exact heq_of_eq (CAlgDaggerCat.hom_ext (DaggerCat.ext (eq_of_heq hfun)))

private theorem cAlgDaggerCat_obj_ext {A B : CAlgDaggerCat.{v, u}}
    (hA : A.A = B.A) (ha : HEq A.a.toFunctor B.a.toFunctor) : A = B := by
  rcases A with ⟨⟨D₁, a₁, hu₁, ha₁⟩⟩
  rcases B with ⟨⟨D₂, a₂, hu₂, ha₂⟩⟩
  dsimp only at hA ha
  subst hA
  have heqa : a₁ = a₂ := DaggerCat.ext (eq_of_heq ha)
  subst heqa
  rfl

private theorem rbDaggerCat_obj_roundtrip (D : RBDaggerCat.{v, u}) :
    (rbDaggerCatToCAlgDaggerCat ⋙ cAlgDaggerCatToRBDaggerCat).obj D = D := by
  cases D with
  | mk α =>
    exact congrArg (fun r ↦ @RBDaggerCat.of α _ r)
      (rectangularBandedOfIsCAlgebraStr_cAlgFunctorOfRectangularBanded α)

private theorem cAlgDaggerCat_obj_roundtrip (A : CAlgDaggerCat.{v, u}) :
    (cAlgDaggerCatToRBDaggerCat ⋙ rbDaggerCatToCAlgDaggerCat).obj A = A := by
  refine cAlgDaggerCat_obj_ext rfl ?_
  exact heq_of_eq (cAlgFunctorOfRectangularBanded_rectangularBandedOfIsCAlgebraStr
    (CAlgDaggerCat.isCAlgebraStr_a A))

/-- Strict isomorphism of large categories `RBDAG ≅ C-ALG` (`main.tex:784–785`). -/
def rbDaggerCatStrictIsoCAlgDaggerCat :
    StrictCatIso RBDaggerCat.{v, u} CAlgDaggerCat.{v, u} where
  hom := rbDaggerCatToCAlgDaggerCat
  inv := cAlgDaggerCatToRBDaggerCat
  hom_inv_id :=
    Functor.hext rbDaggerCat_obj_roundtrip fun X Y F ↦
      rbDaggerCat_hom_heq (rbDaggerCat_obj_roundtrip X) (rbDaggerCat_obj_roundtrip Y) _ F
        (heq_of_eq (by simp; rfl))
  inv_hom_id :=
    Functor.hext cAlgDaggerCat_obj_roundtrip fun A B F ↦
      cAlgDaggerCat_hom_heq (cAlgDaggerCat_obj_roundtrip A) (cAlgDaggerCat_obj_roundtrip B)
        _ F (heq_of_eq (by simp; rfl))

/-- Equivalence of large categories `RBDaggerCat.{v, u} ≌ CAlgDaggerCat.{v, u}`
(`main.tex:784–785`). -/
def rbDaggerCatEquivCAlgDaggerCat :
    RBDaggerCat.{v, u} ≌ CAlgDaggerCat.{v, u} :=
  rbDaggerCatStrictIsoCAlgDaggerCat.toEquivalence

/-- Equivalence of large categories `RBDaggerCat.{v, u} ≌ DaggerCat.cofreeMonad.{v, u}.Algebra`
(`main.tex:784–785`). -/
def rbDaggerCatEquivCofreeMonadAlgebra :
    RBDaggerCat.{v, u} ≌ DaggerCat.cofreeMonad.{v, u}.Algebra :=
  rbDaggerCatEquivCAlgDaggerCat.trans CAlgDaggerCat.equivAlgebra

/-! ### 8. Comparison Functor Essential Surjectivity and Non-Monadicity (`main.tex:787`) -/

private theorem preservesHomMul_inv_of_strictDaggerIso_hom
    {D₁ : Type u₁} [DaggerCategory.{v₁} D₁] [RectangularBanded D₁]
    {D₂ : Type u₂} [DaggerCategory.{v₂} D₂] [RectangularBanded D₂]
    (e : StrictDaggerIso D₁ D₂) [PreservesHomMul e.hom] :
    PreservesHomMul e.inv := by
  refine ⟨fun {X Y} p q ↦ ?_⟩
  have hhom :
      e.hom.map (e.inv.map (RectangularBanded.homMul p q)) =
        e.hom.map (RectangularBanded.homMul (e.inv.map p) (e.inv.map q)) := by
    have hp := Functor.congr_hom e.inv_hom_id p
    have hq := Functor.congr_hom e.inv_hom_id q
    have hpq := Functor.congr_hom e.inv_hom_id (RectangularBanded.homMul p q)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hp hq hpq
    rw [map_homMul_eq e.hom, hp, hq, hpq, RectangularBanded.comp_homMul]
  have h1 := Functor.congr_hom e.hom_inv_id (e.inv.map (RectangularBanded.homMul p q))
  have h2 := Functor.congr_hom e.hom_inv_id (RectangularBanded.homMul (e.inv.map p) (e.inv.map q))
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h1 h2
  have h3 := congrArg (fun k ↦ eqToHom (e.inv_hom_obj _).symm ≫ e.inv.map k ≫
    eqToHom (e.inv_hom_obj _)) hhom
  rw [h1, h2] at h3
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp] using h3

/-- The comparison functor `cofreeComparison : Cat.{v, u} ⥤ CAlgDaggerCat.{v, u}` is essentially
surjective (`main.tex:787`): every `C`-algebra `A` is isomorphic to
`cofreeComparison.obj (Cat.of (BandQuot A.A))`. -/
theorem cofreeComparison_essSurj : cofreeComparison.{v, u}.EssSurj := by
  refine ⟨fun A ↦ ?_⟩
  let r : RectangularBanded A.A :=
    rectangularBandedOfIsCAlgebraStr (CAlgDaggerCat.isCAlgebraStr_a A)
  let _ := r
  let B : Cat.{v, u} := Cat.of (BandQuot A.A)
  let e : StrictDaggerIso A.A (CofreeDagger (BandQuot A.A)) :=
    strictDaggerIsoOfIsCofreeOver (isCofreeOver_bandQuotProj A.A)
  have hhom_dag : e.hom.IsDagger := e.isDagger_hom
  have hinv_dag : e.inv.IsDagger := e.inv_isDagger
  have hhom_mul : PreservesHomMul e.hom := by
    have h := preservesHomMul_cofreeDaggerLift_of_isCofreeOver (isCofreeOver_bandQuotProj A.A)
    dsimp only at h
    rw [rectangularBandedOfIsCofreeOver_bandQuotProj A.A] at h
    rw [strictDaggerIsoOfIsCofreeOver_hom]
    exact h
  have hinv_mul : PreservesHomMul e.inv := preservesHomMul_inv_of_strictDaggerIso_hom e
  let rbIso : RBDaggerCat.of (CofreeDagger (BandQuot A.A)) ≅ RBDaggerCat.of A.A :=
    { hom := RBDaggerCat.homOfFunctor e.inv
      inv := RBDaggerCat.homOfFunctor e.hom
      hom_inv_id := RBDaggerCat.ext (by simp only [RBDaggerCat.comp_toFunctor,
        RBDaggerCat.homOfFunctor_toFunctor, RBDaggerCat.id_toFunctor]; exact e.inv_hom_id)
      inv_hom_id := RBDaggerCat.ext (by simp only [RBDaggerCat.comp_toFunctor,
        RBDaggerCat.homOfFunctor_toFunctor, RBDaggerCat.id_toFunctor]; exact e.hom_inv_id) }
  let cIso :
      rbDaggerCatToCAlgDaggerCat.obj (RBDaggerCat.of (CofreeDagger (BandQuot A.A))) ≅
        rbDaggerCatToCAlgDaggerCat.obj (RBDaggerCat.of A.A) :=
    rbDaggerCatToCAlgDaggerCat.mapIso rbIso
  have hleft :
      cofreeComparison.obj B =
        rbDaggerCatToCAlgDaggerCat.obj (RBDaggerCat.of (CofreeDagger (BandQuot A.A))) := by
    refine cAlgDaggerCat_obj_ext rfl ?_
    refine heq_of_eq ?_
    rw [cofreeComparison_obj_a_toFunctor]
    exact (cAlgFunctorOfIsCofreeOver_cofreeDaggerProj (BandQuot A.A)).symm.trans
      (cAlgFunctorOfIsCofreeOver_cofreeDaggerProj_eq_cAlgFunctorOfRectangularBanded
        (BandQuot A.A))
  have hright : rbDaggerCatToCAlgDaggerCat.obj (RBDaggerCat.of A.A) = A :=
    cAlgDaggerCat_obj_roundtrip A
  exact ⟨B, ⟨eqToIso hleft ≪≫ cIso ≪≫ eqToIso hright⟩⟩

/-- The comparison functor `cofreeComparison.{v, u} : Cat.{v, u} ⥤ CAlgDaggerCat.{v, u}` is not an
equivalence of categories (`main.tex:787`; it is neither full nor faithful by `Errata.lean`). -/
theorem not_isEquivalence_cofreeComparison : ¬ cofreeComparison.{v, u}.IsEquivalence := by
  intro heq
  exact comparison_not_faithful.{v, u} inferInstance

/-- The right adjoint `Cat.cofreeDagger.{v, u} : Cat.{v, u} ⥤ DaggerCat.{v, u}` is not monadic
(`main.tex:787`, where the closing remark writes "not comonadic" when referring to the comparison
functor `CAT → C-ALG` into monad algebras). -/
theorem not_monadicRightAdjoint_cofreeDagger :
    ¬ Nonempty (MonadicRightAdjoint Cat.cofreeDagger.{v, u}) := by
  rintro ⟨h⟩
  have hcomp_faith :
      (Monad.comparison h.adj ⋙ h.adj.toMonad.forget).Faithful :=
    Functor.Faithful.comp (Monad.comparison h.adj) h.adj.toMonad.forget
  have hcofree_faith : Cat.cofreeDagger.{v, u}.Faithful :=
    Functor.Faithful.of_iso (Monad.comparisonForget h.adj)
  exact monadComparison_not_faithful.{v, u} inferInstance

/-- `IsEmpty` formulation of `not_monadicRightAdjoint_cofreeDagger`. -/
theorem isEmpty_monadicRightAdjoint_cofreeDagger :
    IsEmpty (MonadicRightAdjoint Cat.cofreeDagger.{v, u}) :=
  not_nonempty_iff.mp not_monadicRightAdjoint_cofreeDagger.{v, u}

end Papers.arxiv_2609_14285
