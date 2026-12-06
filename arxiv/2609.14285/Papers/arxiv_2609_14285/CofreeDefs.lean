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
public import PaperLib.GroupTheory.Semigroup.ReesQuotient

import Mathlib.CategoryTheory.SingleObj

/-!
# Rectangular Banded Dagger Categories, Band Quotients, and C-Algebras

This module characterizes Green's $\mathcal{R}$-relation on rectangular bands and introduces
rectangular banded dagger categories (`RectangularBanded`, `BandQuot`, `PreservesHomMul`,
`RBDaggerCat`), Eilenberg–Moore algebras for the cofree dagger monad (`CAlgDaggerCat`,
`IsCAlgebraStr`, `IsCAlgebra`), canonical instances on `CofreeDagger`, and a concrete
non-degenerate witness over `SingleObj (Multiplicative ℤ)`, following Pacaud Lemay
(*Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`).

## Main declarations

- `Papers.arxiv_2609_14285.greenR_iff_of_isRectangularBand`: characterization of Green's
  $\mathcal{R}$-relation on rectangular bands via `a * b = b`.
- `Papers.arxiv_2609_14285.RectangularBanded`,
  `Papers.arxiv_2609_14285.RectangularBanded.op`: rectangular banded dagger category structure,
  hom-semigroup API, interchange law, and dual structure.
- `Papers.arxiv_2609_14285.BandQuot`, `Papers.arxiv_2609_14285.BandQuot.proj`: quotient base
  category by Green's $\mathcal{R}$-relation and its projection functor.
- `Papers.arxiv_2609_14285.PreservesHomMul`, `Papers.arxiv_2609_14285.RBDaggerCat`:
  rectangular banded dagger functors, the large category `RBDAG`, and forgetful functor to
  `DaggerCat`.
- `Papers.arxiv_2609_14285.CAlgDaggerCat`, `Papers.arxiv_2609_14285.IsCAlgebraStr`,
  `Papers.arxiv_2609_14285.IsCAlgebra`: Eilenberg–Moore category `C-ALG` for
  `DaggerCat.cofreeMonad` and unpacked algebra predicates.
- `Papers.arxiv_2609_14285.instRectangularBandedCofreeDagger`,
  `Papers.arxiv_2609_14285.cofreeIntRBDaggerCat`,
  `Papers.arxiv_2609_14285.cofreeInt_homMul_noncomm`: canonical rectangular band structure on
  `CofreeDagger B` and non-degenerate witness over `SingleObj (Multiplicative ℤ)`.

## Source correspondence

Formalizes the definitions and structural preliminaries of Sections 3.2 and 3.3 of Pacaud Lemay,
*Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`:
- Section 3.2 (Definition 3.10, Lemma 3.12 / Eq. (16), Lemma 3.13):
  `RectangularBanded`, `RectangularBanded.op`, `RectangularBanded.homMul_comp_homMul`, `BandQuot`,
  `BandQuot.proj`, `instRectangularBandedCofreeDagger`.
- Section 3.3 (Definition 3.24, Definitions 3.34–3.35):
  `PreservesHomMul`, `RBDaggerCat`, `CAlgDaggerCat`, `IsCAlgebraStr`, `IsCAlgebra`.
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Green's $\mathcal{R}$-Relation on Rectangular Bands -/

/-- In a rectangular band `S`, Green's $\mathcal{R}$-relation `Semigroup.GreenR a b` holds if and
only if `a * b = b`. -/
theorem greenR_iff_of_isRectangularBand {S : Type*} [Semigroup S]
    (hS : Semigroup.IsRectangularBand S) (a b : S) :
    Semigroup.GreenR a b ↔ a * b = b := by
  rw [Semigroup.greenR_iff]
  constructor
  · rintro ⟨_, hba⟩
    obtain ⟨u, hu⟩ := Semigroup.greenRLE_iff.mp hba
    refine WithOne.cases_on u ?_ ?_ hu
    · intro h1
      have hab : a = b := WithOne.coe_inj.mp ((mul_one (a : WithOne S)).symm.trans h1)
      simpa [hab] using hS.isBand b
    · intro x hx
      have hax : a * x = b := WithOne.coe_inj.mp ((WithOne.coe_mul a x).trans hx)
      calc
        a * b = a * (a * x) := by rw [hax]
        _ = (a * a) * x := (mul_assoc a a x).symm
        _ = a * x := by rw [hS.isBand a]
        _ = b := hax
  · intro hab
    refine ⟨Semigroup.greenRLE_iff.mpr ⟨a, ?_⟩, Semigroup.greenRLE_iff.mpr ⟨b, ?_⟩⟩
    · rw [← WithOne.coe_mul, ← hab]
      exact congrArg WithOne.coe ((Semigroup.isRectangularBand_iff.mp hS) a b)
    · rw [← WithOne.coe_mul, hab]

/-! ### 2. Rectangular Banded Dagger Categories, Band Quotients, and `RBDaggerCat` -/

/-- A rectangular banded dagger category `(D, †, *)` equips each hom-set `(X ⟶ Y)` with an
associative, idempotent binary operation `homMul` satisfying middle cancellation, such that
categorical composition is a band morphism and `(·†)` is a band anti-morphism. -/
class RectangularBanded (D : Type u) [DaggerCategory.{v} D] : Type (max u v) where
  /-- Rectangular-band multiplication `f * g` on parallel morphisms `X ⟶ Y`. -/
  homMul : ∀ {X Y : D}, (X ⟶ Y) → (X ⟶ Y) → (X ⟶ Y)
  /-- Associativity of `homMul` on each hom-set. -/
  homMul_assoc : ∀ {X Y : D} (f g h : X ⟶ Y),
    homMul (homMul f g) h = homMul f (homMul g h) := by cat_disch
  /-- Idempotency `f * f = f` on each hom-set. -/
  homMul_idem : ∀ {X Y : D} (f : X ⟶ Y), homMul f f = f := by cat_disch
  /-- Middle cancellation `(f * g) * h = f * h` on each hom-set. -/
  homMul_middle : ∀ {X Y : D} (f g h : X ⟶ Y), homMul (homMul f g) h = homMul f h := by cat_disch
  /-- Categorical composition distributes over `homMul` on both sides. -/
  comp_homMul : ∀ {W X Y Z : D} (f : W ⟶ X) (g h : X ⟶ Y) (k : Y ⟶ Z),
    f ≫ homMul g h ≫ k = homMul (f ≫ g ≫ k) (f ≫ h ≫ k) := by cat_disch
  /-- Dagger is an anti-homomorphism with respect to `homMul`. -/
  dagger_homMul : ∀ {X Y : D} (f g : X ⟶ Y), (homMul f g)† = homMul (g†) (f†) := by cat_disch

namespace RectangularBanded

/-- Extensionality for `RectangularBanded` structures on a dagger category `D`. -/
@[ext] theorem ext {D : Type u} [DaggerCategory.{v} D] {r₁ r₂ : RectangularBanded D}
    (h : ∀ {X Y : D} (f g : X ⟶ Y), r₁.homMul f g = r₂.homMul f g) : r₁ = r₂ := by
  cases r₁; cases r₂; congr 1; funext X Y f g; exact h f g

section AxiomsAndIdentities
variable {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]

/-- Idempotency rewrite rule `homMul f f = f`. -/
@[simp, grind =] theorem homMul_idem_eq {X Y : D} (f : X ⟶ Y) : homMul f f = f := homMul_idem f

/-- Left-nested middle cancellation `homMul (homMul f g) h = homMul f h`. -/
@[simp, grind =] theorem homMul_middle_eq {X Y : D} (f g h : X ⟶ Y) :
    homMul (homMul f g) h = homMul f h := homMul_middle f g h

/-- Right-nested middle cancellation `homMul f (homMul g h) = homMul f h`. -/
@[simp, grind =] theorem homMul_middle_right_eq {X Y : D} (f g h : X ⟶ Y) :
    homMul f (homMul g h) = homMul f h := by rw [← homMul_assoc, homMul_middle]

/-- Dagger anti-morphism rewrite rule `(homMul f g)† = homMul (g†) (f†)`. -/
@[simp, grind =] theorem dagger_homMul_eq {X Y : D} (f g : X ⟶ Y) :
    (homMul f g)† = homMul (g†) (f†) := dagger_homMul f g

/-- Non-global semigroup instance on `(X ⟶ Y)` induced by `RectangularBanded.homMul`. -/
@[instance_reducible] def homSemigroup {X Y : D} : Semigroup (X ⟶ Y) :=
  { mul := homMul, mul_assoc := homMul_assoc }

/-- Every hom-set `(X ⟶ Y)` equipped with `RectangularBanded.homSemigroup` is a rectangular
band. -/
theorem isRectangularBand_hom {X Y : D} : @Semigroup.IsRectangularBand (X ⟶ Y) homSemigroup :=
  (@Semigroup.isRectangularBand_iff (X ⟶ Y) homSemigroup).mpr fun f g ↦ by
    change homMul (homMul f g) f = f; rw [homMul_middle_eq, homMul_idem_eq]

/-- Left composition distributes over `homMul`: `f ≫ homMul g h = homMul (f ≫ g) (f ≫ h)`. -/
theorem comp_homMul_left {W X Y : D} (f : W ⟶ X) (g h : X ⟶ Y) :
    f ≫ homMul g h = homMul (f ≫ g) (f ≫ h) := by simpa using comp_homMul f g h (𝟙 Y)

/-- Right composition distributes over `homMul`: `homMul g h ≫ k = homMul (g ≫ k) (h ≫ k)`. -/
theorem homMul_comp_right {X Y Z : D} (g h : X ⟶ Y) (k : Y ⟶ Z) :
    homMul g h ≫ k = homMul (g ≫ k) (h ≫ k) := by simpa using comp_homMul (𝟙 X) g h k

/-- Interchange law `homMul f g ≫ homMul h k = homMul (f ≫ h) (g ≫ k)`. -/
theorem homMul_comp_homMul {X Y Z : D} (f g : X ⟶ Y) (h k : Y ⟶ Z) :
    homMul f g ≫ homMul h k = homMul (f ≫ h) (g ≫ k) := by
  rw [comp_homMul_left, homMul_comp_right, homMul_comp_right, ← homMul_assoc,
    homMul_middle_eq, homMul_middle_eq]

end AxiomsAndIdentities

/-- Opposite rectangular banded structure `(D, †, *^{op})` reversing `homMul` (non-global). -/
@[instance_reducible]
def op (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] : RectangularBanded D where
  homMul f g := homMul g f
  homMul_assoc f g h := (homMul_assoc h g f).symm
  homMul_idem f := homMul_idem f
  homMul_middle f g h := by rw [← homMul_assoc, homMul_middle]
  comp_homMul f g h k := comp_homMul f h g k
  dagger_homMul f g := dagger_homMul g f

/-- Evaluation of `homMul` in `RectangularBanded.op D`. -/
@[simp, grind =] theorem op_homMul {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]
    {X Y : D} (f g : X ⟶ Y) : (op D).homMul f g = homMul g f := by rfl

end RectangularBanded

/-- Object wrapper for the base category `BandQuot D`, quotienting each hom-set of a rectangular
banded dagger category `D` by Green's $\mathcal{R}$-relation (`homMul f g = g`). -/
@[ext] structure BandQuot (D : Type u) : Type u where
  /-- Wrap an object of `D` as an object of `BandQuot D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace BandQuot

/-- `BandQuot D` inherits `Inhabited` from `D`. -/
instance instInhabited {D : Type u} [Inhabited D] : Inhabited (BandQuot D) := ⟨⟨default⟩⟩

/-- `BandQuot D` inherits `Nonempty` from `D`. -/
instance instNonempty {D : Type u} [Nonempty D] : Nonempty (BandQuot D) :=
  Nonempty.map mk inferInstance

/-- Canonical object bijection `BandQuot D ≃ D`. -/
def equiv (D : Type u) : BandQuot D ≃ D := ⟨as, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `BandQuot.equiv`. -/
@[simp, grind =] theorem equiv_apply {D : Type u} (X : BandQuot D) : equiv D X = X.as := by rfl

/-- Inverse evaluation of `BandQuot.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply {D : Type u} (X : D) : (equiv D).symm X = ⟨X⟩ := by rfl

section Rel
variable {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]

/-- Green's $\mathcal{R}$-relation on `(X ⟶ Y)` under `RectangularBanded.homSemigroup`. -/
def rel {X Y : D} (f g : X ⟶ Y) : Prop :=
  @Semigroup.GreenR (X ⟶ Y) RectangularBanded.homSemigroup f g

/-- Definitional formula for `BandQuot.rel`. -/
theorem rel_def {X Y : D} (f g : X ⟶ Y) :
    rel f g = @Semigroup.GreenR (X ⟶ Y) RectangularBanded.homSemigroup f g := by rfl

/-- Characterization of `BandQuot.rel` via `homMul f g = g`. -/
@[simp, grind =] theorem rel_iff {X Y : D} {f g : X ⟶ Y} :
    rel f g ↔ RectangularBanded.homMul f g = g :=
  @greenR_iff_of_isRectangularBand (X ⟶ Y) RectangularBanded.homSemigroup
    RectangularBanded.isRectangularBand_hom f g

/-- `BandQuot.rel` is a congruence with respect to categorical composition. -/
theorem rel_comp {X Y Z : D} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z}
    (hf : rel f₁ f₂) (hg : rel g₁ g₂) : rel (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  rw [rel_iff] at hf hg ⊢; rw [← RectangularBanded.homMul_comp_homMul, hf, hg]

/-- `BandQuot.rel` is an equivalence relation on `(X ⟶ Y)`. -/
theorem rel_equivalence {X Y : D} : Equivalence (rel (D := D) (X := X) (Y := Y)) := by
  exact @Semigroup.greenR_equivalence (X ⟶ Y) RectangularBanded.homSemigroup

end Rel

/-- Equivalence setoid on `(X ⟶ Y)` generated by `BandQuot.rel`. -/
@[expose]
def setoid (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D]
    (X Y : D) : Setoid (X ⟶ Y) :=
  ⟨rel, rel_equivalence⟩

/-- Quotient category structure on `BandQuot D` with morphisms `(X.as ⟶ Y.as) / BandQuot.rel`. -/
instance instCategory (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] :
    Category.{v} (BandQuot D) where
  Hom X Y := _root_.Quotient (setoid D X.as Y.as)
  id X := _root_.Quotient.mk (setoid D X.as X.as) (𝟙 X.as)
  comp {X Y Z} φ ψ :=
    _root_.Quotient.lift₂
      (fun f g ↦ _root_.Quotient.mk (setoid D X.as Z.as) (f ≫ g))
      (fun _ _ _ _ hf hg ↦ _root_.Quotient.sound (rel_comp hf hg)) φ ψ
  id_comp {X Y} φ := by
    rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
    exact _root_.Quotient.inductionOn φ fun f ↦
      congrArg (_root_.Quotient.mk (setoid D X Y)) (Category.id_comp f)
  comp_id {X Y} φ := by
    rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
    exact _root_.Quotient.inductionOn φ fun f ↦
      congrArg (_root_.Quotient.mk (setoid D X Y)) (Category.comp_id f)
  assoc {W X Y Z} φ ψ χ := by
    rcases W with ⟨W⟩; rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; rcases Z with ⟨Z⟩
    exact _root_.Quotient.inductionOn₃ φ ψ χ fun f g h ↦
      congrArg (_root_.Quotient.mk (setoid D W Z)) (Category.assoc f g h)

section HomMk
variable {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]

/-- Quotient map sending `f : X ⟶ Y` in `D` to `[f] : mk X ⟶ mk Y` in `BandQuot D`. -/
def homMk {X Y : D} (f : X ⟶ Y) : mk X ⟶ mk Y := _root_.Quotient.mk (setoid D X Y) f

/-- Definitional formula for `BandQuot.homMk`. -/
theorem homMk_def {X Y : D} (f : X ⟶ Y) : homMk f = _root_.Quotient.mk (setoid D X Y) f := by rfl

/-- Composition of equivalence classes in `BandQuot D`. -/
@[simp, grind =] theorem homMk_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homMk f ≫ homMk g = homMk (f ≫ g) := by rfl

/-- Identity morphism in `BandQuot D` as the equivalence class of `𝟙 X`. -/
@[simp, grind =] theorem homMk_id (X : D) : homMk (𝟙 X : X ⟶ X) = 𝟙 (mk X) := by rfl

/-- Equality of equivalence classes in `BandQuot D` holds iff `homMul f g = g`. -/
theorem homMk_eq_iff {X Y : D} {f g : X ⟶ Y} :
    homMk f = homMk g ↔ RectangularBanded.homMul f g = g :=
  (_root_.Quotient.eq (r := setoid D X Y)).trans rel_iff

/-- Quotient induction principle for morphisms in `BandQuot D`. -/
@[elab_as_elim, induction_eliminator]
theorem hom_induction {motive : ∀ {X Y : BandQuot D}, (X ⟶ Y) → Prop}
    (homMk : ∀ {X Y : D} (f : X ⟶ Y), motive (BandQuot.homMk f))
    {X Y : BandQuot D} (φ : X ⟶ Y) : motive φ := by
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; exact _root_.Quotient.inductionOn φ fun f ↦ homMk f

end HomMk

/-- Canonical quotient functor `BandQuot.proj D : D ⥤ BandQuot D`. -/
@[expose]
def proj (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] : D ⥤ BandQuot D :=
  { obj := mk, map := homMk }

/-- Definitional formula for `BandQuot.proj`. -/
theorem proj_def (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] :
    proj D = { obj := mk, map := homMk } := by rfl

/-- Object action of `BandQuot.proj`. -/
@[simp, grind =] theorem proj_obj {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]
    (X : D) : (proj D).obj X = mk X := by rfl

/-- Morphism action of `BandQuot.proj`. -/
@[simp, grind =] theorem proj_map {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]
    {X Y : D} (f : X ⟶ Y) : (proj D).map f = homMk f := by rfl

end BandQuot

/-- Predicate class asserting that `F : C ⥤ D` preserves `RectangularBanded.homMul`. -/
class PreservesHomMul {C : Type u₁} [DaggerCategory.{v₁} C] [RectangularBanded C]
    {D : Type u₂} [DaggerCategory.{v₂} D] [RectangularBanded D] (F : C ⥤ D) : Prop where
  /-- Preservation of `homMul` on parallel morphisms. -/
  map_homMul : ∀ {X Y : C} (f g : X ⟶ Y),
    F.map (RectangularBanded.homMul f g) = RectangularBanded.homMul (F.map f) (F.map g) := by
    cat_disch

/-- Characterization of `PreservesHomMul`. -/
theorem preservesHomMul_iff {C : Type u₁} [DaggerCategory.{v₁} C] [RectangularBanded C]
    {D : Type u₂} [DaggerCategory.{v₂} D] [RectangularBanded D] (F : C ⥤ D) :
    PreservesHomMul F ↔ ∀ {X Y : C} (f g : X ⟶ Y),
      F.map (RectangularBanded.homMul f g) = RectangularBanded.homMul (F.map f) (F.map g) :=
  ⟨fun h ↦ h.map_homMul, fun h ↦ ⟨h⟩⟩

/-- Rewrite rule for functors preserving `RectangularBanded.homMul`. -/
@[simp, grind =] theorem map_homMul_eq {C : Type u₁} [DaggerCategory.{v₁} C]
    [RectangularBanded C] {D : Type u₂} [DaggerCategory.{v₂} D] [RectangularBanded D]
    (F : C ⥤ D) [PreservesHomMul F] {X Y : C} (f g : X ⟶ Y) :
    F.map (RectangularBanded.homMul f g) = RectangularBanded.homMul (F.map f) (F.map g) :=
  PreservesHomMul.map_homMul f g

/-- Identity functors preserve `RectangularBanded.homMul`. -/
instance instPreservesHomMulId (C : Type u) [DaggerCategory.{v} C] [RectangularBanded C] :
    PreservesHomMul (𝟭 C) where map_homMul _ _ := rfl

/-- Composites of `homMul`-preserving functors preserve `homMul`. -/
instance instPreservesHomMulComp
    {C : Type u₁} [DaggerCategory.{v₁} C] [RectangularBanded C]
    {D : Type u₂} [DaggerCategory.{v₂} D] [RectangularBanded D]
    {E : Type u₃} [DaggerCategory.{v₃} E] [RectangularBanded E]
    (F : C ⥤ D) (G : D ⥤ E) [PreservesHomMul F] [PreservesHomMul G] :
    PreservesHomMul (F ⋙ G) where map_homMul _ _ := by simp

/-- Bundled large category `RBDAG` of rectangular banded dagger categories and functors. -/
structure RBDaggerCat : Type (max (u + 1) (v + 1)) where
  /-- Underlying type of objects. -/
  α : Type u
  /-- Underlying dagger category structure. -/
  [str : DaggerCategory.{v} α]
  /-- Underlying rectangular banded structure. -/
  [rbStr : RectangularBanded α]

namespace RBDaggerCat

instance : CoeSort RBDaggerCat.{v, u} (Type u) := ⟨RBDaggerCat.α⟩

/-- Dagger category instance on a bundled `RBDaggerCat`. -/
instance strInst (D : RBDaggerCat.{v, u}) : DaggerCategory.{v} D := D.str

/-- RectangularBanded instance on a bundled `RBDaggerCat`. -/
instance rbInst (D : RBDaggerCat.{v, u}) : RectangularBanded D := D.rbStr

/-- Bundle a type equipped with `DaggerCategory` and `RectangularBanded` into `RBDaggerCat`. -/
@[expose, implicit_reducible]
def of (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] : RBDaggerCat.{v, u} := ⟨D⟩

/-- Coercion of `RBDaggerCat.of D` to `Type u` recovers `D`. -/
theorem coe_of (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] :
    (of D : Type u) = D := by rfl

/-- Carrier field of `RBDaggerCat.of D`. -/
@[simp, grind =] theorem alpha_of (D : Type u) [DaggerCategory.{v} D] [RectangularBanded D] :
    (of D).α = D := by rfl

/-- Morphisms in `RBDaggerCat`: dagger functors preserving `RectangularBanded.homMul`. -/
@[ext] structure Hom (C D : RBDaggerCat.{v, u}) where
  /-- Construct a morphism in `RBDaggerCat` from a dagger functor preserving `homMul`. -/
  ofFunctor ::
  /-- Underlying functor. -/
  toFunctor : C ⥤ D
  /-- Witness that `toFunctor` is a dagger functor. -/
  isDagger : toFunctor.IsDagger
  /-- Witness that `toFunctor` preserves `RectangularBanded.homMul`. -/
  preservesHomMul : PreservesHomMul toFunctor

instance : Quiver RBDaggerCat.{v, u} where Hom C D := Hom C D

/-- Promote a rectangular banded dagger functor `F : C ⥤ D` to `of C ⟶ of D` in `RBDaggerCat`. -/
def homOfFunctor {C D : Type u} [DaggerCategory.{v} C] [RectangularBanded C]
    [DaggerCategory.{v} D] [RectangularBanded D]
    (F : C ⥤ D) [hDag : F.IsDagger] [hMul : PreservesHomMul F] : of C ⟶ of D := ⟨F, hDag, hMul⟩

/-- Extensionality for morphisms in `RBDaggerCat`. -/
@[ext] theorem ext {C D : RBDaggerCat.{v, u}} {F G : C ⟶ D} (h : F.toFunctor = G.toFunctor) :
    F = G := by cases F; cases G; congr 1

/-- The underlying functor of a morphism in `RBDaggerCat` is a dagger functor. -/
instance instIsDaggerToFunctor {C D : RBDaggerCat.{v, u}} (F : C ⟶ D) : F.toFunctor.IsDagger :=
  F.isDagger

/-- The underlying functor of a morphism in `RBDaggerCat` preserves `homMul`. -/
instance instPreservesHomMulToFunctor {C D : RBDaggerCat.{v, u}} (F : C ⟶ D) :
    PreservesHomMul F.toFunctor := F.preservesHomMul

/-- Large category structure on `RBDaggerCat.{v, u}`. -/
instance category : LargeCategory.{max v u} RBDaggerCat.{v, u} where
  id C := ⟨𝟭 C, inferInstance, inferInstance⟩
  comp F G := ⟨F.toFunctor ⋙ G.toFunctor, inferInstance, inferInstance⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Underlying functor of the identity morphism in `RBDaggerCat`. -/
@[simp] theorem id_toFunctor {C : RBDaggerCat.{v, u}} : (𝟙 C : C ⟶ C).toFunctor = 𝟭 C := by rfl

/-- Underlying functor of a composite morphism in `RBDaggerCat`. -/
@[simp] theorem comp_toFunctor {C D E : RBDaggerCat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor := by rfl

/-- Underlying functor of `RBDaggerCat.homOfFunctor F`. -/
@[simp] theorem homOfFunctor_toFunctor {C D : Type u}
    [DaggerCategory.{v} C] [RectangularBanded C]
    [DaggerCategory.{v} D] [RectangularBanded D]
    (F : C ⥤ D) [F.IsDagger] [PreservesHomMul F] : (homOfFunctor F).toFunctor = F := by rfl

/-- Identity functor promotes to identity morphism in `RBDaggerCat`. -/
@[simp] theorem homOfFunctor_id (C : Type u) [DaggerCategory.{v} C] [RectangularBanded C] :
    homOfFunctor (𝟭 C) = 𝟙 (of C) := by rfl

/-- Promotion to `RBDaggerCat` commutes with functor composition. -/
@[simp] theorem homOfFunctor_comp {C D E : Type u}
    [DaggerCategory.{v} C] [RectangularBanded C]
    [DaggerCategory.{v} D] [RectangularBanded D]
    [DaggerCategory.{v} E] [RectangularBanded E]
    (F : C ⥤ D) (G : D ⥤ E) [F.IsDagger] [PreservesHomMul F] [G.IsDagger] [PreservesHomMul G] :
    homOfFunctor (F ⋙ G) = homOfFunctor F ≫ homOfFunctor G := by rfl

/-- Equivalence between rectangular banded dagger functors `C ⥤ D` and `of C ⟶ of D`. -/
def equivRBDaggerCatHom (C D : Type u) [DaggerCategory.{v} C] [RectangularBanded C]
    [DaggerCategory.{v} D] [RectangularBanded D] :
    { F : C ⥤ D // F.IsDagger ∧ PreservesHomMul F } ≃ (of C ⟶ of D) :=
  ⟨fun F ↦ @homOfFunctor C D _ _ _ _ F.1 F.2.1 F.2.2,
    fun G ↦ ⟨G.toFunctor, G.isDagger, G.preservesHomMul⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `RBDaggerCat.equivRBDaggerCatHom`. -/
@[simp] theorem equivRBDaggerCatHom_apply {C D : Type u}
    [DaggerCategory.{v} C] [RectangularBanded C]
    [DaggerCategory.{v} D] [RectangularBanded D]
    (F : { F : C ⥤ D // F.IsDagger ∧ PreservesHomMul F }) :
    (equivRBDaggerCatHom C D F).toFunctor = F.1 := by rfl

/-- Inverse evaluation of `RBDaggerCat.equivRBDaggerCatHom`. -/
@[simp] theorem equivRBDaggerCatHom_symm_apply {C D : Type u}
    [DaggerCategory.{v} C] [RectangularBanded C]
    [DaggerCategory.{v} D] [RectangularBanded D] (G : of C ⟶ of D) :
    ((equivRBDaggerCatHom C D).symm G).1 = G.toFunctor := by rfl

/-- Forgetful functor `RBDAG ⥤ DAG` forgetting the rectangular banded structure. -/
@[expose]
def forgetToDaggerCat : RBDaggerCat.{v, u} ⥤ DaggerCat.{v, u} :=
  { obj := fun D ↦ DaggerCat.of D, map := fun F ↦ ⟨F.toFunctor, F.isDagger⟩ }

/-- Object action of `RBDaggerCat.forgetToDaggerCat`. -/
@[simp] theorem forgetToDaggerCat_obj (D : RBDaggerCat.{v, u}) :
    forgetToDaggerCat.obj D = DaggerCat.of D := by rfl

/-- Morphism action of `RBDaggerCat.forgetToDaggerCat`. -/
@[simp] theorem forgetToDaggerCat_map {C D : RBDaggerCat.{v, u}} (F : C ⟶ D) :
    (forgetToDaggerCat.map F).toFunctor = F.toFunctor := by rfl

/-- `RBDaggerCat.forgetToDaggerCat` is faithful. -/
instance forgetToDaggerCat_faithful : forgetToDaggerCat.{v, u}.Faithful where
  map_injective h := ext (congrArg DaggerCat.Hom.toFunctor h)

end RBDaggerCat

/-- Canonical rectangular banded structure on `CofreeDagger B` given by `(f₁, f₂) * (g₁, g₂) =
(f₁, g₂)`. -/
instance instRectangularBandedCofreeDagger (B : Type u) [Category.{v} B] :
    RectangularBanded (CofreeDagger B) where
  homMul := CofreeDagger.homMul
  homMul_assoc _ _ _ := by ext <;> rfl
  homMul_idem _ := by ext <;> rfl
  homMul_middle _ _ _ := by ext <;> rfl
  comp_homMul _ _ _ _ := by ext <;> rfl
  dagger_homMul := CofreeDagger.dagger_homMul

/-- `RectangularBanded.homMul` on `CofreeDagger B` agrees with `CofreeDagger.homMul`. -/
@[simp, grind =] theorem cofreeDagger_rectangularBanded_homMul_eq {B : Type u} [Category.{v} B]
    {X Y : CofreeDagger B} (f g : X ⟶ Y) :
    RectangularBanded.homMul f g = CofreeDagger.homMul f g := by rfl

/-- `CofreeDagger.map F` preserves `RectangularBanded.homMul` for any functor `F : B₁ ⥤ B₂`. -/
instance instPreservesHomMulCofreeDaggerMap {B₁ : Type u₁} [Category.{v₁} B₁]
    {B₂ : Type u₂} [Category.{v₂} B₂] (F : B₁ ⥤ B₂) :
    PreservesHomMul (CofreeDagger.map F) where
  map_homMul _ _ := by ext <;> rfl

/-! ### 3. Algebras for the Cofree Dagger Monad (`CAlgDaggerCat`) -/

/-- Eilenberg-Moore category `C-ALG` of algebras for `DaggerCat.cofreeMonad` on
`DaggerCat.{v, u}`. -/
@[ext]
structure CAlgDaggerCat : Type (max (u + 1) (v + 1)) extends DaggerCat.cofreeMonad.{v, u}.Algebra

/-- Predicate stating that `str : CofreeDagger D ⥤ D` equips `(D, †)` with a
`DaggerCat.cofreeMonad`-algebra structure: `str` is a dagger functor satisfying the unit law
`CofreeDagger.lift (𝟭 D) ⋙ str = 𝟭 D` and the associativity law
`CofreeDagger.map (CofreeDagger.proj D) ⋙ str = CofreeDagger.map str ⋙ str`. -/
def IsCAlgebraStr {D : Type u} [DaggerCategory.{v} D] (str : CofreeDagger D ⥤ D) : Prop :=
  str.IsDagger ∧ CofreeDagger.lift (𝟭 D) ⋙ str = 𝟭 D ∧
    CofreeDagger.map (CofreeDagger.proj D) ⋙ str = CofreeDagger.map str ⋙ str

/-- Definitional formula for `IsCAlgebraStr`. -/
theorem isCAlgebraStr_def {D : Type u} [DaggerCategory.{v} D] (str : CofreeDagger D ⥤ D) :
    IsCAlgebraStr str = (str.IsDagger ∧ CofreeDagger.lift (𝟭 D) ⋙ str = 𝟭 D ∧
      CofreeDagger.map (CofreeDagger.proj D) ⋙ str = CofreeDagger.map str ⋙ str) := by rfl

/-- Characterization of `IsCAlgebraStr`. -/
theorem isCAlgebraStr_iff {D : Type u} [DaggerCategory.{v} D] {str : CofreeDagger D ⥤ D} :
    IsCAlgebraStr str ↔ str.IsDagger ∧ CofreeDagger.lift (𝟭 D) ⋙ str = 𝟭 D ∧
      CofreeDagger.map (CofreeDagger.proj D) ⋙ str = CofreeDagger.map str ⋙ str := by
  exact Iff.rfl

/-- A dagger category `(D, †)` admits a `C`-algebra structure if there exists a functor
`str : CofreeDagger D ⥤ D` satisfying `IsCAlgebraStr str`. -/
def IsCAlgebra (D : Type u) [DaggerCategory.{v} D] : Prop :=
  ∃ str : CofreeDagger D ⥤ D, IsCAlgebraStr str

/-- Definitional formula for `IsCAlgebra`. -/
theorem isCAlgebra_def (D : Type u) [DaggerCategory.{v} D] :
    IsCAlgebra D = ∃ str : CofreeDagger D ⥤ D, IsCAlgebraStr str := by rfl

/-- Characterization of `IsCAlgebra`. -/
theorem isCAlgebra_iff {D : Type u} [DaggerCategory.{v} D] :
    IsCAlgebra D ↔ ∃ str : CofreeDagger D ⥤ D, IsCAlgebraStr str := by exact Iff.rfl

namespace CAlgDaggerCat

/-- Large Eilenberg-Moore category structure on `CAlgDaggerCat.{v, u}`. -/
instance category : LargeCategory.{max v u} CAlgDaggerCat.{v, u} where
  Hom X Y := X.toAlgebra ⟶ Y.toAlgebra
  id X := 𝟙 X.toAlgebra
  comp f g := f ≫ g

/-- Extensionality for morphisms in `CAlgDaggerCat.{v, u}`. -/
@[ext] theorem hom_ext {X Y : CAlgDaggerCat.{v, u}} {f g : X ⟶ Y} (h : f.f = g.f) : f = g :=
  Monad.Algebra.Hom.ext h

/-- Underlying `DaggerCat` morphism of the identity in `CAlgDaggerCat`. -/
@[simp] theorem id_f (X : CAlgDaggerCat.{v, u}) : (𝟙 X : X ⟶ X).f = 𝟙 X.A := by rfl

/-- Underlying `DaggerCat` morphism of a composite in `CAlgDaggerCat`. -/
@[simp] theorem comp_f {X Y Z : CAlgDaggerCat.{v, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).f = f.f ≫ g.f := by rfl

/-- Forgetful functor `CAlgDaggerCat.{v, u} ⥤ DaggerCat.{v, u}`. -/
@[expose]
def forgetToDaggerCat : CAlgDaggerCat.{v, u} ⥤ DaggerCat.{v, u} :=
  { obj := fun X ↦ X.A, map := fun f ↦ f.f }

/-- Object action of `CAlgDaggerCat.forgetToDaggerCat`. -/
@[simp] theorem forgetToDaggerCat_obj (X : CAlgDaggerCat.{v, u}) :
    forgetToDaggerCat.obj X = X.A := by rfl

/-- Morphism action of `CAlgDaggerCat.forgetToDaggerCat`. -/
@[simp] theorem forgetToDaggerCat_map {X Y : CAlgDaggerCat.{v, u}} (f : X ⟶ Y) :
    forgetToDaggerCat.map f = f.f := by rfl

/-- `CAlgDaggerCat.forgetToDaggerCat` is faithful. -/
instance forgetToDaggerCat_faithful : forgetToDaggerCat.{v, u}.Faithful where
  map_injective h := hom_ext h

/-- Canonical categorical equivalence `CAlgDaggerCat.{v, u} ≌ DaggerCat.cofreeMonad.Algebra`. -/
def equivAlgebra : CAlgDaggerCat.{v, u} ≌ DaggerCat.cofreeMonad.{v, u}.Algebra where
  functor := { obj := toAlgebra, map := fun f ↦ f }
  inverse := { obj := fun A ↦ ⟨A⟩, map := fun f ↦ f }
  unitIso := NatIso.ofComponents fun _ ↦ Iso.refl _
  counitIso := NatIso.ofComponents fun _ ↦ Iso.refl _

/-- Forward object action of `CAlgDaggerCat.equivAlgebra`. -/
@[simp] theorem equivAlgebra_functor_obj (X : CAlgDaggerCat.{v, u}) :
    equivAlgebra.functor.obj X = X.toAlgebra := by rfl

/-- Construct a `CAlgDaggerCat` object over `DaggerCat.of D` from `IsCAlgebraStr str`. -/
@[expose]
def mkOfIsCAlgebraStr {D : Type u} [DaggerCategory.{v} D]
    (str : CofreeDagger D ⥤ D) (hstr : IsCAlgebraStr str) : CAlgDaggerCat.{v, u} :=
  let h := isCAlgebraStr_iff.mp hstr
  ⟨⟨DaggerCat.of D, ⟨str, h.1⟩, DaggerCat.ext h.2.1, DaggerCat.ext h.2.2⟩⟩

/-- Underlying `DaggerCat` object of `CAlgDaggerCat.mkOfIsCAlgebraStr`. -/
@[simp] theorem mkOfIsCAlgebraStr_A {D : Type u} [DaggerCategory.{v} D]
    (str : CofreeDagger D ⥤ D) (hstr : IsCAlgebraStr str) :
    (mkOfIsCAlgebraStr str hstr).A = DaggerCat.of D := by rfl

/-- Underlying structure functor of `CAlgDaggerCat.mkOfIsCAlgebraStr`. -/
@[simp] theorem mkOfIsCAlgebraStr_a_toFunctor {D : Type u} [DaggerCategory.{v} D]
    (str : CofreeDagger D ⥤ D) (hstr : IsCAlgebraStr str) :
    (mkOfIsCAlgebraStr str hstr).a.toFunctor = str := by rfl

/-- The structure functor of any `A : CAlgDaggerCat` satisfies `IsCAlgebraStr`. -/
theorem isCAlgebraStr_a (A : CAlgDaggerCat.{v, u}) : IsCAlgebraStr (D := A.A) A.a.toFunctor :=
  ⟨A.a.isDagger, congrArg DaggerCat.Hom.toFunctor A.unit,
    congrArg DaggerCat.Hom.toFunctor A.assoc⟩

/-- The unit law of a `C`-algebra `A` forces `A.a.toFunctor.obj X = X.as`. -/
@[simp] theorem unit_obj_eq (A : CAlgDaggerCat.{v, u}) (X : CofreeDagger A.A) :
    A.a.toFunctor.obj X = X.as :=
  Functor.congr_obj (congrArg DaggerCat.Hom.toFunctor A.unit) X.as

end CAlgDaggerCat

/-! ### 4. Concrete Non-Degenerate Witness -/

/-- Concrete bundled `RBDaggerCat` witness over `SingleObj (Multiplicative ℤ)`. -/
def cofreeIntRBDaggerCat : RBDaggerCat.{0, 0} :=
  RBDaggerCat.of (CofreeDagger (SingleObj (Multiplicative ℤ)))

/-- Definitional formula for `cofreeIntRBDaggerCat`. -/
theorem cofreeIntRBDaggerCat_def :
    cofreeIntRBDaggerCat = RBDaggerCat.of (CofreeDagger (SingleObj (Multiplicative ℤ))) := by rfl

/-- Non-degeneracy witness for `cofreeIntRBDaggerCat`: `homMul` is neither left-zero nor right-zero
nor commutative on `CofreeDagger (SingleObj (Multiplicative ℤ))`. -/
theorem cofreeInt_homMul_noncomm :
    ∃ (X : cofreeIntRBDaggerCat) (f g : X ⟶ X),
      RectangularBanded.homMul f g ≠ f ∧ RectangularBanded.homMul f g ≠ g ∧
        RectangularBanded.homMul f g ≠ RectangularBanded.homMul g f := by
  let X : CofreeDagger (SingleObj (Multiplicative ℤ)) := ⟨SingleObj.star (Multiplicative ℤ)⟩
  let f : X ⟶ X := ⟨Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (2 : ℤ)⟩
  let g : X ⟶ X := ⟨Multiplicative.ofAdd (3 : ℤ), Multiplicative.ofAdd (4 : ℤ)⟩
  refine ⟨X, f, g, ?_, ?_, ?_⟩
  · intro h
    have hs : Multiplicative.toAdd (CofreeDagger.homMul f g).snd = Multiplicative.toAdd f.snd :=
      congrArg (fun k ↦ Multiplicative.toAdd k.snd) h
    simp [f, g] at hs
  · intro h
    have hf : Multiplicative.toAdd (CofreeDagger.homMul f g).fst = Multiplicative.toAdd g.fst :=
      congrArg (fun k ↦ Multiplicative.toAdd k.fst) h
    simp [f, g] at hf
  · intro h
    have hc : Multiplicative.toAdd (CofreeDagger.homMul f g).fst =
        Multiplicative.toAdd (CofreeDagger.homMul g f).fst :=
      congrArg (fun k ↦ Multiplicative.toAdd k.fst) h
    simp [f, g] at hc

end Papers.arxiv_2609_14285
