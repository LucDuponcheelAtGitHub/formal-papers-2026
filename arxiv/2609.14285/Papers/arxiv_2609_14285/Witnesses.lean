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
public import Papers.arxiv_2609_14285.Section4ZigzagDecomp
public import Papers.arxiv_2609_14285.Errata

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Clifford Band Decomposition, Adjoint Zigzag Reversal, and Separation Witnesses

This module formalizes three complementary parts of Pacaud Lemay (*Characterizing (Co)Free Dagger
Categories*, `arXiv:2609.14285`), all proved under standard Lean axioms:

1. **Clifford rectangular-band decomposition (`main.tex:351–352`)**: every nonempty hom-set
   `(X ⟶ Y)` in a rectangular banded dagger category decomposes multiplicatively as
   `(X ⟶ Y) ≃* (S * e) × (e * S)` into a left-zero subsemigroup and a right-zero subsemigroup via
   `Semigroup.IsRectangularBand.mulEquivProd`.
2. **Dagger of zigzag decomposition (`main.tex:1017–1018`)**: `AltZigzag.revDag` reverses an
   alternating zigzag list and applies `(·†)` to every entry, preserving `compVal` (up to `(·†)`)
   and `IsZigzagDecomp`, and yielding `decomp (f†) = (decomp f).revDag`.
3. **Concrete non-vacuity and separation witnesses (`main.tex:269–272`)**:
   - Properness of the image subcategory and band quotient on `Fin 2`:
     `Functor.ImageCategory (CofreeDagger.proj (Fin 2))` and `BandQuot (CofreeDagger (Fin 2))`
     are neither equivalent nor strictly isomorphic to `Fin 2` (and are strictly isomorphic to
     `Discrete (Fin 2)`), and `CofreeDagger.proj (SingleObj (Multiplicative ℤ))` is not faithful.
   - Joint `IsCofree` / `RectangularBanded` / `IsCAlgebra` witness on
     `CofreeDagger (SingleObj (Multiplicative ℤ))`, together with two distinct `IsCAlgebraStr`
     structures (`sharpCofreeDBFunctor` vs `cAlgStrOpInt`) and distinct bundled `CAlgDaggerCat`
     algebras.
   - Joint `IsFree` / `ZigzagStructure` / `IsZCoalg` witnesses on
     `ZigzagDagger (SingleObj (Multiplicative ℤ))` and `ZigzagDagger (Fin 2)`.
   - A nontrivial dagger category (`SingleObj (Multiplicative ℤ)` with `f† = f`) that is neither
     cofree nor free (`¬ IsCofree` and `¬ IsFree`).

## Main declarations

- `Papers.arxiv_2609_14285.homMul_leftMulSubsemigroup`,
  `Papers.arxiv_2609_14285.homMul_rightMulSubsemigroup`,
  `Papers.arxiv_2609_14285.homBandDecomp`: Clifford rectangular-band decomposition of hom-sets.
- `Papers.arxiv_2609_14285.AltZigzag.append`, `Papers.arxiv_2609_14285.AltZigzag.revDag`,
  `Papers.arxiv_2609_14285.AltZigzag.revDag_compVal`,
  `Papers.arxiv_2609_14285.AltZigzag.isZigzagDecomp_revDag`,
  `Papers.arxiv_2609_14285.decomp_dagger_eq`: adjoint reversal of zigzag decompositions.
- `Papers.arxiv_2609_14285.not_nonempty_equiv_imageCategory_cofreeDaggerProj_finTwo`,
  `Papers.arxiv_2609_14285.not_nonempty_equiv_bandQuot_cofreeDagger_finTwo`,
  `Papers.arxiv_2609_14285.opCofreeDBFunctor`, `Papers.arxiv_2609_14285.cAlgStrOpInt`,
  `Papers.arxiv_2609_14285.cofreeInt_joint_witness`,
  `Papers.arxiv_2609_14285.isZCoalgStr_zigzagDagger_map_incl`,
  `Papers.arxiv_2609_14285.zigzagInt_joint_witness`,
  `Papers.arxiv_2609_14285.zigzagFinTwo_joint_witness`,
  `Papers.arxiv_2609_14285.idDaggerSingleObjInt_witness`: concrete non-vacuity and separation
  witnesses.

## Source correspondence

Formalizes remarks and structural characterizations of Pacaud Lemay, *Characterizing (Co)Free
Dagger Categories*, `arXiv:2609.14285`:
- Image subcategory non-equivalence (`main.tex:269–272`):
  `isEmpty_imageCategory_cofreeDaggerProj_finTwo_hom_zero_one`,
  `isEmpty_bandQuot_cofreeDagger_finTwo_hom_zero_one`,
  `not_nonempty_equiv_imageCategory_cofreeDaggerProj_finTwo`,
  `not_nonempty_strictCatIso_imageCategory_cofreeDaggerProj_finTwo`,
  `not_nonempty_equiv_bandQuot_cofreeDagger_finTwo`,
  `not_nonempty_strictCatIso_bandQuot_cofreeDagger_finTwo`,
  `imageCategoryCofreeDaggerFinTwoStrictCatIsoDiscrete`, `not_faithful_cofreeDaggerProj_int`.
- Clifford rectangular-band decomposition (`main.tex:351–352`): `homMul_leftMulSubsemigroup`,
  `homMul_rightMulSubsemigroup`, `isLeftZeroSemigroup_homMul_leftMulSubsemigroup`,
  `isRightZeroSemigroup_homMul_rightMulSubsemigroup`, `isRectangularBand_homMul_prod`,
  `homBandDecomp`.
- Adjoint zigzag decomposition (`main.tex:1017–1018`): `AltZigzag.append`, `AltZigzag.TailTrueZag`,
  `AltZigzag.revDag`, `AltZigzag.revDag_compVal`, `AltZigzag.isZigzagDecomp_revDag`,
  `decomp_dagger_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Clifford Rectangular-Band Decomposition of Hom-Sets (`main.tex:351–352`) -/

section CliffordBandDecomp

variable {D : Type u} [DaggerCategory.{v} D] [RectangularBanded D]

/-- Non-global semigroup instance on `(X ⟶ Y)` given by `RectangularBanded.homMul`. -/
@[instance_reducible]
local instance instSemigroupWitnessHomMul {X Y : D} : Semigroup (X ⟶ Y) :=
  { mul := RectangularBanded.homMul, mul_assoc := RectangularBanded.homMul_assoc }

private theorem isRectangularBand_witnessHomMul {X Y : D} :
    Semigroup.IsRectangularBand (X ⟶ Y) :=
  Semigroup.isRectangularBand_iff.mpr fun f g ↦ by
    change RectangularBanded.homMul (RectangularBanded.homMul f g) f = f
    rw [RectangularBanded.homMul_middle_eq, RectangularBanded.homMul_idem_eq]

/-- Left-multiple subsemigroup `{f * e | f : X ⟶ Y}` of `(X ⟶ Y)` at `e : X ⟶ Y`. -/
@[expose]
def homMul_leftMulSubsemigroup {X Y : D} (e : X ⟶ Y) : Subsemigroup (X ⟶ Y) :=
  Semigroup.leftMulSubsemigroup e

/-- Right-multiple subsemigroup `{e * f | f : X ⟶ Y}` of `(X ⟶ Y)` at `e : X ⟶ Y`. -/
@[expose]
def homMul_rightMulSubsemigroup {X Y : D} (e : X ⟶ Y) : Subsemigroup (X ⟶ Y) :=
  Semigroup.rightMulSubsemigroup e

/-- Membership in `homMul_leftMulSubsemigroup e`. -/
@[simp, grind =]
theorem mem_homMul_leftMulSubsemigroup_iff {X Y : D} {e f : X ⟶ Y} :
    f ∈ homMul_leftMulSubsemigroup e ↔ ∃ g : X ⟶ Y, f = RectangularBanded.homMul g e :=
  Semigroup.mem_leftMulSubsemigroup_iff

/-- Membership in `homMul_rightMulSubsemigroup e`. -/
@[simp, grind =]
theorem mem_homMul_rightMulSubsemigroup_iff {X Y : D} {e f : X ⟶ Y} :
    f ∈ homMul_rightMulSubsemigroup e ↔ ∃ g : X ⟶ Y, f = RectangularBanded.homMul e g :=
  Semigroup.mem_rightMulSubsemigroup_iff

/-- `homMul_leftMulSubsemigroup e` is a left-zero subsemigroup (`a * b = a`). -/
theorem isLeftZeroSemigroup_homMul_leftMulSubsemigroup {X Y : D} (e : X ⟶ Y) :
    Semigroup.IsLeftZeroSemigroup (homMul_leftMulSubsemigroup e) :=
  isRectangularBand_witnessHomMul.isLeftZeroSemigroup_leftMulSubsemigroup e

/-- `homMul_rightMulSubsemigroup e` is a right-zero subsemigroup (`a * b = b`). -/
theorem isRightZeroSemigroup_homMul_rightMulSubsemigroup {X Y : D} (e : X ⟶ Y) :
    Semigroup.IsRightZeroSemigroup (homMul_rightMulSubsemigroup e) :=
  isRectangularBand_witnessHomMul.isRightZeroSemigroup_rightMulSubsemigroup e

/-- Product multiplication on `homMul_leftMulSubsemigroup e × homMul_rightMulSubsemigroup e`
evaluates as `(a₁, b₁) * (a₂, b₂) = (a₁, b₂)`. -/
@[simp]
theorem homMul_prod_mul_eq {X Y : D} (e : X ⟶ Y)
    (p q : homMul_leftMulSubsemigroup e × homMul_rightMulSubsemigroup e) :
    p * q = (p.1, q.2) :=
  Prod.ext (isLeftZeroSemigroup_homMul_leftMulSubsemigroup e p.1 q.1)
    (isRightZeroSemigroup_homMul_rightMulSubsemigroup e p.2 q.2)

/-- The product `homMul_leftMulSubsemigroup e × homMul_rightMulSubsemigroup e` is a rectangular
band. -/
theorem isRectangularBand_homMul_prod {X Y : D} (e : X ⟶ Y) :
    Semigroup.IsRectangularBand
      (homMul_leftMulSubsemigroup e × homMul_rightMulSubsemigroup e) :=
  Semigroup.isRectangularBand_prod
    (isLeftZeroSemigroup_homMul_leftMulSubsemigroup e)
    (isRightZeroSemigroup_homMul_rightMulSubsemigroup e)

/-- Clifford rectangular-band decomposition (`main.tex:351–352`): for any `e : X ⟶ Y`,
`(X ⟶ Y) ≃* homMul_leftMulSubsemigroup e × homMul_rightMulSubsemigroup e` via
`f ↦ (f * e, e * f)` with inverse `(a, b) ↦ a * b`. -/
def homBandDecomp {X Y : D} (e : X ⟶ Y) :
    (X ⟶ Y) ≃* homMul_leftMulSubsemigroup e × homMul_rightMulSubsemigroup e :=
  isRectangularBand_witnessHomMul.mulEquivProd e

/-- First coordinate of `homBandDecomp e f` equals `RectangularBanded.homMul f e`. -/
@[simp, grind =]
theorem homBandDecomp_apply_fst_coe {X Y : D} (e f : X ⟶ Y) :
    ((homBandDecomp e f).1 : X ⟶ Y) = RectangularBanded.homMul f e :=
  isRectangularBand_witnessHomMul.mulEquivProd_apply_fst_coe e f

/-- Second coordinate of `homBandDecomp e f` equals `RectangularBanded.homMul e f`. -/
@[simp, grind =]
theorem homBandDecomp_apply_snd_coe {X Y : D} (e f : X ⟶ Y) :
    ((homBandDecomp e f).2 : X ⟶ Y) = RectangularBanded.homMul e f :=
  isRectangularBand_witnessHomMul.mulEquivProd_apply_snd_coe e f

/-- Inverse evaluation of `homBandDecomp e` equals `RectangularBanded.homMul p.1.1 p.2.1`. -/
@[simp, grind =]
theorem homBandDecomp_symm_apply {X Y : D} (e : X ⟶ Y)
    (p : homMul_leftMulSubsemigroup e × homMul_rightMulSubsemigroup e) :
    (homBandDecomp e).symm p = RectangularBanded.homMul p.1.1 p.2.1 :=
  isRectangularBand_witnessHomMul.mulEquivProd_symm_apply e p

/-- `homBandDecomp e` intertwines `RectangularBanded.homMul` with the product band operation. -/
theorem homBandDecomp_map_homMul {X Y : D} (e f g : X ⟶ Y) :
    homBandDecomp e (RectangularBanded.homMul f g) = homBandDecomp e f * homBandDecomp e g :=
  map_mul (homBandDecomp e) f g

/-- The inverse of `homBandDecomp e` maps product multiplication to `RectangularBanded.homMul`. -/
theorem homBandDecomp_symm_mul {X Y : D} (e : X ⟶ Y)
    (p q : homMul_leftMulSubsemigroup e × homMul_rightMulSubsemigroup e) :
    (homBandDecomp e).symm (p * q) =
      RectangularBanded.homMul ((homBandDecomp e).symm p) ((homBandDecomp e).symm q) :=
  map_mul (homBandDecomp e).symm p q

end CliffordBandDecomp

/-! ### 2. Dagger of Zigzag Decomposition (`main.tex:1017–1018`) -/

namespace AltZigzag

section AppendAndRevDag

variable {D : Type u}

/-- Concatenate two composable `AltZigzag` paths `X ⟶ Y` and `Y ⟶ Z`. -/
def append [Category.{v} D] :
    ∀ {X Y Z : D}, AltZigzag D X Y → AltZigzag D Y Z → AltZigzag D X Z
  | _, _, _, single z w, q => cons z w q
  | _, _, _, cons z w rest, q => cons z w (rest.append q)

/-- Appending to `AltZigzag.single` yields `AltZigzag.cons`. -/
@[simp, grind =]
theorem append_single [Category.{v} D] {X M Y Z : D}
    (z : X ⟶ M) (w : M ⟶ Y) (q : AltZigzag D Y Z) :
    (single z w).append q = cons z w q := by rfl

/-- Appending to `AltZigzag.cons` recurses on the tail. -/
@[simp, grind =]
theorem append_cons [Category.{v} D] {X M W Y Z : D}
    (z : X ⟶ M) (w : M ⟶ W) (rest : AltZigzag D W Y) (q : AltZigzag D Y Z) :
    (cons z w rest).append q = cons z w (rest.append q) := by rfl

/-- Associativity of `AltZigzag.append`. -/
@[simp]
theorem append_assoc [Category.{v} D] {X Y Z W : D}
    (p : AltZigzag D X Y) (q : AltZigzag D Y Z) (r : AltZigzag D Z W) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | single z w => simp
  | cons z w rest ih => simp [ih]

/-- Length is additive under `AltZigzag.append`. -/
@[simp, grind =]
theorem length_append [Category.{v} D] {X Y Z : D}
    (p : AltZigzag D X Y) (q : AltZigzag D Y Z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | single z w => simp [Nat.add_comm]
  | cons z w rest ih => simp [ih, Nat.add_right_comm]

/-- Composite value of `p.append q` equals `p.compVal ≫ q.compVal`. -/
@[simp, grind =]
theorem compVal_append [Category.{v} D] {X Y Z : D}
    (p : AltZigzag D X Y) (q : AltZigzag D Y Z) :
    (p.append q).compVal = p.compVal ≫ q.compVal := by
  induction p with
  | single z w => simp
  | cons z w rest ih => simp [ih, Category.assoc]

/-- Whether the trailing morphism of an `AltZigzag` is a true zag (`zig (w†) ∧ ¬ zig w`). -/
def TailTrueZag [DaggerCategory.{v} D] (zig : MorphismProperty D) :
    ∀ {X Y : D}, AltZigzag D X Y → Prop
  | _, _, single _ w => zig (w†) ∧ ¬ zig w
  | _, _, cons _ _ rest => rest.TailTrueZag zig

/-- `TailTrueZag` on `AltZigzag.single`. -/
@[simp, grind =]
theorem tailTrueZag_single [DaggerCategory.{v} D] (zig : MorphismProperty D)
    {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y) :
    (single z w).TailTrueZag zig ↔ zig (w†) ∧ ¬ zig w := by exact Iff.rfl

/-- `TailTrueZag` on `AltZigzag.cons`. -/
@[simp, grind =]
theorem tailTrueZag_cons [DaggerCategory.{v} D] (zig : MorphismProperty D)
    {X M Z Y : D} (z : X ⟶ M) (w : M ⟶ Z) (rest : AltZigzag D Z Y) :
    (cons z w rest).TailTrueZag zig ↔ rest.TailTrueZag zig := by exact Iff.rfl

/-- `HeadTrueZig` on `p.append q` depends only on `p`. -/
@[simp, grind =]
theorem headTrueZig_append_iff [DaggerCategory.{v} D] (zig : MorphismProperty D)
    {X Y Z : D} (p : AltZigzag D X Y) (q : AltZigzag D Y Z) :
    (p.append q).HeadTrueZig zig ↔ p.HeadTrueZig zig := by
  cases p <;> simp

/-- `TailTrueZag` on `p.append q` depends only on `q`. -/
@[simp, grind =]
theorem tailTrueZag_append_iff [DaggerCategory.{v} D] (zig : MorphismProperty D)
    {X Y Z : D} (p : AltZigzag D X Y) (q : AltZigzag D Y Z) :
    (p.append q).TailTrueZag zig ↔ q.TailTrueZag zig := by
  induction p with
  | single z w => simp
  | cons z w rest ih => simp [ih]

/-- Characterization of `IsZigzagDecomp` on an appended path `p.append q`. -/
theorem isZigzagDecomp_append_iff [DaggerCategory.{v} D] (zig : MorphismProperty D)
    {X Y Z : D} (p : AltZigzag D X Y) (q : AltZigzag D Y Z) :
    (p.append q).IsZigzagDecomp zig ↔
      p.IsZigzagDecomp zig ∧ p.TailTrueZag zig ∧ q.HeadTrueZig zig ∧ q.IsZigzagDecomp zig := by
  induction p with
  | single z w =>
    simp only [append_single, isZigzagDecomp_cons, isZigzagDecomp_single, tailTrueZag_single]
    tauto
  | cons z w rest ih =>
    simp only [append_cons, isZigzagDecomp_cons, tailTrueZag_cons, headTrueZig_append_iff, ih]
    tauto

/-- Reverse an `AltZigzag` path and apply `(·†)` to every morphism (`main.tex:1017–1018`). -/
def revDag [DaggerCategory.{v} D] :
    ∀ {X Y : D}, AltZigzag D X Y → AltZigzag D Y X
  | _, _, single z w => single (w†) (z†)
  | _, _, cons z w rest => rest.revDag.append (single (w†) (z†))

/-- `revDag` on `AltZigzag.single`. -/
@[simp, grind =]
theorem revDag_single [DaggerCategory.{v} D] {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y) :
    (single z w).revDag = single (w†) (z†) := by rfl

/-- `revDag` on `AltZigzag.cons`. -/
@[simp, grind =]
theorem revDag_cons [DaggerCategory.{v} D] {X M Z Y : D}
    (z : X ⟶ M) (w : M ⟶ Z) (rest : AltZigzag D Z Y) :
    (cons z w rest).revDag = rest.revDag.append (single (w†) (z†)) := by rfl

/-- `revDag` reverses `AltZigzag.append`. -/
@[simp]
theorem revDag_append [DaggerCategory.{v} D] {X Y Z : D}
    (p : AltZigzag D X Y) (q : AltZigzag D Y Z) :
    (p.append q).revDag = q.revDag.append p.revDag := by
  induction p with
  | single z w => simp
  | cons z w rest ih => simp [ih]

/-- `revDag` is an involution on `AltZigzag`. -/
@[simp]
theorem revDag_revDag [DaggerCategory.{v} D] {X Y : D} (p : AltZigzag D X Y) :
    p.revDag.revDag = p := by
  induction p with
  | single z w => simp
  | cons z w rest ih => simp [ih]

/-- Evaluating `compVal` on `p.revDag` equals `(p.compVal)†`. -/
@[simp]
theorem revDag_compVal [DaggerCategory.{v} D] {X Y : D} (p : AltZigzag D X Y) :
    p.revDag.compVal = (p.compVal)† := by
  induction p with
  | single z w => simp
  | cons z w rest ih => simp [ih]

/-- `HeadTrueZig` of `p.revDag` is equivalent to `TailTrueZag` of `p`. -/
@[simp, grind =]
theorem headTrueZig_revDag_iff [DaggerCategory.{v} D] (zig : MorphismProperty D)
    {X Y : D} (p : AltZigzag D X Y) :
    p.revDag.HeadTrueZig zig ↔ p.TailTrueZag zig := by
  induction p with
  | single z w => simp
  | cons z w rest ih => simp [ih]

/-- `TailTrueZag` of `p.revDag` is equivalent to `HeadTrueZig` of `p`. -/
@[simp, grind =]
theorem tailTrueZag_revDag_iff [DaggerCategory.{v} D] (zig : MorphismProperty D)
    {X Y : D} (p : AltZigzag D X Y) :
    p.revDag.TailTrueZag zig ↔ p.HeadTrueZig zig := by
  cases p <;> simp

/-- `p.revDag` is a valid zigzag decomposition if and only if `p` is. -/
@[simp]
theorem isZigzagDecomp_revDag [DaggerCategory.{v} D] (zig : MorphismProperty D)
    {X Y : D} (p : AltZigzag D X Y) :
    p.revDag.IsZigzagDecomp zig ↔ p.IsZigzagDecomp zig := by
  induction p with
  | single z w => simp [and_comm]
  | cons z w rest ih =>
    simp only [revDag_cons, isZigzagDecomp_append_iff, ih, tailTrueZag_revDag_iff,
      headTrueZig_single, isZigzagDecomp_single, DaggerCategory.dagger_dagger,
      isZigzagDecomp_cons]
    tauto

end AppendAndRevDag

end AltZigzag

/-- Zigzag decomposition of an adjoint morphism (`main.tex:1017–1018`):
`ZigzagStructure.decomp (f†) = (ZigzagStructure.decomp f).revDag`. -/
theorem decomp_dagger_eq {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {X Y : D} (f : X ⟶ Y) :
    ZigzagStructure.decomp (f†) = (ZigzagStructure.decomp f).revDag := by
  refine (ZigzagStructure.decomp_eq_iff ?_).mpr ?_
  · exact (AltZigzag.isZigzagDecomp_revDag ZigzagStructure.zig _).mpr
      (ZigzagStructure.isZigzagDecomp_decomp f)
  · rw [AltZigzag.revDag_compVal, ZigzagStructure.compVal_decomp]

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section ImageSubcategoryProperness

private theorem eq_of_equiv_finTwo {C : Type*} [Category C]
    (hC : ∀ {X Y : C}, (X ⟶ Y) → X = Y) : IsEmpty (C ≌ Fin 2) := by
  refine ⟨fun e ↦ ?_⟩
  let f₀₁ : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)
  have hobj : e.inverse.obj (0 : Fin 2) = e.inverse.obj (1 : Fin 2) := hC (e.inverse.map f₀₁)
  let iso : (0 : Fin 2) ≅ (1 : Fin 2) :=
    (e.counitIso.app (0 : Fin 2)).symm ≪≫ eqToIso (congrArg e.functor.obj hobj) ≪≫
      e.counitIso.app (1 : Fin 2)
  exact absurd (leOfHom iso.inv) (by decide)

private theorem imageCategory_cofreeDaggerProj_finTwo_hom_eq_obj
    {X Y : Functor.ImageCategory (CofreeDagger.proj (Fin 2))} (φ : X ⟶ Y) : X = Y := by
  let _ := instBijectiveObjCofreeDaggerProj (Fin 2)
  obtain ⟨ψ⟩ := (imageMorphism_cofreeDaggerProj_iff φ.hom).mp φ.property
  exact WideSubcategory.ext (le_antisymm (leOfHom φ.hom) (leOfHom ψ))

private theorem bandQuot_cofreeDagger_finTwo_hom_eq_obj
    {X Y : BandQuot (CofreeDagger (Fin 2))} (φ : X ⟶ Y) : X = Y := by
  induction φ using BandQuot.hom_induction with
  | homMk p => exact BandQuot.ext (CofreeDagger.ext (le_antisymm p.fst.le p.snd.le))

/-- In `Functor.ImageCategory (CofreeDagger.proj (Fin 2))`, there is no morphism from `⟨0⟩` to
`⟨1⟩`, even though `(0 : Fin 2) ⟶ 1` is nonempty (`main.tex:269–272`). -/
theorem isEmpty_imageCategory_cofreeDaggerProj_finTwo_hom_zero_one :
    let _ := instBijectiveObjCofreeDaggerProj (Fin 2)
    IsEmpty ((⟨(0 : Fin 2)⟩ : Functor.ImageCategory (CofreeDagger.proj (Fin 2))) ⟶ ⟨1⟩) :=
  let _ := instBijectiveObjCofreeDaggerProj (Fin 2)
  ⟨fun φ ↦ absurd (imageCategory_cofreeDaggerProj_finTwo_hom_eq_obj φ) (by
    intro h; have h' := congrArg WideSubcategory.obj h; exact absurd h' (by decide))⟩

/-- In `BandQuot (CofreeDagger (Fin 2))`, there is no morphism from `⟨⟨0⟩⟩` to `⟨⟨1⟩⟩`. -/
theorem isEmpty_bandQuot_cofreeDagger_finTwo_hom_zero_one :
    IsEmpty ((BandQuot.mk ⟨(0 : Fin 2)⟩ : BandQuot (CofreeDagger (Fin 2))) ⟶
      BandQuot.mk ⟨1⟩) :=
  ⟨fun φ ↦ absurd (bandQuot_cofreeDagger_finTwo_hom_eq_obj φ) (by
    intro h; have h' := congrArg (fun x ↦ x.as.as) h; exact absurd h' (by decide))⟩

/-- `Functor.ImageCategory (CofreeDagger.proj (Fin 2))` is not equivalent to `Fin 2`
(`main.tex:269–272`). -/
theorem not_nonempty_equiv_imageCategory_cofreeDaggerProj_finTwo :
    let _ := instBijectiveObjCofreeDaggerProj (Fin 2)
    ¬ Nonempty (Functor.ImageCategory (CofreeDagger.proj (Fin 2)) ≌ Fin 2) := by
  let _ := instBijectiveObjCofreeDaggerProj (Fin 2)
  exact fun ⟨e⟩ ↦
    (eq_of_equiv_finTwo imageCategory_cofreeDaggerProj_finTwo_hom_eq_obj).false e

/-- `Functor.ImageCategory (CofreeDagger.proj (Fin 2))` is not strictly isomorphic to `Fin 2`. -/
theorem not_nonempty_strictCatIso_imageCategory_cofreeDaggerProj_finTwo :
    let _ := instBijectiveObjCofreeDaggerProj (Fin 2)
    ¬ Nonempty (StrictCatIso (Functor.ImageCategory (CofreeDagger.proj (Fin 2))) (Fin 2)) :=
  fun ⟨e⟩ ↦ not_nonempty_equiv_imageCategory_cofreeDaggerProj_finTwo ⟨e.toEquivalence⟩

/-- `BandQuot (CofreeDagger (Fin 2))` is not equivalent to `Fin 2` (`main.tex:269–272`). -/
theorem not_nonempty_equiv_bandQuot_cofreeDagger_finTwo :
    ¬ Nonempty (BandQuot (CofreeDagger (Fin 2)) ≌ Fin 2) :=
  fun ⟨e⟩ ↦ (eq_of_equiv_finTwo bandQuot_cofreeDagger_finTwo_hom_eq_obj).false e

/-- `BandQuot (CofreeDagger (Fin 2))` is not strictly isomorphic to `Fin 2`. -/
theorem not_nonempty_strictCatIso_bandQuot_cofreeDagger_finTwo :
    ¬ Nonempty (StrictCatIso (BandQuot (CofreeDagger (Fin 2))) (Fin 2)) :=
  fun ⟨e⟩ ↦ not_nonempty_equiv_bandQuot_cofreeDagger_finTwo ⟨e.toEquivalence⟩

/-- Explicit strict isomorphism `Functor.ImageCategory (CofreeDagger.proj (Fin 2)) ≅ Discrete
(Fin 2)`. -/
def imageCategoryCofreeDaggerFinTwoStrictCatIsoDiscrete :
    let _ := instBijectiveObjCofreeDaggerProj (Fin 2)
    StrictCatIso (Functor.ImageCategory (CofreeDagger.proj (Fin 2))) (Discrete (Fin 2)) :=
  let _ := instBijectiveObjCofreeDaggerProj (Fin 2)
  { hom :=
      { obj := fun X ↦ Discrete.mk X.obj
        map := fun φ ↦
          Discrete.eqToHom (congrArg WideSubcategory.obj
            (imageCategory_cofreeDaggerProj_finTwo_hom_eq_obj φ))
        map_id := fun _ ↦ Discrete.hom_eq
        map_comp := fun _ _ ↦ Discrete.hom_eq }
    inv :=
      { obj := fun X ↦ ⟨X.as⟩
        map := fun φ ↦ eqToHom (congrArg WideSubcategory.mk (Discrete.eq_of_hom φ))
        map_id := fun _ ↦ WideSubcategory.hom_ext _ (Subsingleton.elim _ _)
        map_comp := fun _ _ ↦ WideSubcategory.hom_ext _ (Subsingleton.elim _ _) }
    hom_inv_id := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      WideSubcategory.hom_ext _ (Subsingleton.elim _ _)
    inv_hom_id := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Discrete.hom_eq }

/-- Over `SingleObj (Multiplicative ℤ)`, `CofreeDagger.proj` is not faithful
(`main.tex:269–270`). -/
theorem not_faithful_cofreeDaggerProj_int :
    ¬ (CofreeDagger.proj (SingleObj (Multiplicative ℤ))).Faithful := by
  intro hfaith
  let X₀ : CofreeDagger (SingleObj (Multiplicative ℤ)) := ⟨SingleObj.star (Multiplicative ℤ)⟩
  let p₁ : X₀ ⟶ X₀ := ⟨(1 : Multiplicative ℤ), (1 : Multiplicative ℤ)⟩
  let p₂ : X₀ ⟶ X₀ := ⟨(1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)⟩
  have hmap : (CofreeDagger.proj (SingleObj (Multiplicative ℤ))).map p₁ =
      (CofreeDagger.proj (SingleObj (Multiplicative ℤ))).map p₂ := rfl
  have heq := hfaith.map_injective hmap
  have hval := congrArg (fun p : X₀ ⟶ X₀ ↦ Multiplicative.toAdd p.snd) heq
  change (0 : ℤ) = 1 at hval
  exact absurd hval (by decide)

end ImageSubcategoryProperness

section CofreeIntWitness

/-- Opposite `C`-algebra structure functor `CofreeDagger (CofreeDagger B) ⥤ CofreeDagger B`
sending `((f, g), (h, k))` to `(k, g)`, corresponding to `RectangularBanded.op`. -/
@[expose]
def opCofreeDBFunctor (B : Type u) [Category.{v} B] :
    CofreeDagger (CofreeDagger B) ⥤ CofreeDagger B where
  obj X := X.as
  map p := ⟨p.snd.snd, p.fst.snd⟩
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Object action of `opCofreeDBFunctor`. -/
@[simp, grind =]
theorem opCofreeDBFunctor_obj {B : Type u} [Category.{v} B]
    (X : CofreeDagger (CofreeDagger B)) :
    (opCofreeDBFunctor B).obj X = X.as := by rfl

/-- Morphism action of `opCofreeDBFunctor`: `((f, g), (h, k)) ↦ (k, g)`. -/
@[simp, grind =]
theorem opCofreeDBFunctor_map {B : Type u} [Category.{v} B]
    {X Y : CofreeDagger (CofreeDagger B)} (p : X ⟶ Y) :
    (opCofreeDBFunctor B).map p = ⟨p.snd.snd, p.fst.snd⟩ := by rfl

/-- `opCofreeDBFunctor B` is a dagger functor. -/
instance opCofreeDBFunctor_isDagger (B : Type u) [Category.{v} B] :
    (opCofreeDBFunctor B).IsDagger where
  map_dagger _ := rfl

/-- `opCofreeDBFunctor B` equips `CofreeDagger B` with a `C`-algebra structure
(`IsCAlgebraStr`). -/
theorem isCAlgebraStr_opCofreeDBFunctor (B : Type u) [Category.{v} B] :
    IsCAlgebraStr (opCofreeDBFunctor B) := by
  rw [isCAlgebraStr_iff]
  refine ⟨opCofreeDBFunctor_isDagger B, ?_, ?_⟩
  · refine Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq <| by
      apply CofreeDagger.hom_ext <;> rfl
  · refine Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq <| by
      apply CofreeDagger.hom_ext <;> rfl

/-- Opposite `C`-algebra structure functor on `CofreeDagger (SingleObj (Multiplicative ℤ))`,
sending `((f, g), (h, k))` to `(k, g)`. -/
@[expose]
def cAlgStrOpInt :
    CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ))) ⥤
      CofreeDagger (SingleObj (Multiplicative ℤ)) :=
  opCofreeDBFunctor (SingleObj (Multiplicative ℤ))

/-- Object action of `cAlgStrOpInt`. -/
@[simp, grind =]
theorem cAlgStrOpInt_obj
    (X : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ)))) :
    cAlgStrOpInt.obj X = X.as := by rfl

/-- Morphism action of `cAlgStrOpInt`: `((f, g), (h, k)) ↦ (k, g)`. -/
@[simp, grind =]
theorem cAlgStrOpInt_map
    {X Y : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ)))} (p : X ⟶ Y) :
    cAlgStrOpInt.map p = ⟨p.snd.snd, p.fst.snd⟩ := by rfl

/-- `cAlgStrOpInt` satisfies `IsCAlgebraStr`. -/
theorem isCAlgebraStr_cAlgStrOpInt : IsCAlgebraStr cAlgStrOpInt :=
  isCAlgebraStr_opCofreeDBFunctor (SingleObj (Multiplicative ℤ))

/-- `sharpCofreeDBFunctor (SingleObj (Multiplicative ℤ))` and `cAlgStrOpInt` are distinct
`C`-algebra structure functors. -/
theorem sharpCofreeDBFunctor_ne_cAlgStrOpInt :
    sharpCofreeDBFunctor (SingleObj (Multiplicative ℤ)) ≠ cAlgStrOpInt := by
  intro h
  let X₀ : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ))) :=
    ⟨⟨SingleObj.star (Multiplicative ℤ)⟩⟩
  let p : X₀ ⟶ X₀ :=
    ⟨⟨Multiplicative.ofAdd (1 : ℤ), 𝟙 X₀.as.as⟩, ⟨𝟙 X₀.as.as, 𝟙 X₀.as.as⟩⟩
  have hm := Functor.congr_hom h p
  have hval := congrArg (fun q ↦ Multiplicative.toAdd q.fst) hm
  change (1 : ℤ) = 0 at hval
  exact absurd hval (by decide)

/-- Witness of two distinct `IsCAlgebraStr` functors and two distinct bundled `CAlgDaggerCat.{0, 0}`
algebras on `CofreeDagger (SingleObj (Multiplicative ℤ))`. -/
theorem exists_distinct_cAlgebraStr_cofreeInt :
    (∃ str₁ str₂ :
        CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ))) ⥤
          CofreeDagger (SingleObj (Multiplicative ℤ)),
        IsCAlgebraStr str₁ ∧ IsCAlgebraStr str₂ ∧ str₁ ≠ str₂) ∧
      (∃ A₁ A₂ : CAlgDaggerCat.{0, 0},
        A₁.A = DaggerCat.of (CofreeDagger (SingleObj (Multiplicative ℤ))) ∧
        A₂.A = DaggerCat.of (CofreeDagger (SingleObj (Multiplicative ℤ))) ∧ A₁ ≠ A₂) := by
  refine ⟨⟨sharpCofreeDBFunctor _, cAlgStrOpInt,
      sharpCofreeDBFunctor_isCAlgebraStr _, isCAlgebraStr_cAlgStrOpInt,
      sharpCofreeDBFunctor_ne_cAlgStrOpInt⟩,
    ⟨CAlgDaggerCat.mkOfIsCAlgebraStr _ (sharpCofreeDBFunctor_isCAlgebraStr _),
      CAlgDaggerCat.mkOfIsCAlgebraStr _ isCAlgebraStr_cAlgStrOpInt, rfl, rfl, fun h ↦ ?_⟩⟩
  have hheq : HEq
      (CAlgDaggerCat.mkOfIsCAlgebraStr (sharpCofreeDBFunctor (SingleObj (Multiplicative ℤ)))
        (sharpCofreeDBFunctor_isCAlgebraStr _)).a.toFunctor
      (CAlgDaggerCat.mkOfIsCAlgebraStr cAlgStrOpInt isCAlgebraStr_cAlgStrOpInt).a.toFunctor := by
    rw [h]
  simp only [CAlgDaggerCat.mkOfIsCAlgebraStr_a_toFunctor] at hheq
  exact sharpCofreeDBFunctor_ne_cAlgStrOpInt (eq_of_heq hheq)

/-- Joint non-vacuity witness on `CofreeDagger (SingleObj (Multiplicative ℤ))`: it is cofree,
carries a rectangular banded structure, admits a `C`-algebra structure, and has nontrivial
hom-sets. -/
theorem cofreeInt_joint_witness :
    IsCofree (CofreeDagger (SingleObj (Multiplicative ℤ))) ∧
      Nonempty (RectangularBanded (CofreeDagger (SingleObj (Multiplicative ℤ)))) ∧
      IsCAlgebra (CofreeDagger (SingleObj (Multiplicative ℤ))) ∧
      ∃ X : CofreeDagger (SingleObj (Multiplicative ℤ)), Nontrivial (X ⟶ X) := by
  have hnc := cofreeInt_homMul_noncomm
  rw [cofreeIntRBDaggerCat_def] at hnc
  obtain ⟨X, f, g, _, _, hne⟩ := hnc
  refine ⟨isCofree_iff.mpr ⟨SingleObj (Multiplicative ℤ), inferInstance, CofreeDagger.proj _,
      isCofreeOver_cofreeDaggerProj _⟩,
    ⟨instRectangularBandedCofreeDagger _⟩,
    isCAlgebra_iff.mpr ⟨sharpCofreeDBFunctor _, sharpCofreeDBFunctor_isCAlgebraStr _⟩,
    ⟨X, ⟨⟨f, g, fun h ↦ hne (by rw [h])⟩⟩⟩⟩

end CofreeIntWitness

section FreeWitnesses

/-- For any category `B : Type u` (`Category.{u}`), `ZigzagDagger.map (ZigzagDagger.incl B)`
equips `ZigzagDagger B` with a `Z`-coalgebra structure (`IsZCoalgStr`). -/
theorem isZCoalgStr_zigzagDagger_map_incl (B : Type u) [Category.{u} B] :
    IsZCoalgStr (ZigzagDagger.map (ZigzagDagger.incl B)) := by
  rw [isZCoalgStr_iff]
  refine ⟨ZigzagDagger.map_isDagger (ZigzagDagger.incl B), ?_, ?_⟩
  · rw [ZigzagDagger.map_comp_lift, Functor.comp_id]
    exact (ZigzagDagger.lift_unique (𝟭 (ZigzagDagger B)) rfl).symm
  · rw [← ZigzagDagger.map_comp, ← ZigzagDagger.map_comp]
    exact congrArg ZigzagDagger.map (ZigzagDagger.incl_comp_map (ZigzagDagger.incl B)).symm

/-- Every `ZigzagDagger B` (`B : Type u`, `Category.{u} B`) admits a `Z`-coalgebra structure. -/
theorem isZCoalg_zigzagDagger (B : Type u) [Category.{u} B] :
    IsZCoalg (ZigzagDagger B) :=
  isZCoalg_iff.mpr ⟨ZigzagDagger.map (ZigzagDagger.incl B), isZCoalgStr_zigzagDagger_map_incl B⟩

/-- Bundled `ZCoalgDaggerCat` object on `ZigzagDagger B`. -/
@[expose]
def zigzagDaggerZCoalg (B : Type u) [Category.{u} B] : ZCoalgDaggerCat.{u} :=
  ZCoalgDaggerCat.mkOfIsZCoalgStr (ZigzagDagger.map (ZigzagDagger.incl B))
    (isZCoalgStr_zigzagDagger_map_incl B)

/-- Joint non-vacuity witness on `ZigzagDagger (SingleObj (Multiplicative ℤ))`: it is free,
carries a `ZigzagStructure`, admits a `Z`-coalgebra structure, and contains a nontrivial true zig
endomorphism. -/
theorem zigzagInt_joint_witness :
    IsFree (ZigzagDagger (SingleObj (Multiplicative ℤ))) ∧
      Nonempty (ZigzagStructure (ZigzagDagger (SingleObj (Multiplicative ℤ)))) ∧
      IsZCoalg (ZigzagDagger (SingleObj (Multiplicative ℤ))) ∧
      (∃ (X : ZigzagDagger (SingleObj (Multiplicative ℤ))) (φ : X ⟶ X),
        ZigzagStructure.IsTrueZig φ) ∧
      ∃ X : ZigzagDagger (SingleObj (Multiplicative ℤ)), Nontrivial (X ⟶ X) := by
  have htz0 := zigzagInt_exists_isTrueZig
  rw [zigzagIntZZDaggerCat_def] at htz0
  obtain ⟨X, φ, htz⟩ := htz0
  refine ⟨isFree_iff.mpr ⟨SingleObj (Multiplicative ℤ), inferInstance, ZigzagDagger.incl _,
      isFreeOver_zigzagDaggerIncl _⟩,
    ⟨instZigzagStructureZigzagDagger _⟩,
    isZCoalg_zigzagDagger _,
    ⟨X, φ, htz⟩,
    ⟨X, ⟨φ, 𝟙 X, fun h ↦ not_isTrueZig_id X (h ▸ htz)⟩⟩⟩

/-- Joint non-vacuity witness on `ZigzagDagger (Fin 2)`: it is free, carries a `ZigzagStructure`,
admits a `Z`-coalgebra structure, has morphisms in the reversed direction `mk 1 ⟶ mk 0`, and has
a true zig morphism `mk 0 ⟶ mk 1`. -/
theorem zigzagFinTwo_joint_witness :
    IsFree (ZigzagDagger (Fin 2)) ∧
      Nonempty (ZigzagStructure (ZigzagDagger (Fin 2))) ∧
      IsZCoalg (ZigzagDagger (Fin 2)) ∧
      Nonempty (ZigzagDagger.mk (1 : Fin 2) ⟶ ZigzagDagger.mk (0 : Fin 2)) ∧
      ∃ (X Y : ZigzagDagger (Fin 2)) (φ : X ⟶ Y), ZigzagStructure.IsTrueZig φ := by
  let u : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)
  let φ : ZigzagDagger.mk (0 : Fin 2) ⟶ ZigzagDagger.mk (1 : Fin 2) :=
    (ZigzagDagger.incl (Fin 2)).map u
  have hzig : ZigzagStructure.zig φ := zigzagDaggerZig_incl_map u
  have hnzig : ¬ ZigzagStructure.zig (φ†) := by
    change ¬ zigzagDaggerZig (((ZigzagDagger.incl (Fin 2)).map u)†)
    rw [zigzagDaggerZig_dagger_incl_map_iff, ZigzagDagger.isIdHom_iff]
    rintro ⟨h01, _⟩
    exact absurd h01 (by decide)
  refine ⟨isFree_iff.mpr ⟨Fin 2, inferInstance, ZigzagDagger.incl (Fin 2),
      isFreeOver_zigzagDaggerIncl (Fin 2)⟩,
    ⟨instZigzagStructureZigzagDagger (Fin 2)⟩,
    isZCoalg_zigzagDagger (Fin 2),
    ZigzagDagger.finTwoZigzagOneZero_nonempty,
    ⟨ZigzagDagger.mk 0, ZigzagDagger.mk 1, φ,
      ZigzagStructure.isTrueZig_iff.mpr ⟨hzig, hnzig⟩⟩⟩

end FreeWitnesses

section NeitherCofreeNorFree

/-- Any dagger category `D` possessing an object `X₀` with `Nontrivial (X₀ ⟶ X₀)` on which every
endomorphism is self-adjoint (`f† = f`) cannot be cofree. -/
theorem not_isCofree_of_nontrivial_endo_dagger_eq {D : Type u} [DaggerCategory.{v} D]
    (X₀ : D) [Nontrivial (X₀ ⟶ X₀)] (hid : ∀ f : X₀ ⟶ X₀, f† = f) :
    ¬ IsCofree D := by
  intro hCof
  obtain ⟨B, _, E, hE⟩ := isCofree_iff.mp hCof
  let e : StrictDaggerIso D (CofreeDagger B) := strictDaggerIsoOfIsCofreeOver hE
  have _ : e.hom.IsDagger := e.isDagger_hom
  have _ : e.hom.Faithful := Functor.Faithful.of_comp_iso (eqToIso e.hom_inv_id)
  obtain ⟨f, g, hne⟩ := exists_pair_ne (X₀ ⟶ X₀)
  have hne_map : e.hom.map f ≠ e.hom.map g := fun h ↦ hne (e.hom.map_injective h)
  let Y₀ : CofreeDagger B := e.hom.obj X₀
  let p : Y₀ ⟶ Y₀ := e.hom.map f
  let p' : Y₀ ⟶ Y₀ := e.hom.map g
  have hp_dag : p† = p := by
    change (e.hom.map f)† = e.hom.map f
    rw [← Functor.IsDagger.map_dagger, hid f]
  have hp'_dag : p'† = p' := by
    change (e.hom.map g)† = e.hom.map g
    rw [← Functor.IsDagger.map_dagger, hid g]
  have hp_fst_snd : p.snd = p.fst := congrArg CofreeDagger.Hom.fst hp_dag
  have hp'_fst_snd : p'.snd = p'.fst := congrArg CofreeDagger.Hom.fst hp'_dag
  let q : Y₀ ⟶ Y₀ := ⟨p.fst, p'.fst⟩
  have h₀ : e.inv.obj Y₀ = X₀ := e.inv_hom_obj X₀
  let k : X₀ ⟶ X₀ := eqToHom h₀.symm ≫ e.inv.map q ≫ eqToHom h₀
  have h_hom_k : e.hom.map k = q := by
    have hcongr := Functor.congr_hom e.inv_hom_id q
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hcongr
    simp only [k, Functor.map_comp, eqToHom_map, hcongr, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hq_dag : q† = q := by
    rw [← h_hom_k, ← Functor.IsDagger.map_dagger, hid k]
  have hfst_eq : p'.fst = p.fst := by
    simpa [q] using congrArg CofreeDagger.Hom.fst hq_dag
  have hp_eq_p' : p = p' := CofreeDagger.hom_ext hfst_eq.symm
    (hp_fst_snd.trans (hfst_eq.symm.trans hp'_fst_snd.symm))
  exact hne_map hp_eq_p'

/-- Any single-object dagger category `D` (`Subsingleton D`) with `Nontrivial (X₀ ⟶ X₀)` on which
every endomorphism is self-adjoint (`f† = f`) cannot be free. -/
theorem not_isFree_of_subsingleton_of_nontrivial_endo_dagger_eq
    {D : Type u} [DaggerCategory.{v} D] [Subsingleton D]
    (X₀ : D) [Nontrivial (X₀ ⟶ X₀)] (hid : ∀ f : X₀ ⟶ X₀, f† = f) :
    ¬ IsFree D := by
  intro hFree
  obtain ⟨zz⟩ := isFree_iff_nonempty_zigzagStructure.mp hFree
  let _ := zz
  have h_all_id : ∀ f : X₀ ⟶ X₀, f = 𝟙 X₀ := by
    intro f
    have hdec := ZigzagStructure.isZigzagDecomp_decomp f
    have hval := ZigzagStructure.compVal_decomp f
    cases hp : ZigzagStructure.decomp f with
    | @single _ M _ z w =>
      rw [hp] at hdec hval
      obtain rfl := Subsingleton.elim X₀ M
      obtain ⟨hz, hw⟩ := (AltZigzag.isZigzagDecomp_single _ z w).mp hdec
      have hz_zag : ZigzagStructure.IsZag z := by
        rw [ZigzagStructure.isZag_iff, hid z]
        exact hz
      have hz_id : z = 𝟙 X₀ := (zig_and_isZag_endo_iff z).mp ⟨hz, hz_zag⟩
      have hw_zig : ZigzagStructure.zig w := by rwa [← hid w]
      have hw_zag : ZigzagStructure.IsZag w := (ZigzagStructure.isZag_iff).mpr hw
      have hw_id : w = 𝟙 X₀ := (zig_and_isZag_endo_iff w).mp ⟨hw_zig, hw_zag⟩
      simpa [AltZigzag.compVal_single, hz_id, hw_id] using hval.symm
    | @cons _ M Z _ z w rest =>
      rw [hp] at hdec
      obtain rfl := Subsingleton.elim X₀ M
      obtain rfl := Subsingleton.elim X₀ Z
      obtain ⟨_, ⟨hw1, hw2⟩, _, _⟩ := (AltZigzag.isZigzagDecomp_cons _ z w rest).mp hdec
      exact False.elim (hw2 (by rwa [hid w] at hw1))
  obtain ⟨f, g, hne⟩ := exists_pair_ne (X₀ ⟶ X₀)
  exact hne ((h_all_id f).trans (h_all_id g).symm)

/-- Concrete witness of a nontrivial dagger category that is neither cofree nor free:
`SingleObj (Multiplicative ℤ)` equipped with `DaggerCategory.ofStarMonoid` (`star := id`). -/
theorem idDaggerSingleObjInt_witness :
    let _ : StarMul (Multiplicative ℤ) :=
      { star := id, star_involutive := fun _ ↦ rfl, star_mul := fun _ _ ↦ mul_comm _ _ }
    let _ : DaggerCategory (SingleObj (Multiplicative ℤ)) :=
      DaggerCategory.ofStarMonoid (Multiplicative ℤ)
    Nontrivial (SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ)) ∧
      ¬ IsCofree (SingleObj (Multiplicative ℤ)) ∧
      ¬ IsFree (SingleObj (Multiplicative ℤ)) := by
  dsimp only
  let _ : StarMul (Multiplicative ℤ) :=
    { star := id, star_involutive := fun _ ↦ rfl, star_mul := fun _ _ ↦ mul_comm _ _ }
  let _ : DaggerCategory (SingleObj (Multiplicative ℤ)) :=
    DaggerCategory.ofStarMonoid (Multiplicative ℤ)
  have _ : Nontrivial (SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ)) :=
    ⟨⟨(1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ), fun h ↦ by
      have hval : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h
      omega⟩⟩
  have hid : ∀ f : SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ),
      f† = f := fun _ ↦ rfl
  exact ⟨inferInstance,
    not_isCofree_of_nontrivial_endo_dagger_eq (SingleObj.star (Multiplicative ℤ)) hid,
    not_isFree_of_subsingleton_of_nontrivial_endo_dagger_eq
      (SingleObj.star (Multiplicative ℤ)) hid⟩

end NeitherCofreeNorFree

end Papers.arxiv_2609_14285
