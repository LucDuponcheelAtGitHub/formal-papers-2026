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
public import Papers.arxiv_2609_14285.FreeDefs
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Discrete.Basic

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.SingleObj

/-!
# Formalization Notes Counterexamples and Sharp Repairs

This module formalizes concrete counterexamples on genuine canonical carriers together with sharp
repaired statements for four mathematical discrepancies in Pacaud Lemay (*Characterizing (Co)Free
Dagger Categories*, `arXiv:2609.14285`), all proved under standard Lean axioms.

## Main declarations

- **Erratum 1 (`main.tex:393–396`)**:
  `Papers.arxiv_2609_14285.mul_eq_left_iff_swap_eq_right_of_isRectangularBand`,
  `Papers.arxiv_2609_14285.mul_eq_right_iff_swap_eq_left_of_isRectangularBand`,
  `Papers.arxiv_2609_14285.greenL_iff_of_isRectangularBand`,
  `Papers.arxiv_2609_14285.greenL_iff_swap_of_isRectangularBand`,
  `Papers.arxiv_2609_14285.greenR_iff_mul_eq_right_or_swap_of_isRectangularBand`,
  `Papers.arxiv_2609_14285.cofreeDagger_greenR_iff`,
  `Papers.arxiv_2609_14285.erratum_greenL_not_iff_mul_eq_right`,
  `Papers.arxiv_2609_14285.erratum_greenL_not_iff_mul_eq_right_or_swap`,
  `Papers.arxiv_2609_14285.erratum_greenL_and_not_mul_eq_right_or_swap`,
  `Papers.arxiv_2609_14285.erratum_not_forall_greenL_iff_mul_eq_right_or_swap`.
- **Erratum 2 (`main.tex:647`, Corollary)**:
  `Papers.arxiv_2609_14285.literalCofreeDBFunctor`,
  `Papers.arxiv_2609_14285.sharpCofreeDBFunctor`,
  `Papers.arxiv_2609_14285.erratum_literalCofreeDB_not_isDagger`,
  `Papers.arxiv_2609_14285.erratum_literalCofreeDB_not_isCAlgebraStr`,
  `Papers.arxiv_2609_14285.erratum_literalCofreeDB_ne_sharp`,
  `Papers.arxiv_2609_14285.erratum_literalCofreeDB_ne_cofreeMonad_mu`,
  `Papers.arxiv_2609_14285.sharpCofreeDBFunctor_isDagger`,
  `Papers.arxiv_2609_14285.sharpCofreeDBFunctor_comp_proj`,
  `Papers.arxiv_2609_14285.sharpCofreeDBFunctor_eq_lift`,
  `Papers.arxiv_2609_14285.sharpCofreeDBFunctor_isCAlgebraStr`.
- **Erratum 3 (`main.tex:787`, Section 3.3 closing remark)**:
  `Papers.arxiv_2609_14285.cofreeComparison`,
  `Papers.arxiv_2609_14285.comparisonNotFullIso`,
  `Papers.arxiv_2609_14285.erratum_comparison_not_full`,
  `Papers.arxiv_2609_14285.erratum_monadComparison_not_full`,
  `Papers.arxiv_2609_14285.comparison_not_faithful`,
  `Papers.arxiv_2609_14285.monadComparison_not_faithful`.
- **Erratum 4 (`main.tex:1289–1292`)**:
  `Papers.arxiv_2609_14285.zigzagCollapseFunctor`,
  `Papers.arxiv_2609_14285.erratum_zigzagFunctor_not_preserves_isTrueZig`,
  `Papers.arxiv_2609_14285.erratum_zigzagFunctor_decomp_ne_map`,
  `Papers.arxiv_2609_14285.erratum_zigzagFunctor_not_preserves_decomp`.

## Source correspondence and errata

- **Erratum 1 (`main.tex:393–396`)**: While `x * y = x ↔ y * x = y` holds in
  every rectangular band and characterizes Green's $\mathcal{L}$-relation
  (`Semigroup.GreenL x y ↔ x * y = x`), equation `\label{def:sim}` asserts
  `x L_* y ⇔ x * y = y or y * x = x`, which characterizes Green's $\mathcal{R}$-relation
  (`Semigroup.GreenR`) rather than `Semigroup.GreenL`.
- **Erratum 2 (`main.tex:647`, Corollary)**: The explicit formula
  `D_B((f, g), (h, k)) = (f, k)` is ill-typed when `X ≠ Y` and, even over the single-object
  category `SingleObj (Multiplicative ℤ)`, fails to be a dagger functor or a `C`-algebra
  structure and differs from the universal lift `(f, h)`. The sharp repair is
  `CofreeDagger.map (CofreeDagger.proj B)`, sending `((f, g), (h, k)) ↦ (f, h)`.
- **Erratum 3 (`main.tex:787`, Section 3.3)**: The closing remark states that the comparison
  functor `CAT → C-ALG` is full (and essentially surjective) though not faithful. In fact it is
  neither full nor faithful in any universe pair `(v, u)`: universe-lifted `Fin 2` and
  `Discrete (Fin 2)` give isomorphic objects in `CAlgDaggerCat.{v, u}`, yet no functor between them
  induces the object-preserving isomorphism.
- **Erratum 4 (`main.tex:1289–1292`)**: In the proof of the lemma at
  `main.tex:1287–1299`, it is claimed that any zigzag dagger functor preserves true zigs, true
  zags, and zigzag decompositions entrywise
  (`\mathcal{Z}[\mathcal{F}(f)] = \mathcal{F}(\mathcal{Z}[f])`).
  This fails for non-faithful zigzag dagger functors, e.g. `ZigzagDagger.map` applied to
  `Fin 2 ⥤ Discrete Unit` collapses a true zig to an identity and collapses a length-2 normal
  decomposition to length 1. (The lemma statement at `main.tex:1287` itself is true and proved in
  `Section4ZCoalgebras.lean` via the universal property of `inclZig`.)
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v u

/-! ### 1. Erratum 1 (`main.tex:393–396`): Green's $\mathcal{L}_*$ vs $\mathcal{R}_*$ -/

section RectangularBandRepairs

/-- In any rectangular band `(S, *)`, `a * b = a` holds if and only if `b * a = b`
(confirming the intermediate equivalence stated at `main.tex:393`). -/
theorem mul_eq_left_iff_swap_eq_right_of_isRectangularBand {S : Type*} [Semigroup S]
    (hS : Semigroup.IsRectangularBand S) (a b : S) :
    a * b = a ↔ b * a = b := by
  constructor
  · intro hab
    calc
      b * a = b * (a * b) := by rw [hab]
      _ = b * a * b := (mul_assoc b a b).symm
      _ = b := hS b a
  · intro hba
    calc
      a * b = a * (b * a) := by rw [hba]
      _ = a * b * a := (mul_assoc a b a).symm
      _ = a := hS a b

/-- In any rectangular band `(S, *)`, `a * b = b` holds if and only if `b * a = a`. -/
theorem mul_eq_right_iff_swap_eq_left_of_isRectangularBand {S : Type*} [Semigroup S]
    (hS : Semigroup.IsRectangularBand S) (a b : S) :
    a * b = b ↔ b * a = a := by
  constructor
  · intro hab
    calc
      b * a = (a * b) * a := by rw [hab]
      _ = a := hS a b
  · intro hba
    calc
      a * b = (b * a) * b := by rw [hba]
      _ = b := hS b a

/-- Sharp repair for `\label{def:sim}` (`main.tex:395`): in any rectangular band `S`, Green's
$\mathcal{L}$-relation `Semigroup.GreenL a b` holds if and only if `a * b = a`. -/
theorem greenL_iff_of_isRectangularBand {S : Type*} [Semigroup S]
    (hS : Semigroup.IsRectangularBand S) (a b : S) :
    Semigroup.GreenL a b ↔ a * b = a := by
  rw [Semigroup.greenL_iff]
  constructor
  · rintro ⟨hab, _⟩
    exact IsIdempotentElem.mul_eq_left_of_greenLLE (hS.isBand b) hab
  · intro hab
    have hba : b * a = b :=
      (mul_eq_left_iff_swap_eq_right_of_isRectangularBand hS a b).mp hab
    exact ⟨Semigroup.greenLLE_iff.mpr ⟨a, by rw [← WithOne.coe_mul, hab]⟩,
      Semigroup.greenLLE_iff.mpr ⟨b, by rw [← WithOne.coe_mul, hba]⟩⟩

/-- Symmetric form of `greenL_iff_of_isRectangularBand`: `Semigroup.GreenL a b ↔ b * a = b`. -/
theorem greenL_iff_swap_of_isRectangularBand {S : Type*} [Semigroup S]
    (hS : Semigroup.IsRectangularBand S) (a b : S) :
    Semigroup.GreenL a b ↔ b * a = b :=
  (greenL_iff_of_isRectangularBand hS a b).trans
    (mul_eq_left_iff_swap_eq_right_of_isRectangularBand hS a b)

/-- Disjunctive form of Green's $\mathcal{R}$-relation on a rectangular band:
`Semigroup.GreenR a b ↔ a * b = b ∨ b * a = a`, showing that `\label{def:sim}` characterizes
`GreenR` rather than `GreenL`. -/
theorem greenR_iff_mul_eq_right_or_swap_of_isRectangularBand {S : Type*} [Semigroup S]
    (hS : Semigroup.IsRectangularBand S) (a b : S) :
    Semigroup.GreenR a b ↔ (a * b = b ∨ b * a = a) := by
  rw [greenR_iff_of_isRectangularBand hS]
  have hiff := mul_eq_right_iff_swap_eq_left_of_isRectangularBand hS a b
  tauto

end RectangularBandRepairs

/-- On a hom-set `X ⟶ Y` of `CofreeDagger B` with `RectangularBanded.homSemigroup`, Green's
$\mathcal{R}$-relation holds iff the forward components coincide. -/
theorem cofreeDagger_greenR_iff {B : Type u} [Category.{v} B]
    {X Y : CofreeDagger B} (p q : X ⟶ Y) :
    @Semigroup.GreenR (X ⟶ Y) RectangularBanded.homSemigroup p q ↔ p.fst = q.fst := by
  rw [← BandQuot.rel_def, BandQuot.rel_iff, cofreeDagger_rectangularBanded_homMul_eq]
  exact ⟨fun h ↦ by simpa using congrArg CofreeDagger.Hom.fst h,
    fun h ↦ CofreeDagger.hom_ext h rfl⟩

section Erratum1Witness

/-- Non-global semigroup instance on endomorphisms of `CofreeDagger (SingleObj (Multiplicative ℤ))`
given by `RectangularBanded.homSemigroup`. -/
@[instance_reducible]
local instance instSemigroupCofreeIntEnd :
    Semigroup ((⟨SingleObj.star (Multiplicative ℤ)⟩ :
        CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
        ⟨SingleObj.star (Multiplicative ℤ)⟩) :=
  RectangularBanded.homSemigroup

private theorem cofreeIntEnd_mul_eq_right_iff
    (x y : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
        CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
        ⟨SingleObj.star (Multiplicative ℤ)⟩) :
    x * y = y ↔ x.fst = y.fst := by
  have hgreen : Semigroup.GreenR x y ↔ x * y = y :=
    greenR_iff_of_isRectangularBand RectangularBanded.isRectangularBand_hom x y
  exact hgreen.symm.trans (cofreeDagger_greenR_iff x y)

/-- Refutation of the `⇐` direction of `\label{def:sim}` (`main.tex:395`): on the genuine
rectangular band `CofreeDagger (SingleObj (Multiplicative ℤ))` endomorphism hom-set equipped with
`RectangularBanded.homSemigroup`, there exist elements satisfying `x * y = y` that are not
$\mathcal{L}$-related. -/
theorem erratum_greenL_not_iff_mul_eq_right :
    ∃ x y : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
        CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
        ⟨SingleObj.star (Multiplicative ℤ)⟩,
      x * y = y ∧ ¬ Semigroup.GreenL x y := by
  let X₀ : CofreeDagger (SingleObj (Multiplicative ℤ)) :=
    ⟨SingleObj.star (Multiplicative ℤ)⟩
  let x : X₀ ⟶ X₀ := ⟨Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ)⟩
  let y : X₀ ⟶ X₀ := ⟨Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (2 : ℤ)⟩
  have hxy : x * y = y := (cofreeIntEnd_mul_eq_right_iff x y).mpr rfl
  refine ⟨x, y, hxy, fun hL ↦ ?_⟩
  have hL' : x * y = x :=
    (greenL_iff_of_isRectangularBand RectangularBanded.isRectangularBand_hom x y).mp hL
  have hval := congrArg (fun p : X₀ ⟶ X₀ ↦ Multiplicative.toAdd p.snd) (hL'.symm.trans hxy)
  change (1 : ℤ) = 2 at hval
  omega

/-- Refutation of `\label{def:sim}` (`main.tex:395`) in its literal disjunctive form: there exist
elements in the rectangular band satisfying `x * y = y ∨ y * x = x` with `¬ Semigroup.GreenL x y`.
-/
theorem erratum_greenL_not_iff_mul_eq_right_or_swap :
    ∃ x y : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
        CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
        ⟨SingleObj.star (Multiplicative ℤ)⟩,
      (x * y = y ∨ y * x = x) ∧ ¬ Semigroup.GreenL x y := by
  obtain ⟨x, y, hxy, hnot⟩ := erratum_greenL_not_iff_mul_eq_right
  exact ⟨x, y, Or.inl hxy, hnot⟩

/-- Refutation of the `⇒` direction of `\label{def:sim}` (`main.tex:395`) on the rectangular
band `Semigroup.LeftZeroSemigroup ℤ × Semigroup.RightZeroSemigroup ℤ`: there exist
$\mathcal{L}$-related elements failing `x * y = y ∨ y * x = x`. -/
theorem erratum_greenL_and_not_mul_eq_right_or_swap :
    ∃ x y : Semigroup.LeftZeroSemigroup ℤ × Semigroup.RightZeroSemigroup ℤ,
      Semigroup.GreenL x y ∧ ¬ (x * y = y ∨ y * x = x) := by
  let hRB : Semigroup.IsRectangularBand
      (Semigroup.LeftZeroSemigroup ℤ × Semigroup.RightZeroSemigroup ℤ) :=
    Semigroup.isRectangularBand_prod
      (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup ℤ)
      (Semigroup.RightZeroSemigroup.isRightZeroSemigroup ℤ)
  let x : Semigroup.LeftZeroSemigroup ℤ × Semigroup.RightZeroSemigroup ℤ := (⟨1⟩, ⟨0⟩)
  let y : Semigroup.LeftZeroSemigroup ℤ × Semigroup.RightZeroSemigroup ℤ := (⟨2⟩, ⟨0⟩)
  refine ⟨x, y, (greenL_iff_of_isRectangularBand hRB x y).mpr rfl, ?_⟩
  rintro (h1 | h2)
  · have hval := congrArg (fun p ↦ p.1.val) h1
    change (1 : ℤ) = 2 at hval
    omega
  · have hval := congrArg (fun p ↦ p.1.val) h2
    change (2 : ℤ) = 1 at hval
    omega

/-- Literal universal negation of `\label{def:sim}` (`main.tex:395`) on the rectangular band of
endomorphisms of `CofreeDagger (SingleObj (Multiplicative ℤ))`. -/
theorem erratum_not_forall_greenL_iff_mul_eq_right_or_swap :
    ¬ ∀ x y : (⟨SingleObj.star (Multiplicative ℤ)⟩ :
        CofreeDagger (SingleObj (Multiplicative ℤ))) ⟶
        ⟨SingleObj.star (Multiplicative ℤ)⟩,
      (Semigroup.GreenL x y ↔ x * y = y ∨ y * x = x) := by
  intro hall
  obtain ⟨x, y, hdisj, hnot⟩ := erratum_greenL_not_iff_mul_eq_right_or_swap
  exact hnot ((hall x y).mpr hdisj)

end Erratum1Witness

/-! ### 2. Erratum 2 (`main.tex:647`): Explicit Formula for `D_B : C[C[B]] → C[B]` -/

/-- The literal functor formula `((f, g), (h, k)) ↦ (f, k)` from `main.tex:647`, well-typed on
`B := SingleObj (Multiplicative ℤ)` because all objects coincide and `Multiplicative ℤ` is
commutative. -/
@[expose]
def literalCofreeDBFunctor :
    CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ))) ⥤
      CofreeDagger (SingleObj (Multiplicative ℤ)) where
  obj X := X.as
  map p := ⟨p.fst.fst, p.snd.snd⟩
  map_id _ := by ext <;> rfl
  map_comp p q := by
    ext
    · rfl
    · let a : Multiplicative ℤ := p.snd.snd
      let b : Multiplicative ℤ := q.snd.snd
      change b * a = a * b
      exact mul_comm b a

/-- Object action of `literalCofreeDBFunctor`. -/
@[simp, grind =]
theorem literalCofreeDBFunctor_obj
    (X : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ)))) :
    literalCofreeDBFunctor.obj X = X.as := by rfl

/-- Morphism action of `literalCofreeDBFunctor`. -/
@[simp, grind =]
theorem literalCofreeDBFunctor_map
    {X Y : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ)))} (p : X ⟶ Y) :
    literalCofreeDBFunctor.map p = ⟨p.fst.fst, p.snd.snd⟩ := by rfl

/-- The repaired formula `CofreeDagger.map (CofreeDagger.proj B)` sending
`((f, g), (h, k)) ↦ (f, h)` for any category `B`. -/
@[expose]
def sharpCofreeDBFunctor (B : Type u) [Category.{v} B] :
    CofreeDagger (CofreeDagger B) ⥤ CofreeDagger B :=
  CofreeDagger.map (CofreeDagger.proj B)

/-- Definitional formula for `sharpCofreeDBFunctor`. -/
theorem sharpCofreeDBFunctor_def (B : Type u) [Category.{v} B] :
    sharpCofreeDBFunctor B = CofreeDagger.map (CofreeDagger.proj B) := by rfl

/-- Object action of `sharpCofreeDBFunctor`. -/
@[simp, grind =]
theorem sharpCofreeDBFunctor_obj {B : Type u} [Category.{v} B]
    (X : CofreeDagger (CofreeDagger B)) :
    (sharpCofreeDBFunctor B).obj X = X.as := by rfl

/-- Morphism action of `sharpCofreeDBFunctor`: `((f, g), (h, k)) ↦ (f, h)`. -/
@[simp, grind =]
theorem sharpCofreeDBFunctor_map {B : Type u} [Category.{v} B]
    {X Y : CofreeDagger (CofreeDagger B)} (p : X ⟶ Y) :
    (sharpCofreeDBFunctor B).map p = ⟨p.fst.fst, p.snd.fst⟩ := by rfl

/-- Refutation of the dagger-functor property for the literal `main.tex:647` formula
`((f, g), (h, k)) ↦ (f, k)`: it fails to preserve `(·†)`. -/
theorem erratum_literalCofreeDB_not_isDagger :
    ¬ literalCofreeDBFunctor.IsDagger ∧
      ∃ (X Y : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ)))) (p : X ⟶ Y),
        literalCofreeDBFunctor.map (p†) ≠ (literalCofreeDBFunctor.map p)† := by
  let X₀ : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ))) :=
    ⟨⟨SingleObj.star (Multiplicative ℤ)⟩⟩
  let p : X₀ ⟶ X₀ :=
    ⟨⟨Multiplicative.ofAdd (1 : ℤ), 𝟙 X₀.as.as⟩, ⟨𝟙 X₀.as.as, 𝟙 X₀.as.as⟩⟩
  have hneq : literalCofreeDBFunctor.map (p†) ≠ (literalCofreeDBFunctor.map p)† := by
    intro h
    have hval := congrArg (fun q ↦ Multiplicative.toAdd q.snd) h
    change (0 : ℤ) = 1 at hval
    omega
  exact ⟨fun hdag ↦ hneq (hdag.map_dagger p), X₀, X₀, p, hneq⟩

/-- The literal `main.tex:647` functor fails to be a `C`-algebra structure on
`CofreeDagger (SingleObj (Multiplicative ℤ))` (failing both `IsDagger` and the unit law). -/
theorem erratum_literalCofreeDB_not_isCAlgebraStr :
    ¬ IsCAlgebraStr literalCofreeDBFunctor ∧
      CofreeDagger.lift (𝟭 (CofreeDagger (SingleObj (Multiplicative ℤ)))) ⋙
        literalCofreeDBFunctor ≠ 𝟭 (CofreeDagger (SingleObj (Multiplicative ℤ))) := by
  have hunit :
      CofreeDagger.lift (𝟭 (CofreeDagger (SingleObj (Multiplicative ℤ)))) ⋙
        literalCofreeDBFunctor ≠ 𝟭 (CofreeDagger (SingleObj (Multiplicative ℤ))) := by
    intro h
    let X₀ : CofreeDagger (SingleObj (Multiplicative ℤ)) :=
      ⟨SingleObj.star (Multiplicative ℤ)⟩
    let q : X₀ ⟶ X₀ := ⟨𝟙 X₀.as, Multiplicative.ofAdd (1 : ℤ)⟩
    have hq := Functor.congr_hom h q
    have hval := congrArg (fun r ↦ Multiplicative.toAdd r.snd) hq
    change (0 : ℤ) = 1 at hval
    omega
  exact ⟨fun hstr ↦ erratum_literalCofreeDB_not_isDagger.1 (isCAlgebraStr_iff.mp hstr).1, hunit⟩

/-- The literal `main.tex:647` formula differs from the repaired functor `sharpCofreeDBFunctor`
at a concrete morphism `p : X₀ ⟶ X₀`. -/
theorem erratum_literalCofreeDB_ne_sharp :
    literalCofreeDBFunctor ≠ sharpCofreeDBFunctor (SingleObj (Multiplicative ℤ)) ∧
      ∃ (X Y : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ)))) (p : X ⟶ Y),
        literalCofreeDBFunctor.map p ≠
          (sharpCofreeDBFunctor (SingleObj (Multiplicative ℤ))).map p := by
  let X₀ : CofreeDagger (CofreeDagger (SingleObj (Multiplicative ℤ))) :=
    ⟨⟨SingleObj.star (Multiplicative ℤ)⟩⟩
  let p : X₀ ⟶ X₀ :=
    ⟨⟨𝟙 X₀.as.as, 𝟙 X₀.as.as⟩, ⟨Multiplicative.ofAdd (1 : ℤ), 𝟙 X₀.as.as⟩⟩
  have hneq :
      literalCofreeDBFunctor.map p ≠
        (sharpCofreeDBFunctor (SingleObj (Multiplicative ℤ))).map p := by
    intro h
    have hval := congrArg (fun q ↦ Multiplicative.toAdd q.snd) h
    change (0 : ℤ) = 1 at hval
    omega
  exact ⟨fun h ↦ hneq (Functor.congr_hom h p), X₀, X₀, p, hneq⟩

/-- Under a `StarMul` dagger on `SingleObj (Multiplicative ℤ)`, the literal `main.tex:647`
formula differs from `(DaggerCat.cofreeMonad.μ.app (DaggerCat.of _)).toFunctor`, whereas
`sharpCofreeDBFunctor` equals it. -/
theorem erratum_literalCofreeDB_ne_cofreeMonad_mu :
    let _ : StarMul (Multiplicative ℤ) :=
      { star := id, star_involutive := fun _ ↦ rfl, star_mul := fun _ _ ↦ mul_comm _ _ }
    let _ : DaggerCategory (SingleObj (Multiplicative ℤ)) :=
      DaggerCategory.ofStarMonoid (Multiplicative ℤ)
    literalCofreeDBFunctor ≠
        (DaggerCat.cofreeMonad.μ.app
          (DaggerCat.of (SingleObj (Multiplicative ℤ)))).toFunctor ∧
      sharpCofreeDBFunctor (SingleObj (Multiplicative ℤ)) =
        (DaggerCat.cofreeMonad.μ.app
          (DaggerCat.of (SingleObj (Multiplicative ℤ)))).toFunctor := by
  dsimp only
  let _ : StarMul (Multiplicative ℤ) :=
    { star := id, star_involutive := fun _ ↦ rfl, star_mul := fun _ _ ↦ mul_comm _ _ }
  let _ : DaggerCategory (SingleObj (Multiplicative ℤ)) :=
    DaggerCategory.ofStarMonoid (Multiplicative ℤ)
  have hsharp :
      sharpCofreeDBFunctor (SingleObj (Multiplicative ℤ)) =
        (DaggerCat.cofreeMonad.μ.app (DaggerCat.of (SingleObj (Multiplicative ℤ)))).toFunctor :=
    (DaggerCat.cofreeMonad_μ_app_toFunctor (DaggerCat.of (SingleObj (Multiplicative ℤ)))).symm
  exact ⟨fun h ↦ erratum_literalCofreeDB_ne_sharp.1 (h.trans hsharp.symm), hsharp⟩

/-- Sharp repair for `main.tex:647`: `sharpCofreeDBFunctor B` is a dagger functor. -/
instance sharpCofreeDBFunctor_isDagger (B : Type u) [Category.{v} B] :
    (sharpCofreeDBFunctor B).IsDagger :=
  CofreeDagger.map_isDagger (CofreeDagger.proj B)

/-- Sharp repair for `main.tex:647`: `sharpCofreeDBFunctor B` satisfies the defining equation
`D_B ⋙ proj B = proj (CofreeDagger B) ⋙ proj B`. -/
theorem sharpCofreeDBFunctor_comp_proj (B : Type u) [Category.{v} B] :
    sharpCofreeDBFunctor B ⋙ CofreeDagger.proj B =
      CofreeDagger.proj (CofreeDagger B) ⋙ CofreeDagger.proj B :=
  CofreeDagger.map_comp_proj (CofreeDagger.proj B)

/-- Sharp repair for `main.tex:647`: `sharpCofreeDBFunctor B` is the unique dagger lift of
`CofreeDagger.proj (CofreeDagger B) ⋙ CofreeDagger.proj B`. -/
theorem sharpCofreeDBFunctor_eq_lift (B : Type u) [Category.{v} B] :
    sharpCofreeDBFunctor B =
      CofreeDagger.lift (CofreeDagger.proj (CofreeDagger B) ⋙ CofreeDagger.proj B) :=
  CofreeDagger.map_eq_lift (CofreeDagger.proj B)

/-- Sharp repair for `main.tex:647`: `sharpCofreeDBFunctor B` equips `CofreeDagger B` with a
`C`-algebra structure (`IsCAlgebraStr`). -/
theorem sharpCofreeDBFunctor_isCAlgebraStr (B : Type u) [Category.{v} B] :
    IsCAlgebraStr (sharpCofreeDBFunctor B) := by
  rw [isCAlgebraStr_iff]
  refine ⟨sharpCofreeDBFunctor_isDagger B, ?_, ?_⟩
  · refine Functor.hext (fun _ ↦ rfl) fun X Y p ↦ heq_of_eq <| by
      apply CofreeDagger.hom_ext <;> rfl
  · rw [sharpCofreeDBFunctor_def]
    calc
      CofreeDagger.map (CofreeDagger.proj (CofreeDagger B)) ⋙
          CofreeDagger.map (CofreeDagger.proj B) =
        CofreeDagger.map (CofreeDagger.proj (CofreeDagger B) ⋙ CofreeDagger.proj B) :=
        (CofreeDagger.map_comp _ _).symm
      _ = CofreeDagger.map (CofreeDagger.map (CofreeDagger.proj B) ⋙ CofreeDagger.proj B) := by
        rw [CofreeDagger.map_comp_proj]
      _ = CofreeDagger.map (CofreeDagger.map (CofreeDagger.proj B)) ⋙
          CofreeDagger.map (CofreeDagger.proj B) :=
        CofreeDagger.map_comp _ _

/-! ### 3. Erratum 3 (`main.tex:787`): Comparison Functor `CAT → C-ALG` is Neither Full Nor
Faithful -/

/-- Comparison functor `Cat.{v, u} ⥤ CAlgDaggerCat.{v, u}` induced by the adjunction
`DaggerCat.forgetToCat ⊣ Cat.cofreeDagger`. -/
@[expose]
def cofreeComparison : Cat.{v, u} ⥤ CAlgDaggerCat.{v, u} where
  obj B := ⟨(Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).obj B⟩
  map F := (Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).map F
  map_id B :=
    CAlgDaggerCat.hom_ext
      (congrArg Monad.Algebra.Hom.f
        ((Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).map_id B))
  map_comp F G :=
    CAlgDaggerCat.hom_ext
      (congrArg Monad.Algebra.Hom.f
        ((Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).map_comp F G))

/-- Underlying dagger category of `cofreeComparison.obj B`. -/
@[simp]
theorem cofreeComparison_obj_A (B : Cat.{v, u}) :
    (cofreeComparison.obj B).A = DaggerCat.of (CofreeDagger B) := by rfl

/-- Underlying structure functor of `cofreeComparison.obj B`. -/
@[simp]
theorem cofreeComparison_obj_a_toFunctor (B : Cat.{v, u}) :
    (cofreeComparison.obj B).a.toFunctor = CofreeDagger.map (CofreeDagger.proj B) := by rfl

/-- Underlying functor of `cofreeComparison.map F`. -/
@[simp]
theorem cofreeComparison_map_f_toFunctor {B₁ B₂ : Cat.{v, u}} (F : B₁ ⟶ B₂) :
    (cofreeComparison.map F).f.toFunctor = CofreeDagger.map F.toFunctor := by rfl

section Erratum3

attribute [local instance] CategoryTheory.uliftCategory

/-- Explicit isomorphism in `CAlgDaggerCat.{v, u}` between universe-lifted `Fin 2` and
`Discrete (Fin 2)` under `cofreeComparison.{v, u}`, sending `⟨⟨i⟩⟩ ↦ ⟨⟨Discrete.mk i⟩⟩`. -/
@[expose]
def comparisonNotFullIso :
    cofreeComparison.{v, u}.obj (Cat.of (ULiftHom.{v} (ULift.{u} (Fin 2)))) ≅
      cofreeComparison.{v, u}.obj
        (Cat.of (ULiftHom.{v} (ULift.{u} (Discrete (Fin 2))))) where
  hom :=
    { f := show DaggerCat.of (CofreeDagger (ULiftHom.{v} (ULift.{u} (Fin 2)))) ⟶
          DaggerCat.of (CofreeDagger (ULiftHom.{v} (ULift.{u} (Discrete (Fin 2))))) from
        DaggerCat.Hom.ofFunctor
          { obj := fun X ↦ ⟨ULiftHom.objUp ⟨Discrete.mk X.as.objDown.down⟩⟩
            map := fun p ↦
              ⟨⟨Discrete.eqToHom (le_antisymm p.fst.down.le p.snd.down.le)⟩,
                ⟨Discrete.eqToHom (le_antisymm p.snd.down.le p.fst.down.le)⟩⟩
            map_id := fun _ ↦ by
              apply CofreeDagger.hom_ext <;> apply ULift.ext <;> apply Discrete.hom_eq
            map_comp := fun _ _ ↦ by
              apply CofreeDagger.hom_ext <;> apply ULift.ext <;> apply Discrete.hom_eq }
          ⟨fun _ ↦ by apply CofreeDagger.hom_ext <;> apply ULift.ext <;> apply Discrete.hom_eq⟩
      h := by
        apply DaggerCat.ext
        refine Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq <| by
          apply CofreeDagger.hom_ext <;> apply ULift.ext <;> apply Discrete.hom_eq }
  inv :=
    { f := show DaggerCat.of (CofreeDagger (ULiftHom.{v} (ULift.{u} (Discrete (Fin 2))))) ⟶
          DaggerCat.of (CofreeDagger (ULiftHom.{v} (ULift.{u} (Fin 2)))) from
        DaggerCat.Hom.ofFunctor
          { obj := fun X ↦ ⟨ULiftHom.objUp ⟨X.as.objDown.down.as⟩⟩
            map := fun {X Y} p ↦
              ⟨⟨(eqToHom (Discrete.eq_of_hom
                  (p.fst.down : X.as.objDown.down ⟶ Y.as.objDown.down)) :
                  X.as.objDown.down.as ⟶ Y.as.objDown.down.as)⟩,
                ⟨(eqToHom (Discrete.eq_of_hom
                  (p.snd.down : Y.as.objDown.down ⟶ X.as.objDown.down)) :
                  Y.as.objDown.down.as ⟶ X.as.objDown.down.as)⟩⟩
            map_id := fun _ ↦ by
              have hsub : ∀ {a b : Fin 2} (f g : a ⟶ b), f = g := fun _ _ ↦ Subsingleton.elim _ _
              apply CofreeDagger.hom_ext <;> apply ULift.ext <;> exact hsub _ _
            map_comp := fun _ _ ↦ by
              have hsub : ∀ {a b : Fin 2} (f g : a ⟶ b), f = g := fun _ _ ↦ Subsingleton.elim _ _
              apply CofreeDagger.hom_ext <;> apply ULift.ext <;> exact hsub _ _ }
          ⟨fun _ ↦ by
            have hsub : ∀ {a b : Fin 2} (f g : a ⟶ b), f = g := fun _ _ ↦ Subsingleton.elim _ _
            apply CofreeDagger.hom_ext <;> apply ULift.ext <;> exact hsub _ _⟩
      h := by
        apply DaggerCat.ext
        have hsub : ∀ {a b : Fin 2} (f g : a ⟶ b), f = g := fun _ _ ↦ Subsingleton.elim _ _
        refine Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq <| by
          apply CofreeDagger.hom_ext <;> apply ULift.ext <;> exact hsub _ _ }
  hom_inv_id := by
    apply CAlgDaggerCat.hom_ext
    apply DaggerCat.ext
    have hsub : ∀ {a b : Fin 2} (f g : a ⟶ b), f = g := fun _ _ ↦ Subsingleton.elim _ _
    refine Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq <| by
      apply CofreeDagger.hom_ext <;> apply ULift.ext <;> exact hsub _ _
  inv_hom_id := by
    apply CAlgDaggerCat.hom_ext
    apply DaggerCat.ext
    refine Functor.hext (fun ⟨⟨_⟩⟩ ↦ rfl) fun _ _ _ ↦ heq_of_eq <| by
      apply CofreeDagger.hom_ext <;> apply ULift.ext <;> apply Discrete.hom_eq

/-- Forward object action of `comparisonNotFullIso` on underlying `CofreeDagger` objects. -/
theorem comparisonNotFullIso_hom_f_obj
    (X : CofreeDagger (ULiftHom.{v} (ULift.{u} (Fin 2)))) :
    comparisonNotFullIso.{v, u}.hom.f.toFunctor.obj X =
      ⟨ULiftHom.objUp ⟨Discrete.mk X.as.objDown.down⟩⟩ := by rfl

private def finTwoObj (i : Fin 2) : ULiftHom.{v} (ULift.{u} (Fin 2)) :=
  ULiftHom.objUp ⟨i⟩

private def discFinTwoObj (i : Fin 2) : ULiftHom.{v} (ULift.{u} (Discrete (Fin 2))) :=
  ULiftHom.objUp ⟨Discrete.mk i⟩

/-- Refutation of fullness in `main.tex:787`: `cofreeComparison.{v, u}` is not full, because
`comparisonNotFullIso.hom` does not lie in its image (`Fin 2` has a morphism `0 ⟶ 1` whereas
`Discrete (Fin 2)` has none between `Discrete.mk 0` and `Discrete.mk 1`). -/
theorem erratum_comparison_not_full : ¬ cofreeComparison.{v, u}.Full := by
  intro hfull
  obtain ⟨F, hF⟩ := hfull.map_surjective comparisonNotFullIso.{v, u}.hom
  have hfun : CofreeDagger.map F.toFunctor = comparisonNotFullIso.{v, u}.hom.f.toFunctor :=
    (cofreeComparison_map_f_toFunctor F).symm.trans
      (congrArg (fun α ↦ α.f.toFunctor) hF)
  have h0_obj := Functor.congr_obj hfun ⟨finTwoObj.{v, u} 0⟩
  simp only [CofreeDagger.map_obj] at h0_obj
  have h1_obj := Functor.congr_obj hfun ⟨finTwoObj.{v, u} 1⟩
  simp only [CofreeDagger.map_obj] at h1_obj
  have h0 : F.toFunctor.obj (finTwoObj.{v, u} 0) = discFinTwoObj.{v, u} 0 :=
    congrArg CofreeDagger.as h0_obj
  have h1 : F.toFunctor.obj (finTwoObj.{v, u} 1) = discFinTwoObj.{v, u} 1 :=
    congrArg CofreeDagger.as h1_obj
  let f₀₁ : finTwoObj.{v, u} 0 ⟶ finTwoObj.{v, u} 1 := ⟨homOfLE (by decide)⟩
  have hm : discFinTwoObj.{v, u} 0 ⟶ discFinTwoObj.{v, u} 1 :=
    eqToHom h0.symm ≫ F.toFunctor.map f₀₁ ≫ eqToHom h1
  have heq : (0 : Fin 2) = 1 := Discrete.eq_of_hom hm.down
  exact absurd heq (by decide)

/-- The Mathlib monad comparison functor `Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}`
is likewise not full. -/
theorem erratum_monadComparison_not_full :
    ¬ (Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).Full := by
  intro hfull
  obtain ⟨F, hF⟩ := hfull.map_surjective
    (comparisonNotFullIso.{v, u}.hom :
      (Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).obj
          (Cat.of (ULiftHom.{v} (ULift.{u} (Fin 2)))) ⟶
        (Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).obj
          (Cat.of (ULiftHom.{v} (ULift.{u} (Discrete (Fin 2))))))
  have hfun : CofreeDagger.map F.toFunctor = comparisonNotFullIso.{v, u}.hom.f.toFunctor :=
    congrArg (fun α ↦ α.f.toFunctor) hF
  have h0_obj := Functor.congr_obj hfun ⟨finTwoObj.{v, u} 0⟩
  simp only [CofreeDagger.map_obj] at h0_obj
  have h1_obj := Functor.congr_obj hfun ⟨finTwoObj.{v, u} 1⟩
  simp only [CofreeDagger.map_obj] at h1_obj
  have h0 : F.toFunctor.obj (finTwoObj.{v, u} 0) = discFinTwoObj.{v, u} 0 :=
    congrArg CofreeDagger.as h0_obj
  have h1 : F.toFunctor.obj (finTwoObj.{v, u} 1) = discFinTwoObj.{v, u} 1 :=
    congrArg CofreeDagger.as h1_obj
  let f₀₁ : finTwoObj.{v, u} 0 ⟶ finTwoObj.{v, u} 1 := ⟨homOfLE (by decide)⟩
  have hm : discFinTwoObj.{v, u} 0 ⟶ discFinTwoObj.{v, u} 1 :=
    eqToHom h0.symm ≫ F.toFunctor.map f₀₁ ≫ eqToHom h1
  have heq : (0 : Fin 2) = 1 := Discrete.eq_of_hom hm.down
  exact absurd heq (by decide)

private def finTwoToIntConst :
    Cat.of (ULiftHom.{v} (ULift.{u} (Fin 2))) ⟶
      Cat.of (ULiftHom.{v} (ULift.{u} (SingleObj (Multiplicative ℤ)))) :=
  Functor.toCatHom
    { obj := fun _ ↦ ULiftHom.objUp ⟨SingleObj.star (Multiplicative ℤ)⟩
      map := fun _ ↦ ⟨(1 : Multiplicative ℤ)⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ ULift.ext (mul_one (1 : Multiplicative ℤ)).symm }

private def finTwoToIntGen :
    Cat.of (ULiftHom.{v} (ULift.{u} (Fin 2))) ⟶
      Cat.of (ULiftHom.{v} (ULift.{u} (SingleObj (Multiplicative ℤ)))) :=
  Functor.toCatHom
    { obj := fun _ ↦ ULiftHom.objUp ⟨SingleObj.star (Multiplicative ℤ)⟩
      map := fun {i j : ULiftHom.{v} (ULift.{u} (Fin 2))} _ ↦
        ⟨if i.objDown.down = j.objDown.down then (1 : Multiplicative ℤ)
          else Multiplicative.ofAdd (1 : ℤ)⟩
      map_id := fun i ↦ ULift.ext (by simp; rfl)
      map_comp := fun {i j k : ULiftHom.{v} (ULift.{u} (Fin 2))} f g ↦ by
        apply ULift.ext
        have hij : i.objDown.down ≤ j.objDown.down := f.down.le
        have hjk : j.objDown.down ≤ k.objDown.down := g.down.le
        rcases Fin.exists_fin_two.mp ⟨i.objDown.down, rfl⟩ with hi | hi <;>
          rcases Fin.exists_fin_two.mp ⟨j.objDown.down, rfl⟩ with hj | hj <;>
          rcases Fin.exists_fin_two.mp ⟨k.objDown.down, rfl⟩ with hk | hk <;>
          simp_all <;> rfl }

private theorem singleObj_eqToHom_conj_down
    {a b c d : ULiftHom.{v} (ULift.{u} (SingleObj (Multiplicative ℤ)))}
    (p : a = b) (q : c = d) (x : b ⟶ c) :
    (eqToHom p ≫ x ≫ eqToHom q).down = x.down := by
  cases p; cases q; simp

/-- Confirmation of non-faithfulness in `main.tex:787`: `cofreeComparison.{v, u}` is not
faithful, as two distinct functors between universe-lifted `Fin 2` and
`SingleObj (Multiplicative ℤ)` agree on `CofreeDagger` (where all hom-sets with distinct objects
are empty). -/
theorem comparison_not_faithful : ¬ cofreeComparison.{v, u}.Faithful := by
  intro hfaith
  have heq_map : cofreeComparison.{v, u}.map finTwoToIntConst.{v, u} =
      cofreeComparison.{v, u}.map finTwoToIntGen.{v, u} := by
    apply CAlgDaggerCat.hom_ext
    apply DaggerCat.ext
    refine Functor.hext (fun _ ↦ rfl) fun
        (X Y : CofreeDagger (ULiftHom.{v} (ULift.{u} (Fin 2)))) (p : X ⟶ Y) ↦
        heq_of_eq <| by
      have hxy : X.as.objDown.down = Y.as.objDown.down := le_antisymm p.fst.down.le p.snd.down.le
      apply CofreeDagger.hom_ext <;> apply ULift.ext
      · change (1 : Multiplicative ℤ) =
          if X.as.objDown.down = Y.as.objDown.down then 1 else Multiplicative.ofAdd (1 : ℤ)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h)]
      · change (1 : Multiplicative ℤ) =
          if Y.as.objDown.down = X.as.objDown.down then 1 else Multiplicative.ofAdd (1 : ℤ)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy.symm h)]
  have heq : finTwoToIntConst.{v, u} = finTwoToIntGen.{v, u} := hfaith.map_injective heq_map
  let f₀₁ : finTwoObj.{v, u} 0 ⟶ finTwoObj.{v, u} 1 := ⟨homOfLE (by decide)⟩
  have hmap := Functor.congr_hom (congrArg Cat.Hom.toFunctor heq) f₀₁
  have hdown := (congrArg ULift.down hmap).trans (singleObj_eqToHom_conj_down _ _ _)
  have hval := congrArg Multiplicative.toAdd hdown
  simp [finTwoToIntConst, finTwoToIntGen, finTwoObj] at hval

/-- The Mathlib monad comparison functor `Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}`
is likewise not faithful. -/
theorem monadComparison_not_faithful :
    ¬ (Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).Faithful := by
  intro hfaith
  have heq_map :
      (Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).map finTwoToIntConst.{v, u} =
        (Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}).map finTwoToIntGen.{v, u} := by
    apply Monad.Algebra.Hom.ext
    apply DaggerCat.ext
    refine Functor.hext (fun _ ↦ rfl) fun
        (X Y : CofreeDagger (ULiftHom.{v} (ULift.{u} (Fin 2)))) (p : X ⟶ Y) ↦
        heq_of_eq <| by
      have hxy : X.as.objDown.down = Y.as.objDown.down := le_antisymm p.fst.down.le p.snd.down.le
      apply CofreeDagger.hom_ext <;> apply ULift.ext
      · change (1 : Multiplicative ℤ) =
          if X.as.objDown.down = Y.as.objDown.down then 1 else Multiplicative.ofAdd (1 : ℤ)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h)]
      · change (1 : Multiplicative ℤ) =
          if Y.as.objDown.down = X.as.objDown.down then 1 else Multiplicative.ofAdd (1 : ℤ)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy.symm h)]
  have heq : finTwoToIntConst.{v, u} = finTwoToIntGen.{v, u} := hfaith.map_injective heq_map
  let f₀₁ : finTwoObj.{v, u} 0 ⟶ finTwoObj.{v, u} 1 := ⟨homOfLE (by decide)⟩
  have hmap := Functor.congr_hom (congrArg Cat.Hom.toFunctor heq) f₀₁
  have hdown := (congrArg ULift.down hmap).trans (singleObj_eqToHom_conj_down _ _ _)
  have hval := congrArg Multiplicative.toAdd hdown
  simp [finTwoToIntConst, finTwoToIntGen, finTwoObj] at hval

end Erratum3

/-! ### 4. Erratum 4 (`main.tex:1289–1292`): Zigzag Functor Need Not Preserve `decomp` -/

section Erratum4Witness

private def finTwoToDiscreteUnit : Fin 2 ⥤ Discrete Unit where
  obj _ := Discrete.mk ()
  map _ := 𝟙 (Discrete.mk ())

/-- Zigzag dagger functor `ZigzagDagger (Fin 2) ⥤ ZigzagDagger (Discrete Unit)` collapsing all
morphisms of `Fin 2` to identities in the terminal category `Discrete Unit`. -/
def zigzagCollapseFunctor : ZigzagDagger (Fin 2) ⥤ ZigzagDagger (Discrete Unit) :=
  ZigzagDagger.map finTwoToDiscreteUnit

/-- Definitional formula for `zigzagCollapseFunctor`. -/
private theorem zigzagCollapseFunctor_def :
    zigzagCollapseFunctor = ZigzagDagger.map finTwoToDiscreteUnit := by rfl

/-- Object action of `zigzagCollapseFunctor`. -/
@[simp]
theorem zigzagCollapseFunctor_obj (X : ZigzagDagger (Fin 2)) :
    zigzagCollapseFunctor.obj X = ZigzagDagger.mk (Discrete.mk ()) := by rfl

/-- `zigzagCollapseFunctor` is a dagger functor. -/
instance zigzagCollapseFunctor_isDagger : zigzagCollapseFunctor.IsDagger := by
  rw [zigzagCollapseFunctor_def]
  infer_instance

/-- `zigzagCollapseFunctor` preserves zig morphisms (`PreservesZig`). -/
instance zigzagCollapseFunctor_preservesZig : PreservesZig zigzagCollapseFunctor := by
  rw [zigzagCollapseFunctor_def]
  infer_instance

private theorem altZigzag_length_map {C : Type*} [Category C] {D : Type*} [Category D]
    (F : C ⥤ D) {X Y : C} (p : AltZigzag C X Y) : (p.map F).length = p.length := by
  induction p with
  | single _ _ => simp only [AltZigzag.map_single, AltZigzag.length_single]
  | cons _ _ _ ih => simp only [AltZigzag.map_cons, AltZigzag.length_cons, ih]

private theorem zigzagCollapseFunctor_map_incl (u : (0 : Fin 2) ⟶ (1 : Fin 2)) :
    zigzagCollapseFunctor.map ((ZigzagDagger.incl (Fin 2)).map u) =
      𝟙 (ZigzagDagger.mk (Discrete.mk ())) := by
  rw [zigzagCollapseFunctor_def]
  change (ZigzagDagger.map finTwoToDiscreteUnit).map (ZigzagDagger.homMk (.single u (𝟙 1))) = _
  rw [ZigzagDagger.map_homMk, ZigzagDagger.PreZigzag.map_single]
  have h1 : finTwoToDiscreteUnit.map u = 𝟙 (Discrete.mk ()) := rfl
  have h2 : finTwoToDiscreteUnit.map (𝟙 (1 : Fin 2)) = 𝟙 (Discrete.mk ()) := rfl
  rw [h1, h2]
  exact (ZigzagDagger.id_eq_homMk (ZigzagDagger.mk (Discrete.mk ()))).symm

/-- Counterexample showing a zigzag dagger functor need not preserve true zigs (`main.tex:1289`):
`zigzagCollapseFunctor` sends a true zig in `ZigzagDagger (Fin 2)` to an identity morphism. -/
theorem erratum_zigzagFunctor_not_preserves_isTrueZig :
    ∃ (X Y : ZigzagDagger (Fin 2)) (f : X ⟶ Y),
      ZigzagStructure.IsTrueZig f ∧ ¬ ZigzagStructure.IsTrueZig (zigzagCollapseFunctor.map f) := by
  let u : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)
  let f : ZigzagDagger.mk (0 : Fin 2) ⟶ ZigzagDagger.mk (1 : Fin 2) :=
    (ZigzagDagger.incl (Fin 2)).map u
  have hzig : ZigzagStructure.zig f := zigzagDaggerZig_incl_map u
  have hnzig : ¬ ZigzagStructure.zig (f†) := by
    change ¬ zigzagDaggerZig (((ZigzagDagger.incl (Fin 2)).map u)†)
    rw [zigzagDaggerZig_dagger_incl_map_iff, ZigzagDagger.isIdHom_iff]
    rintro ⟨h01, _⟩
    exact absurd h01 (by decide)
  have hmap_id : zigzagCollapseFunctor.map f = 𝟙 (ZigzagDagger.mk (Discrete.mk ())) :=
    zigzagCollapseFunctor_map_incl u
  refine ⟨ZigzagDagger.mk 0, ZigzagDagger.mk 1, f,
    ZigzagStructure.isTrueZig_iff.mpr ⟨hzig, hnzig⟩, fun htrue ↦ ?_⟩
  change ZigzagStructure.IsTrueZig (X := ZigzagDagger.mk (Discrete.mk ()))
    (Y := ZigzagDagger.mk (Discrete.mk ())) (zigzagCollapseFunctor.map f) at htrue
  rw [ZigzagStructure.isTrueZig_iff, hmap_id, DaggerCategory.dagger_id] at htrue
  exact htrue.2 htrue.1

/-- Refutation of equation `\label{eq:ZF=FZ}` (`main.tex:1291`): on the length-2 normal morphism
`φ = (z ≫ z†) ≫ (z ≫ z†)` in `ZigzagDagger (Fin 2)`, `zigzagCollapseFunctor` collapses its zigzag
decomposition from length `2` to length `1`, so
`ZigzagStructure.decomp (zigzagCollapseFunctor.map φ) ≠ (ZigzagStructure.decomp φ).map ...`. -/
theorem erratum_zigzagFunctor_decomp_ne_map :
    let u : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)
    let z : ZigzagDagger.mk (0 : Fin 2) ⟶ ZigzagDagger.mk 1 :=
      (ZigzagDagger.incl (Fin 2)).map u
    let φ : ZigzagDagger.mk (0 : Fin 2) ⟶ ZigzagDagger.mk (0 : Fin 2) := (z ≫ z†) ≫ (z ≫ z†)
    (ZigzagStructure.decomp φ).length = 2 ∧
      (ZigzagStructure.decomp (zigzagCollapseFunctor.map φ)).length = 1 ∧
      ZigzagStructure.decomp (zigzagCollapseFunctor.map φ) ≠
        (ZigzagStructure.decomp φ).map zigzagCollapseFunctor := by
  dsimp only
  let u : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)
  let z : ZigzagDagger.mk (0 : Fin 2) ⟶ ZigzagDagger.mk 1 :=
    (ZigzagDagger.incl (Fin 2)).map u
  let φ : ZigzagDagger.mk (0 : Fin 2) ⟶ ZigzagDagger.mk (0 : Fin 2) := (z ≫ z†) ≫ (z ≫ z†)
  let q : AltZigzag (ZigzagDagger (Fin 2)) (ZigzagDagger.mk 0) (ZigzagDagger.mk 0) :=
    .cons z (z†) (.single z (z†))
  have hzig : ZigzagStructure.zig z := zigzagDaggerZig_incl_map u
  have hnzig : ¬ ZigzagStructure.zig (z†) := by
    change ¬ zigzagDaggerZig (((ZigzagDagger.incl (Fin 2)).map u)†)
    rw [zigzagDaggerZig_dagger_incl_map_iff, ZigzagDagger.isIdHom_iff]
    rintro ⟨h01, _⟩
    exact absurd h01 (by decide)
  have hq_dec : q.IsZigzagDecomp ZigzagStructure.zig := by
    simp only [q, AltZigzag.isZigzagDecomp_cons, AltZigzag.headTrueZig_single,
      AltZigzag.isZigzagDecomp_single, DaggerCategory.dagger_dagger]
    exact ⟨hzig, ⟨hzig, hnzig⟩, ⟨hzig, hnzig⟩, hzig, hzig⟩
  have hq_val : q.compVal = φ := by
    simp only [q, AltZigzag.compVal_cons, AltZigzag.compVal_single, φ]
  have hdec_φ : ZigzagStructure.decomp φ = q :=
    (ZigzagStructure.decomp_unique hq_dec hq_val).symm
  have hlen_φ : (ZigzagStructure.decomp φ).length = 2 := by
    rw [hdec_φ]
    simp only [q, AltZigzag.length_cons, AltZigzag.length_single]
  have hmap_z : zigzagCollapseFunctor.map z = 𝟙 (ZigzagDagger.mk (Discrete.mk ())) :=
    zigzagCollapseFunctor_map_incl u
  have hmap_dag : zigzagCollapseFunctor.map (z†) = 𝟙 (ZigzagDagger.mk (Discrete.mk ())) := by
    rw [zigzagCollapseFunctor_isDagger.map_dagger, hmap_z]
    exact DaggerCategory.dagger_id (ZigzagDagger.mk (Discrete.mk ()))
  have hmap_φ : zigzagCollapseFunctor.map φ = 𝟙 (ZigzagDagger.mk (Discrete.mk ())) := by
    dsimp only [φ]
    rw [zigzagCollapseFunctor.map_comp, zigzagCollapseFunctor.map_comp, hmap_z, hmap_dag]
    change (𝟙 (ZigzagDagger.mk (Discrete.mk ())) ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _) = 𝟙 _
    simp only [Category.comp_id]
  have hdec_map : ZigzagStructure.decomp (zigzagCollapseFunctor.map φ) =
      AltZigzag.single (𝟙 (ZigzagDagger.mk (Discrete.mk ())))
        (𝟙 (ZigzagDagger.mk (Discrete.mk ()))) := by
    rw [hmap_φ]
    refine (ZigzagStructure.decomp_unique ?_ ?_).symm
    · rw [AltZigzag.isZigzagDecomp_single, DaggerCategory.dagger_id]
      exact ⟨ZigzagStructure.zig_id _, ZigzagStructure.zig_id _⟩
    · simp only [AltZigzag.compVal_single, Category.comp_id]
  have hlen_map : (ZigzagStructure.decomp (zigzagCollapseFunctor.map φ)).length = 1 := by
    rw [hdec_map]
    simp only [AltZigzag.length_single]
  refine ⟨hlen_φ, hlen_map, fun h ↦ ?_⟩
  have hlen := congrArg AltZigzag.length h
  rw [hlen_map, altZigzag_length_map, hlen_φ] at hlen
  exact absurd hlen (by decide)

/-- Existential refutation in `ZZDaggerCat.{0, 0}` of the claim (`\label{eq:ZF=FZ}`,
`main.tex:1291`) that every morphism in `ZZDaggerCat` preserves decomposition length. -/
theorem erratum_zigzagFunctor_not_preserves_decomp :
    ∃ (D₁ D₂ : ZZDaggerCat.{0, 0}) (F : D₁ ⟶ D₂) (X Y : D₁) (f : X ⟶ Y),
      (ZigzagStructure.decomp (F.toFunctor.map f)).length ≠ (ZigzagStructure.decomp f).length := by
  let u : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)
  let z : ZigzagDagger.mk (0 : Fin 2) ⟶ ZigzagDagger.mk 1 :=
    (ZigzagDagger.incl (Fin 2)).map u
  let φ : ZigzagDagger.mk (0 : Fin 2) ⟶ ZigzagDagger.mk (0 : Fin 2) := (z ≫ z†) ≫ (z ≫ z†)
  obtain ⟨h1, h2, _⟩ := erratum_zigzagFunctor_decomp_ne_map
  refine ⟨ZZDaggerCat.of (ZigzagDagger (Fin 2)),
    ZZDaggerCat.of (ZigzagDagger (Discrete Unit)),
    ZZDaggerCat.homOfFunctor zigzagCollapseFunctor,
    ZigzagDagger.mk 0, ZigzagDagger.mk 0, φ, ?_⟩
  change (ZigzagStructure.decomp (zigzagCollapseFunctor.map φ)).length ≠
    (ZigzagStructure.decomp φ).length
  rw [h1, h2]
  decide

end Erratum4Witness

end Papers.arxiv_2609_14285
