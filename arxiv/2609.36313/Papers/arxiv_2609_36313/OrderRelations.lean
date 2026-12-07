module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.LinearOrder.StrictOrder

/-!
# Order Relations, Cones, and Definable Binary Relations

This module formalizes Section 1.2 of Grzegorz Jagiella, *On canonicity of almost linear minimal
orders* (`arXiv:2609.36313v2`), under standard Lean axioms, covering bicomparability, strict
parts, incomparability, upper/lower/incomparable cones of binary relations, and definability
closure properties for binary relations.

## Main declarations

- `RelBicomparable`, `relBicomparable_def`, `relBicomparable_iff`, `RelBicomparable.symm`,
  `instSymmRelBicomparable`, `relBicomparable_refl`, `equivalence_relBicomparable`,
  `relBicomparableSetoid`: bicomparability `x ∼_P y` and its equivalence-relation properties.
- `RelStrictPart`, `relStrictPart_def`, `relStrictPart_iff`,
  `relStrictPart_iff_not_relBicomparable`, `isStrictOrder_relStrictPart`,
  `relStrictPart_eq_self`: strict part `x <_P y` of a binary relation.
- `RelIncomp`, `relIncomp_def`, `relIncomp_iff`, `relIncomp_refl`, `instReflRelIncomp`,
  `relIncomp_symm`, `instSymmRelIncomp`, `relIncomp_comm`, `relIncomp_relStrictPart_iff`,
  `relIncomp_relStrictPart_iff_relBicomparable`: incomparability `x ∥_R y`.
- `upperCone`, `lowerCone`, `incompSet`, `upperCone_union_lowerCone_union_incompSet`,
  `disjoint_upperCone_lowerCone`, `disjoint_upperCone_incompSet`,
  `disjoint_lowerCone_incompSet`: upper, lower, and incomparable cones and partition/disjointness.
- `DefinableRel₂`, `definableRel₂_def`, `definableRel₂_iff`, `definableRel₂_iff_definable`,
  `DefinableRel₂.mono`, `definableRel₂_eq`, `definableRel₂_lt`, `DefinableRel₂.and`,
  `DefinableRel₂.or`, `DefinableRel₂.not`, `DefinableRel₂.iff`, `DefinableRel₂.swap`,
  `DefinableRel₂.relBicomparable`, `DefinableRel₂.relStrictPart`, `DefinableRel₂.relIncomp`,
  `DefinableRel₂.definable₁_right`, `DefinableRel₂.definable₁_left`, `DefinableRel₂.upperCone`,
  `DefinableRel₂.lowerCone`, `DefinableRel₂.incompSet`, `definable₁_of_finite_subset`,
  `definable₁_of_finite`, `definable₁_of_compl_finite`, `definable₂_of_finite_subset`,
  `definable₂_of_finite`, `DefinableRel₂.map_expansion`: binary-relation definability and closure
  lemmas.

## Source correspondence

- Section 1.2 (`minimal2.tex`, lines 104–126): `RelBicomparable`, `RelStrictPart`, `RelIncomp`,
  `upperCone`, `lowerCone`, `incompSet`, `DefinableRel₂`, and their API lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language

/-! ### 1. Order and Preorder Relations and Cones -/

section OrderRelations

variable {M : Type*}

/-- The bicomparability relation `x ∼_P y` of a binary relation `P`, holding iff `P x y ∧ P y x`. -/
@[expose]
def RelBicomparable (P : M → M → Prop) (x y : M) : Prop :=
  P x y ∧ P y x

/-- Definitional unfolding of `RelBicomparable`. -/
theorem relBicomparable_def (P : M → M → Prop) (x y : M) :
    RelBicomparable P x y = (P x y ∧ P y x) := rfl

@[simp, grind =]
theorem relBicomparable_iff {P : M → M → Prop} {x y : M} :
    RelBicomparable P x y ↔ P x y ∧ P y x := Iff.rfl

/-- Symmetry of `RelBicomparable P` for any binary relation `P`. -/
theorem RelBicomparable.symm {P : M → M → Prop} {x y : M} (h : RelBicomparable P x y) :
    RelBicomparable P y x :=
  ⟨h.2, h.1⟩

/-- Symmetry instance for `RelBicomparable P`. -/
instance instSymmRelBicomparable (P : M → M → Prop) : Std.Symm (RelBicomparable P) :=
  ⟨fun _ _ h ↦ h.symm⟩

/-- Reflexivity of `RelBicomparable P` when `P` is reflexive. -/
theorem relBicomparable_refl (P : M → M → Prop) [Std.Refl P] (x : M) :
    RelBicomparable P x x :=
  ⟨refl x, refl x⟩

/-- For any preorder `P`, bicomparability `RelBicomparable P` is an equivalence relation. -/
theorem equivalence_relBicomparable (P : M → M → Prop) [IsPreorder M P] :
    Equivalence (RelBicomparable P) where
  refl x := ⟨refl x, refl x⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨_root_.trans h₁.1 h₂.1, _root_.trans h₂.2 h₁.2⟩

/-- `Setoid` of `P`-bicomparability for a preorder `P`. -/
@[expose, instance_reducible]
def relBicomparableSetoid (P : M → M → Prop) [IsPreorder M P] : Setoid M :=
  ⟨RelBicomparable P, equivalence_relBicomparable P⟩

/-- The strict part `x <_P y` of a binary relation `P`, holding iff `P x y ∧ ¬ P y x`. -/
@[expose]
def RelStrictPart (P : M → M → Prop) (x y : M) : Prop :=
  P x y ∧ ¬ P y x

/-- Definitional unfolding of `RelStrictPart`. -/
theorem relStrictPart_def (P : M → M → Prop) (x y : M) :
    RelStrictPart P x y = (P x y ∧ ¬ P y x) := rfl

@[simp, grind =]
theorem relStrictPart_iff {P : M → M → Prop} {x y : M} :
    RelStrictPart P x y ↔ P x y ∧ ¬ P y x := Iff.rfl

/-- Characterization of `RelStrictPart P` via non-bicomparability:
`RelStrictPart P x y ↔ P x y ∧ ¬ RelBicomparable P x y`. -/
theorem relStrictPart_iff_not_relBicomparable {P : M → M → Prop} {x y : M} :
    RelStrictPart P x y ↔ P x y ∧ ¬ RelBicomparable P x y :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun h ↦ h₂ h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun hyx ↦ h₂ ⟨h₁, hyx⟩⟩⟩

/-- When `P` is a preorder, its strict part `RelStrictPart P` is a strict partial order. -/
instance isStrictOrder_relStrictPart (P : M → M → Prop) [IsPreorder M P] :
    IsStrictOrder M (RelStrictPart P) where
  irrefl _ h := h.2 h.1
  trans _ _ _ h₁ h₂ := ⟨_root_.trans h₁.1 h₂.1, fun hzx ↦ h₁.2 (_root_.trans h₂.1 hzx)⟩

/-- When `R` is already a strict partial order, its strict part coincides with `R`. -/
@[simp]
theorem relStrictPart_eq_self (R : M → M → Prop) [IsStrictOrder M R] :
    RelStrictPart R = R := by
  ext x y
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, asymm h⟩⟩

/-- The incomparability relation `x ∥_R y` of a binary relation `R`, holding iff
`¬ (R x y ∨ R y x)`. -/
@[expose]
def RelIncomp (R : M → M → Prop) (x y : M) : Prop :=
  ¬ (R x y ∨ R y x)

/-- Definitional unfolding of `RelIncomp`. -/
theorem relIncomp_def (R : M → M → Prop) (x y : M) :
    RelIncomp R x y = ¬ (R x y ∨ R y x) := rfl

@[simp, grind =]
theorem relIncomp_iff {R : M → M → Prop} {x y : M} :
    RelIncomp R x y ↔ ¬ R x y ∧ ¬ R y x :=
  not_or

/-- Reflexivity of `RelIncomp R` for any irreflexive relation `R`. -/
theorem relIncomp_refl (R : M → M → Prop) [Std.Irrefl R] (x : M) :
    RelIncomp R x x :=
  relIncomp_iff.mpr ⟨irrefl x, irrefl x⟩

/-- Reflexivity instance for `RelIncomp R` when `R` is irreflexive. -/
instance instReflRelIncomp (R : M → M → Prop) [Std.Irrefl R] : Std.Refl (RelIncomp R) :=
  ⟨relIncomp_refl R⟩

/-- Symmetry of `RelIncomp R` for any binary relation `R`. -/
theorem relIncomp_symm {R : M → M → Prop} {x y : M} (h : RelIncomp R x y) :
    RelIncomp R y x :=
  relIncomp_iff.mpr ⟨(relIncomp_iff.mp h).2, (relIncomp_iff.mp h).1⟩

/-- Symmetry instance for `RelIncomp R`. -/
instance instSymmRelIncomp (R : M → M → Prop) : Std.Symm (RelIncomp R) :=
  ⟨fun _ _ ↦ relIncomp_symm⟩

/-- Symmetry equivalence `RelIncomp R x y ↔ RelIncomp R y x`. -/
theorem relIncomp_comm {R : M → M → Prop} {x y : M} :
    RelIncomp R x y ↔ RelIncomp R y x :=
  ⟨relIncomp_symm, relIncomp_symm⟩

/-- Incomparability for `RelStrictPart P` is the disjunction of `P`-incomparability and
`P`-bicomparability. -/
theorem relIncomp_relStrictPart_iff {P : M → M → Prop} {x y : M} :
    RelIncomp (RelStrictPart P) x y ↔ RelIncomp P x y ∨ RelBicomparable P x y := by
  simp only [relIncomp_iff, relStrictPart_iff, relBicomparable_iff]
  tauto

/-- When `P` is total, incomparability for `RelStrictPart P` coincides with `RelBicomparable P`. -/
theorem relIncomp_relStrictPart_iff_relBicomparable (P : M → M → Prop) [Std.Total P] {x y : M} :
    RelIncomp (RelStrictPart P) x y ↔ RelBicomparable P x y := by
  rw [relIncomp_relStrictPart_iff]
  refine ⟨fun h ↦ h.elim (fun hi ↦ ?_) id, Or.inr⟩
  rcases total_of P x y with hxy | hyx
  · exact ((relIncomp_iff.mp hi).1 hxy).elim
  · exact ((relIncomp_iff.mp hi).2 hyx).elim

/-- The upper cone `{x : M | R a x}` of `a : M` with respect to `R`. -/
@[expose]
def upperCone (R : M → M → Prop) (a : M) : Set M :=
  {x | R a x}

/-- Definitional unfolding of `upperCone`. -/
theorem upperCone_def (R : M → M → Prop) (a : M) :
    upperCone R a = {x | R a x} := rfl

@[simp, grind =]
theorem mem_upperCone_iff {R : M → M → Prop} {a x : M} :
    x ∈ upperCone R a ↔ R a x := Iff.rfl

/-- The lower cone `{x : M | R x a}` of `a : M` with respect to `R`. -/
@[expose]
def lowerCone (R : M → M → Prop) (a : M) : Set M :=
  {x | R x a}

/-- Definitional unfolding of `lowerCone`. -/
theorem lowerCone_def (R : M → M → Prop) (a : M) :
    lowerCone R a = {x | R x a} := rfl

@[simp, grind =]
theorem mem_lowerCone_iff {R : M → M → Prop} {a x : M} :
    x ∈ lowerCone R a ↔ R x a := Iff.rfl

/-- The incomparable set `{x : M | RelIncomp R x a}` of `a : M` with respect to `R`. -/
@[expose]
def incompSet (R : M → M → Prop) (a : M) : Set M :=
  {x | RelIncomp R x a}

/-- Definitional unfolding of `incompSet`. -/
theorem incompSet_def (R : M → M → Prop) (a : M) :
    incompSet R a = {x | RelIncomp R x a} := rfl

@[simp, grind =]
theorem mem_incompSet_iff {R : M → M → Prop} {a x : M} :
    x ∈ incompSet R a ↔ RelIncomp R x a := Iff.rfl

/-- For an irreflexive relation `R`, `a ∈ incompSet R a`. -/
theorem self_mem_incompSet (R : M → M → Prop) [Std.Irrefl R] (a : M) :
    a ∈ incompSet R a :=
  relIncomp_refl R a

/-- For any binary relation `R` and `a : M`, the upper cone, lower cone, and incomparable set of `a`
cover `M`. -/
theorem upperCone_union_lowerCone_union_incompSet (R : M → M → Prop) (a : M) :
    upperCone R a ∪ lowerCone R a ∪ incompSet R a = Set.univ := by
  ext x
  simp only [mem_union, mem_upperCone_iff, mem_lowerCone_iff, mem_incompSet_iff, relIncomp_iff,
    mem_univ, iff_true]
  tauto

/-- For an asymmetric relation `R` (in particular a strict order), `upperCone R a` and
`lowerCone R a` are disjoint. -/
theorem disjoint_upperCone_lowerCone (R : M → M → Prop) [Std.Asymm R] (a : M) :
    Disjoint (upperCone R a) (lowerCone R a) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ asymm h₁ h₂

/-- `upperCone R a` and `incompSet R a` are disjoint for any binary relation `R`. -/
theorem disjoint_upperCone_incompSet (R : M → M → Prop) (a : M) :
    Disjoint (upperCone R a) (incompSet R a) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (relIncomp_iff.mp h₂).2 h₁

/-- `lowerCone R a` and `incompSet R a` are disjoint for any binary relation `R`. -/
theorem disjoint_lowerCone_incompSet (R : M → M → Prop) (a : M) :
    Disjoint (lowerCone R a) (incompSet R a) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (relIncomp_iff.mp h₂).1 h₁

end OrderRelations

/-! ### 2. Definability of Binary Relations -/

section RelationDefinability

universe u v u' v' w

section BasicRelDefinability

variable {M : Type w}

/-- Definability of a binary relation `R : M → M → Prop` over a parameter set `A : Set M`,
defined as `A.Definable₂ L {p : M × M | R p.1 p.2}`. -/
@[expose]
def DefinableRel₂ (A : Set M) (L : Language.{u, v}) [L.Structure M] (R : M → M → Prop) : Prop :=
  A.Definable₂ L {p : M × M | R p.1 p.2}

/-- Definitional unfolding of `DefinableRel₂`. -/
theorem definableRel₂_def (A : Set M) (L : Language.{u, v}) [L.Structure M] (R : M → M → Prop) :
    DefinableRel₂ A L R = A.Definable₂ L {p : M × M | R p.1 p.2} := rfl

variable {L : Language.{u, v}} [L.Structure M]

/-- Propositional unfolding of `DefinableRel₂` to `Set.Definable₂`. -/
@[grind =]
theorem definableRel₂_iff {A : Set M} {R : M → M → Prop} :
    DefinableRel₂ A L R ↔ A.Definable₂ L {p : M × M | R p.1 p.2} := Iff.rfl

/-- Equivalence between `DefinableRel₂ A L R` and `Fin 2`-tuple definability
`A.Definable L {v : Fin 2 → M | R (v 0) (v 1)}`. -/
theorem definableRel₂_iff_definable {A : Set M} {R : M → M → Prop} :
    DefinableRel₂ A L R ↔ A.Definable L {v : Fin 2 → M | R (v 0) (v 1)} := Iff.rfl

/-- Parameter-set monotonicity for `DefinableRel₂`. -/
theorem DefinableRel₂.mono {A B : Set M} {R : M → M → Prop} (h : DefinableRel₂ A L R)
    (hAB : A ⊆ B) : DefinableRel₂ B L R :=
  Set.Definable.mono h hAB

/-- Equality on `M` is definable over any parameter set `A`. -/
theorem definableRel₂_eq (A : Set M) : DefinableRel₂ A L (· = ·) :=
  Definable.diagonal L A

/-- In any `StrictOrderedStructure`, `<` is definable over any parameter set `A`. -/
theorem definableRel₂_lt [Language.IsStrictOrdered L] [LT M] [L.StrictOrderedStructure M]
    (A : Set M) : DefinableRel₂ A L (· < ·) := by
  refine (Set.empty_definable_iff.mpr
    ⟨(Language.Term.var (Sum.inl 0)).bdLt (Language.Term.var (Sum.inl 1)), ?_⟩).mono
    (empty_subset A)
  ext v
  simp [Language.Formula.Realize]

/-- Conjunction of `A`-definable binary relations is `A`-definable. -/
theorem DefinableRel₂.and {A : Set M} {R S : M → M → Prop} (hR : DefinableRel₂ A L R)
    (hS : DefinableRel₂ A L S) : DefinableRel₂ A L (fun x y ↦ R x y ∧ S x y) :=
  hR.inter hS

/-- Disjunction of `A`-definable binary relations is `A`-definable. -/
theorem DefinableRel₂.or {A : Set M} {R S : M → M → Prop} (hR : DefinableRel₂ A L R)
    (hS : DefinableRel₂ A L S) : DefinableRel₂ A L (fun x y ↦ R x y ∨ S x y) :=
  hR.union hS

/-- Pointwise negation of an `A`-definable binary relation is `A`-definable. -/
theorem DefinableRel₂.not {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R) :
    DefinableRel₂ A L (fun x y ↦ ¬ R x y) :=
  hR.compl

/-- Bi-implication of `A`-definable binary relations is `A`-definable. -/
theorem DefinableRel₂.iff {A : Set M} {R S : M → M → Prop} (hR : DefinableRel₂ A L R)
    (hS : DefinableRel₂ A L S) : DefinableRel₂ A L (fun x y ↦ R x y ↔ S x y) := by
  have h : (fun x y ↦ R x y ↔ S x y) = fun x y ↦ (R x y ∧ S x y) ∨ (¬ R x y ∧ ¬ S x y) := by
    ext x y; tauto
  rw [h]
  exact (hR.and hS).or (hR.not.and hS.not)

/-- Swapping arguments preserves `DefinableRel₂`. -/
theorem DefinableRel₂.swap {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R) :
    DefinableRel₂ A L (Function.swap R) := by
  rw [definableRel₂_iff_definable] at hR ⊢
  have heq : {v : Fin 2 → M | Function.swap R (v 0) (v 1)} =
      (fun g : Fin 2 → M ↦ g ∘ ![1, 0]) ⁻¹' {v : Fin 2 → M | R (v 0) (v 1)} := by
    ext v
    simp [Function.swap]
  rw [heq]
  exact hR.preimage_comp ![1, 0]

/-- If `P` is `A`-definable, then `RelBicomparable P` is `A`-definable. -/
theorem DefinableRel₂.relBicomparable {A : Set M} {P : M → M → Prop} (hP : DefinableRel₂ A L P) :
    DefinableRel₂ A L (RelBicomparable P) :=
  hP.and hP.swap

/-- If `P` is `A`-definable, then `RelStrictPart P` is `A`-definable. -/
theorem DefinableRel₂.relStrictPart {A : Set M} {P : M → M → Prop} (hP : DefinableRel₂ A L P) :
    DefinableRel₂ A L (RelStrictPart P) :=
  hP.and hP.swap.not

/-- If `R` is `A`-definable, then `RelIncomp R` is `A`-definable. -/
theorem DefinableRel₂.relIncomp {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R) :
    DefinableRel₂ A L (RelIncomp R) :=
  (hR.or hR.swap).not

/-- Right section `{x : M | R a x}` of an `A`-definable binary relation `R` at `a ∈ A` is
`A`-definable. -/
theorem DefinableRel₂.definable₁_right {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R)
    {a : M} (ha : a ∈ A) : A.Definable₁ L {x : M | R a x} := by
  have hmap : A.DefinableMap L (fun v : Fin 1 → M ↦ ![a, v 0]) := fun i ↦ by
    match i with
    | ⟨0, _⟩ => exact L.definableFun_const (Fin 1) ha
    | ⟨1, _⟩ => exact DefinableFun.proj L (i := 0)
  have hpre := hR.preimage_map hmap
  have heq : {x : Fin 1 → M | x 0 ∈ {y : M | R a y}} =
      (fun v : Fin 1 → M ↦ ![a, v 0]) ⁻¹' {x : Fin 2 → M | (x 0, x 1) ∈ {p : M × M | R p.1 p.2}} :=
    rfl
  rw [Set.Definable₁, heq]
  exact hpre

/-- Left section `{x : M | R x a}` of an `A`-definable binary relation `R` at `a ∈ A` is
`A`-definable. -/
theorem DefinableRel₂.definable₁_left {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R)
    {a : M} (ha : a ∈ A) : A.Definable₁ L {x : M | R x a} :=
  hR.swap.definable₁_right ha

/-- If `R` is `A`-definable and `a ∈ A`, then `upperCone R a` is `A`-definable. -/
theorem DefinableRel₂.upperCone {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R)
    {a : M} (ha : a ∈ A) : A.Definable₁ L (upperCone R a) :=
  hR.definable₁_right ha

/-- If `R` is `A`-definable and `a ∈ A`, then `lowerCone R a` is `A`-definable. -/
theorem DefinableRel₂.lowerCone {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R)
    {a : M} (ha : a ∈ A) : A.Definable₁ L (lowerCone R a) :=
  hR.definable₁_left ha

/-- If `R` is `A`-definable and `a ∈ A`, then `incompSet R a` is `A`-definable. -/
theorem DefinableRel₂.incompSet {A : Set M} {R : M → M → Prop} (hR : DefinableRel₂ A L R)
    {a : M} (ha : a ∈ A) : A.Definable₁ L (incompSet R a) :=
  hR.relIncomp.definable₁_left ha

/-- Every finite subset `s ⊆ A` is `A`-definable in `M`. -/
theorem definable₁_of_finite_subset {A s : Set M} (hs : s.Finite) (hsub : s ⊆ A) :
    A.Definable₁ L s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact Set.definable_empty
  | @insert a t _ _ ih =>
    rw [← Set.singleton_union]
    exact (Definable.singleton_of_mem L (hsub (mem_insert a t))).union
      (ih ((subset_insert a t).trans hsub))

/-- Every finite subset of `M` is `M`-definable (`Set.univ.Definable₁ L s`). -/
theorem definable₁_of_finite {s : Set M} (hs : s.Finite) :
    (Set.univ : Set M).Definable₁ L s :=
  definable₁_of_finite_subset hs (subset_univ s)

/-- Every cofinite subset of `M` is `M`-definable (`Set.univ.Definable₁ L s`). -/
theorem definable₁_of_compl_finite {s : Set M} (hs : sᶜ.Finite) :
    (Set.univ : Set M).Definable₁ L s :=
  compl_compl s ▸ (definable₁_of_finite hs).compl

/-- Every finite subset of `M × M` supported on `A ×ˢ A` is `A`-definable. -/
theorem definable₂_of_finite_subset {A : Set M} {s : Set (M × M)} (hs : s.Finite)
    (hsub : ∀ p ∈ s, p.1 ∈ A ∧ p.2 ∈ A) : A.Definable₂ L s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact Set.definable_empty
  | @insert p t _ _ ih =>
    have hpA := hsub p (mem_insert p t)
    have hp : A.Definable₂ L {p} := by
      have h1 : A.Definable L {v : Fin 2 → M | v 0 = p.1} :=
        (DefinableFun.proj L (i := 0)).ofPred_eq_const hpA.1
      have h2 : A.Definable L {v : Fin 2 → M | v 1 = p.2} :=
        (DefinableFun.proj L (i := 1)).ofPred_eq_const hpA.2
      have hpeq : {v : Fin 2 → M | (v 0, v 1) ∈ ({p} : Set (M × M))} =
          {v : Fin 2 → M | v 0 = p.1} ∩ {v : Fin 2 → M | v 1 = p.2} := by
        ext v
        simp [Prod.ext_iff]
      rw [Set.Definable₂, hpeq]
      exact h1.inter h2
    have heq : insert p t = {p} ∪ t := Set.singleton_union.symm
    rw [heq]
    exact hp.union (ih fun q hq ↦ hsub q (mem_insert_of_mem p hq))

/-- Every finite subset of `M × M` is `M`-definable (`Set.univ.Definable₂ L s`). -/
theorem definable₂_of_finite {s : Set (M × M)} (hs : s.Finite) :
    (Set.univ : Set M).Definable₂ L s :=
  definable₂_of_finite_subset hs fun _ _ ↦ ⟨trivial, trivial⟩

end BasicRelDefinability

/-- Language-expansion monotonicity for `DefinableRel₂`. -/
theorem DefinableRel₂.map_expansion {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
    [L.Structure M] [Language.Structure L' M] {A : Set M} {R : M → M → Prop}
    (h : DefinableRel₂ A L R) (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] :
    DefinableRel₂ A L' R :=
  Set.Definable.map_expansion h ϕ

end RelationDefinability

end Papers.arxiv_2609_36313
