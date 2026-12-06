module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthew Collinson,
"Topologically valued transition structures", arXiv:2604.14031v1,
https://arxiv.org/abs/2604.14031v1. Original paper copyright (c) 2026 Matthew Collinson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.PFilter

/-!
# Enriched Frames (Beds), Companion Operators, Bed Morphisms, and Frame Filter Transfer

Point-free algebraic foundations for topologically valued transition structures on frames:
construction and functoriality of filters on frames (`Order.PFilter.ofFramePred`,
`Order.PFilter.comapFrameHom`, `Order.PFilter.mapSurjective`, and the Galois insertion
`Order.PFilter.giMapSurjective` for surjective frame homomorphisms), meet-semilattice
`□`-operators (`Order.IsBoxOperator`), monotone companion `◇`-operators (`Order.IsCompanionDia`),
bundled enriched frames (`Bed`), extremal and pathological operator examples together with
Boolean-frame non-uniqueness witnesses (`Order.idBoxHom`, `Order.extremeBoxHom`,
`Order.botDiaHom`, `Order.idDiaHom`, `Order.exists_distinct_companionDia_boolean`,
`Order.exists_distinct_box_for_companionDia_boolean`), and lax bed morphisms (`BedHom`) forming
the category `CategoryTheory.Category Bed`.

## Main declarations

- `Order.PFilter.ofFramePred`, `Order.PFilter.comapFrameHom`, `Order.PFilter.mapSurjective`,
  `Order.PFilter.gc_mapSurjective_comapFrameHom`, `Order.PFilter.giMapSurjective`: construction of
  filters on frames from top/meet/upward-closure predicates, contravariant preimage transfer along
  frame homomorphisms, covariant direct-image transfer along surjective frame homomorphisms, and
  their Galois insertion.
- `Order.IsBoxOperator`, `InfTopHom.isBoxOperator`, `Order.IsBoxOperator.toInfTopHom`,
  `Order.IsCompanionDia`: predicates for meet-preserving `□`-operators and companion `◇`-operators
  satisfying `□ x ⊓ ◇ y ≤ ◇ (x ⊓ y)`, bridged with bundled `InfTopHom`.
- `Bed`, `Bed.withBotDia`, `Bed.withIdDia`: bundled frames furnished with a companion pair of
  `□`- and `◇`-operators, with canonical bottom-`◇` and deflationary identity-`◇` constructors.
- `Order.idBoxHom`, `Order.extremeBoxHom`, `Order.botDiaHom`, `Order.idDiaHom`,
  `Order.exists_distinct_companionDia_boolean`,
  `Order.exists_distinct_box_for_companionDia_boolean`:
  extremal `□`-operators, companion `◇`-operators, and non-uniqueness witnesses on the four-element
  Boolean frame `Bool × Bool`.
- `BedHom`, `BedHom.id`, `BedHom.comp`, `Bed.instCategory`: lax bed morphisms satisfying
  `f (B.box b) ≤ A.box (f b)` and `f (B.dia b) ≤ A.dia (f b)`, and the category structure on `Bed`.

## Source correspondence

- `Topsy-paper.tex` (`arXiv:2604.14031v1`, Section 1 & Section 4–5):
  - `new1.5`, `item-240-a` (lines 313–343, 1129–1131, 1288–1292, 2219–2233):
    `Order.PFilter.ofFramePred`, `Order.PFilter.comapFrameHom`, `Order.PFilter.comapFrameHom_id`,
    `Order.PFilter.comapFrameHom_comp`, `Order.PFilter.comapFrameHom_mono`,
    `Order.PFilter.mapSurjective`, `Order.PFilter.le_comapFrameHom_mapSurjective`,
    `Order.PFilter.mapSurjective_comapFrameHom`, `Order.PFilter.gc_mapSurjective_comapFrameHom`,
    `Order.PFilter.giMapSurjective`.
  - Section 1, Definition of operators and beds (lines 351–370): `Order.IsBoxOperator`,
    `InfTopHom.isBoxOperator`, `Order.IsBoxOperator.toInfTopHom`, `Order.IsCompanionDia`, `Bed`,
    `Bed.box_top`, `Bed.box_inf`, `Bed.box_mono`, `Bed.dia_mono`, `Bed.box_inf_dia_le`,
    `Bed.isBoxOperator_box`, `Bed.isCompanionDia`, `Bed.mk_eq_mk_iff`.
  - Section 1, Examples (a)–(c) and Boolean non-uniqueness (lines 377–401): `Order.idBoxHom`,
    `Order.extremeBoxHom`, `Order.extremeBoxHom_top`, `Order.extremeBoxHom_of_ne_top`,
    `Order.extremeBoxHom_le_self`, `Order.botDiaHom`, `Order.isCompanionDia_bot`,
    `Bed.withBotDia`, `Order.idDiaHom`, `Order.isCompanionDia_id_of_le`, `Bed.withIdDia`,
    `Order.exists_distinct_companionDia_boolean`,
    `Order.exists_distinct_box_for_companionDia_boolean`.
  - `item-210-h` (lines 407–424): `BedHom`, `BedHom.map_box_le`, `BedHom.map_dia_le`,
    `BedHom.id`, `BedHom.comp`, `Bed.instCategory`, `Bed.id_def`, `Bed.comp_def`.
-/

@[expose] public section

namespace Papers.arxiv_2604_14031

/-! ### Frame filters and transfer along frame homomorphisms -/

namespace Order.PFilter

section OfFramePred

variable {A : Type*} [Order.Frame A]

/-- Construct a filter on a frame `A` from a subset containing `⊤`, closed under binary meets `⊓`,
and upward-closed with respect to `≤`. -/
def ofFramePred (s : Set A) (htop : ⊤ ∈ s)
    (hinf : ∀ ⦃x y : A⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s)
    (hup : ∀ ⦃x y : A⦄, x ≤ y → x ∈ s → y ∈ s) : Order.PFilter A :=
  (Order.IsPFilter.of_def ⟨⊤, htop⟩
    (fun _ hx _ hy ↦ ⟨_, hinf hx hy, inf_le_left, inf_le_right⟩)
    (fun hxy hx ↦ hup hxy hx)).toPFilter

/-- Underlying carrier-set equation for `Order.PFilter.ofFramePred`. -/
theorem ofFramePred_def (s : Set A) (htop : ⊤ ∈ s)
    (hinf : ∀ ⦃x y : A⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s)
    (hup : ∀ ⦃x y : A⦄, x ≤ y → x ∈ s → y ∈ s) :
    (ofFramePred s htop hinf hup : Set A) = s := rfl

@[simp, norm_cast]
lemma coe_ofFramePred (s : Set A) (htop : ⊤ ∈ s)
    (hinf : ∀ ⦃x y : A⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s)
    (hup : ∀ ⦃x y : A⦄, x ≤ y → x ∈ s → y ∈ s) :
    (ofFramePred s htop hinf hup : Set A) = s := rfl

@[simp, grind =]
lemma mem_ofFramePred_iff {s : Set A} {htop : ⊤ ∈ s}
    {hinf : ∀ ⦃x y : A⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s}
    {hup : ∀ ⦃x y : A⦄, x ≤ y → x ∈ s → y ∈ s} {x : A} :
    x ∈ ofFramePred s htop hinf hup ↔ x ∈ s := Iff.rfl

end OfFramePred

section Comap

variable {C B A : Type*} [Order.Frame C] [Order.Frame B] [Order.Frame A]

/-- Contravariant preimage `f^\leftarrow(F) = {b ∈ B | f b ∈ F}` of a filter `F` on a frame `A`
along a frame homomorphism `f : FrameHom B A`. -/
def comapFrameHom (f : FrameHom B A) (F : Order.PFilter A) : Order.PFilter B :=
  ofFramePred (f ⁻¹' (F : Set A))
    (by change f ⊤ ∈ F; rw [map_top]; exact Order.PFilter.top_mem)
    (fun x y hx hy ↦ by change f (x ⊓ y) ∈ F; rw [map_inf]; exact Order.PFilter.inf_mem hx hy)
    (fun _ _ hxy hx ↦ Order.PFilter.mem_of_le (OrderHomClass.mono f hxy) hx)

/-- Underlying carrier-set equation for `Order.PFilter.comapFrameHom`. -/
theorem comapFrameHom_def (f : FrameHom B A) (F : Order.PFilter A) :
    (comapFrameHom f F : Set B) = f ⁻¹' (F : Set A) := rfl

@[simp, norm_cast]
lemma coe_comapFrameHom (f : FrameHom B A) (F : Order.PFilter A) :
    (comapFrameHom f F : Set B) = f ⁻¹' (F : Set A) := rfl

@[simp, grind =]
lemma mem_comapFrameHom_iff {f : FrameHom B A} {F : Order.PFilter A} {b : B} :
    b ∈ comapFrameHom f F ↔ f b ∈ F := Iff.rfl

/-- Preimage of a frame filter along the identity frame homomorphism is the filter itself. -/
@[simp]
theorem comapFrameHom_id (F : Order.PFilter A) :
    comapFrameHom (FrameHom.id A) F = F :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- Contravariant functoriality of `Order.PFilter.comapFrameHom` under composition of frame
homomorphisms. -/
@[simp]
theorem comapFrameHom_comp (g : FrameHom B A) (f : FrameHom C B) (F : Order.PFilter A) :
    comapFrameHom (g.comp f) F = comapFrameHom f (comapFrameHom g F) :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- Preimage transfer `Order.PFilter.comapFrameHom f` is monotone with respect to filter
inclusion. -/
theorem comapFrameHom_mono {f : FrameHom B A} : Monotone (comapFrameHom f) :=
  fun _ _ hFG _ hb ↦ hFG hb

end Comap

section MapSurjective

variable {A B : Type*} [Order.Frame A] [Order.Frame B]

/-- Covariant direct image `f[F] = f '' F` of a filter `F` on a frame `A` along a surjective frame
homomorphism `f : FrameHom A B`. -/
def mapSurjective (f : FrameHom A B) (hf : Function.Surjective f)
    (F : Order.PFilter A) : Order.PFilter B :=
  ofFramePred (f '' (F : Set A))
    ⟨⊤, Order.PFilter.top_mem, map_top f⟩
    (fun _ _ ⟨x, hx, e₁⟩ ⟨y, hy, e₂⟩ ↦
      ⟨x ⊓ y, Order.PFilter.inf_mem hx hy, e₁ ▸ e₂ ▸ map_inf f x y⟩)
    (fun _ v hle ⟨x, hx, e⟩ ↦ by
      obtain ⟨y, rfl⟩ := hf v
      have hfx : f x ≤ f y := e ▸ hle
      refine ⟨x ⊔ y, Order.PFilter.mem_of_le le_sup_left hx, ?_⟩
      rw [map_sup, sup_eq_right.mpr hfx])

/-- Underlying carrier-set equation for `Order.PFilter.mapSurjective`. -/
theorem mapSurjective_def (f : FrameHom A B) (hf : Function.Surjective f)
    (F : Order.PFilter A) :
    (mapSurjective f hf F : Set B) = f '' (F : Set A) := rfl

@[simp, norm_cast]
lemma coe_mapSurjective (f : FrameHom A B) (hf : Function.Surjective f)
    (F : Order.PFilter A) :
    (mapSurjective f hf F : Set B) = f '' (F : Set A) := rfl

@[simp, grind =]
lemma mem_mapSurjective_iff {f : FrameHom A B} {hf : Function.Surjective f}
    {F : Order.PFilter A} {v : B} :
    v ∈ mapSurjective f hf F ↔ ∃ x ∈ F, f x = v :=
  Set.mem_image f (F : Set A) v

/-- Every filter `F` on `A` is contained in the preimage of its direct image along a surjective
frame homomorphism `f : FrameHom A B`. -/
theorem le_comapFrameHom_mapSurjective (f : FrameHom A B) (hf : Function.Surjective f)
    (F : Order.PFilter A) :
    F ≤ comapFrameHom f (mapSurjective f hf F) :=
  fun x hx ↦ mem_comapFrameHom_iff.mpr (mem_mapSurjective_iff.mpr ⟨x, hx, rfl⟩)

/-- Direct image along a surjective frame homomorphism `f` is a left inverse to preimage transfer
`Order.PFilter.comapFrameHom f`. -/
@[simp]
theorem mapSurjective_comapFrameHom (f : FrameHom A B) (hf : Function.Surjective f)
    (G : Order.PFilter B) :
    mapSurjective f hf (comapFrameHom f G) = G := by
  refine SetLike.ext fun v ↦ ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · obtain ⟨x, rfl⟩ := hf v
    exact mem_mapSurjective_iff.mpr ⟨x, hv, rfl⟩

/-- Monotone Galois connection between `Order.PFilter.mapSurjective f hf` and
`Order.PFilter.comapFrameHom f` for a surjective frame homomorphism `f`. -/
theorem gc_mapSurjective_comapFrameHom (f : FrameHom A B) (hf : Function.Surjective f) :
    GaloisConnection (mapSurjective f hf) (comapFrameHom f) := fun F G ↦
  ⟨fun h x hx ↦ h (mem_mapSurjective_iff.mpr ⟨x, hx, rfl⟩),
    fun h _ hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_mapSurjective_iff.mp hv
      exact h hx⟩

/-- Galois insertion between `Order.PFilter.mapSurjective f hf` and `Order.PFilter.comapFrameHom f`
for a surjective frame homomorphism `f : FrameHom A B`. -/
def giMapSurjective (f : FrameHom A B) (hf : Function.Surjective f) :
    GaloisInsertion (mapSurjective f hf) (comapFrameHom f) :=
  (gc_mapSurjective_comapFrameHom f hf).toGaloisInsertion
    fun G ↦ (mapSurjective_comapFrameHom f hf G).symm.le

end MapSurjective

end Order.PFilter

/-! ### `□`-operators, companion `◇`-operators, and bundled beds -/

namespace Order

section Operators

variable {A : Type*} [Order.Frame A]

/-- A `□`-operator on a frame `A` is a monotone map `A → A` preserving `⊤` and binary meets `⊓`. -/
def IsBoxOperator (box : A → A) : Prop :=
  Monotone box ∧ box ⊤ = ⊤ ∧ ∀ x y : A, box (x ⊓ y) = box x ⊓ box y

/-- Unfolding equation for `Order.IsBoxOperator`. -/
theorem isBoxOperator_def (box : A → A) :
    IsBoxOperator box =
      (Monotone box ∧ box ⊤ = ⊤ ∧ ∀ x y : A, box (x ⊓ y) = box x ⊓ box y) := rfl

@[simp, grind =]
lemma isBoxOperator_iff {box : A → A} :
    IsBoxOperator box ↔
      Monotone box ∧ box ⊤ = ⊤ ∧ ∀ x y : A, box (x ⊓ y) = box x ⊓ box y := Iff.rfl

/-- Bundle a map satisfying `Order.IsBoxOperator` as an `InfTopHom A A`. -/
def IsBoxOperator.toInfTopHom {box : A → A} (h : IsBoxOperator box) : InfTopHom A A where
  toFun := box
  map_inf' := h.2.2
  map_top' := h.2.1

@[simp]
lemma IsBoxOperator.coe_toInfTopHom {box : A → A} (h : IsBoxOperator box) :
    ⇑h.toInfTopHom = box := rfl

/-- Given an operator `box : A → A` on a frame `A`, a companion `◇`-operator is a monotone map
`dia : A → A` satisfying `box x ⊓ dia y ≤ dia (x ⊓ y)` for all `x, y : A`. -/
def IsCompanionDia (box dia : A → A) : Prop :=
  Monotone dia ∧ ∀ x y : A, box x ⊓ dia y ≤ dia (x ⊓ y)

/-- Unfolding equation for `Order.IsCompanionDia`. -/
theorem isCompanionDia_def (box dia : A → A) :
    IsCompanionDia box dia =
      (Monotone dia ∧ ∀ x y : A, box x ⊓ dia y ≤ dia (x ⊓ y)) := rfl

@[simp, grind =]
lemma isCompanionDia_iff {box dia : A → A} :
    IsCompanionDia box dia ↔
      Monotone dia ∧ ∀ x y : A, box x ⊓ dia y ≤ dia (x ⊓ y) := Iff.rfl

end Operators

end Order

namespace InfTopHom

/-- Every meet-and-top homomorphism `box : InfTopHom A A` on a frame `A` is a `□`-operator. -/
theorem isBoxOperator {A : Type*} [Order.Frame A] (box : InfTopHom A A) :
    Order.IsBoxOperator box :=
  ⟨OrderHomClass.mono box, map_top box, map_inf box⟩

end InfTopHom

/-- A bed (enriched frame) consisting of a frame furnished with a meet-semilattice `□`-operator
and a monotone companion `◇`-operator satisfying `□ x ⊓ ◇ y ≤ ◇ (x ⊓ y)`. -/
structure Bed.{u} where
  /-- Underlying carrier type of the bed. -/
  carrier : Type u
  /-- Frame structure on the underlying carrier. -/
  [frame : Order.Frame carrier]
  /-- The `□`-operator on the underlying frame, bundled as an `InfTopHom`. -/
  box : InfTopHom carrier carrier
  /-- The companion `◇`-operator on the underlying frame, bundled as an `OrderHom`. -/
  dia : carrier →o carrier
  /-- Companion inequality `□ x ⊓ ◇ y ≤ ◇ (x ⊓ y)` for all `x, y`. -/
  companion : ∀ x y : carrier, box x ⊓ dia y ≤ dia (x ⊓ y)

namespace Bed

universe u

attribute [coe] Bed.carrier

/-- Coercion from a bundled `Bed` to its underlying carrier type. -/
instance instCoeSort : CoeSort Bed.{u} (Type u) where
  coe := Bed.carrier

/-- Frame structure on the underlying carrier of a bed. -/
instance instFrame (A : Bed.{u}) : Order.Frame A.carrier :=
  A.frame

/-- The `□`-operator of a bed preserves the top element `⊤`. -/
theorem box_top (A : Bed.{u}) : A.box ⊤ = ⊤ :=
  map_top A.box

/-- The `□`-operator of a bed preserves binary meets `⊓`. -/
theorem box_inf (A : Bed.{u}) (x y : A) : A.box (x ⊓ y) = A.box x ⊓ A.box y :=
  map_inf A.box x y

/-- The `□`-operator of a bed is monotone. -/
theorem box_mono (A : Bed.{u}) : Monotone A.box :=
  OrderHomClass.mono A.box

/-- The `◇`-operator of a bed is monotone. -/
theorem dia_mono (A : Bed.{u}) : Monotone A.dia :=
  A.dia.monotone

/-- Companion inequality `A.box x ⊓ A.dia y ≤ A.dia (x ⊓ y)` in a bed `A`. -/
theorem box_inf_dia_le (A : Bed.{u}) (x y : A) : A.box x ⊓ A.dia y ≤ A.dia (x ⊓ y) :=
  A.companion x y

/-- The bundled `□`-operator of any bed satisfies `Order.IsBoxOperator`. -/
theorem isBoxOperator_box (A : Bed.{u}) : Order.IsBoxOperator A.box :=
  InfTopHom.isBoxOperator A.box

/-- In any bed `A`, `A.dia` is a companion `◇`-operator for `A.box`. -/
theorem isCompanionDia (A : Bed.{u}) : Order.IsCompanionDia A.box A.dia :=
  ⟨A.dia_mono, A.companion⟩

/-- Two beds on the same underlying frame `X` are equal if and only if their `□`- and `◇`-operators
coincide. -/
theorem mk_eq_mk_iff {X : Type u} [inst : Order.Frame X] {b₁ b₂ : InfTopHom X X}
    {d₁ d₂ : X →o X} {h₁ : ∀ x y : X, b₁ x ⊓ d₁ y ≤ d₁ (x ⊓ y)}
    {h₂ : ∀ x y : X, b₂ x ⊓ d₂ y ≤ d₂ (x ⊓ y)} :
    (@Bed.mk X inst b₁ d₁ h₁ = @Bed.mk X inst b₂ d₂ h₂) ↔ b₁ = b₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    injection h with _ _ hb hd
    exact ⟨hb, hd⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Bed

/-! ### Extremal operator examples and Boolean non-uniqueness -/

namespace Order

section Examples

/-- The identity `□`-operator `x ↦ x` on a frame `A`, bundled as an `InfTopHom A A`. -/
def idBoxHom (A : Type*) [Order.Frame A] : InfTopHom A A :=
  InfTopHom.id A

/-- Unfolding equation for `Order.idBoxHom`. -/
theorem idBoxHom_def (A : Type*) [Order.Frame A] : idBoxHom A = InfTopHom.id A := rfl

@[simp, grind =]
lemma idBoxHom_apply {A : Type*} [Order.Frame A] (x : A) : idBoxHom A x = x := rfl

/-- The extreme two-valued `□`-operator on a frame `A`, sending `⊤` to `⊤` and every `x ≠ ⊤` to
`⊥`. -/
noncomputable def extremeBoxHom (A : Type*) [Order.Frame A] : InfTopHom A A where
  toFun x := @ite _ (x = ⊤) (Classical.propDecidable _) ⊤ ⊥
  map_inf' x y := by
    classical
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx, hy]
  map_top' := by simp

/-- Pointwise unfolding equation for `Order.extremeBoxHom`. -/
theorem extremeBoxHom_def (A : Type*) [Order.Frame A] (x : A) :
    extremeBoxHom A x = @ite _ (x = ⊤) (Classical.propDecidable _) ⊤ ⊥ := rfl

/-- Evaluation of `Order.extremeBoxHom` at `⊤`. -/
theorem extremeBoxHom_top (A : Type*) [Order.Frame A] : extremeBoxHom A ⊤ = ⊤ :=
  map_top (extremeBoxHom A)

/-- Evaluation of `Order.extremeBoxHom` at any element `x ≠ ⊤`. -/
@[simp]
theorem extremeBoxHom_of_ne_top {A : Type*} [Order.Frame A] {x : A} (hx : x ≠ ⊤) :
    extremeBoxHom A x = ⊥ := by
  simp [extremeBoxHom, hx]

/-- The extreme `□`-operator `Order.extremeBoxHom A` is deflationary: `extremeBoxHom A x ≤ x` for
all `x : A`. -/
theorem extremeBoxHom_le_self {A : Type*} [Order.Frame A] (x : A) :
    extremeBoxHom A x ≤ x := by
  classical
  by_cases hx : x = ⊤
  · subst hx
    exact le_top
  · rw [extremeBoxHom_of_ne_top hx]
    exact bot_le

/-- The constant bottom `◇`-operator `x ↦ ⊥` on a frame `A`, bundled as an `OrderHom`. -/
def botDiaHom (A : Type*) [Order.Frame A] : A →o A where
  toFun _ := ⊥
  monotone' _ _ _ := le_rfl

/-- Pointwise unfolding equation for `Order.botDiaHom`. -/
theorem botDiaHom_def (A : Type*) [Order.Frame A] : ⇑(botDiaHom A) = fun _ ↦ ⊥ := rfl

@[simp, grind =]
lemma botDiaHom_apply {A : Type*} [Order.Frame A] (x : A) : botDiaHom A x = ⊥ := rfl

/-- The constant bottom operator `Order.botDiaHom A` is a companion `◇`-operator for every
`□`-operator on `A`. -/
theorem isCompanionDia_bot {A : Type*} [Order.Frame A] (box : InfTopHom A A) :
    IsCompanionDia box (botDiaHom A) :=
  ⟨(botDiaHom A).monotone, fun _ _ ↦ by simp⟩

/-- The identity `◇`-operator `x ↦ x` on a frame `A`, bundled as an `OrderHom`. -/
def idDiaHom (A : Type*) [Order.Frame A] : A →o A :=
  OrderHom.id

/-- Unfolding equation for `Order.idDiaHom`. -/
theorem idDiaHom_def (A : Type*) [Order.Frame A] : idDiaHom A = OrderHom.id := rfl

@[simp, grind =]
lemma idDiaHom_apply {A : Type*} [Order.Frame A] (x : A) : idDiaHom A x = x := rfl

/-- The identity operator `Order.idDiaHom A` is a companion `◇`-operator for every deflationary
`□`-operator on `A`. -/
theorem isCompanionDia_id_of_le {A : Type*} [Order.Frame A] (box : InfTopHom A A)
    (hdefl : ∀ x : A, box x ≤ x) :
    IsCompanionDia box (idDiaHom A) :=
  ⟨(idDiaHom A).monotone, fun x y ↦ inf_le_inf_right y (hdefl x)⟩

end Examples

end Order

namespace Bed

universe u

/-- Equip a frame `A` and any `□`-operator `box : InfTopHom A A` with the constant-`⊥` companion
`◇`-operator `Order.botDiaHom A`. -/
def withBotDia (A : Type u) [Order.Frame A] (box : InfTopHom A A) : Bed.{u} where
  carrier := A
  box := box
  dia := Order.botDiaHom A
  companion _ _ := by simp

@[simp]
lemma withBotDia_carrier (A : Type u) [Order.Frame A] (box : InfTopHom A A) :
    (withBotDia A box : Type u) = A := rfl

@[simp]
lemma withBotDia_box (A : Type u) [Order.Frame A] (box : InfTopHom A A) :
    (withBotDia A box).box = box := rfl

@[simp]
lemma withBotDia_dia (A : Type u) [Order.Frame A] (box : InfTopHom A A) :
    (withBotDia A box).dia = Order.botDiaHom A := rfl

/-- Equip a frame `A` and any deflationary `□`-operator `box : InfTopHom A A` with the identity
companion `◇`-operator `Order.idDiaHom A`. -/
def withIdDia (A : Type u) [Order.Frame A] (box : InfTopHom A A)
    (hdefl : ∀ x : A, box x ≤ x) : Bed.{u} where
  carrier := A
  box := box
  dia := Order.idDiaHom A
  companion x y := inf_le_inf_right y (hdefl x)

@[simp]
lemma withIdDia_carrier (A : Type u) [Order.Frame A] (box : InfTopHom A A)
    (hdefl : ∀ x : A, box x ≤ x) :
    (withIdDia A box hdefl : Type u) = A := rfl

@[simp]
lemma withIdDia_box (A : Type u) [Order.Frame A] (box : InfTopHom A A)
    (hdefl : ∀ x : A, box x ≤ x) :
    (withIdDia A box hdefl).box = box := rfl

@[simp]
lemma withIdDia_dia (A : Type u) [Order.Frame A] (box : InfTopHom A A)
    (hdefl : ∀ x : A, box x ≤ x) :
    (withIdDia A box hdefl).dia = Order.idDiaHom A := rfl

end Bed

namespace Order

/-- Even on the four-element Boolean frame `Bool × Bool`, a single `□`-operator
(`Order.idBoxHom (Bool × Bool)`) admits distinct companion `◇`-operators. -/
theorem exists_distinct_companionDia_boolean :
    ∃ d₁ d₂ : (Bool × Bool) →o (Bool × Bool),
      d₁ ≠ d₂ ∧
        IsCompanionDia (idBoxHom (Bool × Bool)) d₁ ∧
        IsCompanionDia (idBoxHom (Bool × Bool)) d₂ := by
  refine ⟨botDiaHom (Bool × Bool), idDiaHom (Bool × Bool), ?_,
    isCompanionDia_bot (idBoxHom (Bool × Bool)),
    isCompanionDia_id_of_le (idBoxHom (Bool × Bool)) fun _ ↦ le_rfl⟩
  intro h
  have htop := DFunLike.congr_fun h (true, true)
  rw [botDiaHom_apply, idDiaHom_apply] at htop
  exact absurd htop (by decide)

/-- Even on the four-element Boolean frame `Bool × Bool`, a single `◇`-operator
(`Order.idDiaHom (Bool × Bool)`) is a companion of distinct `□`-operators. -/
theorem exists_distinct_box_for_companionDia_boolean :
    ∃ b₁ b₂ : InfTopHom (Bool × Bool) (Bool × Bool),
      b₁ ≠ b₂ ∧
        IsCompanionDia b₁ (idDiaHom (Bool × Bool)) ∧
        IsCompanionDia b₂ (idDiaHom (Bool × Bool)) := by
  refine ⟨idBoxHom (Bool × Bool), extremeBoxHom (Bool × Bool), ?_,
    isCompanionDia_id_of_le (idBoxHom (Bool × Bool)) (fun _ ↦ le_rfl),
    isCompanionDia_id_of_le (extremeBoxHom (Bool × Bool)) extremeBoxHom_le_self⟩
  intro h
  have hval := DFunLike.congr_fun h (true, false)
  have hne : ((true, false) : Bool × Bool) ≠ ⊤ := by decide
  rw [idBoxHom_apply, extremeBoxHom_of_ne_top hne] at hval
  exact absurd hval (by decide)

end Order

/-! ### Lax bed morphisms and the category `Bed` -/

/-- A bed morphism `B → A` between beds is a frame homomorphism `f : FrameHom B A` that is lax with
respect to both the `□`- and `◇`-operators: `f (B.box b) ≤ A.box (f b)` and
`f (B.dia b) ≤ A.dia (f b)` for all `b : B`. -/
structure BedHom.{u} (B A : Bed.{u}) where
  /-- Underlying frame homomorphism `B → A`. -/
  toFrameHom : FrameHom B A
  /-- Lax commutation with the `□`-operators: `f (B.box b) ≤ A.box (f b)`. -/
  map_box_le' : ∀ b : B, toFrameHom (B.box b) ≤ A.box (toFrameHom b)
  /-- Lax commutation with the `◇`-operators: `f (B.dia b) ≤ A.dia (f b)`. -/
  map_dia_le' : ∀ b : B, toFrameHom (B.dia b) ≤ A.dia (toFrameHom b)

namespace BedHom

universe u

section Basic

variable {D C B A : Bed.{u}}

/-- `FunLike` instance coercing a `BedHom B A` to its underlying function `B → A`. -/
instance instFunLike : FunLike (BedHom B A) B A where
  coe f := f.toFrameHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `FrameHomClass` instance witnessing that every `BedHom B A` preserves finite meets, `⊤`, and
arbitrary suprema. -/
instance instFrameHomClass : FrameHomClass (BedHom B A) B A where
  map_sSup f := map_sSup f.toFrameHom
  map_inf f := map_inf f.toFrameHom
  map_top f := map_top f.toFrameHom

@[ext]
theorem ext {f g : BedHom B A} (h : ∀ b : B, f b = g b) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma coe_mk (f : FrameHom B A) (hbox : ∀ b : B, f (B.box b) ≤ A.box (f b))
    (hdia : ∀ b : B, f (B.dia b) ≤ A.dia (f b)) :
    ⇑(BedHom.mk f hbox hdia) = f := rfl

@[simp]
lemma toFrameHom_mk (f : FrameHom B A) (hbox : ∀ b : B, f (B.box b) ≤ A.box (f b))
    (hdia : ∀ b : B, f (B.dia b) ≤ A.dia (f b)) :
    (BedHom.mk f hbox hdia).toFrameHom = f := rfl

@[simp]
lemma coe_toFrameHom (f : BedHom B A) : ⇑f.toFrameHom = f := rfl

/-- A bed morphism `f : BedHom B A` satisfies `f (B.box b) ≤ A.box (f b)` for all `b : B`. -/
theorem map_box_le (f : BedHom B A) (b : B) : f (B.box b) ≤ A.box (f b) :=
  f.map_box_le' b

/-- A bed morphism `f : BedHom B A` satisfies `f (B.dia b) ≤ A.dia (f b)` for all `b : B`. -/
theorem map_dia_le (f : BedHom B A) (b : B) : f (B.dia b) ≤ A.dia (f b) :=
  f.map_dia_le' b

/-- The identity bed morphism on a bed `A`. -/
protected def id (A : Bed.{u}) : BedHom A A where
  toFrameHom := FrameHom.id A
  map_box_le' _ := le_rfl
  map_dia_le' _ := le_rfl

@[simp]
lemma id_apply {A : Bed.{u}} (a : A) : BedHom.id A a = a := rfl

@[simp]
lemma toFrameHom_id (A : Bed.{u}) : (BedHom.id A).toFrameHom = FrameHom.id A := rfl

/-- Composition `g.comp f : BedHom C A` of bed morphisms `g : BedHom B A` and `f : BedHom C B`. -/
def comp (g : BedHom B A) (f : BedHom C B) : BedHom C A where
  toFrameHom := g.toFrameHom.comp f.toFrameHom
  map_box_le' c := (OrderHomClass.mono g (f.map_box_le c)).trans (g.map_box_le (f c))
  map_dia_le' c := (OrderHomClass.mono g (f.map_dia_le c)).trans (g.map_dia_le (f c))

@[simp]
lemma comp_apply (g : BedHom B A) (f : BedHom C B) (c : C) : (g.comp f) c = g (f c) := rfl

@[simp]
lemma toFrameHom_comp (g : BedHom B A) (f : BedHom C B) :
    (g.comp f).toFrameHom = g.toFrameHom.comp f.toFrameHom := rfl

@[simp]
theorem id_comp (f : BedHom B A) : (BedHom.id A).comp f = f :=
  ext fun _ ↦ rfl

@[simp]
theorem comp_id (f : BedHom B A) : f.comp (BedHom.id B) = f :=
  ext fun _ ↦ rfl

@[simp]
theorem comp_assoc (h : BedHom B A) (g : BedHom C B) (f : BedHom D C) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ ↦ rfl

end Basic

end BedHom

namespace Bed

open CategoryTheory

universe u

/-- Category structure on bundled beds `Bed.{u}` with lax bed morphisms `BedHom B A`. -/
instance instCategory : Category Bed.{u} where
  Hom B A := BedHom B A
  id A := BedHom.id A
  comp f g := g.comp f

/-- Identity morphism in `Bed.{u}` equals `BedHom.id`. -/
theorem id_def (A : Bed.{u}) : (𝟙 A : A ⟶ A) = BedHom.id A := rfl

/-- Categorical composition `f ≫ g` in `Bed.{u}` equals `BedHom.comp g f`. -/
theorem comp_def {C B A : Bed.{u}} (f : C ⟶ B) (g : B ⟶ A) :
    (f ≫ g : C ⟶ A) = BedHom.comp g f := rfl

end Bed

end Papers.arxiv_2604_14031
