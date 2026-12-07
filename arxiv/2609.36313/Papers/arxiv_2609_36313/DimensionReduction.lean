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

public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import PaperLib.ModelTheory.LinearOrder.StrictOrder

import Papers.arxiv_2609_36313.ColexReduction

/-!
# Dimension Reduction for Interpreted Infinite Linear Orders

This module completes the formalization of dimension reduction ($n \to 1$) from Section 5 of
Grzegorz Jagiella, *On canonicity of almost linear minimal orders* (`arXiv:2609.36313v2`) under
standard Lean axioms. Building on `ColexReduction`, it constructs `1`-dimensional whole-domain
interpretations of `Language.strictOrder` and `Language.order` from definable strict orders and
deduces the full $n \to 1$ dimension-reduction theorems for arbitrary infinite linear orders and
for $(\mathbb{N}, <)$ and $(\mathbb{N}, \le)$.

## Main declarations

- `ofWholeDimOneStrictOrder`, `ofWholeDimOneStrictOrder_dim`,
  `ofWholeDimOneStrictOrder_domainFormula`, `ofWholeDimOneStrictOrder_coord`: constructs a
  `1`-dimensional whole-domain `Interpretation Language.strictOrder B L M (Set.univ : Set M)` from
  a definable strict order `S` on `M` and a surjective map `π₁ : M → B` satisfying
  `S x y ↔ π₁ x < π₁ y`.
- `ofWholeDimOneOrder`, `ofWholeDimOneOrder_dim`, `ofWholeDimOneOrder_domainFormula`,
  `ofWholeDimOneOrder_coord`: constructs a `1`-dimensional whole-domain
  `Interpretation Language.order B L M (Set.univ : Set M)` from a definable strict order `S` on
  `M` and a surjective map `π₁ : M → B` satisfying `S x y ↔ π₁ x < π₁ y`.
- `exists_dim_one_interpretation_strictOrder_of_interpretable`: dimension reduction for
  `Interpretable Language.strictOrder A L M` where `A` is an infinite linear order.
- `exists_dim_one_interpretation_strictOrder_nat_of_interpretable`: dimension reduction for
  `Interpretable Language.strictOrder ℕ L M` preserving `(ℕ, <)`.
- `exists_dim_one_interpretation_order_of_interpretable`: dimension reduction for
  `Interpretable Language.order A L M` where `A` is an infinite linear order.
- `exists_dim_one_interpretation_order_nat_of_interpretable`: dimension reduction for
  `Interpretable Language.order ℕ L M` preserving `(ℕ, ≤)`.

## Source correspondence

- Section 5, Proposition 5.2 (`minimal2.tex:445-458`):
  `ofWholeDimOneStrictOrder`, `ofWholeDimOneOrder`,
  `exists_dim_one_interpretation_strictOrder_of_interpretable`,
  `exists_dim_one_interpretation_strictOrder_nat_of_interpretable`,
  `exists_dim_one_interpretation_order_of_interpretable`,
  `exists_dim_one_interpretation_order_nat_of_interpretable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w w'

section OneDimensionalInterpretationConstructors

section StrictOrderConstructor

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {B : Type w'} [LinearOrder B] [Language.strictOrder.Structure B]

/-- Constructs a `1`-dimensional whole-domain first-order interpretation
`Interpretation Language.strictOrder B L M (Set.univ : Set M)` (with `dim = 1` and
`domainFormula = ⊤`) from an `M`-definable binary relation `S` on `M` and a surjective map
`π₁ : M → B` satisfying `∀ x y : M, S x y ↔ π₁ x < π₁ y`. -/
@[expose]
noncomputable def ofWholeDimOneStrictOrder
    [StrictOrderedStructure Language.strictOrder B]
    (S : M → M → Prop) (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    (π₁ : M → B) (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y) :
    Interpretation Language.strictOrder B L M (Set.univ : Set M) :=
  let φS : L[[(Set.univ : Set M)]].Formula (Fin 2) := hdef.choose
  have hφS : ∀ v : Fin 2 → M, φS.Realize v ↔ S (v 0) (v 1) := fun v ↦
    (Set.ext_iff.mp hdef.choose_spec v).symm
  let φlt : L[[(Set.univ : Set M)]].Formula (Fin 1 ⊕ Fin 1) :=
    φS.relabel (Fin.cases (Sum.inl 0) (fun _ ↦ Sum.inr 0))
  let φgt : L[[(Set.univ : Set M)]].Formula (Fin 1 ⊕ Fin 1) :=
    φS.relabel (Fin.cases (Sum.inr 0) (fun _ ↦ Sum.inl 0))
  let φeq : L[[(Set.univ : Set M)]].Formula (Fin 1 ⊕ Fin 1) := φlt.not ⊓ φgt.not
  Interpretation.ofAtomic 1 ⊤ φeq (fun x ↦ π₁ (x.1 0))
    (fun b ↦ let ⟨m, hm⟩ := hsurj b; ⟨⟨fun _ ↦ m, Formula.realize_top.mpr trivial⟩, hm⟩)
    (fun x y ↦ by
      have h₁ : φlt.Realize (Sum.elim x.1 y.1) ↔ π₁ (x.1 0) < π₁ (y.1 0) := by
        rw [Formula.realize_relabel, hφS, hS]; rfl
      have h₂ : φgt.Realize (Sum.elim x.1 y.1) ↔ π₁ (y.1 0) < π₁ (x.1 0) := by
        rw [Formula.realize_relabel, hφS, hS]; rfl
      simp only [φeq, Formula.realize_inf, Formula.realize_not, h₁, h₂]
      exact ⟨fun ⟨ha, hb⟩ ↦ le_antisymm (not_lt.mp hb) (not_lt.mp ha),
        fun h ↦ ⟨by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩⟩)
    (fun f ↦ Empty.elim f) (fun f ↦ Empty.elim f)
    (fun | .lt => φS.relabel (fun i : Fin 2 ↦ (i, 0)))
    (fun R x ↦ by
      obtain ⟨rfl, hR⟩ := strictOrder.rel_eq_ltSymb R
      cases hR
      have hrel : RelMap (ltSymb : Language.strictOrder.Relations 2) (fun i ↦ π₁ ((x i).1 0)) ↔
          π₁ ((x 0).1 0) < π₁ ((x 1).1 0) := relMap_ltSymb _
      rw [hrel]
      change (φS.relabel (fun i : Fin 2 ↦ (i, 0))).Realize
        (fun p : Fin 2 × Fin 1 ↦ (x p.1).1 p.2) ↔ _
      rw [Formula.realize_relabel, hφS, hS]; rfl)

/-- The tuple dimension of `ofWholeDimOneStrictOrder` is `1`. -/
@[simp, grind =]
theorem ofWholeDimOneStrictOrder_dim
    [StrictOrderedStructure Language.strictOrder B]
    (S : M → M → Prop) (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    (π₁ : M → B) (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y) :
    (ofWholeDimOneStrictOrder S hdef π₁ hsurj hS).dim = 1 := rfl

/-- The domain formula of `ofWholeDimOneStrictOrder` is `⊤`. -/
@[simp, grind =]
theorem ofWholeDimOneStrictOrder_domainFormula
    [StrictOrderedStructure Language.strictOrder B]
    (S : M → M → Prop) (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    (π₁ : M → B) (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y) :
    (ofWholeDimOneStrictOrder S hdef π₁ hsurj hS).domainFormula = ⊤ := rfl

/-- The coordinate map of `ofWholeDimOneStrictOrder` evaluates `π₁` at coordinate `0`. -/
@[simp, grind =]
theorem ofWholeDimOneStrictOrder_coord
    [StrictOrderedStructure Language.strictOrder B]
    (S : M → M → Prop) (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    (π₁ : M → B) (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y)
    (x : {v : Fin 1 → M // (⊤ : L[[(Set.univ : Set M)]].Formula (Fin 1)).Realize v}) :
    (ofWholeDimOneStrictOrder S hdef π₁ hsurj hS).coord x = π₁ (x.1 0) := rfl

end StrictOrderConstructor

section OrderConstructor

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {B : Type w'} [LinearOrder B] [Language.order.Structure B]

/-- Constructs a `1`-dimensional whole-domain first-order interpretation
`Interpretation Language.order B L M (Set.univ : Set M)` (with `dim = 1` and `domainFormula = ⊤`)
from an `M`-definable binary relation `S` on `M` and a surjective map `π₁ : M → B` satisfying
`∀ x y : M, S x y ↔ π₁ x < π₁ y`. -/
@[expose]
noncomputable def ofWholeDimOneOrder
    [Language.order.OrderedStructure B]
    (S : M → M → Prop) (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    (π₁ : M → B) (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y) :
    Interpretation Language.order B L M (Set.univ : Set M) :=
  let φS : L[[(Set.univ : Set M)]].Formula (Fin 2) := hdef.choose
  have hφS : ∀ v : Fin 2 → M, φS.Realize v ↔ S (v 0) (v 1) := fun v ↦
    (Set.ext_iff.mp hdef.choose_spec v).symm
  let φlt : L[[(Set.univ : Set M)]].Formula (Fin 1 ⊕ Fin 1) :=
    φS.relabel (Fin.cases (Sum.inl 0) (fun _ ↦ Sum.inr 0))
  let φgt : L[[(Set.univ : Set M)]].Formula (Fin 1 ⊕ Fin 1) :=
    φS.relabel (Fin.cases (Sum.inr 0) (fun _ ↦ Sum.inl 0))
  let φeq : L[[(Set.univ : Set M)]].Formula (Fin 1 ⊕ Fin 1) := φlt.not ⊓ φgt.not
  let φle : L[[(Set.univ : Set M)]].Formula (Fin 2 × Fin 1) :=
    (φS.relabel (Fin.cases (1, 0) (fun _ ↦ (0, 0)))).not
  Interpretation.ofAtomic 1 ⊤ φeq (fun x ↦ π₁ (x.1 0))
    (fun b ↦ let ⟨m, hm⟩ := hsurj b; ⟨⟨fun _ ↦ m, Formula.realize_top.mpr trivial⟩, hm⟩)
    (fun x y ↦ by
      have h₁ : φlt.Realize (Sum.elim x.1 y.1) ↔ π₁ (x.1 0) < π₁ (y.1 0) := by
        rw [Formula.realize_relabel, hφS, hS]; rfl
      have h₂ : φgt.Realize (Sum.elim x.1 y.1) ↔ π₁ (y.1 0) < π₁ (x.1 0) := by
        rw [Formula.realize_relabel, hφS, hS]; rfl
      simp only [φeq, Formula.realize_inf, Formula.realize_not, h₁, h₂]
      exact ⟨fun ⟨ha, hb⟩ ↦ le_antisymm (not_lt.mp hb) (not_lt.mp ha),
        fun h ↦ ⟨by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩⟩)
    (fun f ↦ Empty.elim f) (fun f ↦ Empty.elim f)
    (fun | .le => φle)
    (fun {l} R x ↦ match l, R with
      | 2, .le => by
        have hrel : RelMap (leSymb : Language.order.Relations 2) (fun i ↦ π₁ ((x i).1 0)) ↔
            π₁ ((x 0).1 0) ≤ π₁ ((x 1).1 0) := relMap_leSymb _
        change φle.Realize (fun p : Fin 2 × Fin 1 ↦ (x p.1).1 p.2) ↔
          RelMap (leSymb : Language.order.Relations 2) (fun i ↦ π₁ ((x i).1 0))
        rw [hrel]
        simp only [φle, Formula.realize_not, Formula.realize_relabel, hφS, hS]
        exact not_lt)

/-- The tuple dimension of `ofWholeDimOneOrder` is `1`. -/
@[simp, grind =]
theorem ofWholeDimOneOrder_dim
    [Language.order.OrderedStructure B]
    (S : M → M → Prop) (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    (π₁ : M → B) (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y) :
    (ofWholeDimOneOrder S hdef π₁ hsurj hS).dim = 1 := rfl

/-- The domain formula of `ofWholeDimOneOrder` is `⊤`. -/
@[simp, grind =]
theorem ofWholeDimOneOrder_domainFormula
    [Language.order.OrderedStructure B]
    (S : M → M → Prop) (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    (π₁ : M → B) (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y) :
    (ofWholeDimOneOrder S hdef π₁ hsurj hS).domainFormula = ⊤ := rfl

/-- The coordinate map of `ofWholeDimOneOrder` evaluates `π₁` at coordinate `0`. -/
@[simp, grind =]
theorem ofWholeDimOneOrder_coord
    [Language.order.OrderedStructure B]
    (S : M → M → Prop) (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    (π₁ : M → B) (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y)
    (x : {v : Fin 1 → M // (⊤ : L[[(Set.univ : Set M)]].Formula (Fin 1)).Realize v}) :
    (ofWholeDimOneOrder S hdef π₁ hsurj hS).coord x = π₁ (x.1 0) := rfl

end OrderConstructor

end OneDimensionalInterpretationConstructors

section PropositionFiveTwo

/-- If an arbitrary `L`-structure `M : Type w` interprets an infinite linear order `(A, <)` in
`Language.strictOrder` (in any dimension and with any definable domain), then `M` interprets an
infinite linear order `(B, <)` (`B : Type w` in `M`'s universe) in dimension `1` with whole domain
`⊤`, witnessed by an `M`-definable strict order `S` on `M` and a surjective map `π₁ : M → B` such
that `∀ x y : M, S x y ↔ π₁ x < π₁ y`. -/
theorem exists_dim_one_interpretation_strictOrder_of_interpretable
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Type w'} [LinearOrder A] [Infinite A]
    [Language.strictOrder.Structure A] [StrictOrderedStructure Language.strictOrder A]
    (hI : Interpretable Language.strictOrder A L M) :
    ∃ (B : Type w) (instLO : LinearOrder B) (_ : @Infinite B)
      (instStr : Language.strictOrder.Structure B)
      (_ : @StrictOrderedStructure Language.strictOrder B _ instLO.toLT instStr)
      (S : M → M → Prop) (π₁ : M → B)
      (I₁ : @Interpretation Language.strictOrder B instStr L M _ (Set.univ : Set M)),
      (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2} ∧
      IsStrictOrder M S ∧
      Function.Surjective π₁ ∧
      (∀ x y : M, S x y ↔ @LT.lt B instLO.toLT (π₁ x) (π₁ y)) ∧
      ∃ hdim : I₁.dim = 1,
        I₁.domainFormula = ⊤ ∧
        ∀ x : {v : Fin I₁.dim → M // I₁.domainFormula.Realize v},
          I₁.coord x = π₁ (x.1 (hdim ▸ (0 : Fin 1))) := by
  obtain ⟨P, ⟨I⟩⟩ := hI
  have hpos : 0 < I.dim := dim_pos_of_infinite I
  obtain ⟨d₀⟩ := I.nonempty_domain
  obtain ⟨B, instLO, hinfB, S, π₁, hdefS, hstrict, hsurj₁, hS⟩ :=
    exists_definable₂_strictOrder_of_surjective_fin hpos (extCoord I d₀)
      (surjective_extCoord I d₀) (definable_extCoord_lt I d₀)
  let instStr : Language.strictOrder.Structure B :=
    @strictOrderStructure B instLO.toLT
  have hSOS : @StrictOrderedStructure Language.strictOrder B _ instLO.toLT instStr :=
    @strictOrderedStructure_strictOrderStructure B instLO.toLT
  let I₁ : @Interpretation Language.strictOrder B instStr L M _ (Set.univ : Set M) :=
    @ofWholeDimOneStrictOrder L M _ B instLO instStr hSOS S hdefS π₁ hsurj₁ hS
  exact ⟨B, instLO, hinfB, instStr, hSOS, S, π₁, I₁,
    hdefS, hstrict, hsurj₁, hS, rfl, rfl, fun _ ↦ rfl⟩

/-- If an arbitrary `L`-structure `M` interprets `(ℕ, <)` in `Language.strictOrder` (equipped with
its canonical strict-order structure `strictOrderStructure ℕ`), in any dimension and with any
definable domain, then `M` interprets `(ℕ, <)` in dimension `1` with whole domain `⊤`, witnessed by
an `M`-definable strict order `S` on `M` and a surjective map `π₁ : M → ℕ` such that
`∀ x y : M, S x y ↔ π₁ x < π₁ y`. -/
theorem exists_dim_one_interpretation_strictOrder_nat_of_interpretable
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hI : @Interpretable Language.strictOrder ℕ (strictOrderStructure ℕ) L M _) :
    let _ : Language.strictOrder.Structure ℕ := strictOrderStructure ℕ
    ∃ (S : M → M → Prop) (π₁ : M → ℕ)
      (I₁ : Interpretation Language.strictOrder ℕ L M (Set.univ : Set M)),
      (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2} ∧
      IsStrictOrder M S ∧
      Function.Surjective π₁ ∧
      (∀ x y : M, S x y ↔ π₁ x < π₁ y) ∧
      ∃ hdim : I₁.dim = 1,
        I₁.domainFormula = ⊤ ∧
        ∀ x : {v : Fin I₁.dim → M // I₁.domainFormula.Realize v},
          I₁.coord x = π₁ (x.1 (hdim ▸ (0 : Fin 1))) := by
  let _ : Language.strictOrder.Structure ℕ := strictOrderStructure ℕ
  obtain ⟨P, ⟨I⟩⟩ := hI
  have hpos : 0 < I.dim := dim_pos_of_infinite I
  obtain ⟨d₀⟩ := I.nonempty_domain
  obtain ⟨S, π₁, hdefS, hstrict, hsurj₁, hS⟩ :=
    exists_definable₂_strictOrder_nat_of_surjective_fin hpos (extCoord I d₀)
      (surjective_extCoord I d₀) (definable_extCoord_lt I d₀)
  let I₁ := ofWholeDimOneStrictOrder S hdefS π₁ hsurj₁ hS
  exact ⟨S, π₁, I₁, hdefS, hstrict, hsurj₁, hS, rfl, rfl, fun _ ↦ rfl⟩

/-- If an arbitrary `L`-structure `M : Type w` interprets an infinite linear order `(A, ≤)` in
`Language.order` (in any dimension and with any definable domain), then `M` interprets an infinite
linear order `(B, ≤)` (`B : Type w` in `M`'s universe) in dimension `1` with whole domain `⊤`,
witnessed by an `M`-definable strict order `S` on `M` and a surjective map `π₁ : M → B` such that
`∀ x y : M, S x y ↔ π₁ x < π₁ y`. -/
theorem exists_dim_one_interpretation_order_of_interpretable
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Type w'} [LinearOrder A] [Infinite A]
    [Language.order.Structure A] [Language.order.OrderedStructure A]
    (hI : Interpretable Language.order A L M) :
    ∃ (B : Type w) (instLO : LinearOrder B) (_ : @Infinite B)
      (instStr : Language.order.Structure B)
      (_ : @Language.OrderedStructure Language.order B _ instLO.toLE instStr)
      (S : M → M → Prop) (π₁ : M → B)
      (I₁ : @Interpretation Language.order B instStr L M _ (Set.univ : Set M)),
      (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2} ∧
      IsStrictOrder M S ∧
      Function.Surjective π₁ ∧
      (∀ x y : M, S x y ↔ @LT.lt B instLO.toLT (π₁ x) (π₁ y)) ∧
      ∃ hdim : I₁.dim = 1,
        I₁.domainFormula = ⊤ ∧
        ∀ x : {v : Fin I₁.dim → M // I₁.domainFormula.Realize v},
          I₁.coord x = π₁ (x.1 (hdim ▸ (0 : Fin 1))) := by
  obtain ⟨P, ⟨I⟩⟩ := hI
  have hpos : 0 < I.dim := dim_pos_of_infinite I
  obtain ⟨d₀⟩ := I.nonempty_domain
  obtain ⟨B, instLO, hinfB, S, π₁, hdefS, hstrict, hsurj₁, hS⟩ :=
    exists_definable₂_strictOrder_of_surjective_fin hpos (extCoord I d₀)
      (surjective_extCoord I d₀) (definable_extCoord_lt_of_order I d₀)
  let instStr : Language.order.Structure B :=
    @orderStructure B instLO.toLE
  have hOS : @Language.OrderedStructure Language.order B _ instLO.toLE instStr :=
    @orderedStructure_orderStructure B instLO.toLE
  let I₁ : @Interpretation Language.order B instStr L M _ (Set.univ : Set M) :=
    @ofWholeDimOneOrder L M _ B instLO instStr hOS S hdefS π₁ hsurj₁ hS
  exact ⟨B, instLO, hinfB, instStr, hOS, S, π₁, I₁,
    hdefS, hstrict, hsurj₁, hS, rfl, rfl, fun _ ↦ rfl⟩

/-- If an arbitrary `L`-structure `M` interprets `(ℕ, ≤)` in `Language.order` (equipped with its
canonical order structure `orderStructure ℕ`), in any dimension and with any definable domain, then
`M` interprets `(ℕ, ≤)` in dimension `1` with whole domain `⊤`, witnessed by an `M`-definable
strict order `S` on `M` and a surjective map `π₁ : M → ℕ` such that
`∀ x y : M, S x y ↔ π₁ x < π₁ y`. -/
theorem exists_dim_one_interpretation_order_nat_of_interpretable
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hI : @Interpretable Language.order ℕ (orderStructure ℕ) L M _) :
    let _ : Language.order.Structure ℕ := orderStructure ℕ
    ∃ (S : M → M → Prop) (π₁ : M → ℕ)
      (I₁ : Interpretation Language.order ℕ L M (Set.univ : Set M)),
      (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2} ∧
      IsStrictOrder M S ∧
      Function.Surjective π₁ ∧
      (∀ x y : M, S x y ↔ π₁ x < π₁ y) ∧
      ∃ hdim : I₁.dim = 1,
        I₁.domainFormula = ⊤ ∧
        ∀ x : {v : Fin I₁.dim → M // I₁.domainFormula.Realize v},
          I₁.coord x = π₁ (x.1 (hdim ▸ (0 : Fin 1))) := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  obtain ⟨P, ⟨I⟩⟩ := hI
  have hpos : 0 < I.dim := dim_pos_of_infinite I
  obtain ⟨d₀⟩ := I.nonempty_domain
  obtain ⟨S, π₁, hdefS, hstrict, hsurj₁, hS⟩ :=
    exists_definable₂_strictOrder_nat_of_surjective_fin hpos (extCoord I d₀)
      (surjective_extCoord I d₀) (definable_extCoord_lt_of_order I d₀)
  let I₁ := ofWholeDimOneOrder S hdefS π₁ hsurj₁ hS
  exact ⟨S, π₁, I₁, hdefS, hstrict, hsurj₁, hS, rfl, rfl, fun _ ↦ rfl⟩

end PropositionFiveTwo

end Papers.arxiv_2609_36313
