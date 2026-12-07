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

public import Papers.arxiv_2609_36313.MinimalOrders

import Papers.arxiv_2609_36313.OmegaQE
import Mathlib.Data.Set.Finite.Lattice

/-!
# Extending Preorders, Stabilization to Linearity, and Minimality of $(\omega, <, f)$

This module formalizes the first part of Section 3.2 (lines 318–363) of Grzegorz Jagiella,
*On canonicity of almost linear minimal orders* (`arXiv:2609.36313v2`), under standard Lean
axioms.

## Main declarations

- `preorderOfStrictOrder`, `isPreorder_preorderOfStrictOrder`, `total_preorderOfStrictOrder`,
  `relStrictPart_preorderOfStrictOrder`, `relBicomparable_preorderOfStrictOrder`,
  `definableRel₂_preorderOfStrictOrder`, `equivalence_relIncomp_relStrictPart_of_total`,
  `interpretsLinearOrder_iff_exists_linear_preorder`,
  `interpretsOmega_iff_exists_linear_preorder`: correspondence between orders with transitive
  incomparability and linear preorders, and characterization of interpreting $\omega$.
- `preorderPlus`, `isPreorder_preorderPlus`, `le_preorderPlus`, `definableRel₂_preorderPlus`,
  `incompMax`, `definableRel₂_incompMax`, `preorderPlus_iff_or_incompMax`,
  `relStrictPart_le_relStrictPart_preorderPlus`: upper-cone preorder extension $P^+$, maximal
  incomparable elements $A_P$, and strict-part monotonicity.
- `finite_incompPart_of_infinite_chain`, `finite_relBicomparable_of_infinite_chain`,
  `incompPart_preorderPlus_subset`, `mem_upperPart_preorderPlus_of_maximal_incompPart`,
  `preorderIter`, `isPreorder_preorderIter`, `definableRel₂_preorderIter`,
  `relStrictPart_preorderIter_mono`: finiteness of bicomparability classes, shrinkage of
  $I_{<_P}(M)$ under $P \mapsto P^+$, and the iterated sequence $P_i$.
- `total_of_eq_preorderPlus`: stabilization $P = P^+$ implies linearity of $P$.
- `NatOrderFunFunc`, `natOrderFunLang`, `natOrderFunStructure`,
  `dimOneInterprets_natOrderFun_of_surjective`,
  `isMinimal_natOrderFun_iff_eventually_const_sub`,
  `isMinimal_natOrderFun_iff_eventually_add_const`: minimality criterion for $(\mathbb{N}, <, f)$
  when $f(n) \ge n$.

## Source correspondence

- Section 3.2, Fact 3.7 (`minimal2.tex`, lines 318–320):
  `preorderOfStrictOrder`, `equivalence_relIncomp_relStrictPart_of_total`,
  `interpretsLinearOrder_iff_exists_linear_preorder`,
  `interpretsOmega_iff_exists_linear_preorder`.
- Section 3.2, Lemma 3.8 (`minimal2.tex`, lines 322–340):
  `preorderPlus`, `incompMax`, `preorderPlus_iff_or_incompMax`,
  `relStrictPart_le_relStrictPart_preorderPlus`.
- Section 3.2, Lemma 3.9 (`minimal2.tex`, lines 344–352, 375):
  `finite_relBicomparable_of_infinite_chain`, `incompPart_preorderPlus_subset`,
  `mem_upperPart_preorderPlus_of_maximal_incompPart`, `preorderIter`,
  `total_of_eq_preorderPlus`.
- Section 3.2, Lemma 3.10 (`minimal2.tex`, lines 355–363):
  `NatOrderFunFunc`, `natOrderFunLang`, `natOrderFunStructure`,
  `isMinimal_natOrderFun_iff_eventually_const_sub`,
  `isMinimal_natOrderFun_iff_eventually_add_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language

/-! ### 1. Linear Preorders and Interpreting Linear Orders / $\omega$ -/

section LinearPreorders

universe u v w

section PurePreorderOfStrictOrder
variable {M : Type w}

/-- The total binary relation `R x y ∨ RelIncomp R x y` associated to a binary relation `R`. -/
@[expose]
def preorderOfStrictOrder (R : M → M → Prop) (x y : M) : Prop := R x y ∨ RelIncomp R x y
/-- Definitional unfolding of `preorderOfStrictOrder`. -/
theorem preorderOfStrictOrder_def (R : M → M → Prop) (x y : M) :
    preorderOfStrictOrder R x y = (R x y ∨ RelIncomp R x y) := rfl
/-- Characterization of `preorderOfStrictOrder`. -/
@[simp, grind =] theorem preorderOfStrictOrder_iff {R : M → M → Prop} {x y : M} :
    preorderOfStrictOrder R x y ↔ R x y ∨ RelIncomp R x y := Iff.rfl

/-- When `R` is a strict partial order whose incomparability relation is an equivalence relation,
`preorderOfStrictOrder R` is a preorder on `M`. -/
theorem isPreorder_preorderOfStrictOrder {R : M → M → Prop} [IsStrictOrder M R]
    (heq : Equivalence (RelIncomp R)) : IsPreorder M (preorderOfStrictOrder R) where
  refl x := Or.inr (heq.refl x)
  trans x _ z hxy hyz := by
    rcases hxy with h₁ | h₁ <;> rcases hyz with h₂ | h₂
    · exact Or.inl (_root_.trans h₁ h₂)
    · exact Or.inl ((rel_congr_of_equivalence_relIncomp heq (heq.refl x) h₂).mp h₁)
    · exact Or.inl ((rel_congr_of_equivalence_relIncomp heq (heq.symm h₁) (heq.refl z)).mp h₂)
    · exact Or.inr (heq.trans h₁ h₂)

/-- `preorderOfStrictOrder R` is always a total relation on `M`. -/
instance total_preorderOfStrictOrder (R : M → M → Prop) : Std.Total (preorderOfStrictOrder R) :=
  ⟨fun x y ↦ by simp only [preorderOfStrictOrder_iff, relIncomp_iff]; tauto⟩

/-- For any strict partial order `R`, the strict part of `preorderOfStrictOrder R` is `R`. -/
@[simp] theorem relStrictPart_preorderOfStrictOrder {R : M → M → Prop} [IsStrictOrder M R] :
    RelStrictPart (preorderOfStrictOrder R) = R := by
  ext x y; simp only [relStrictPart_iff, preorderOfStrictOrder_iff, relIncomp_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim id fun hi ↦ (h₂ (Or.inr ⟨hi.2, hi.1⟩)).elim,
    fun h ↦ ⟨Or.inl h, fun h' ↦ h'.elim (asymm h) fun hi ↦ hi.2 h⟩⟩

/-- For any strict partial order `R`, bicomparability under `preorderOfStrictOrder R` coincides
with `RelIncomp R`. -/
@[simp] theorem relBicomparable_preorderOfStrictOrder {R : M → M → Prop} [IsStrictOrder M R] :
    RelBicomparable (preorderOfStrictOrder R) = RelIncomp R := by
  ext x y; simp only [relBicomparable_iff, preorderOfStrictOrder_iff, relIncomp_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun hxy ↦ h₂.elim (asymm hxy) fun hi ↦ hi.2 hxy,
      fun hyx ↦ h₁.elim (asymm hyx) fun hi ↦ hi.2 hyx⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨Or.inr ⟨h₁, h₂⟩, Or.inr ⟨h₂, h₁⟩⟩⟩

/-- If `R` is `A`-definable, then `preorderOfStrictOrder R` is `A`-definable. -/
theorem definableRel₂_preorderOfStrictOrder {A : Set M} {L : Language.{u, v}} [L.Structure M]
    {R : M → M → Prop} (hR : DefinableRel₂ A L R) : DefinableRel₂ A L (preorderOfStrictOrder R) :=
  hR.or hR.relIncomp

/-- For any total preorder `P`, the incomparability relation of `RelStrictPart P` is an
equivalence relation. -/
theorem equivalence_relIncomp_relStrictPart_of_total (P : M → M → Prop) [IsPreorder M P]
    [Std.Total P] : Equivalence (RelIncomp (RelStrictPart P)) := by
  have heq : RelIncomp (RelStrictPart P) = RelBicomparable P := by
    ext x y; exact relIncomp_relStrictPart_iff_relBicomparable P
  exact heq ▸ equivalence_relBicomparable P
end PurePreorderOfStrictOrder

/-- A structure `(L, M)` interprets an infinite linear order in dimension `1` if and only if `M`
admits an `M`-definable total preorder whose strict part has an infinite chain. -/
theorem interpretsLinearOrder_iff_exists_linear_preorder {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    InterpretsLinearOrder L M ↔
      ∃ P : M → M → Prop, DefinableRel₂ (Set.univ : Set M) L P ∧
        IsPreorder M P ∧ Std.Total P ∧ ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C := by
  rw [interpretsLinearOrder_iff_exists_chain_and_antichain]
  constructor
  · rintro ⟨R, hdef, hso, hchain, hant⟩
    have heq := (@equivalence_relIncomp_iff_forall_isAntichain_incompSet M R hso).mpr hant
    refine ⟨preorderOfStrictOrder R, definableRel₂_preorderOfStrictOrder hdef,
      @isPreorder_preorderOfStrictOrder M R hso heq, total_preorderOfStrictOrder R, ?_⟩
    rwa [@relStrictPart_preorderOfStrictOrder M R hso]
  · rintro ⟨P, hdef, hpre, htot, hchain⟩
    have heq := @equivalence_relIncomp_relStrictPart_of_total M P hpre htot
    exact ⟨RelStrictPart P, hdef.relStrictPart, @isStrictOrder_relStrictPart M P hpre, hchain,
      (@equivalence_relIncomp_iff_forall_isAntichain_incompSet M (RelStrictPart P)
        (@isStrictOrder_relStrictPart M P hpre)).mp heq⟩

/-- On a minimal structure equipped with an `M`-definable strict partial order `lt₀` of
`Type(ω)` or `Type(ω*)`, interpreting `(ℕ, <)` is equivalent to interpreting an infinite linear
order. -/
theorem interpretsOmega_iff_interpretsLinearOrder_of_isTypeOm_or_isTypemO {L : Language.{u, v}}
    {M : Type w} [L.Structure M] (hmin : L.IsMinimal M) {lt₀ : M → M → Prop}
    [IsStrictOrder M lt₀] (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀)
    (htype : IsTypeOm lt₀ ∨ IsTypemO lt₀) :
    InterpretsOmega L M ↔ InterpretsLinearOrder L M := by
  refine ⟨InterpretsOmega.interpretsLinearOrder, fun ⟨A, _, R, _, hR⟩ ↦ ?_⟩
  classical
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  have hintA : @DimOneInterprets L M _ Language.strictOrder A (strictOrderStructure A) :=
    (dimOneInterprets_strictOrder_iff A).mpr ⟨R, hR⟩
  have hminA : @Language.IsMinimal Language.strictOrder A (strictOrderStructure A) :=
    @isMinimal_of_dimOneInterprets L M _ Language.strictOrder A (strictOrderStructure A)
      hmin _ hintA
  obtain ⟨π, hsurj, hker, hfun, hrel⟩ := hintA
  obtain ⟨R', hR'₁, -, hiso⟩ := infinite_minimal_linearOrder_interdefinable hminA
  let S : M → M → Prop := fun x y ↦ R' (π x) (π y)
  have hS_def : DefinableRel₂ (Set.univ : Set M) L S :=
    DimOneInterprets.definable_preimage hsurj hker hfun hrel hR'₁
  rcases hiso with h₁ | h₂
  · obtain ⟨e⟩ := h₁
    have hS_so : IsStrictOrder M S :=
      { irrefl := fun x hx ↦ Nat.lt_irrefl (e (π x)) (e.map_rel_iff.mpr hx)
        trans := fun _ _ _ ha hb ↦ e.map_rel_iff.mp (lt_trans (e.map_rel_iff.mpr ha)
          (e.map_rel_iff.mpr hb)) }
    exact ⟨S, orderInterprets_iff_exists_surjective.mpr ⟨hS_def, hS_so, e ∘ π,
      e.surjective.comp hsurj, fun _ _ ↦ e.map_rel_iff.symm⟩⟩
  · exfalso
    obtain ⟨e⟩ := h₂
    let ψ : M → ℕ ⊕ₗ ℕᵒᵈ := e ∘ π
    have hS_iff : ∀ x y : M, S x y ↔ ψ x < ψ y := fun _ _ ↦ e.map_rel_iff.symm
    let _ : IsStrictOrder M S :=
      { irrefl := fun x hx ↦ lt_irrefl (ψ x) ((hS_iff x x).mp hx)
        trans := fun _ _ _ ha hb ↦ (hS_iff _ _).mpr (lt_trans ((hS_iff _ _).mp ha)
          ((hS_iff _ _).mp hb)) }
    choose g hg using (show Function.Surjective ψ from e.surjective.comp hsurj)
    let f₁ : ℕ → M := fun n ↦ g (Sum.inlₗ n)
    have hf₁ : ∀ i j : ℕ, i < j → S (f₁ i) (f₁ j) := fun i j hij ↦ (hS_iff _ _).mpr <| by
      dsimp only [f₁]; rw [hg, hg]; exact Sum.Lex.toLex_lt_toLex.mpr (.inl hij)
    let f₂ : ℕ → M := fun n ↦ g (Sum.inrₗ (OrderDual.toDual n))
    have hf₂ : ∀ i j : ℕ, i < j → S (f₂ j) (f₂ i) := fun i j hij ↦ (hS_iff _ _).mpr <| by
      dsimp only [f₂]; rw [hg, hg]; exact Sum.Lex.toLex_lt_toLex.mpr (.inr hij)
    have hf₁_inj : Function.Injective f₁ := fun i j hij ↦
      (lt_trichotomy i j).elim (fun h ↦ (irrefl_of S (f₁ j) (hij ▸ hf₁ i j h)).elim) fun h ↦
        h.elim id fun hgt ↦ (irrefl_of S (f₁ j) (hij ▸ hf₁ j i hgt)).elim
    have hchainS : ∃ C : Set M, C.Infinite ∧ IsChain S C := ⟨Set.range f₁,
      Set.infinite_range_of_injective hf₁_inj, by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact (lt_trichotomy i j).elim (fun h ↦ Or.inl (hf₁ i j h)) fun h ↦
          h.elim (fun heq ↦ (hne (congr_arg f₁ heq)).elim) fun hgt ↦ Or.inr (hf₁ j i hgt)⟩
    have hasc := (exists_ascending_chain_iff hmin hS_def).mp ⟨f₁, hf₁⟩
    have hdesc := (exists_descending_chain_iff hmin hS_def).mp ⟨f₂, hf₂⟩
    rcases htype.elim (type_fixed_of_isTypeOm hmin hlt₀ hS_def hchainS)
      (type_fixed_of_isTypemO hmin hlt₀ hS_def hchainS) with hOmS | hmOS
    · exact hdesc.elim (fun hmOS ↦ not_isTypeOm_and_isTypemO hmin ⟨hOmS, hmOS⟩)
        (fun hOmOS ↦ not_isTypeOm_and_isTypeOmO hmin ⟨hOmS, hOmOS⟩)
    · exact hasc.elim (fun hOmS ↦ not_isTypeOm_and_isTypemO hmin ⟨hOmS, hmOS⟩)
        (fun hOmOS ↦ not_isTypemO_and_isTypeOmO hmin ⟨hmOS, hOmOS⟩)

/-- On a minimal structure equipped with an `M`-definable strict partial order `lt₀` of
`Type(ω)` or `Type(ω*)`, `M` interprets `(ℕ, <)` iff `M` admits an `M`-definable total preorder
with infinite strict chains. -/
theorem interpretsOmega_iff_exists_linear_preorder_of_isTypeOm_or_isTypemO
    {L : Language.{u, v}} {M : Type w} [L.Structure M] (hmin : L.IsMinimal M)
    {lt₀ : M → M → Prop} [IsStrictOrder M lt₀] (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀)
    (htype : IsTypeOm lt₀ ∨ IsTypemO lt₀) :
    InterpretsOmega L M ↔
      ∃ P : M → M → Prop, DefinableRel₂ (Set.univ : Set M) L P ∧
        IsPreorder M P ∧ Std.Total P ∧ ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C :=
  (interpretsOmega_iff_interpretsLinearOrder_of_isTypeOm_or_isTypemO hmin hlt₀ htype).trans
    interpretsLinearOrder_iff_exists_linear_preorder

/-- On a minimal structure equipped with an `M`-definable strict partial order `lt₀` of
`Type(ω)`, `M` interprets `(ℕ, <)` if and only if `M` admits an `M`-definable total preorder with
infinite strict chains. -/
theorem interpretsOmega_iff_exists_linear_preorder {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hmin : L.IsMinimal M) {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀) (hOm : IsTypeOm lt₀) :
    InterpretsOmega L M ↔
      ∃ P : M → M → Prop, DefinableRel₂ (Set.univ : Set M) L P ∧
        IsPreorder M P ∧ Std.Total P ∧ ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C :=
  interpretsOmega_iff_exists_linear_preorder_of_isTypeOm_or_isTypemO hmin hlt₀ (Or.inl hOm)
end LinearPreorders

/-! ### 2. One-Step Preorder Extension $P^+$, Maximal Incomparables $A_P$, and Iterates -/

section PreorderExtension
universe u v w
section PurePreorderPlus
variable {M : Type w}

/-- The one-step upper-cone extension `P⁺` of a binary relation `P`:
`preorderPlus P x y` holds iff `upperCone (RelStrictPart P) y ⊆ upperCone (RelStrictPart P) x`. -/
@[expose]
def preorderPlus (P : M → M → Prop) (x y : M) : Prop :=
  upperCone (RelStrictPart P) y ⊆ upperCone (RelStrictPart P) x
/-- Definitional unfolding of `preorderPlus`. -/
theorem preorderPlus_def (P : M → M → Prop) (x y : M) :
    preorderPlus P x y = (upperCone (RelStrictPart P) y ⊆ upperCone (RelStrictPart P) x) := rfl
/-- Characterization of `preorderPlus`. -/
@[simp, grind =] theorem preorderPlus_iff {P : M → M → Prop} {x y : M} :
    preorderPlus P x y ↔ upperCone (RelStrictPart P) y ⊆ upperCone (RelStrictPart P) x := Iff.rfl

/-- `preorderPlus P` is a preorder on `M` for any binary relation `P`. -/
instance isPreorder_preorderPlus (P : M → M → Prop) : IsPreorder M (preorderPlus P) where
  refl _ := Subset.rfl
  trans _ _ _ hxy hyz := Subset.trans hyz hxy

/-- When `P` is a preorder, `preorderPlus P` extends `P`. -/
theorem le_preorderPlus {P : M → M → Prop} [IsPreorder M P] {x y : M} (h : P x y) :
    preorderPlus P x y := fun _ hz ↦
  ⟨_root_.trans h hz.1, fun hzx ↦ hz.2 (_root_.trans hzx h)⟩

/-- Relation `A_P(x, y)` asserting that `y` is a `RelStrictPart P`-maximal element of the
`P`-incomparable set of `x`. -/
@[expose]
def incompMax (P : M → M → Prop) (x y : M) : Prop :=
  RelIncomp P x y ∧ ¬ ∃ z : M, RelIncomp P x z ∧ RelStrictPart P y z
/-- Definitional unfolding of `incompMax`. -/
theorem incompMax_def (P : M → M → Prop) (x y : M) :
    incompMax P x y = (RelIncomp P x y ∧ ¬ ∃ z : M, RelIncomp P x z ∧ RelStrictPart P y z) := rfl
/-- Characterization of `incompMax`. -/
@[simp, grind =] theorem incompMax_iff {P : M → M → Prop} {x y : M} :
    incompMax P x y ↔ RelIncomp P x y ∧ ¬ ∃ z : M, RelIncomp P x z ∧ RelStrictPart P y z :=
  Iff.rfl

/-- Characterization of `preorderPlus P` via `incompMax P`: for a preorder `P`,
`preorderPlus P x y ↔ P x y ∨ incompMax P x y`. -/
theorem preorderPlus_iff_or_incompMax {P : M → M → Prop} [IsPreorder M P] {x y : M} :
    preorderPlus P x y ↔ P x y ∨ incompMax P x y := by
  constructor
  · intro hplus
    by_cases hxy : P x y
    · exact Or.inl hxy
    · refine Or.inr ⟨relIncomp_iff.mpr ⟨hxy, fun hyx ↦ ?_⟩, fun ⟨z, hxz, hyz⟩ ↦ ?_⟩
      · have hxx : RelStrictPart P x x := hplus ⟨hyx, hxy⟩; exact hxx.2 hxx.1
      · exact (relIncomp_iff.mp hxz).1 (hplus hyz).1
  · rintro (hxy | ⟨hinc, hmax⟩)
    · exact le_preorderPlus hxy
    · intro z hyz
      have hcomp : ¬ RelIncomp P x z := fun hxz ↦ hmax ⟨z, hxz, hyz⟩
      rw [relIncomp_iff, not_and_or, not_not, not_not] at hcomp
      have hnzx : ¬ P z x := fun hzx ↦ (relIncomp_iff.mp hinc).2 (_root_.trans hyz.1 hzx)
      exact ⟨hcomp.resolve_right hnzx, hnzx⟩

/-- For any preorder `P`, the strict part of `preorderPlus P` extends the strict part of `P`. -/
theorem relStrictPart_le_relStrictPart_preorderPlus {P : M → M → Prop} [IsPreorder M P] {x y : M}
    (h : RelStrictPart P x y) : RelStrictPart (preorderPlus P) x y :=
  ⟨le_preorderPlus h.1, fun hyx ↦ (preorderPlus_iff_or_incompMax.mp hyx).elim h.2
    fun hmax ↦ (relIncomp_iff.mp hmax.1).2 h.1⟩

/-- Monotonicity of `incompPart` under `preorderPlus`:
`incompPart (RelStrictPart (preorderPlus P)) ⊆ incompPart (RelStrictPart P)`. -/
theorem incompPart_preorderPlus_subset {P : M → M → Prop} [IsPreorder M P] :
    incompPart (RelStrictPart (preorderPlus P)) ⊆ incompPart (RelStrictPart P) := fun _ ha ↦
  ha.subset fun _ hx hni ↦ hx fun h ↦ hni
    (h.imp relStrictPart_le_relStrictPart_preorderPlus relStrictPart_le_relStrictPart_preorderPlus)

/-- Iterated upper-cone extension of a binary relation `P`: `P_0 = P` and `P_{i+1} = (P_i)⁺`. -/
@[expose]
def preorderIter (P : M → M → Prop) : ℕ → M → M → Prop
  | 0 => P
  | i + 1 => preorderPlus (preorderIter P i)
/-- Base step `preorderIter P 0 = P`. -/
@[simp] theorem preorderIter_zero (P : M → M → Prop) : preorderIter P 0 = P := rfl
/-- Inductive step `preorderIter P (i + 1) = preorderPlus (preorderIter P i)`. -/
@[simp] theorem preorderIter_succ (P : M → M → Prop) (i : ℕ) :
    preorderIter P (i + 1) = preorderPlus (preorderIter P i) := rfl

/-- Every iterate `preorderIter P i` of a preorder `P` is a preorder on `M`. -/
instance isPreorder_preorderIter (P : M → M → Prop) [IsPreorder M P] :
    ∀ i : ℕ, IsPreorder M (preorderIter P i)
  | 0 => inferInstanceAs (IsPreorder M P)
  | _ + 1 => isPreorder_preorderPlus _

/-- Monotonicity of `preorderIter P i` in `i`. -/
theorem le_preorderIter {P : M → M → Prop} [IsPreorder M P] {i j : ℕ} (hij : i ≤ j) {x y : M}
    (h : preorderIter P i x y) : preorderIter P j x y := by
  induction hij with
  | refl => exact h
  | @step _ _ ih => exact le_preorderPlus ih

/-- Monotonicity of `RelStrictPart (preorderIter P i)` in `i`. -/
theorem relStrictPart_preorderIter_mono {P : M → M → Prop} [IsPreorder M P] {i j : ℕ}
    (hij : i ≤ j) {x y : M} (h : RelStrictPart (preorderIter P i) x y) :
    RelStrictPart (preorderIter P j) x y := by
  induction hij with
  | refl => exact h
  | @step _ _ ih => exact relStrictPart_le_relStrictPart_preorderPlus ih

/-- Any `RelStrictPart P`-chain remains a `RelStrictPart (preorderIter P i)`-chain for all `i`. -/
theorem isChain_relStrictPart_preorderIter {P : M → M → Prop} [IsPreorder M P] {C : Set M}
    (hC : IsChain (RelStrictPart P) C) (i : ℕ) :
    IsChain (RelStrictPart (preorderIter P i)) C := fun _ hx _ hy hne ↦
  (hC hx hy hne).imp (relStrictPart_preorderIter_mono (Nat.zero_le i))
    (relStrictPart_preorderIter_mono (Nat.zero_le i))
end PurePreorderPlus

section DefinabilityAndMinimalProperties

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma definableRel₂_forall_fin3 {A : Set M} {S : Set (Fin 3 → M)}
    (hS : A.Definable L S) :
    DefinableRel₂ A L (fun x y ↦ ∀ z : M, ![x, y, z] ∈ S) := by
  rw [definableRel₂_iff_definable]
  let idx : Fin 3 → Fin 2 ⊕ Fin 1 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
  refine (congr_arg (Set.Definable A L) (Set.ext fun v ↦ ?_)).mpr
    ((hS.preimage_comp idx).forall_of_finite)
  simp only [mem_ofPred_eq, mem_preimage]
  have hcomp : ∀ u : Fin 1 → M, Sum.elim v u ∘ idx = ![v 0, v 1, u 0] := fun u ↦ by
    ext i; fin_cases i <;> rfl
  exact ⟨fun h u ↦ (hcomp u).symm ▸ h (u 0), fun h z ↦ hcomp (fun _ ↦ z) ▸ h (fun _ ↦ z)⟩

/-- If `P` is `A`-definable, then `preorderPlus P` is `A`-definable. -/
theorem definableRel₂_preorderPlus {A : Set M} {P : M → M → Prop}
    (hP : DefinableRel₂ A L P) : DefinableRel₂ A L (preorderPlus P) := by
  have hS := hP.relStrictPart
  have h₃ : A.Definable L
      {w : Fin 3 → M | ¬ RelStrictPart P (w 1) (w 2) ∨ RelStrictPart P (w 0) (w 2)} :=
    (hS.preimage_comp ![1, 2]).compl.union (hS.preimage_comp ![0, 2])
  convert definableRel₂_forall_fin3 h₃ using 1
  ext x y
  simp only [preorderPlus_iff, subset_def, mem_upperCone_iff]
  exact forall_congr' fun _ ↦ imp_iff_not_or

/-- If `P` is `A`-definable, then `incompMax P` is `A`-definable. -/
theorem definableRel₂_incompMax {A : Set M} {P : M → M → Prop}
    (hP : DefinableRel₂ A L P) : DefinableRel₂ A L (incompMax P) := by
  have h₃ : A.Definable L
      {w : Fin 3 → M | ¬ (RelIncomp P (w 0) (w 2) ∧ RelStrictPart P (w 1) (w 2))} :=
    ((hP.relIncomp.preimage_comp ![0, 2]).inter (hP.relStrictPart.preimage_comp ![1, 2])).compl
  convert hP.relIncomp.and (definableRel₂_forall_fin3 h₃) using 1
  ext x y
  simp [incompMax_iff]

/-- Every iterate `preorderIter P i` of an `A`-definable relation `P` is `A`-definable. -/
theorem definableRel₂_preorderIter {A : Set M} {P : M → M → Prop}
    (hP : DefinableRel₂ A L P) : ∀ i : ℕ, DefinableRel₂ A L (preorderIter P i)
  | 0 => hP
  | i + 1 => definableRel₂_preorderPlus (definableRel₂_preorderIter hP i)

/-- Every `M`-definable strict partial order `R` on a minimal structure with an infinite chain
has finite `incompPart R`. -/
theorem finite_incompPart_of_infinite_chain (hmin : L.IsMinimal M) {R : M → M → Prop}
    [IsStrictOrder M R] (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain R C) :
    (incompPart R).Finite := by
  rcases isType_cases hmin hR with h₀ | hOm | hmO | hOmO
  · exfalso
    obtain ⟨C, hCinf, hC⟩ := hchain
    have hsub : C ⊆ (incompPart R)ᶜ := fun x hxC hxI ↦ by
      have hdiff : (C \ {x}).Infinite := hCinf.sdiff (Set.finite_singleton x)
      refine hdiff (hxI.subset fun y ⟨hyC, hyne⟩ hni ↦ hni ?_)
      exact (hC hyC hxC hyne).elim Or.inl Or.inr
    exact hCinf (h₀.subset hsub)
  · exact hOm.subset (disjoint_lowerPart_incompPart R hmin).symm.subset_compl_right
  · exact hmO.subset (disjoint_upperPart_incompPart R hmin).symm.subset_compl_right
  · exact hOmO.2.2

/-- Every bicomparability class of an `M`-definable preorder on a minimal structure with an
infinite strict chain is finite. -/
theorem finite_relBicomparable_of_infinite_chain (hmin : L.IsMinimal M) {P : M → M → Prop}
    [IsPreorder M P] (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C) (b : M) :
    {a : M | RelBicomparable P a b}.Finite := by
  let B : Set M := {a : M | RelBicomparable P a b}
  have hBdef : (Set.univ : Set M).Definable₁ L B := hP.relBicomparable.definable₁_left (mem_univ b)
  rcases hmin.2 B hBdef with hBfin | hBcfin
  · exact hBfin
  · exfalso
    obtain ⟨C, hCinf, hC⟩ := hchain
    have hCB_inf : (C \ Bᶜ).Infinite := hCinf.sdiff hBcfin
    obtain ⟨x, hxC, hxnBc⟩ := hCB_inf.nonempty
    obtain ⟨y, ⟨hyC, hynBc⟩, hyne⟩ := (hCB_inf.sdiff (Set.finite_singleton x)).nonempty
    have hxB : RelBicomparable P x b := not_not.mp hxnBc
    have hyB : RelBicomparable P y b := not_not.mp hynBc
    have hxyB : RelBicomparable P x y :=
      (equivalence_relBicomparable P).trans hxB ((equivalence_relBicomparable P).symm hyB)
    exact (hC hxC hyC (Ne.symm hyne)).elim (fun h ↦ h.2 hxyB.2) (fun h ↦ h.2 hxyB.1)

/-- If `b ∈ incompPart (RelStrictPart P)` is `RelStrictPart P`-maximal in
`incompPart (RelStrictPart P)` for an `M`-definable preorder `P` with an infinite strict chain on
a minimal structure, then `b ∈ upperPart (RelStrictPart (preorderPlus P))`. -/
theorem mem_upperPart_preorderPlus_of_maximal_incompPart (hmin : L.IsMinimal M)
    {P : M → M → Prop} [IsPreorder M P] (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C) {b : M}
    (hb : b ∈ incompPart (RelStrictPart P))
    (hbmax : ∀ y ∈ incompPart (RelStrictPart P), ¬ RelStrictPart P b y) :
    b ∈ upperPart (RelStrictPart (preorderPlus P)) := by
  classical
  let R := RelStrictPart P
  have hR : DefinableRel₂ (Set.univ : Set M) L R := hP.relStrictPart
  have hUp_fin : (upperCone R b).Finite := hb.subset fun _ hx hni ↦ hni (Or.inr hx)
  have hInc_x_fin : ∀ x ∈ upperCone R b, (incompSet P x).Finite := fun x hbx ↦
    ((hmin.2 (incompSet R x) (hR.incompSet (mem_univ x))).resolve_right
      fun hxI ↦ hbmax x hxI hbx).subset fun _ ha ↦ relIncomp_relStrictPart_iff.mpr (Or.inl ha)
  have hInc_b_cofin : (incompSet P b)ᶜ.Finite :=
    (hb.union (finite_relBicomparable_of_infinite_chain hmin hP hchain b)).subset fun a ha ↦
      if haR : a ∈ incompSet R b then Or.inr ((relIncomp_relStrictPart_iff.mp haR).resolve_left ha)
      else Or.inl haR
  let C : Set M := incompSet P b \ ⋃ x ∈ upperCone R b, incompSet P x
  have hCc_fin : Cᶜ.Finite := by
    have heq : Cᶜ = (incompSet P b)ᶜ ∪ ⋃ x ∈ upperCone R b, incompSet P x := by
      ext a; simp [C]; tauto
    exact heq ▸ hInc_b_cofin.union (hUp_fin.biUnion hInc_x_fin)
  have hC_plus : ∀ a ∈ C, preorderPlus P a b := fun a ⟨hab_inc, ha_notU⟩ x hbx ↦ by
    have hax_comp : ¬ RelIncomp P a x := fun hax ↦ ha_notU (mem_biUnion hbx hax)
    rw [relIncomp_iff, not_and_or, not_not, not_not] at hax_comp
    have hnxa : ¬ P x a := fun hxa ↦ (relIncomp_iff.mp hab_inc).2 (_root_.trans hbx.1 hxa)
    exact ⟨hax_comp.resolve_right hnxa, hnxa⟩
  obtain ⟨C₀, hC₀inf, hC₀⟩ := hchain
  have hchain_plus : ∃ C₀ : Set M, C₀.Infinite ∧ IsChain (RelStrictPart (preorderPlus P)) C₀ :=
    ⟨C₀, hC₀inf, fun _ hx _ hy hne ↦ (hC₀ hx hy hne).imp
      relStrictPart_le_relStrictPart_preorderPlus relStrictPart_le_relStrictPart_preorderPlus⟩
  have hbi_plus_fin : {a : M | RelBicomparable (preorderPlus P) a b}.Finite :=
    finite_relBicomparable_of_infinite_chain hmin (definableRel₂_preorderPlus hP) hchain_plus b
  exact (hCc_fin.union hbi_plus_fin).subset fun a ha ↦
    if haC : a ∈ C then Or.inr (not_not.mp fun hnbi ↦
      ha (relStrictPart_iff_not_relBicomparable.mpr ⟨hC_plus a haC, hnbi⟩))
    else Or.inl haC

/-- Any `RelStrictPart P`-maximal element of `incompPart (RelStrictPart P)` leaves `incompPart`
after one `preorderPlus` step. -/
theorem notMem_incompPart_preorderPlus_of_maximal_incompPart (hmin : L.IsMinimal M)
    {P : M → M → Prop} [IsPreorder M P] (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C) {b : M}
    (hb : b ∈ incompPart (RelStrictPart P))
    (hbmax : ∀ y ∈ incompPart (RelStrictPart P), ¬ RelStrictPart P b y) :
    b ∉ incompPart (RelStrictPart (preorderPlus P)) :=
  Set.disjoint_left.mp (disjoint_upperPart_incompPart (RelStrictPart (preorderPlus P)) hmin)
    (mem_upperPart_preorderPlus_of_maximal_incompPart hmin hP hchain hb hbmax)
end DefinabilityAndMinimalProperties
end PreorderExtension

/-! ### 3. Stabilization Implies Linearity -/

section PreorderStabilization
universe u v w

private lemma exists_maximal_of_finite {M : Type w} {R : M → M → Prop} [IsStrictOrder M R]
    {S : Set M} (hS : S.Finite) (hne : S.Nonempty) : ∃ m ∈ S, ∀ y ∈ S, ¬ R m y := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hne).elim
  | @insert a t _ _ ih =>
    rcases Set.eq_empty_or_nonempty t with rfl | htne
    · exact ⟨a, mem_insert a ∅, fun y hy hay ↦
        (mem_insert_iff.mp hy).elim (fun h ↦ irrefl_of R a (h ▸ hay)) (notMem_empty y)⟩
    · obtain ⟨m, hm, hmmax⟩ := ih htne
      exact if hma : R m a then ⟨a, mem_insert a t, fun y hy hay ↦ (mem_insert_iff.mp hy).elim
          (fun h ↦ irrefl_of R a (h ▸ hay)) fun hyt ↦ hmmax y hyt (_root_.trans hma hay)⟩
        else ⟨m, mem_insert_of_mem a hm, fun y hy hmy ↦ (mem_insert_iff.mp hy).elim
          (fun h ↦ hma (h ▸ hmy)) fun hyt ↦ hmmax y hyt hmy⟩

/-- If an `M`-definable preorder `P` on a minimal structure `M` has infinite strict chains and
satisfies `P = preorderPlus P`, then `P` is total (linear). -/
theorem total_of_eq_preorderPlus {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hmin : L.IsMinimal M) {P : M → M → Prop} [IsPreorder M P]
    (hP : DefinableRel₂ (Set.univ : Set M) L P)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (RelStrictPart P) C)
    (hstab : P = preorderPlus P) : Std.Total P := by
  have hI_empty : incompPart (RelStrictPart P) = ∅ := by
    by_contra hne
    obtain ⟨b, hb, hbmax⟩ := exists_maximal_of_finite (R := RelStrictPart P)
      (finite_incompPart_of_infinite_chain hmin hP.relStrictPart hchain)
      (Set.nonempty_iff_ne_empty.mpr hne)
    have hnot := notMem_incompPart_preorderPlus_of_maximal_incompPart hmin hP hchain hb hbmax
    rw [← hstab] at hnot; exact hnot hb
  refine ⟨fun a y ↦ ?_⟩
  by_contra hni
  have ha_notI : a ∉ incompPart (RelStrictPart P) := by simp [hI_empty]
  have hIncP_fin : (incompSet P a).Finite :=
    ((hmin.2 _ (hP.relStrictPart.incompSet (mem_univ a))).resolve_right ha_notI).subset
      fun _ hz ↦ relIncomp_relStrictPart_iff.mpr (Or.inl hz)
  obtain ⟨b, hb, hbmax⟩ :=
    exists_maximal_of_finite (R := RelStrictPart P) hIncP_fin ⟨y, relIncomp_symm hni⟩
  have hplus : preorderPlus P a b := preorderPlus_iff_or_incompMax.mpr (Or.inr
    ⟨relIncomp_symm hb, fun ⟨z, haz, hbz⟩ ↦ hbmax z (relIncomp_symm haz) hbz⟩)
  rw [← hstab] at hplus
  exact (relIncomp_iff.mp (relIncomp_symm hb)).1 hplus
end PreorderStabilization

/-! ### 4. Minimality of $(\mathbb{N}, <, f)$ -/

section NatOrderFunMinimality
universe u v

/-- Function symbols of `natOrderFunLang`: a single unary function symbol `f`. -/
inductive NatOrderFunFunc : ℕ → Type
  /-- Distinguished unary function symbol. -/
  | f : NatOrderFunFunc 1
  deriving DecidableEq

/-- The expansion language `(<, f)` consisting of `StrictOrderRel.lt` and one unary function
symbol `NatOrderFunFunc.f`. -/
@[expose]
def natOrderFunLang : Language := ⟨NatOrderFunFunc, StrictOrderRel⟩
/-- Definitional unfolding of `natOrderFunLang`. -/
theorem natOrderFunLang_def : natOrderFunLang = ⟨NatOrderFunFunc, StrictOrderRel⟩ := rfl
/-- `natOrderFunLang` is a strict-ordered language with `ltSymb := StrictOrderRel.lt`. -/
instance instIsStrictOrderedNatOrderFunLang : Language.IsStrictOrdered natOrderFunLang := ⟨.lt⟩

/-- The canonical `natOrderFunLang`-structure on `ℕ` interpreting `<` as the usual strict order
and `NatOrderFunFunc.f` as `f : ℕ → ℕ`. -/
@[expose, instance_reducible]
def natOrderFunStructure (f : ℕ → ℕ) : natOrderFunLang.Structure ℕ where
  funMap | .f, xs => f (xs 0)
  RelMap | .lt, xs => xs 0 < xs 1
/-- Evaluation of `NatOrderFunFunc.f` in `natOrderFunStructure f`. -/
@[simp] theorem natOrderFunStructure_funMap_f (f : ℕ → ℕ) (xs : Fin 1 → ℕ) :
    @Structure.funMap natOrderFunLang ℕ (natOrderFunStructure f) 1 .f xs = f (xs 0) := rfl
/-- Evaluation of `StrictOrderRel.lt` in `natOrderFunStructure f`. -/
@[simp] theorem natOrderFunStructure_relMap_lt (f : ℕ → ℕ) (xs : Fin 2 → ℕ) :
    @Structure.RelMap natOrderFunLang ℕ (natOrderFunStructure f) 2 .lt xs ↔ xs 0 < xs 1 := Iff.rfl
/-- Evaluation of `ltSymb` in `natOrderFunStructure f`. -/
theorem natOrderFunStructure_relMap_ltSymb (f : ℕ → ℕ) (xs : Fin 2 → ℕ) :
    @Structure.RelMap natOrderFunLang ℕ (natOrderFunStructure f) 2 ltSymb xs ↔ xs 0 < xs 1 :=
  Iff.rfl
/-- `natOrderFunStructure f` is a `StrictOrderedStructure` on `ℕ`. -/
instance instStrictOrderedStructureNatOrderFun (f : ℕ → ℕ) :
    @Language.StrictOrderedStructure natOrderFunLang ℕ _ _ (natOrderFunStructure f) :=
  let _ := natOrderFunStructure f; ⟨fun _ ↦ Iff.rfl⟩

/-- Criterion for `DimOneInterprets L M natOrderFunLang ℕ` via a surjective map `π : M → ℕ`. -/
theorem dimOneInterprets_natOrderFun_of_surjective {L : Language.{u, v}} {M : Type*}
    [L.Structure M] {f : ℕ → ℕ} {π : M → ℕ} (hsurj : Function.Surjective π)
    (hker : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y))
    (hlt : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x < π y))
    (hfun : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ f (π x) = π y)) :
    @DimOneInterprets L M _ natOrderFunLang ℕ (natOrderFunStructure f) := by
  let _ : natOrderFunLang.Structure ℕ := natOrderFunStructure f
  refine ⟨π, hsurj, hker, fun {m} g ↦ ?_, fun {m} R ↦ ?_⟩
  · cases g; exact hfun
  · cases R; exact hlt

private lemma definableRel₂_add_const {L : Language.{u, v}} [Language.IsStrictOrdered L]
    [L.Structure ℕ] [L.StrictOrderedStructure ℕ] :
    ∀ m : ℕ, DefinableRel₂ (Set.univ : Set ℕ) L (fun x y : ℕ ↦ y = x + m)
  | 0 => by simpa only [Nat.add_zero] using (definableRel₂_eq (L := L) (Set.univ : Set ℕ)).swap
  | m + 1 => by
    have hlt := definableRel₂_lt (L := L) (Set.univ : Set ℕ)
    have hsucc : DefinableRel₂ (Set.univ : Set ℕ) L (fun x y ↦ y = x + 1) := by
      have h₃ : (Set.univ : Set ℕ).Definable L {w : Fin 3 → ℕ | ¬ (w 0 < w 2 ∧ w 2 < w 1)} :=
        ((hlt.preimage_comp ![0, 2]).inter (hlt.preimage_comp ![2, 1])).compl
      convert hlt.and (definableRel₂_forall_fin3 h₃) using 1
      ext x y; simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun _ ↦ ⟨by omega, fun _ ⟨_, _⟩ ↦ by omega⟩,
        fun ⟨_, hno⟩ ↦ by by_contra hne; exact hno (x + 1) ⟨by omega, by omega⟩⟩
    have ih := definableRel₂_add_const (L := L) m
    have h₃ : (Set.univ : Set ℕ).Definable L
        {w : Fin 3 → ℕ | ¬ (w 2 = w 0 + m ∧ w 1 = w 2 + 1)} :=
      ((ih.preimage_comp ![0, 2]).inter (hsucc.preimage_comp ![2, 1])).compl
    convert (definableRel₂_forall_fin3 h₃).not using 1
    ext x y; simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, not_forall, not_not]
    exact ⟨fun _ ↦ ⟨x + m, rfl, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩

private lemma definableRel₂_graph_natOrderFun (f : ℕ → ℕ) :
    @DefinableRel₂ ℕ (Set.univ : Set ℕ) natOrderFunLang (natOrderFunStructure f)
      (fun x y ↦ f x = y) := by
  let _ : natOrderFunLang.Structure ℕ := natOrderFunStructure f
  refine (Set.empty_definable_iff.mpr
    ⟨(Term.func NatOrderFunFunc.f ![Term.var (Sum.inl 0)]).bdEqual (Term.var (Sum.inl 1)),
      ?_⟩).mono (empty_subset _)
  ext v; simp [Formula.Realize, Term.realize]

private lemma definable₁_exists_left {L : Language.{u, v}} [L.Structure ℕ] {R : ℕ → ℕ → Prop}
    (hR : DefinableRel₂ (Set.univ : Set ℕ) L R) :
    (Set.univ : Set ℕ).Definable₁ L {y : ℕ | ∃ x : ℕ, R x y} := by
  rw [Set.Definable₁]
  have hall : (Set.univ : Set ℕ).Definable L {v : Fin 1 → ℕ | ∀ x : ℕ, ¬ R x (v 0)} := by
    refine (congr_arg (Set.Definable Set.univ L) (Set.ext fun v ↦ ?_)).mpr
      ((hR.preimage_comp ![Sum.inr (0 : Fin 1), Sum.inl (0 : Fin 1)]).compl.forall_of_finite)
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage]
    exact ⟨fun h u ↦ by simpa using h (u 0), fun h x ↦ by simpa using h (fun _ ↦ x)⟩
  convert hall.compl using 1
  ext v; simp

private lemma finite_nat_bddAbove {S : Set ℕ} (hS : S.Finite) : ∃ B : ℕ, ∀ n ∈ S, n < B := by
  classical
  exact ⟨hS.toFinset.sup id + 1, fun n hn ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (hS.mem_toFinset.mpr hn))⟩

/-- Suppose `N = (ℕ, <, f)` is the first-order structure with `<` interpreted as the usual strict
order and `f : ℕ → ℕ` satisfying `n ≤ f n` for all `n : ℕ`. Then `N` is minimal if and only if
`f n - n` is eventually constant. -/
theorem isMinimal_natOrderFun_iff_eventually_const_sub {f : ℕ → ℕ} (hf : ∀ n : ℕ, n ≤ f n) :
    @Language.IsMinimal natOrderFunLang ℕ (natOrderFunStructure f) ↔
      ∃ k n₀ : ℕ, ∀ n ≥ n₀, f n - n = k := by
  classical
  constructor
  · intro hmin
    let _ : natOrderFunLang.Structure ℕ := natOrderFunStructure f
    by_contra hnot
    have hgraph := definableRel₂_graph_natOrderFun f
    have hAm_fin : ∀ m : ℕ, {n : ℕ | f n - n = m}.Finite := fun m ↦ by
      have hadd := definableRel₂_add_const (L := natOrderFunLang) m
      have hAm_eq : {n : ℕ | f n - n = m} = {n : ℕ | ∃ y : ℕ, f n = y ∧ y = n + m} :=
        Set.ext fun n ↦ ⟨fun h ↦ ⟨f n, rfl, by have := hf n; dsimp at h; omega⟩,
          fun ⟨y, hy₁, hy₂⟩ ↦ by change f n - n = m; omega⟩
      have hAm_def : (Set.univ : Set ℕ).Definable₁ natOrderFunLang {n : ℕ | f n - n = m} := by
        rw [hAm_eq]; exact definable₁_exists_left (hgraph.and hadd).swap
      rcases hmin.2 _ hAm_def with hfin | hcfin
      · exact hfin
      · obtain ⟨n₀, hn₀⟩ := finite_nat_bddAbove hcfin
        exact (hnot ⟨m, n₀, fun n hn ↦ by
          by_contra hne; exact Nat.not_lt.mpr hn (hn₀ n hne)⟩).elim
    have hdiv : ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, n + k ≤ f n := fun k ↦ by
      have hBfin : (⋃ m ∈ Finset.range k, {n : ℕ | f n - n = m}).Finite :=
        (Finset.finite_toSet (Finset.range k)).biUnion fun m _ ↦ hAm_fin m
      obtain ⟨n₀, hn₀⟩ := finite_nat_bddAbove hBfin
      refine ⟨n₀, fun n hn ↦ ?_⟩
      by_contra hlt
      exact Nat.not_lt.mpr hn (hn₀ n (mem_biUnion
        (Finset.mem_range.mpr (by have := hf n; omega)) rfl))
    have hrange_def : (Set.univ : Set ℕ).Definable₁ natOrderFunLang (Set.range f) :=
      definable₁_exists_left hgraph
    have hrange_inf : (Set.range f).Infinite := fun hfin ↦ by
      obtain ⟨B, hB⟩ := finite_nat_bddAbove hfin
      exact Nat.not_lt.mpr (hf B) (hB (f B) ⟨B, rfl⟩)
    have hrc_fin : (Set.range f)ᶜ.Finite := (hmin.2 _ hrange_def).resolve_left hrange_inf
    let k := hrc_fin.toFinset.card + 1
    obtain ⟨n₀, hn₀⟩ := hdiv k
    have hsub : Finset.range (n₀ + k) ⊆
        Finset.image f (Finset.range n₀) ∪ hrc_fin.toFinset := fun y hy ↦ by
      have hylt : y < n₀ + k := Finset.mem_range.mp hy
      by_cases hyr : y ∈ Set.range f
      · obtain ⟨n, rfl⟩ := hyr
        have hnlt : n < n₀ := by
          by_contra hnge; have := hn₀ n (Nat.le_of_not_lt hnge); omega
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnlt, rfl⟩)
      · exact Finset.mem_union_right _ (hrc_fin.mem_toFinset.mpr hyr)
    have hcard₁ := Finset.card_le_card hsub
    have hcard₂ := Finset.card_union_le (Finset.image f (Finset.range n₀)) hrc_fin.toFinset
    have hcard₃ : (Finset.image f (Finset.range n₀)).card ≤ n₀ :=
      Finset.card_image_le.trans (by simp)
    rw [Finset.card_range] at hcard₁; dsimp only [k] at hcard₁; omega
  · rintro ⟨k, n₀, hk⟩
    let _ : Language.strictOrder.Structure ℕ := strictOrderStructure ℕ
    have hgraph_def : DefinableRel₂ (Set.univ : Set ℕ) Language.strictOrder
        (fun x y : ℕ ↦ f x = y) := by
      let initSet : Set (ℕ × ℕ) := (fun i : ℕ ↦ (i, f i)) '' {i : ℕ | i < n₀}
      have hinit_def : DefinableRel₂ (Set.univ : Set ℕ) Language.strictOrder
          (fun x y ↦ (x, y) ∈ initSet) :=
        definable₂_of_finite ((Set.finite_lt_nat n₀).image _)
      have hlt_n₀ : (Set.univ : Set ℕ).Definable₁ Language.strictOrder {x : ℕ | x < n₀} :=
        definable₁_of_finite (Set.finite_lt_nat n₀)
      have hmem_left : DefinableRel₂ (Set.univ : Set ℕ) Language.strictOrder
          (fun x _ : ℕ ↦ x < n₀) := by
        simpa [definableRel₂_iff_definable, Set.Definable₁] using
          hlt_n₀.preimage_comp fun _ : Fin 1 ↦ 0
      have htail := definableRel₂_add_const (L := Language.strictOrder) k
      convert hinit_def.or (hmem_left.not.and htail) using 1
      ext x y
      simp only [initSet, mem_image, mem_ofPred_eq, Prod.ext_iff]
      by_cases hx : x < n₀
      · refine ⟨fun h ↦ Or.inl ⟨x, hx, rfl, h⟩, fun h ↦ ?_⟩
        rcases h with ⟨_, _, rfl, rfl⟩ | ⟨hnx, _⟩
        · rfl
        · exact (hnx hx).elim
      · have hfx : f x = x + k := by have := hf x; have := hk x (Nat.le_of_not_lt hx); omega
        refine ⟨fun h ↦ Or.inr ⟨hx, by omega⟩, fun h ↦ ?_⟩
        rcases h with ⟨_, hi, rfl, rfl⟩ | ⟨_, _⟩
        · exact (hx hi).elim
        · omega
    have hint : @DimOneInterprets Language.strictOrder ℕ (strictOrderStructure ℕ)
        natOrderFunLang ℕ (natOrderFunStructure f) :=
      dimOneInterprets_natOrderFun_of_surjective Function.surjective_id
        (definableRel₂_eq Set.univ) (definableRel₂_lt Set.univ) hgraph_def
    exact @isMinimal_of_dimOneInterprets Language.strictOrder ℕ (strictOrderStructure ℕ)
      natOrderFunLang ℕ (natOrderFunStructure f) isMinimal_natStrictOrder inferInstance hint

/-- Equivalent additive formulation of `isMinimal_natOrderFun_iff_eventually_const_sub`: for
`f : ℕ → ℕ` with `∀ n, n ≤ f n`, `(ℕ, <, f)` is minimal iff `f n = n + k` for all sufficiently
large `n`. -/
theorem isMinimal_natOrderFun_iff_eventually_add_const {f : ℕ → ℕ} (hf : ∀ n : ℕ, n ≤ f n) :
    @Language.IsMinimal natOrderFunLang ℕ (natOrderFunStructure f) ↔
      ∃ k n₀ : ℕ, ∀ n ≥ n₀, f n = n + k := by
  rw [isMinimal_natOrderFun_iff_eventually_const_sub hf]
  exact exists_congr fun k ↦ exists_congr fun n₀ ↦ forall_congr' fun n ↦ forall_congr' fun _ ↦
    by have := hf n; omega

end NatOrderFunMinimality

end Papers.arxiv_2609_36313
