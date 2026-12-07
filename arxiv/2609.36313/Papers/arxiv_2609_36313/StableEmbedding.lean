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
public import Mathlib.Data.List.TFAE

import Papers.arxiv_2609_36313.PreorderExtension
import Papers.arxiv_2609_36313.PureOrderTrace
import Papers.arxiv_2609_36313.DimensionReduction
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.TFAE

/-!
# Transfer from the Lower Part and Equivalence of Question Variants

This module formalizes Proposition 5.3 and Theorem 5.4 (`minimal2.tex`, lines 459–480) of Grzegorz
Jagiella, *On canonicity of almost linear minimal orders* (`arXiv:2609.36313v2`), under standard
Lean axioms.

## Main declarations

- `subrelStructure`, `instStrictOrderedStructureSubrel`, `subrelStructure_relMap`,
  `subrelStructure_strictOrder_eq`: induced relational substructure on `S : Set M`.
- `interpretsLinearOrder_of_interpretable`, `interpretable_of_interpretsLinearOrder_countable`,
  `interpretable_strictOrder_iff_interpretsLinearOrder`,
  `interpretable_strictOrder_iff_interpretsLinearOrder_of_countable`,
  `interpretable_strictOrder_nat_iff_interpretsOmega`: equivalence between `Interpretable` and
  `1`-dimensional order interpretability (`InterpretsLinearOrder`, `InterpretsOmega`).
- `interpretsLinearOrder_of_lowerPart`: Proposition 5.3.
- `Variant1`..`Variant4`, `variant1_iff_variant2`, `variant2_iff_interpretsLinearOrder`,
  `variant3_iff_variant4`, `variant2_iff_variant4`, `variant4_imp_variant1`,
  `question_variants_tfae`: Theorem 5.4.

## Source correspondence

- Section 5 (Proposition 5.3, `minimal2.tex:459-465`):
  `subrelStructure`, `instStrictOrderedStructureSubrel`, `interpretsLinearOrder_of_lowerPart`.
- Section 5 (Theorem 5.4, `minimal2.tex:468-480`):
  `Variant1`..`Variant4`, `variant1_iff_variant2`, `variant2_iff_variant4`,
  `variant3_iff_variant4`, `variant4_imp_variant1`, `question_variants_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language

/-! ### 1. Induced Substructures on Subsets and Interpretability Equivalences -/

section SubrelAndInterpretability

universe u v w w'

/-- Canonical induced `L`-structure on a subset `S : Set M` for a relational language `L`. -/
@[expose, instance_reducible]
def subrelStructure (L : Language.{u, v}) [L.IsRelational] {M : Type w} [L.Structure M]
    (S : Set M) : L.Structure ↥S where
  funMap f _ := isEmptyElim f
  RelMap r xs := Structure.RelMap r (Subtype.val ∘ xs)

/-- Evaluation of `Structure.RelMap` in `subrelStructure L S`. -/
@[simp, grind =]
theorem subrelStructure_relMap {L : Language.{u, v}} [L.IsRelational] {M : Type w} [L.Structure M]
    (S : Set M) {n : ℕ} (r : L.Relations n) (xs : Fin n → ↥S) :
    @Structure.RelMap L ↥S (subrelStructure L S) n r xs ↔
      Structure.RelMap r (Subtype.val ∘ xs) := Iff.rfl

/-- Any subset of a strictly ordered relational structure inherits `StrictOrderedStructure`. -/
instance instStrictOrderedStructureSubrel (L : Language.{u, v}) [L.IsRelational]
    [Language.IsStrictOrdered L] {M : Type w} [LT M] [L.Structure M] [L.StrictOrderedStructure M]
    (S : Set M) : @Language.StrictOrderedStructure L ↥S _ _ (subrelStructure L S) :=
  @Language.StrictOrderedStructure.mk L ↥S _ _ (subrelStructure L S) fun xs ↦
    Language.relMap_ltSymb (Subtype.val ∘ xs)

/-- On `Language.strictOrder`, `subrelStructure` coincides with `strictOrderStructure ↥S`. -/
theorem subrelStructure_strictOrder_eq {M : Type w} [LT M] (S : Set M) :
    @subrelStructure Language.strictOrder _ M (strictOrderStructure M) S =
      strictOrderStructure ↥S :=
  Structure.ext (funext fun _ ↦ funext fun f ↦ isEmptyElim f)
    (funext fun _ ↦ funext fun r ↦ funext fun _ ↦ by cases r; rfl)

/-- Any structure interpreting an infinite linear order `(A, <)` in `Language.strictOrder` (in any
dimension and universe) satisfies `InterpretsLinearOrder L M`. -/
theorem interpretsLinearOrder_of_interpretable {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Type w'} [LinearOrder A] [Infinite A] [Language.strictOrder.Structure A]
    [StrictOrderedStructure Language.strictOrder A]
    (hI : Interpretable Language.strictOrder A L M) : InterpretsLinearOrder L M := by
  obtain ⟨B, instLO, hinfB, _, _, S, π₁, _, hdefS, hstrict, hsurj₁, hS, -⟩ :=
    exists_dim_one_interpretation_strictOrder_of_interpretable hI
  exact InterpretsLinearOrder.of_orderInterprets
    (orderInterprets_iff_exists_surjective.mpr ⟨hdefS, hstrict, π₁, hsurj₁, hS⟩)

private structure OrderLift (α : Type 0) : Type w' where
  val : ULift.{w'} α

/-- Under `Countable M`, `InterpretsLinearOrder L M` yields a `DimOneInterprets` witness for an
infinite linear order in any target universe `w'`. -/
theorem dimOneInterprets_of_interpretsLinearOrder_countable {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] (hint : InterpretsLinearOrder L M) :
    ∃ (A : Type w') (_ : LinearOrder A) (_ : Infinite A),
      @DimOneInterprets L M _ Language.strictOrder A (strictOrderStructure A) := by
  obtain ⟨B, _, R, hinfB, hR⟩ := hint
  obtain ⟨hdefR, hsoR, π, hsurj, hπ⟩ := orderInterprets_iff_exists_surjective.mp hR
  have : Countable B := hsurj.countable
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat B
  let A : Type w' := OrderLift.{w'} (Set.range ι)
  let e : B ≃ A := (Equiv.ofInjective ι hι).trans
    (Equiv.ulift.symm.trans ⟨OrderLift.mk, OrderLift.val, fun _ ↦ rfl, fun _ ↦ rfl⟩)
  let instLO : LinearOrder A := LinearOrder.lift' e.symm e.symm.injective
  have hR_A : OrderInterprets L M R A := orderInterprets_iff_exists_surjective.mpr
    ⟨hdefR, hsoR, e ∘ π, e.surjective.comp hsurj, fun x y ↦ (hπ x y).trans (by
      change π x < π y ↔ e.symm (e (π x)) < e.symm (e (π y)); simp)⟩
  exact ⟨A, instLO, Infinite.of_injective e e.injective,
    (dimOneInterprets_strictOrder_iff A).mpr ⟨R, hR_A⟩⟩

/-- Under `Countable M`, `InterpretsLinearOrder L M` yields an `Interpretable` infinite linear
order in any target universe `w'`. -/
theorem interpretable_of_interpretsLinearOrder_countable {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] (hint : InterpretsLinearOrder L M) :
    ∃ (A : Type w') (_ : LinearOrder A) (_ : Infinite A),
      @Interpretable Language.strictOrder A (strictOrderStructure A) L M _ := by
  obtain ⟨A, instLO, hinfA, hdim⟩ :=
    dimOneInterprets_of_interpretsLinearOrder_countable.{u, v, w, w'} hint
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  exact ⟨A, instLO, hinfA, interpretable_of_dimOneInterprets hdim⟩

/-- Interpretability of an infinite linear order in `M`'s universe `w` via `Interpretable` is
equivalent to `InterpretsLinearOrder L M`. -/
theorem interpretable_strictOrder_iff_interpretsLinearOrder {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    (∃ (A : Type w) (_ : LinearOrder A) (_ : Infinite A),
        @Interpretable Language.strictOrder A (strictOrderStructure A) L M _) ↔
      InterpretsLinearOrder L M := by
  refine ⟨fun ⟨A, _, _, hI⟩ ↦ ?_, fun ⟨A, _, R, hinfA, hR⟩ ↦ ?_⟩
  · let _ : Language.strictOrder.Structure A := strictOrderStructure A
    exact interpretsLinearOrder_of_interpretable hI
  · let _ : Language.strictOrder.Structure A := strictOrderStructure A
    exact ⟨A, ‹LinearOrder A›, hinfA,
      interpretable_of_dimOneInterprets ((dimOneInterprets_strictOrder_iff A).mpr ⟨R, hR⟩)⟩

/-- Under `Countable M`, `InterpretsLinearOrder L M` is equivalent to `Interpretable` of an
infinite linear order in any target universe `w'`. -/
theorem interpretable_strictOrder_iff_interpretsLinearOrder_of_countable {L : Language.{u, v}}
    {M : Type w} [L.Structure M] [Countable M] :
    (∃ (A : Type w') (_ : LinearOrder A) (_ : Infinite A),
        @Interpretable Language.strictOrder A (strictOrderStructure A) L M _) ↔
      InterpretsLinearOrder L M :=
  ⟨fun ⟨A, _, _, hI⟩ ↦ by
    let _ : Language.strictOrder.Structure A := strictOrderStructure A
    exact interpretsLinearOrder_of_interpretable hI,
   interpretable_of_interpretsLinearOrder_countable⟩

/-- Arbitrary-dimension interpretability of `(ℕ, <)` is equivalent to `InterpretsOmega L M`. -/
theorem interpretable_strictOrder_nat_iff_interpretsOmega {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    @Interpretable Language.strictOrder ℕ (strictOrderStructure ℕ) L M _ ↔
      InterpretsOmega L M := by
  let _ : Language.strictOrder.Structure ℕ := strictOrderStructure ℕ
  refine ⟨fun hI ↦ ?_, fun ⟨R, hR⟩ ↦ ?_⟩
  · obtain ⟨S, π₁, _, hdefS, hstrict, hsurj₁, hS, -⟩ :=
      exists_dim_one_interpretation_strictOrder_nat_of_interpretable hI
    exact ⟨S, orderInterprets_iff_exists_surjective.mpr ⟨hdefS, hstrict, π₁, hsurj₁, hS⟩⟩
  · exact interpretable_of_dimOneInterprets ((dimOneInterprets_strictOrder_iff ℕ).mpr ⟨R, hR⟩)

end SubrelAndInterpretability

/-! ### 2. Proposition 5.3: Transfer from `(L(M), <, ...)` to `(M, <, ...)` -/

section PropositionFiveThree

universe u v u' v' w

private lemma isMinimal_of_isExpansionOn {L : Language.{u, v}} {L' : Language.{u', v'}}
    {M : Type w} [L.Structure M] [Language.Structure L' M] (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M]
    (hmin : L'.IsMinimal M) : L.IsMinimal M :=
  ⟨hmin.1, fun _ hD ↦ hmin.2 _ (hD.map_expansion ϕ)⟩

private lemma orderInterprets_map_expansion {L : Language.{u, v}} {L' : Language.{u', v'}}
    {M : Type w} [L.Structure M] [Language.Structure L' M] (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M]
    {R : M → M → Prop} {A : Type*} [LT A] (hR : OrderInterprets L M R A) :
    OrderInterprets L' M R A :=
  ⟨hR.1.map_expansion ϕ, hR.2⟩

private lemma interpretsLinearOrder_map_expansion {L : Language.{u, v}} {L' : Language.{u', v'}}
    {M : Type w} [L.Structure M] [Language.Structure L' M] (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M]
    (h : InterpretsLinearOrder L M) : InterpretsLinearOrder L' M :=
  let ⟨A, instLO, R, hinfA, hR⟩ := h
  ⟨A, instLO, R, hinfA, orderInterprets_map_expansion ϕ hR⟩

private lemma definable₁_cone_valid {M : Type w} [LT M] (S : M → M → Prop)
    (hS : @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M) S) :
    let _ : Language.strictOrder.Structure M := strictOrderStructure M
    (Set.univ : Set M).Definable₁ Language.strictOrder {x : M |
      (∀ u : M, u < x → ¬ S u u) ∧
      (∀ u v w : M, u < x → v < x → w < x → S u v → S v w → S u w) ∧
      (∀ u v w : M, u < x → v < x → w < x →
        RelIncomp S u v → RelIncomp S v w → RelIncomp S u w)} := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  have hlt : DefinableRel₂ (Set.univ : Set M) Language.strictOrder ((· < ·) : M → M → Prop) :=
    definableRel₂_lt Set.univ
  have h1 : (Set.univ : Set M).Definable₁ Language.strictOrder
      {x : M | ∀ u : M, u < x → ¬ S u u} := by
    let P : Set ((Fin 1 ⊕ Fin 1) → M) :=
      ((fun p ↦ p ∘ ![Sum.inr 0, Sum.inl 0]) ⁻¹' {q : Fin 2 → M | q 0 < q 1})ᶜ ∪
        ((fun p ↦ p ∘ ![Sum.inr 0, Sum.inr 0]) ⁻¹' {q : Fin 2 → M | S (q 0) (q 1)})ᶜ
    have hP : (Set.univ : Set M).Definable Language.strictOrder P :=
      (hlt.preimage_comp ![Sum.inr 0, Sum.inl 0]).compl.union
        (hS.preimage_comp ![Sum.inr 0, Sum.inr 0]).compl
    rw [Set.Definable₁]
    convert hP.forall_of_finite using 1; ext v
    simp only [P, mem_ofPred_eq, mem_union, mem_preimage, mem_compl_iff, Function.comp_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inr, Sum.elim_inl, ← imp_iff_not_or]
    exact ⟨fun h p hp ↦ h (p 0) hp, fun h u hu ↦ h (fun _ ↦ u) hu⟩
  have htrans_def : ∀ {Q : M → M → Prop},
      DefinableRel₂ (Set.univ : Set M) Language.strictOrder Q →
      (Set.univ : Set M).Definable₁ Language.strictOrder
        {x : M | ∀ u v w : M, u < x → v < x → w < x → Q u v → Q v w → Q u w} := by
    intro Q hQ
    let i0 : Fin 2 → Fin 1 ⊕ Fin 3 := ![Sum.inr 0, Sum.inl 0]
    let i1 : Fin 2 → Fin 1 ⊕ Fin 3 := ![Sum.inr 1, Sum.inl 0]
    let i2 : Fin 2 → Fin 1 ⊕ Fin 3 := ![Sum.inr 2, Sum.inl 0]
    let i01 : Fin 2 → Fin 1 ⊕ Fin 3 := ![Sum.inr 0, Sum.inr 1]
    let i12 : Fin 2 → Fin 1 ⊕ Fin 3 := ![Sum.inr 1, Sum.inr 2]
    let i02 : Fin 2 → Fin 1 ⊕ Fin 3 := ![Sum.inr 0, Sum.inr 2]
    let P : Set ((Fin 1 ⊕ Fin 3) → M) :=
      (fun p ↦ p ∘ i0) ⁻¹' {q | q 0 < q 1}ᶜ ∪ (fun p ↦ p ∘ i1) ⁻¹' {q | q 0 < q 1}ᶜ ∪
      (fun p ↦ p ∘ i2) ⁻¹' {q | q 0 < q 1}ᶜ ∪ (fun p ↦ p ∘ i01) ⁻¹' {q | Q (q 0) (q 1)}ᶜ ∪
      (fun p ↦ p ∘ i12) ⁻¹' {q | Q (q 0) (q 1)}ᶜ ∪ (fun p ↦ p ∘ i02) ⁻¹' {q | Q (q 0) (q 1)}
    have hP : (Set.univ : Set M).Definable Language.strictOrder P :=
      (((((hlt.preimage_comp i0).compl.union (hlt.preimage_comp i1).compl).union
        (hlt.preimage_comp i2).compl).union (hQ.preimage_comp i01).compl).union
        (hQ.preimage_comp i12).compl).union (hQ.preimage_comp i02)
    rw [Set.Definable₁]; convert hP.forall_of_finite using 1; ext v
    simp only [P, mem_ofPred_eq, mem_union, mem_preimage, mem_compl_iff, Function.comp_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inr, Sum.elim_inl,
      i0, i1, i2, i01, i12, i02]
    refine ⟨fun h u ↦ ?_, fun h u₀ u₁ u₂ h0 h1 h2 h01 h12 ↦ ?_⟩
    · have hu := h (u 0) (u 1) (u 2); tauto
    · have hvec := h ![u₀, u₁, u₂]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hvec
      tauto
  rw [Set.Definable₁]
  convert (h1.inter (htrans_def hS)).inter (htrans_def hS.relIncomp) using 1
  ext v; simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]

/-- If `M` is a minimal relational structure with `<` of `Type(ω + ω*)` whose substructure `L(M)`
is minimal and interprets an infinite linear order, then `M` interprets an infinite linear
order. -/
theorem interpretsLinearOrder_of_lowerPart
    {L : Language.{u, v}} [L.IsRelational] [Language.IsStrictOrdered L]
    {M : Type w} [LT M] [L.Structure M] [L.StrictOrderedStructure M]
    [hSOM : IsStrictOrder M (· < ·)]
    (hmin : L.IsMinimal M) (hOmO : IsTypeOmO ((· < ·) : M → M → Prop))
    (hminL : @Language.IsMinimal L ↥(lowerPart ((· < ·) : M → M → Prop))
      (subrelStructure L (lowerPart ((· < ·) : M → M → Prop))))
    (hintL : @InterpretsLinearOrder L ↥(lowerPart ((· < ·) : M → M → Prop))
      (subrelStructure L (lowerPart ((· < ·) : M → M → Prop)))) :
    InterpretsLinearOrder L M := by
  let L_set : Set M := lowerPart ((· < ·) : M → M → Prop)
  let LM : L.Structure ↥L_set := subrelStructure L L_set
  let _ : IsStrictOrder ↥L_set (· < ·) :=
    { irrefl := fun x h ↦ hSOM.irrefl x.1 h, trans := fun _ _ _ h₁ h₂ ↦ hSOM.trans _ _ _ h₁ h₂ }
  have hSOS_L : @L.StrictOrderedStructure ↥L_set _ _ LM :=
    instStrictOrderedStructureSubrel L L_set
  obtain ⟨A, instLin, R, hinfA, hR⟩ := hintL
  have hR_pure := @definable_strictOrder_of_orderInterprets L ↥L_set LM _ _ hSOS_L _ hminL
    (isTypeOm_lowerPart_strictOrder M) A instLin R hR
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  have hmin_pure : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M) :=
    isMinimal_of_isExpansionOn (strictOrderLHom L) hmin
  obtain ⟨S, hS_def, hRS⟩ :=
    exists_definableRel₂_trace_of_definableRel₂_lowerPart hmin_pure hOmO.1 hR_pure
  let φSet : Set M := {x : M | (∀ u : M, u < x → ¬ S u u) ∧
    (∀ u v w : M, u < x → v < x → w < x → S u v → S v w → S u w) ∧
    (∀ u v w : M, u < x → v < x → w < x → RelIncomp S u v → RelIncomp S v w → RelIncomp S u w)}
  let _ : IsStrictOrder ↥L_set R := hR.isStrictOrder
  have heqR : Equivalence (RelIncomp R) := hR.equivalence_relIncomp
  have hincL : ∀ {a b : ↥L_set}, RelIncomp S a.1 b.1 ↔ RelIncomp R a b := fun {a b} ↦ by
    simp only [relIncomp_iff, hRS a b, hRS b a]
  have hL_sub : L_set ⊆ φSet := fun x hxL ↦
    ⟨fun u hux hSuu ↦ irrefl (r := R) (⟨u, mem_lowerPart_of_rel hxL hux⟩ : ↥L_set)
        ((hRS _ _).mpr hSuu),
     fun u v w hux hvx hwx huv hvw ↦
       (hRS ⟨u, mem_lowerPart_of_rel hxL hux⟩ ⟨w, mem_lowerPart_of_rel hxL hwx⟩).mp
         (_root_.trans ((hRS _ ⟨v, mem_lowerPart_of_rel hxL hvx⟩).mpr huv) ((hRS _ _).mpr hvw)),
     fun u v w hux hvx hwx huv hvw ↦ hincL.mpr (heqR.trans
       ((hincL (a := ⟨u, mem_lowerPart_of_rel hxL hux⟩)
         (b := ⟨v, mem_lowerPart_of_rel hxL hvx⟩)).mp huv)
       ((hincL (b := ⟨w, mem_lowerPart_of_rel hxL hwx⟩)).mp hvw))⟩
  have hφ_cfin : φSetᶜ.Finite :=
    (hmin_pure.2 φSet (definable₁_cone_valid S hS_def)).resolve_left (hOmO.1.mono hL_sub)
  obtain ⟨a, haU, haφ_n⟩ := (hOmO.2.1.sdiff hφ_cfin).nonempty
  have haφ : a ∈ φSet := not_not.mp haφ_n
  let C : Set M := {x : M | x < a}
  have hC_def : (Set.univ : Set M).Definable₁ Language.strictOrder C :=
    (definableRel₂_lt Set.univ).lowerCone (mem_univ a)
  let S' : M → M → Prop := fun x y ↦ (x ∉ C ∧ y ∈ C) ∨ (x ∈ C ∧ y ∈ C ∧ S x y)
  have hS'_def : DefinableRel₂ (Set.univ : Set M) L S' := by
    have hL_mem : DefinableRel₂ (Set.univ : Set M) Language.strictOrder (fun x _ ↦ x ∈ C) := by
      simpa [definableRel₂_iff_definable, Set.Definable₁] using
        hC_def.preimage_comp (fun _ : Fin 1 ↦ (0 : Fin 2))
    have hR_mem : DefinableRel₂ (Set.univ : Set M) Language.strictOrder (fun _ y ↦ y ∈ C) := by
      simpa [definableRel₂_iff_definable, Set.Definable₁] using
        hC_def.preimage_comp (fun _ : Fin 1 ↦ (1 : Fin 2))
    exact ((hL_mem.not.and hR_mem).or (hL_mem.and (hR_mem.and hS_def))).map_expansion
      (strictOrderLHom L)
  have hS'_so : IsStrictOrder M S' :=
    { irrefl := fun x hx ↦ hx.elim (fun h ↦ h.1 h.2) (fun h ↦ haφ.1 x h.1 h.2.2)
      trans := fun x y z hxy hyz ↦ by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, hSxy⟩ <;> rcases hyz with ⟨hy', hz⟩ | ⟨_, hz, hSyz⟩
        exacts [(hy' hy).elim, Or.inl ⟨hx, hz⟩, (hy' hy).elim,
          Or.inr ⟨hx, hz, haφ.2.1 x y z hx hy hz hSxy hSyz⟩] }
  have hinc_iff : ∀ x y : M, RelIncomp S' x y ↔
      (x ∉ C ∧ y ∉ C) ∨ (x ∈ C ∧ y ∈ C ∧ RelIncomp S x y) := fun x y ↦ by
    classical
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [S', relIncomp_iff, hx, hy]
  have heqS' : Equivalence (RelIncomp S') :=
    ⟨fun x ↦ (hinc_iff x x).mpr (by
      classical
      exact if hx : x ∈ C then Or.inr ⟨hx, hx, relIncomp_iff.mpr ⟨haφ.1 x hx, haφ.1 x hx⟩⟩
      else Or.inl ⟨hx, hx⟩),
     fun h ↦ relIncomp_symm h, fun {x y z} hxy hyz ↦ (hinc_iff x z).mpr (by
      rcases (hinc_iff x y).mp hxy with ⟨hx, hy⟩ | ⟨hx, hy, hSxy⟩ <;>
        rcases (hinc_iff y z).mp hyz with ⟨hy', hz⟩ | ⟨hy', hz, hSyz⟩
      exacts [Or.inl ⟨hx, hz⟩, (hy hy').elim, (hy' hy).elim,
        Or.inr ⟨hx, hz, haφ.2.2 x y z hx hy hz hSxy hSyz⟩])⟩
  obtain ⟨K, hK_inf, hK_chain⟩ := hR.infinite_iff_exists_infinite_chain.mp hinfA
  let K' : Set M := (Subtype.val '' K) \ Cᶜ
  have hK'_chain : IsChain S' K' := by
    rintro _ ⟨⟨x, hxK, rfl⟩, hxC⟩ _ ⟨⟨y, hyK, rfl⟩, hyC⟩ hne
    exact (hK_chain hxK hyK (fun h ↦ hne (congr_arg Subtype.val h))).elim
      (fun h ↦ Or.inl (Or.inr ⟨not_not.mp hxC, not_not.mp hyC, (hRS x y).mp h⟩))
      (fun h ↦ Or.inr (Or.inr ⟨not_not.mp hyC, not_not.mp hxC, (hRS y x).mp h⟩))
  exact interpretsLinearOrder_iff_exists_chain_and_antichain.mpr
    ⟨S', hS'_def, hS'_so, ⟨K', (hK_inf.image Subtype.val_injective.injOn).sdiff
        (mem_upperPart_iff.mp haU), hK'_chain⟩,
      (@equivalence_relIncomp_iff_forall_isAntichain_incompSet M S' hS'_so).mp heqS'⟩

end PropositionFiveThree

/-! ### 3. Universe-Safe Pure Strict Order and Order-Reversal Helpers -/

section QuestionVariantHelpers

universe u v w

private abbrev strictOrderULift : Language.{u, v} :=
  ⟨fun _ ↦ PEmpty.{u + 1}, fun | 2 => ULift.{v} (StrictOrderRel 2) | _ => PEmpty.{v + 1}⟩

private instance instIsRelationalStrictOrderULift : strictOrderULift.{u, v}.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty.{u + 1})

private noncomputable instance instIsStrictOrderedStrictOrderULift :
    Language.IsStrictOrdered strictOrderULift.{u, v} :=
  ⟨ULift.up .lt⟩

@[instance_reducible]
private noncomputable def strictOrderULiftStructure (N : Type w) [LT N] :
    strictOrderULift.{u, v}.Structure N where
  funMap f _ := PEmpty.elim f
  RelMap {k} r xs := match k, r with
    | 2, ⟨.lt⟩ => xs 0 < xs 1
    | 0, r | 1, r | _ + 3, r => PEmpty.elim r

private instance instStrictOrderedStructureULift (N : Type w) [LT N] :
    @Language.StrictOrderedStructure strictOrderULift.{u, v} N _ _
      (strictOrderULiftStructure N) :=
  @Language.StrictOrderedStructure.mk strictOrderULift.{u, v} N _ _
    (strictOrderULiftStructure N) fun _ ↦ Iff.rfl

private noncomputable def ofStrictOrderULift :
    strictOrderULift.{u, v} →ᴸ Language.strictOrder where
  onFunction _ f := PEmpty.elim f
  onRelation {k} r := match k, r with
    | 2, ⟨.lt⟩ => .lt
    | 0, r | 1, r | _ + 3, r => PEmpty.elim r

private lemma isExpansionOn_ofStrictOrderULift (N : Type w) [LT N] :
    @LHom.IsExpansionOn strictOrderULift.{u, v} Language.strictOrder ofStrictOrderULift N
      (strictOrderULiftStructure N) (strictOrderStructure N) :=
  @LHom.IsExpansionOn.mk strictOrderULift.{u, v} Language.strictOrder ofStrictOrderULift N
    (strictOrderULiftStructure N) (strictOrderStructure N) (fun f _ ↦ PEmpty.elim f)
    (fun {k} r _ ↦ match k, r with
      | 2, ⟨.lt⟩ => rfl
      | 0, r | 1, r | _ + 3, r => PEmpty.elim r)

private lemma subrelStructure_strictOrderULift_eq {M : Type w} [LT M] (S : Set M) :
    @subrelStructure strictOrderULift.{u, v} _ M (strictOrderULiftStructure M) S =
      strictOrderULiftStructure ↥S := by
  refine Structure.ext (funext fun _ ↦ funext fun f ↦ PEmpty.elim f)
    (funext fun k ↦ funext fun r ↦ funext fun xs ↦ ?_)
  match k, r with
  | 2, ⟨.lt⟩ => rfl
  | 0, r | 1, r | _ + 3, r => exact PEmpty.elim r

private lemma isExpansionOn_strictOrderULift_to_lang {L : Language.{u, v}}
    [Language.IsStrictOrdered L] {M : Type w} [LT M] [instM : L.Structure M]
    [L.StrictOrderedStructure M] :
    @LHom.IsExpansionOn strictOrderULift.{u, v} L
      ((strictOrderLHom L).comp ofStrictOrderULift) M (strictOrderULiftStructure M) instM :=
  @LHom.IsExpansionOn.mk strictOrderULift.{u, v} L
    ((strictOrderLHom L).comp ofStrictOrderULift) M (strictOrderULiftStructure M) instM
    (fun f _ ↦ PEmpty.elim f)
    (fun {k} r xs ↦ match k, r with
      | 2, ⟨.lt⟩ => propext (Language.relMap_ltSymb xs)
      | 0, r | 1, r | _ + 3, r => PEmpty.elim r)

private noncomputable def flipRelMap {L : Language.{u, v}} [Language.IsStrictOrdered L]
    {M : Type w} [inst : L.Structure M] : ∀ {k : ℕ}, L.Relations k → (Fin k → M) → Prop
  | 2, r, xs =>
    let _ := Classical.propDecidable (r = ltSymb)
    if r = (ltSymb : L.Relations 2) then @Structure.RelMap L M inst 2 r ![xs 1, xs 0]
    else @Structure.RelMap L M inst 2 r xs
  | _, r, xs => @Structure.RelMap L M inst _ r xs

@[instance_reducible]
private noncomputable def flipLtStructure (L : Language.{u, v}) [Language.IsStrictOrdered L]
    (M : Type w) [inst : L.Structure M] : L.Structure M where
  funMap f xs := @Structure.funMap L M inst _ f xs
  RelMap r xs := flipRelMap r xs

private lemma strictOrderedStructure_flipLtStructure (L : Language.{u, v})
    [Language.IsStrictOrdered L] (M : Type w) [instLT : LT M] [inst : L.Structure M]
    [hSOS : @L.StrictOrderedStructure M _ instLT inst] :
    @L.StrictOrderedStructure M _ ⟨_root_.flip instLT.lt⟩ (flipLtStructure L M) :=
  @Language.StrictOrderedStructure.mk L M _ ⟨_root_.flip instLT.lt⟩ (flipLtStructure L M)
    fun xs ↦ by
      change flipRelMap ltSymb xs ↔ instLT.lt (xs 1) (xs 0)
      simp only [flipRelMap, ite_true]
      exact hSOS.relMap_ltSymb ![xs 1, xs 0]

private noncomputable def flipLtBoundedFormula {L : Language.{u, v}} [Language.IsStrictOrdered L]
    {α : Type*} : ∀ {k : ℕ}, L.BoundedFormula α k → L.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel (l := 2) R ts =>
    let _ := Classical.propDecidable (R = ltSymb)
    if R = (ltSymb : L.Relations 2) then BoundedFormula.rel R ![ts 1, ts 0]
    else BoundedFormula.rel R ts
  | _, .rel R ts => BoundedFormula.rel R ts
  | _, .imp φ₁ φ₂ => (flipLtBoundedFormula φ₁).imp (flipLtBoundedFormula φ₂)
  | _, .all φ => (flipLtBoundedFormula φ).all

private lemma realize_term_flipLt {L : Language.{u, v}} [Language.IsStrictOrdered L] {M : Type w}
    [inst : L.Structure M] {β : Type*} (t : L.Term β) (env : β → M) :
    @Term.realize L M (flipLtStructure L M) β env t = @Term.realize L M inst β env t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    change @Structure.funMap L M inst _ f _ = @Structure.funMap L M inst _ f _
    exact congrArg (@Structure.funMap L M inst _ f) (funext ih)

private lemma realize_flipLtBoundedFormula {L : Language.{u, v}} [Language.IsStrictOrdered L]
    {M : Type w} [inst : L.Structure M] {α : Type*} :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k) (v : α → M) (xs : Fin k → M),
      @BoundedFormula.Realize L M inst α k (flipLtBoundedFormula φ) v xs ↔
        @BoundedFormula.Realize L M (flipLtStructure L M) α k φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [flipLtBoundedFormula, BoundedFormula.Realize, realize_term_flipLt]
  | _, .rel (l := l) R ts, v, xs => by
    classical
    match l, R, ts with
    | 2, R, ts =>
      by_cases hR : R = ltSymb
      · subst hR
        simp only [flipLtBoundedFormula, ite_true, BoundedFormula.Realize]
        change @Structure.RelMap L M inst 2 ltSymb _ ↔ flipRelMap ltSymb _
        simp only [flipRelMap, ite_true]
        refine iff_of_eq (congrArg (@Structure.RelMap L M inst 2 ltSymb) ?_)
        ext ⟨_ | _ | _, hi⟩ <;> [exact (realize_term_flipLt _ _).symm;
          exact (realize_term_flipLt _ _).symm; omega]
      · simp only [flipLtBoundedFormula]
        rw [ite_eq_right_iff.mpr fun h ↦ (hR h).elim]
        simp only [BoundedFormula.Realize]
        change @Structure.RelMap L M inst 2 R _ ↔ flipRelMap R _
        simp only [flipRelMap]
        rw [ite_eq_right_iff.mpr fun h ↦ (hR h).elim]
        exact iff_of_eq (congrArg (@Structure.RelMap L M inst 2 R)
          (funext fun i ↦ (realize_term_flipLt (ts i) _).symm))
    | 0, R, ts | 1, R, ts | _ + 3, R, ts =>
      simp only [flipLtBoundedFormula, BoundedFormula.Realize]
      change @Structure.RelMap L M inst _ R _ ↔ flipRelMap R _
      simp only [flipRelMap]
      exact iff_of_eq (congrArg (@Structure.RelMap L M inst _ R)
        (funext fun i ↦ (realize_term_flipLt (ts i) _).symm))
  | _, .imp φ₁ φ₂, v, xs =>
    imp_congr (realize_flipLtBoundedFormula φ₁ v xs) (realize_flipLtBoundedFormula φ₂ v xs)
  | _, .all φ, v, xs =>
    forall_congr' fun a ↦ realize_flipLtBoundedFormula φ v (Fin.snoc xs a)

private lemma definable_of_definable_flipLt {L : Language.{u, v}} [Language.IsStrictOrdered L]
    {M : Type w} [inst : L.Structure M] {α : Type*} {A : Set M} {s : Set (α → M)}
    (hs : @Set.Definable M A L (flipLtStructure L M) α s) :
    @Set.Definable M A L inst α s := by
  let _ : L.Structure M := flipLtStructure L M
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hs
  let _ : L.Structure M := inst
  refine Set.definable_iff_exists_formula_sum.mpr ⟨flipLtBoundedFormula φ, Set.ext fun v ↦ ?_⟩
  exact (realize_flipLtBoundedFormula φ (Sum.elim (Subtype.val : A → M) v) default).symm

private lemma isMinimal_flipLt {L : Language.{u, v}} [Language.IsStrictOrdered L] {M : Type w}
    [inst : L.Structure M] (hmin : @Language.IsMinimal L M inst) :
    @Language.IsMinimal L M (flipLtStructure L M) :=
  ⟨hmin.1, fun _ hD ↦ hmin.2 _ (definable_of_definable_flipLt hD)⟩

private lemma definableRel₂_of_definableRel₂_flipLt {L : Language.{u, v}}
    [Language.IsStrictOrdered L] {M : Type w} [inst : L.Structure M] {R : M → M → Prop}
    (hR : @DefinableRel₂ M (Set.univ : Set M) L (flipLtStructure L M) R) :
    @DefinableRel₂ M (Set.univ : Set M) L inst R :=
  definable_of_definable_flipLt hR

end QuestionVariantHelpers

/-! ### 4. Theorem 5.4: Equivalence of Question Variants -/

section QuestionVariants

universe u v w w'

/-- Variant (1): every minimal ordered structure with an infinite chain interprets an infinite
linear order in some finite dimension. -/
@[expose]
def Variant1 : Prop :=
  ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
    [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
    L.IsMinimal M → (∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C) →
    ∃ (A : Type w') (_ : LinearOrder A) (_ : Infinite A),
      @Interpretable Language.strictOrder A (strictOrderStructure A) L M _

/-- Definitional unfolding of `Variant1`. -/
theorem variant1_def :
    Variant1.{u, v, w, w'} =
      ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
        [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
        L.IsMinimal M → (∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C) →
        ∃ (A : Type w') (_ : LinearOrder A) (_ : Infinite A),
          @Interpretable Language.strictOrder A (strictOrderStructure A) L M _ := rfl

/-- Variant (2): every minimal ordered structure with an infinite chain interprets an infinite
linear order in dimension `1`. -/
@[expose]
def Variant2 : Prop :=
  ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
    [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
    L.IsMinimal M → (∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C) →
    ∃ (A : Type w') (_ : LinearOrder A) (_ : Infinite A),
      @DimOneInterprets L M _ Language.strictOrder A (strictOrderStructure A)

/-- Definitional unfolding of `Variant2`. -/
theorem variant2_def :
    Variant2.{u, v, w, w'} =
      ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
        [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
        L.IsMinimal M → (∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C) →
        ∃ (A : Type w') (_ : LinearOrder A) (_ : Infinite A),
          @DimOneInterprets L M _ Language.strictOrder A (strictOrderStructure A) := rfl

/-- Variant (3): every minimal ordered structure of `Type(ω)` interprets `(ℕ, <)` in some finite
dimension. -/
@[expose]
def Variant3 : Prop :=
  ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
    [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
    L.IsMinimal M → IsTypeOm ((· < ·) : M → M → Prop) →
    @Interpretable Language.strictOrder ℕ (strictOrderStructure ℕ) L M _

/-- Definitional unfolding of `Variant3`. -/
theorem variant3_def :
    Variant3.{u, v, w} =
      ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
        [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
        L.IsMinimal M → IsTypeOm ((· < ·) : M → M → Prop) →
        @Interpretable Language.strictOrder ℕ (strictOrderStructure ℕ) L M _ := rfl

/-- Variant (4): every minimal ordered structure of `Type(ω)` interprets `(ℕ, <)` in dimension
`1`. -/
@[expose]
def Variant4 : Prop :=
  ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
    [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
    L.IsMinimal M → IsTypeOm ((· < ·) : M → M → Prop) → InterpretsOmega L M

/-- Definitional unfolding of `Variant4`. -/
theorem variant4_def :
    Variant4.{u, v, w} =
      ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
        [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
        L.IsMinimal M → IsTypeOm ((· < ·) : M → M → Prop) → InterpretsOmega L M := rfl

/-- Equivalence between `Variant2` and the `InterpretsLinearOrder` formulation. -/
theorem variant2_iff_interpretsLinearOrder :
    Variant2.{u, v, w, w'} ↔
      ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
        [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
        L.IsMinimal M → (∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C) →
        InterpretsLinearOrder L M := by
  refine ⟨fun h2 L M _ _ _ _ _ hmin hchain ↦ ?_,
    fun hLin L M _ _ _ _ _ hmin hchain ↦ ?_⟩
  · obtain ⟨A, instLO, _, hdim⟩ := h2 hmin hchain
    let _ : LinearOrder A := instLO
    exact InterpretsLinearOrder.of_orderInterprets
      ((dimOneInterprets_strictOrder_iff A).mp hdim).choose_spec
  · have : Countable M :=
      countable_of_exists_infinite_chain hmin (definableRel₂_lt Set.univ) hchain
    exact dimOneInterprets_of_interpretsLinearOrder_countable.{u, v, w, w'} (hLin hmin hchain)

/-- Equivalence between Variants `(1)` and `(2)` of Tanović's question. -/
theorem variant1_iff_variant2 : Variant1.{u, v, w, w'} ↔ Variant2.{u, v, w, w'} := by
  refine ⟨fun h1 ↦ variant2_iff_interpretsLinearOrder.mpr fun hmin hchain ↦ ?_,
    fun h2 L M _ _ _ _ _ hmin hchain ↦ ?_⟩
  · obtain ⟨B, instLO, hinfB, hI⟩ := h1 hmin hchain
    let _ : LinearOrder B := instLO
    let _ : Language.strictOrder.Structure B := strictOrderStructure B
    exact interpretsLinearOrder_of_interpretable hI
  · obtain ⟨A, instLO, hinfA, hdim⟩ := h2 hmin hchain
    let _ : Language.strictOrder.Structure A := strictOrderStructure A
    exact ⟨A, instLO, hinfA, interpretable_of_dimOneInterprets hdim⟩

/-- Equivalence between Variants `(3)` and `(4)` of Tanović's question. -/
theorem variant3_iff_variant4 : Variant3.{u, v, w} ↔ Variant4.{u, v, w} := by
  simp only [Variant3, Variant4, interpretable_strictOrder_nat_iff_interpretsOmega]

private lemma exists_infinite_chain_of_isTypeOm' {M : Type w} [Infinite M] [LT M]
    [IsStrictOrder M (· < ·)] (hOm : IsTypeOm ((· < ·) : M → M → Prop)) :
    ∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C := by
  obtain ⟨f, -, -, hlt⟩ :=
    exists_strict_ascending_chain_in_lowerPart (R := (· < ·)) (Set.infinite_of_finite_compl hOm)
  have hinj : Function.Injective f := fun i j hij ↦
    (lt_trichotomy i j).elim (fun h ↦ (irrefl (f j) (hij ▸ hlt i j h)).elim)
      fun h ↦ h.elim id fun hgt ↦ (irrefl (f j) (hij ▸ hlt j i hgt)).elim
  refine ⟨Set.range f, Set.infinite_range_of_injective hinj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact (lt_trichotomy i j).elim (fun h ↦ Or.inl (hlt i j h)) fun h ↦
    h.elim (fun heq ↦ (hne (congr_arg f heq)).elim) fun hgt ↦ Or.inr (hlt j i hgt)

private lemma not_isTypeZero_of_infinite_chain {M : Type w} [LT M]
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C) :
    ¬ IsTypeZero ((· < ·) : M → M → Prop) := fun h₀ ↦ by
  obtain ⟨C, hCinf, hC⟩ := hchain
  refine hCinf (h₀.subset fun x hxC hxI ↦ (hCinf.sdiff (Set.finite_singleton x)) ?_)
  have hU : ({y : M | x < y} : Set M).Finite := hxI.subset fun _ hy h ↦ h (Or.inr hy)
  have hL : ({y : M | y < x} : Set M).Finite := hxI.subset fun _ hy h ↦ h (Or.inl hy)
  exact (hU.union hL).subset fun y ⟨hyC, hyne⟩ ↦ (hC hxC hyC (Ne.symm hyne)).elim Or.inl Or.inr

private lemma interpretsOmega_of_isTypemO_of_variant4 (h4 : Variant4.{u, v, w})
    {L : Language.{u, v}} {M : Type w} [instM : L.Structure M] [Language.IsStrictOrdered L]
    [instLT : LT M] [hSOSM : @L.StrictOrderedStructure M _ instLT instM]
    [hSOM : @IsStrictOrder M instLT.lt] (hmin : @Language.IsMinimal L M instM)
    (hmO : @IsTypemO M instLT.lt) : @InterpretsOmega L M instM := by
  have hSO : @IsStrictOrder M (_root_.flip instLT.lt) :=
    { irrefl := fun a ha ↦ hSOM.irrefl a ha, trans := fun _ _ _ h₁ h₂ ↦ hSOM.trans _ _ _ h₂ h₁ }
  obtain ⟨R, hR⟩ := @h4 L M (flipLtStructure L M) _ ⟨_root_.flip instLT.lt⟩
    (@strictOrderedStructure_flipLtStructure L _ M instLT instM hSOSM) hSO
    (@isMinimal_flipLt L _ M instM hmin) (isTypeOm_flip_iff.mpr hmO)
  exact ⟨R, @definableRel₂_of_definableRel₂_flipLt L _ M instM R hR.1, hR.2⟩

private lemma interpretsLinearOrder_of_isTypeOmO_of_variant4 (h4 : Variant4.{u, v, w})
    {L : Language.{u, v}} {M : Type w} [instM : L.Structure M] [Language.IsStrictOrdered L]
    [instLT : LT M] [@L.StrictOrderedStructure M _ instLT instM]
    [hSOM : @IsStrictOrder M instLT.lt] (hmin : @Language.IsMinimal L M instM)
    (hOmO : @IsTypeOmO M instLT.lt) : @InterpretsLinearOrder L M instM := by
  let L_set : Set M := lowerPart ((· < ·) : M → M → Prop)
  let LM := ↥L_set
  have hmin_strictM : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M) :=
    @isMinimal_of_isExpansionOn Language.strictOrder L M (strictOrderStructure M) instM
      (strictOrderLHom L) _ hmin
  have hmin_uliftM : @Language.IsMinimal strictOrderULift.{u, v} M
      (strictOrderULiftStructure M) :=
    @isMinimal_of_isExpansionOn strictOrderULift.{u, v} Language.strictOrder M
      (strictOrderULiftStructure M) (strictOrderStructure M) ofStrictOrderULift
      (isExpansionOn_ofStrictOrderULift M) hmin_strictM
  have hmin_uliftLM : @Language.IsMinimal strictOrderULift.{u, v} LM
      (strictOrderULiftStructure LM) :=
    @isMinimal_of_isExpansionOn strictOrderULift.{u, v} Language.strictOrder LM
      (strictOrderULiftStructure LM) (strictOrderStructure LM) ofStrictOrderULift
      (isExpansionOn_ofStrictOrderULift LM) (isMinimal_lowerPart_strictOrder hmin_strictM hOmO.1)
  have hSO_LM : IsStrictOrder LM (· < ·) :=
    { irrefl := fun x h ↦ hSOM.irrefl x.1 h, trans := fun _ _ _ h₁ h₂ ↦ hSOM.trans _ _ _ h₁ h₂ }
  have hint_LM : @InterpretsLinearOrder strictOrderULift.{u, v} LM
      (strictOrderULiftStructure LM) :=
    @InterpretsOmega.interpretsLinearOrder strictOrderULift.{u, v} LM
      (strictOrderULiftStructure LM)
      (@h4 strictOrderULift.{u, v} LM (strictOrderULiftStructure LM) _ _
        (instStrictOrderedStructureULift LM) hSO_LM hmin_uliftLM
        (isTypeOm_lowerPart_strictOrder M))
  have heq_sub :
      @subrelStructure strictOrderULift.{u, v} _ M (strictOrderULiftStructure M) L_set =
        strictOrderULiftStructure LM := subrelStructure_strictOrderULift_eq L_set
  have hint_uliftM : @InterpretsLinearOrder strictOrderULift.{u, v} M
      (strictOrderULiftStructure M) :=
    @interpretsLinearOrder_of_lowerPart strictOrderULift.{u, v} _ _ M _
      (strictOrderULiftStructure M) (instStrictOrderedStructureULift M) _
      hmin_uliftM hOmO (heq_sub.symm ▸ hmin_uliftLM) (heq_sub.symm ▸ hint_LM)
  exact @interpretsLinearOrder_map_expansion strictOrderULift.{u, v} L M
    (strictOrderULiftStructure M) instM ((strictOrderLHom L).comp ofStrictOrderULift)
    isExpansionOn_strictOrderULift_to_lang hint_uliftM

private lemma variant4_imp_interpretsLinearOrder (h4 : Variant4.{u, v, w}) :
    ∀ {L : Language.{u, v}} {M : Type w} [L.Structure M] [Language.IsStrictOrdered L] [LT M]
      [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)],
      L.IsMinimal M → (∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C) →
      InterpretsLinearOrder L M := by
  intro L M _ _ _ _ _ hmin hchain
  rcases isType_cases hmin (definableRel₂_lt Set.univ) with h₀ | hOm | hmO | hOmO
  · exact (not_isTypeZero_of_infinite_chain hchain h₀).elim
  · exact (h4 hmin hOm).interpretsLinearOrder
  · exact (interpretsOmega_of_isTypemO_of_variant4 h4 hmin hmO).interpretsLinearOrder
  · exact interpretsLinearOrder_of_isTypeOmO_of_variant4 h4 hmin hOmO

/-- Implication from Variant `(4)` to Variant `(1)` of Tanović's question. -/
theorem variant4_imp_variant1 : Variant4.{u, v, w} → Variant1.{u, v, w, w'} := by
  intro h4 L M _ _ _ _ _ hmin hchain
  have : Countable M :=
    countable_of_exists_infinite_chain hmin (definableRel₂_lt Set.univ) hchain
  exact interpretable_of_interpretsLinearOrder_countable
    (variant4_imp_interpretsLinearOrder h4 hmin hchain)

/-- Equivalence between Variants `(2)` and `(4)` of Tanović's question. -/
theorem variant2_iff_variant4 : Variant2.{u, v, w, w'} ↔ Variant4.{u, v, w} := by
  refine ⟨fun h2 L M _ _ _ _ _ hmin hOm ↦ ?_,
    fun h4 ↦ variant2_iff_interpretsLinearOrder.mpr (variant4_imp_interpretsLinearOrder h4)⟩
  have : Infinite M := hmin.1
  have hchain := exists_infinite_chain_of_isTypeOm' hOm
  exact (interpretsOmega_iff_isTypeOm_or_isTypemO_lt hmin hchain
    (variant2_iff_interpretsLinearOrder.mp h2 hmin hchain)).mpr (Or.inl hOm)

/-- All four variants of Tanović's question are equivalent across arbitrary universes. -/
theorem question_variants_tfae :
    [Variant1.{u, v, w, w'}, Variant2.{u, v, w, w'},
      Variant3.{u, v, w}, Variant4.{u, v, w}].TFAE := by
  tfae_have 1 ↔ 2 := variant1_iff_variant2
  tfae_have 2 ↔ 4 := variant2_iff_variant4
  tfae_have 3 ↔ 4 := variant3_iff_variant4
  tfae_finish

end QuestionVariants
end Papers.arxiv_2609_36313
