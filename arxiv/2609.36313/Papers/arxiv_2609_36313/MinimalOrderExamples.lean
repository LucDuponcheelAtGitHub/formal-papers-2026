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

public import Papers.arxiv_2609_36313.NatSumDualMinimality

/-!
# Archetypal Minimal Linear Orders and Fact 2.8

This module formalizes the concrete order-type archetypes and Fact 2.8 in Section 2
(`minimal2.tex`, lines 187–188 and 235–237) of Grzegorz Jagiella, *On canonicity of almost
linear minimal orders* (`arXiv:2609.36313v2`), under standard Lean axioms.

## Main declarations

- `isTypeOm_nat_lt`, `isNormalized_nat_lt`: `(ℕ, <)` is a normalized `Type(ω)` linear order.
- `isMinimal_natDualStrictOrder`, `isTypemO_natDual_lt`, `isNormalized_natDual_lt`: `(ℕᵒᵈ, <)`
  is a minimal normalized `Type(ω*)` linear order.
- `isTypeOmO_natSumDual_lt`, `isNormalized_natSumDual_lt`: `(ℕ ⊕ₗ ℕᵒᵈ, <)` is a minimal
  normalized `Type(ω + ω*)` linear order (minimality in `NatSumDualMinimality`).
- `not_nonempty_orderIso_nat_natDual`, `not_nonempty_orderIso_natDual_nat_add_natDual`,
  `unique_normalized_of_isTypeOm`, `unique_normalized_of_isTypemO`,
  `unique_normalized_of_isTypeOmO`: pairwise non-isomorphism and class uniqueness of normalized
  minimal linear orders.
- `not_interdefinable_nat_natSumDual`, `not_interdefinable_natSumDual_nat`,
  `fact2_8_exact_two_minimal_linearOrders`: complete Fact 2.8 classification showing `(ℕ, <)` and
  `(ℕ ⊕ₗ ℕᵒᵈ, <)` are, up to interdefinability, the exact two infinite minimal linear orders.

## Source correspondence

- `minimal2.tex:187-188`: `(ℕ, <)`, `(ℕᵒᵈ, <)`, `(ℕ ⊕ₗ ℕᵒᵈ, <)` archetypes and uniqueness.
- `minimal2.tex:235-237`: `fact2_8_exact_two_minimal_linearOrders`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-! ### 1. Archetypal `(ℕ, <)` and `(ℕᵒᵈ, <)` -/

section NatAndDualArchetypes

private lemma lowerPart_nat_lt : lowerPart ((· < ·) : ℕ → ℕ → Prop) = Set.univ := by
  ext a; simp only [mem_lowerPart_iff, mem_univ, iff_true]
  exact (Set.finite_lt_nat (a + 1)).subset fun x hx ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hx
    simp only [mem_ofPred_eq]; omega

/-- `(ℕ, <)` is of `Type(ω)`. -/
theorem isTypeOm_nat_lt : IsTypeOm ((· < ·) : ℕ → ℕ → Prop) := by
  rw [isTypeOm_iff, lowerPart_nat_lt, compl_univ]
  exact Set.finite_empty

/-- `(ℕ, <)` is normalized. -/
theorem isNormalized_nat_lt : IsNormalized ((· < ·) : ℕ → ℕ → Prop) :=
  Or.inl ⟨isTypeOm_nat_lt, lowerPart_nat_lt⟩

private def dualizeBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, Language.strictOrder.BoundedFormula α n →
      Language.strictOrder.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel (.lt : Language.strictOrder.Relations 2) ts => (ts 1).bdLt (ts 0)
  | _, .imp φ₁ φ₂ => .imp (dualizeBoundedFormula φ₁) (dualizeBoundedFormula φ₂)
  | _, .all φ => .all (dualizeBoundedFormula φ)

private lemma realize_strictOrder_term_ofDual {β : Type*}
    (t : Language.strictOrder.Term β) (env : β → ℕᵒᵈ) :
    OrderDual.ofDual (@Term.realize Language.strictOrder ℕᵒᵈ (strictOrderStructure ℕᵒᵈ) β env t) =
      @Term.realize Language.strictOrder ℕ (strictOrderStructure ℕ) β
        (OrderDual.ofDual ∘ env) t := by
  cases t with
  | var v => rfl
  | func f _ => exact Empty.elim f

private lemma realize_strictOrder_rel {M : Type*} [LT M] {α : Type*} {n : ℕ}
    (ts : Fin 2 → Language.strictOrder.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize Language.strictOrder M (strictOrderStructure M) α n
      (.rel (.lt : Language.strictOrder.Relations 2) ts) v xs ↔
      @Term.realize Language.strictOrder M (strictOrderStructure M) _ (Sum.elim v xs) (ts 0) <
      @Term.realize Language.strictOrder M (strictOrderStructure M) _ (Sum.elim v xs) (ts 1) := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  change RelMap (ltSymb : Language.strictOrder.Relations 2)
      (fun i ↦ (ts i).realize (Sum.elim v xs)) ↔ _
  exact relMap_ltSymb _

private lemma realize_strictOrder_bdLt {M : Type*} [LT M] {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.strictOrder.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize Language.strictOrder M (strictOrderStructure M) α n
      (t₁.bdLt t₂) v xs ↔
      @Term.realize Language.strictOrder M (strictOrderStructure M) _ (Sum.elim v xs) t₁ <
      @Term.realize Language.strictOrder M (strictOrderStructure M) _ (Sum.elim v xs) t₂ := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  exact Term.realize_bdLt

private lemma realize_dualizeBoundedFormula {α : Type*} :
    ∀ {n : ℕ} (φ : Language.strictOrder.BoundedFormula α n)
      (v : α → ℕᵒᵈ) (xs : Fin n → ℕᵒᵈ),
      @BoundedFormula.Realize Language.strictOrder ℕᵒᵈ (strictOrderStructure ℕᵒᵈ) α n φ v xs ↔
        @BoundedFormula.Realize Language.strictOrder ℕ (strictOrderStructure ℕ) α n
          (dualizeBoundedFormula φ) (OrderDual.ofDual ∘ v) (OrderDual.ofDual ∘ xs)
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    have hcomp : Sum.elim (OrderDual.ofDual ∘ v) (OrderDual.ofDual ∘ xs) =
        OrderDual.ofDual ∘ Sum.elim v xs := by ext (a | i) <;> rfl
    change @Term.realize Language.strictOrder ℕᵒᵈ (strictOrderStructure ℕᵒᵈ) _
        (Sum.elim v xs) t₁ =
      @Term.realize Language.strictOrder ℕᵒᵈ (strictOrderStructure ℕᵒᵈ) _
        (Sum.elim v xs) t₂ ↔
      @Term.realize Language.strictOrder ℕ (strictOrderStructure ℕ) _
        (Sum.elim (OrderDual.ofDual ∘ v) (OrderDual.ofDual ∘ xs)) t₁ =
      @Term.realize Language.strictOrder ℕ (strictOrderStructure ℕ) _
        (Sum.elim (OrderDual.ofDual ∘ v) (OrderDual.ofDual ∘ xs)) t₂
    rw [hcomp, ← realize_strictOrder_term_ofDual, ← realize_strictOrder_term_ofDual,
      OrderDual.ofDual.injective.eq_iff]
  | _, .rel (.lt : Language.strictOrder.Relations 2) ts, v, xs => by
    have hcomp : Sum.elim (OrderDual.ofDual ∘ v) (OrderDual.ofDual ∘ xs) =
        OrderDual.ofDual ∘ Sum.elim v xs := by ext (a | i) <;> rfl
    dsimp only [dualizeBoundedFormula]
    rw [realize_strictOrder_rel, realize_strictOrder_bdLt, hcomp,
      ← realize_strictOrder_term_ofDual, ← realize_strictOrder_term_ofDual]
    rfl
  | _, .imp φ₁ φ₂, v, xs =>
    imp_congr (realize_dualizeBoundedFormula φ₁ v xs)
      (realize_dualizeBoundedFormula φ₂ v xs)
  | _, .all φ, v, xs => by
    change (∀ z : ℕᵒᵈ, @BoundedFormula.Realize Language.strictOrder ℕᵒᵈ
        (strictOrderStructure ℕᵒᵈ) α _ φ v (Fin.snoc xs z)) ↔
      ∀ z : ℕ, @BoundedFormula.Realize Language.strictOrder ℕ (strictOrderStructure ℕ) α _
        (dualizeBoundedFormula φ) (OrderDual.ofDual ∘ v) (Fin.snoc (OrderDual.ofDual ∘ xs) z)
    constructor
    · intro h z
      have hz := (realize_dualizeBoundedFormula φ v (Fin.snoc xs (OrderDual.toDual z))).mp
        (h (OrderDual.toDual z))
      have hsnoc : OrderDual.ofDual ∘ Fin.snoc xs (OrderDual.toDual z) =
          Fin.snoc (OrderDual.ofDual ∘ xs) z := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rwa [hsnoc] at hz
    · intro h z
      have hz := h (OrderDual.ofDual z)
      have hsnoc : OrderDual.ofDual ∘ Fin.snoc xs z =
          Fin.snoc (OrderDual.ofDual ∘ xs) (OrderDual.ofDual z) := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      exact (realize_dualizeBoundedFormula φ v (Fin.snoc xs z)).mpr (hsnoc ▸ hz)

/-- `(ℕᵒᵈ, <)` is minimal in `Language.strictOrder`. -/
theorem isMinimal_natDualStrictOrder :
    @Language.IsMinimal Language.strictOrder ℕᵒᵈ (strictOrderStructure ℕᵒᵈ) := by
  refine ⟨Infinite.of_injective OrderDual.toDual OrderDual.toDual.injective, fun D hD ↦ ?_⟩
  obtain ⟨A₀, -, hD₀⟩ :=
    (@Set.definable_iff_finitely_definable ℕᵒᵈ Set.univ Language.strictOrder
      (strictOrderStructure ℕᵒᵈ) (Fin 1) {x : Fin 1 → ℕᵒᵈ | x 0 ∈ D}).mp hD
  obtain ⟨φ, hφ⟩ :=
    (@Set.definable_iff_exists_formula_sum ℕᵒᵈ (A₀ : Set ℕᵒᵈ) Language.strictOrder
      (strictOrderStructure ℕᵒᵈ) (Fin 1) {x : Fin 1 → ℕᵒᵈ | x 0 ∈ D}).mp hD₀
  let D' : Set ℕ := OrderDual.toDual ⁻¹' D
  have hD'_def : @Set.Definable₁ ℕ Set.univ Language.strictOrder (strictOrderStructure ℕ) D' := by
    let _ : Language.strictOrder.Structure ℕ := strictOrderStructure ℕ
    refine Set.Definable.mono (s := {v : Fin 1 → ℕ | v 0 ∈ D'}) ?_
      (Set.subset_univ (A₀.image OrderDual.ofDual : Set ℕ))
    rw [Set.definable_iff_exists_formula_sum]
    let pMap : ↥(A₀ : Set ℕᵒᵈ) → ↥((A₀.image OrderDual.ofDual : Finset ℕ) : Set ℕ) :=
      fun a ↦ ⟨OrderDual.ofDual a.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ a.2)⟩
    refine ⟨Formula.relabel (Sum.map pMap id) (dualizeBoundedFormula φ), ?_⟩
    ext v
    have hmem := (congr_arg (OrderDual.toDual ∘ v ∈ ·) hφ).to_iff
    simp only [Set.mem_ofPred_eq] at hmem ⊢
    rw [Formula.realize_relabel]
    simp only [Formula.Realize] at hmem ⊢
    have hfin : (OrderDual.ofDual ∘ OrderDual.toDual ∘ v) = v := rfl
    have hcomp : Sum.elim (Subtype.val : ↥((A₀.image OrderDual.ofDual : Finset ℕ) : Set ℕ) → ℕ)
        v ∘ Sum.map pMap id = OrderDual.ofDual ∘ Sum.elim Subtype.val (OrderDual.toDual ∘ v) := by
      ext (a | i) <;> rfl
    rw [hcomp]
    refine Iff.trans (by simpa only [D', mem_preimage, Function.comp_apply, hfin] using hmem) ?_
    convert realize_dualizeBoundedFormula φ (Sum.elim Subtype.val (OrderDual.toDual ∘ v)) default
  rcases isMinimal_natStrictOrder.2 D' hD'_def with hfin | hcfin
  · exact Or.inl ((hfin.image OrderDual.toDual).subset fun x hx ↦
      ⟨OrderDual.ofDual x, hx, rfl⟩)
  · exact Or.inr ((hcfin.image OrderDual.toDual).subset fun x hx ↦
      ⟨OrderDual.ofDual x, hx, rfl⟩)

private lemma upperPart_natDual_lt : upperPart ((· < ·) : ℕᵒᵈ → ℕᵒᵈ → Prop) = Set.univ := by
  ext a; simp only [mem_upperPart_iff, mem_univ, iff_true]
  refine ((Set.finite_lt_nat (OrderDual.ofDual a + 1)).preimage
    OrderDual.ofDual.injective.injOn).subset fun x hx ↦ ?_
  simp only [mem_compl_iff, mem_ofPred_eq] at hx
  change ¬ OrderDual.ofDual a < OrderDual.ofDual x at hx
  simp only [mem_preimage, mem_ofPred_eq]; omega

/-- `(ℕᵒᵈ, <)` is of `Type(ω*)`. -/
theorem isTypemO_natDual_lt : IsTypemO ((· < ·) : ℕᵒᵈ → ℕᵒᵈ → Prop) := by
  rw [isTypemO_iff, upperPart_natDual_lt, compl_univ]
  exact Set.finite_empty

/-- `(ℕᵒᵈ, <)` is normalized. -/
theorem isNormalized_natDual_lt : IsNormalized ((· < ·) : ℕᵒᵈ → ℕᵒᵈ → Prop) :=
  Or.inr (Or.inl ⟨isTypemO_natDual_lt, upperPart_natDual_lt⟩)

end NatAndDualArchetypes

/-! ### 2. Type and Normalization of `(ℕ ⊕ₗ ℕᵒᵈ, <)` -/

section NatSumDualType

private lemma lowerPart_natSumDual_lt :
    lowerPart ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) = Set.range Sum.inlₗ := by
  ext x
  obtain ⟨a | d, rfl⟩ := toLex.surjective x
  · simp only [mem_lowerPart_iff, mem_range, exists_apply_eq_apply, iff_true]
    refine ((Set.finite_le_nat a).image Sum.inlₗ).subset fun y hy ↦ ?_
    obtain ⟨b | e, rfl⟩ := toLex.surjective y
    · exact ⟨b, by simpa [Sum.Lex.lt_def] using hy, rfl⟩
    · exact (hy (Sum.Lex.inl_lt_inr a e)).elim
  · simp only [mem_lowerPart_iff, mem_range]
    refine iff_of_false (fun hfin ↦ ?_) (fun ⟨a, ha⟩ ↦ by cases toLex.injective ha)
    refine (Set.infinite_range_of_injective (toLex.injective.comp Sum.inl_injective))
      (hfin.subset ?_)
    rintro _ ⟨a, rfl⟩
    exact Sum.Lex.not_inr_lt_inl

private lemma upperPart_natSumDual_lt :
    upperPart ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) = Set.range Sum.inrₗ := by
  ext x
  obtain ⟨a | d, rfl⟩ := toLex.surjective x
  · simp only [mem_upperPart_iff, mem_range]
    refine iff_of_false (fun hfin ↦ ?_) (fun ⟨d, hd⟩ ↦ by cases toLex.injective hd)
    let _ : Infinite ℕᵒᵈ := Infinite.of_injective OrderDual.toDual OrderDual.toDual.injective
    refine (Set.infinite_range_of_injective (toLex.injective.comp Sum.inr_injective))
      (hfin.subset ?_)
    rintro _ ⟨d, rfl⟩
    exact Sum.Lex.not_inr_lt_inl
  · simp only [mem_upperPart_iff, mem_range, exists_apply_eq_apply, iff_true]
    refine (((Set.finite_le_nat (OrderDual.ofDual d)).image OrderDual.toDual).image Sum.inrₗ).subset
      fun y hy ↦ ?_
    obtain ⟨b | e, rfl⟩ := toLex.surjective y
    · exact (hy (Sum.Lex.inl_lt_inr b d)).elim
    · refine ⟨e, ⟨OrderDual.ofDual e, ?_, OrderDual.toDual_ofDual e⟩, rfl⟩
      simpa [Sum.Lex.lt_def] using hy

private lemma incompPart_natSumDual_lt :
    incompPart ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) = ∅ := by
  ext x
  simp only [mem_incompPart_iff, mem_empty_iff_false, iff_false]
  have heq : {y : ℕ ⊕ₗ ℕᵒᵈ | ¬ (y < x ∨ x < y)} = {x} := by
    ext y; simp [le_antisymm_iff, not_lt]
  rw [heq]
  let _ : Infinite (ℕ ⊕ₗ ℕᵒᵈ) :=
    Infinite.of_injective Sum.inlₗ (toLex.injective.comp Sum.inl_injective)
  exact (Set.finite_singleton x).infinite_compl

/-- `(ℕ ⊕ₗ ℕᵒᵈ, <)` is of `Type(ω + ω*)`. -/
theorem isTypeOmO_natSumDual_lt : IsTypeOmO ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) := by
  let _ : Infinite ℕᵒᵈ := Infinite.of_injective OrderDual.toDual OrderDual.toDual.injective
  rw [isTypeOmO_iff, lowerPart_natSumDual_lt, upperPart_natSumDual_lt, incompPart_natSumDual_lt]
  exact ⟨Set.infinite_range_of_injective (toLex.injective.comp Sum.inl_injective),
    Set.infinite_range_of_injective (toLex.injective.comp Sum.inr_injective), Set.finite_empty⟩

/-- `(ℕ ⊕ₗ ℕᵒᵈ, <)` is normalized. -/
theorem isNormalized_natSumDual_lt : IsNormalized ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) :=
  Or.inr (Or.inr (Or.inl ⟨isTypeOmO_natSumDual_lt, incompPart_natSumDual_lt⟩))

end NatSumDualType

/-! ### 3. Pairwise Non-Isomorphism and Uniqueness of Normalized Archetypes -/

section PairwiseNonIsoAndUniqueness

private lemma relIso_lowerPart_eq {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (e : R ≃r S) : lowerPart S = e '' lowerPart R := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  simp only [mem_lowerPart_iff, mem_image, e.injective.eq_iff, exists_eq_right]
  have heq : {y : B | S (e a) y}ᶜ = e '' {x : A | R a x}ᶜ := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [e.map_rel_iff]
  rw [heq]
  exact Set.finite_image_iff e.injective.injOn

private lemma relIso_upperPart_eq {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (e : R ≃r S) : upperPart S = e '' upperPart R := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  simp only [mem_upperPart_iff, mem_image, e.injective.eq_iff, exists_eq_right]
  have heq : {x : B | S x (e a)}ᶜ = e '' {x : A | R x a}ᶜ := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [e.map_rel_iff]
  rw [heq]
  exact Set.finite_image_iff e.injective.injOn

private lemma relIso_incompPart_eq {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (e : R ≃r S) : incompPart S = e '' incompPart R := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  simp only [mem_incompPart_iff, mem_image, e.injective.eq_iff, exists_eq_right]
  have heq : {x : B | ¬ (S x (e a) ∨ S (e a) x)}ᶜ = e '' {x : A | ¬ (R x a ∨ R a x)}ᶜ := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [e.map_rel_iff]
  rw [heq]
  exact Set.finite_image_iff e.injective.injOn

private lemma relIso_isTypeOm {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (e : R ≃r S) (h : IsTypeOm R) : IsTypeOm S := by
  rw [isTypeOm_iff, relIso_lowerPart_eq e, ← Set.image_compl_eq e.bijective]
  exact h.image e

private lemma relIso_isTypemO {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (e : R ≃r S) (h : IsTypemO R) : IsTypemO S := by
  rw [isTypemO_iff, relIso_upperPart_eq e, ← Set.image_compl_eq e.bijective]
  exact h.image e

private lemma relIso_isTypeOmO {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (e : R ≃r S) (h : IsTypeOmO R) : IsTypeOmO S := by
  rw [isTypeOmO_iff, relIso_lowerPart_eq e, relIso_upperPart_eq e, relIso_incompPart_eq e]
  exact ⟨h.1.image e.injective.injOn, h.2.1.image e.injective.injOn, h.2.2.image e⟩

/-- `ℕ` is not order-isomorphic to `ℕᵒᵈ`. -/
theorem not_nonempty_orderIso_nat_natDual : ¬ Nonempty (ℕ ≃o ℕᵒᵈ) := by
  rintro ⟨e⟩
  let d : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual (e 0) + 1)
  have hd : d < e 0 := Nat.lt_succ_self (OrderDual.ofDual (e 0))
  exact Nat.not_lt_zero (e.symm d) (by simpa using e.symm.strictMono hd)

/-- `ℕᵒᵈ` is not order-isomorphic to `ℕ ⊕ₗ ℕᵒᵈ`. -/
theorem not_nonempty_orderIso_natDual_nat_add_natDual : ¬ Nonempty (ℕᵒᵈ ≃o ℕ ⊕ₗ ℕᵒᵈ) := by
  rintro ⟨e⟩
  let botElem : ℕ ⊕ₗ ℕᵒᵈ := Sum.inlₗ 0
  let d : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual (e.symm botElem) + 1)
  have hd : d < e.symm botElem := Nat.lt_succ_self (OrderDual.ofDual (e.symm botElem))
  have hlt : e d < botElem := by simpa using e.strictMono hd
  refine not_lt_of_ge (Sum.Lex.le_def.mpr ?_) hlt
  rcases ofLex (e d) with k | e'
  exacts [Sum.Lex.inl (Nat.zero_le k), Sum.Lex.sep 0 e']

/-- Every normalized infinite minimal linear order of `Type(ω)` is order-isomorphic to `ℕ`. -/
theorem unique_normalized_of_isTypeOm {A : Type*} [LinearOrder A] [Infinite A]
    (hmin : @Language.IsMinimal Language.strictOrder A (strictOrderStructure A))
    (hnorm : IsNormalized ((· < ·) : A → A → Prop))
    (hOm : IsTypeOm ((· < ·) : A → A → Prop)) : Nonempty (A ≃o ℕ) := by
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  rcases infinite_minimal_linearOrder_orderIso hmin hnorm with h1 | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact h1
  · exact (not_isTypeOm_and_isTypemO hmin ⟨hOm, relIso_isTypemO e.symm.toRelIsoLT
      isTypemO_natDual_lt⟩).elim
  · exact (not_isTypeOm_and_isTypeOmO hmin ⟨hOm, relIso_isTypeOmO e.symm.toRelIsoLT
      isTypeOmO_natSumDual_lt⟩).elim

/-- Every normalized infinite minimal linear order of `Type(ω*)` is order-isomorphic to `ℕᵒᵈ`. -/
theorem unique_normalized_of_isTypemO {A : Type*} [LinearOrder A] [Infinite A]
    (hmin : @Language.IsMinimal Language.strictOrder A (strictOrderStructure A))
    (hnorm : IsNormalized ((· < ·) : A → A → Prop))
    (hmO : IsTypemO ((· < ·) : A → A → Prop)) : Nonempty (A ≃o ℕᵒᵈ) := by
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  rcases infinite_minimal_linearOrder_orderIso hmin hnorm with ⟨⟨e⟩⟩ | h2 | ⟨⟨e⟩⟩
  · exact (not_isTypeOm_and_isTypemO hmin ⟨relIso_isTypeOm e.symm.toRelIsoLT
      isTypeOm_nat_lt, hmO⟩).elim
  · exact h2
  · exact (not_isTypemO_and_isTypeOmO hmin ⟨hmO, relIso_isTypeOmO e.symm.toRelIsoLT
      isTypeOmO_natSumDual_lt⟩).elim

/-- Every normalized infinite minimal linear order of `Type(ω + ω*)` is order-isomorphic to
`ℕ ⊕ₗ ℕᵒᵈ`. -/
theorem unique_normalized_of_isTypeOmO {A : Type*} [LinearOrder A] [Infinite A]
    (hmin : @Language.IsMinimal Language.strictOrder A (strictOrderStructure A))
    (hnorm : IsNormalized ((· < ·) : A → A → Prop))
    (hOmO : IsTypeOmO ((· < ·) : A → A → Prop)) : Nonempty (A ≃o ℕ ⊕ₗ ℕᵒᵈ) := by
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  rcases infinite_minimal_linearOrder_orderIso hmin hnorm with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h3
  · exact (not_isTypeOm_and_isTypeOmO hmin ⟨relIso_isTypeOm e.symm.toRelIsoLT
      isTypeOm_nat_lt, hOmO⟩).elim
  · exact (not_isTypemO_and_isTypeOmO hmin ⟨relIso_isTypemO e.symm.toRelIsoLT
      isTypemO_natDual_lt, hOmO⟩).elim
  · exact h3

end PairwiseNonIsoAndUniqueness

/-! ### 4. Fact 2.8: Exact Classification Up to Interdefinability -/

section Fact28

private lemma isStrictOrder_and_chain_of_relIso {A B : Type*} {R : A → A → Prop}
    [LinearOrder B] [Infinite A] (e : R ≃r ((· < ·) : B → B → Prop)) :
    IsStrictOrder A R ∧ ∃ C : Set A, C.Infinite ∧ IsChain R C := by
  have hso : IsStrictOrder A R :=
    { irrefl := fun a ha ↦ lt_irrefl (e a) (e.map_rel_iff.mpr ha)
      trans := fun _ _ _ h₁ h₂ ↦
        e.map_rel_iff.mp ((e.map_rel_iff.mpr h₁).trans (e.map_rel_iff.mpr h₂)) }
  refine ⟨hso, Set.univ, Set.infinite_univ, fun x _ y _ hne ↦ ?_⟩
  rcases lt_trichotomy (e x) (e y) with h | h | h
  · exact Or.inl (e.map_rel_iff.mp h)
  · exact (hne (e.injective h)).elim
  · exact Or.inr (e.map_rel_iff.mp h)

/-- `(ℕ, <)` and `(ℕ ⊕ₗ ℕᵒᵈ, <)` are not interdefinable on `ℕ`. -/
theorem not_interdefinable_nat_natSumDual :
    ¬ ∃ R : ℕ → ℕ → Prop,
      @DefinableRel₂ ℕ (Set.univ : Set ℕ) Language.strictOrder (strictOrderStructure ℕ) R ∧
      @DefinableRel₂ ℕ (Set.univ : Set ℕ) Language.strictOrder (strictOrderStructureOfRel R)
        ((· < ·) : ℕ → ℕ → Prop) ∧
      Nonempty (R ≃r ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop)) := by
  rintro ⟨R, hRdef, -, ⟨e⟩⟩
  obtain ⟨hso, hchain⟩ := isStrictOrder_and_chain_of_relIso e
  have hOmO : IsTypeOmO R := relIso_isTypeOmO e.symm isTypeOmO_natSumDual_lt
  have hlt_def := definableRel₂_self_strictOrderStructureOfRel ((· < ·) : ℕ → ℕ → Prop) Set.univ
  let _ : Language.strictOrder.Structure ℕ := strictOrderStructure ℕ
  rcases @type_fixed_of_isTypeOm Language.strictOrder ℕ (strictOrderStructure ℕ)
      ((· < ·) : ℕ → ℕ → Prop) R _ hso isMinimal_natStrictOrder hlt_def hRdef hchain
      isTypeOm_nat_lt with hOm | hmO
  · exact not_isTypeOm_and_isTypeOmO isMinimal_natStrictOrder ⟨hOm, hOmO⟩
  · exact not_isTypemO_and_isTypeOmO isMinimal_natStrictOrder ⟨hmO, hOmO⟩

/-- `(ℕ ⊕ₗ ℕᵒᵈ, <)` and `(ℕ, <)` are not interdefinable on `ℕ ⊕ₗ ℕᵒᵈ`. -/
theorem not_interdefinable_natSumDual_nat :
    ¬ ∃ R : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop,
      @DefinableRel₂ (ℕ ⊕ₗ ℕᵒᵈ) (Set.univ : Set (ℕ ⊕ₗ ℕᵒᵈ)) Language.strictOrder
        (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) R ∧
      @DefinableRel₂ (ℕ ⊕ₗ ℕᵒᵈ) (Set.univ : Set (ℕ ⊕ₗ ℕᵒᵈ)) Language.strictOrder
        (strictOrderStructureOfRel R) ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) ∧
      Nonempty (R ≃r ((· < ·) : ℕ → ℕ → Prop)) := by
  rintro ⟨R, hRdef, -, ⟨e⟩⟩
  let _ : Infinite (ℕ ⊕ₗ ℕᵒᵈ) := isMinimal_natSumDualStrictOrder.1
  obtain ⟨hso, hchain⟩ := isStrictOrder_and_chain_of_relIso e
  have hOm : IsTypeOm R := relIso_isTypeOm e.symm isTypeOm_nat_lt
  have hlt_def := definableRel₂_self_strictOrderStructureOfRel
    ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) Set.univ
  let _ : Language.strictOrder.Structure (ℕ ⊕ₗ ℕᵒᵈ) := strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)
  have hOmO : IsTypeOmO R := @type_fixed_of_isTypeOmO Language.strictOrder (ℕ ⊕ₗ ℕᵒᵈ)
    (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) R _ hso
    isMinimal_natSumDualStrictOrder hlt_def hRdef hchain isTypeOmO_natSumDual_lt
  exact not_isTypeOm_and_isTypeOmO isMinimal_natSumDualStrictOrder ⟨hOm, hOmO⟩

universe u

/-- Fact 2.8 (`minimal2.tex:235-237`): up to interdefinability, there are exactly two infinite
minimal linear orders, namely `(ℕ, <)` and `(ℕ ⊕ₗ ℕᵒᵈ, <)`. -/
theorem fact2_8_exact_two_minimal_linearOrders :
    @Language.IsMinimal Language.strictOrder ℕ (strictOrderStructure ℕ) ∧
    @Language.IsMinimal Language.strictOrder (ℕ ⊕ₗ ℕᵒᵈ) (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) ∧
    (¬ ∃ R : ℕ → ℕ → Prop,
      @DefinableRel₂ ℕ (Set.univ : Set ℕ) Language.strictOrder (strictOrderStructure ℕ) R ∧
      @DefinableRel₂ ℕ (Set.univ : Set ℕ) Language.strictOrder (strictOrderStructureOfRel R)
        ((· < ·) : ℕ → ℕ → Prop) ∧
      Nonempty (R ≃r ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop))) ∧
    (¬ ∃ R : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop,
      @DefinableRel₂ (ℕ ⊕ₗ ℕᵒᵈ) (Set.univ : Set (ℕ ⊕ₗ ℕᵒᵈ)) Language.strictOrder
        (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) R ∧
      @DefinableRel₂ (ℕ ⊕ₗ ℕᵒᵈ) (Set.univ : Set (ℕ ⊕ₗ ℕᵒᵈ)) Language.strictOrder
        (strictOrderStructureOfRel R) ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop) ∧
      Nonempty (R ≃r ((· < ·) : ℕ → ℕ → Prop))) ∧
    (∀ {A : Type u} [LinearOrder A] [Infinite A],
      @Language.IsMinimal Language.strictOrder A (strictOrderStructure A) →
        ∃ R' : A → A → Prop,
          @DefinableRel₂ A (Set.univ : Set A) Language.strictOrder (strictOrderStructure A) R' ∧
          @DefinableRel₂ A (Set.univ : Set A) Language.strictOrder (strictOrderStructureOfRel R')
            ((· < ·) : A → A → Prop) ∧
          (Nonempty (R' ≃r ((· < ·) : ℕ → ℕ → Prop)) ∨
            Nonempty (R' ≃r ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop)))) :=
  ⟨isMinimal_natStrictOrder, isMinimal_natSumDualStrictOrder,
    not_interdefinable_nat_natSumDual, not_interdefinable_natSumDual_nat,
    fun hmin ↦ infinite_minimal_linearOrder_interdefinable hmin⟩

end Fact28

end Papers.arxiv_2609_36313
