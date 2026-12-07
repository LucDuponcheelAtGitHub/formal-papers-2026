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

import Mathlib.Data.Set.Finite.Lattice

/-!
# Uniqueness and Characterization of `Type(ω)` Orders Interpreting `(ℕ, <)`

This module formalizes Section 3.1 (`minimal2.tex`, lines 248–316) of Grzegorz Jagiella,
*On canonicity of almost linear minimal orders* (`arXiv:2609.36313v2`), under standard Lean
axioms.

## Main declarations

- `OrderInterprets.isTypeOm`, `OrderInterprets.isTypeOmO`,
  `interpretsOmega_or_interpretsOmegaPlusDual_of_interpretsLinearOrder`,
  `interpretsOmega_iff_isTypeOm_or_isTypemO`, `interpretsOmegaPlusDual_iff_isTypeOmO`,
  `interpretsOmega_iff_isTypeOm_or_isTypemO_lt`, `interpretsOmegaPlusDual_iff_isTypeOmO_lt`:
  order-type restrictions on interpreted infinite linear orders.
- `finite_classes_and_eventually_isAntichain_of_infinite_quotient`,
  `eventually_quotient_classes_isAntichain`: finiteness and almost-everywhere antichain property
  of definable equivalence relations with infinitely many classes.
- `omega_extends_of_isNormalized`, `omega_extends_cofinite`: cofinite extension of `Type(ω)`
  definable strict orders by any strict order interpreting `(ℕ, <)`.
- `almostEqual_of_orderInterprets_nat`, `greatest_almostEqual_of_orderInterprets_nat`: uniqueness
  up to `AlmostEqual` and greatest-element property of orders interpreting `(ℕ, <)`.
- `strictPlus`, `strictPlus_def`, `strictPlus_iff`, `isStrictOrder_strictPlus`, `le_strictPlus`,
  `definableRel₂_upperCone_subset`, `definableRel₂_strictPlus`, `isTypeOm_strictPlus`:
  strict upper-cone extension `R⁺` and its order, definability, and `Type(ω)` properties.
- `orderInterprets_nat_of_isNormalized_eq_strictPlus`, `OrderInterprets.eq_strictPlus`,
  `orderInterprets_nat_iff_eq_strictPlus`, `exists_orderInterprets_nat_of_maximal_almostEqual`,
  `characterization_maximal_almostEqual_class`: characterizations of orders interpreting `(ℕ, <)`
  via fixed points `R = R⁺` and maximality of `AlmostEqual`-classes.

## Source correspondence

- Section 3.1 (Lemma 3.1, `minimal2.tex`, lines 252–262):
  `interpretsOmega_iff_isTypeOm_or_isTypemO`, `interpretsOmegaPlusDual_iff_isTypeOmO`.
- Section 3.1 (Lemma 3.2, `minimal2.tex`, lines 266–272, 287):
  `finite_classes_and_eventually_isAntichain_of_infinite_quotient`.
- Section 3.1 (Proposition 3.3, `minimal2.tex`, lines 274–287):
  `omega_extends_of_isNormalized`, `omega_extends_cofinite`.
- Section 3.1 (Proposition 3.4, `minimal2.tex`, lines 289–293):
  `almostEqual_of_orderInterprets_nat`, `greatest_almostEqual_of_orderInterprets_nat`.
- Section 3.1 (Proposition 3.5 and Theorem 3.6,
  `minimal2.tex`, lines 295–316): `strictPlus`,
  `orderInterprets_nat_of_isNormalized_eq_strictPlus`, `orderInterprets_nat_iff_eq_strictPlus`,
  `exists_orderInterprets_nat_of_maximal_almostEqual`,
  `characterization_maximal_almostEqual_class`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language

/-! ### 1. Internal Definability and Finite-Order Helpers -/

section Helpers

universe u v w

private lemma not_exists_nat_strictAnti (f : ℕ → ℕ) (hf : ∀ n : ℕ, f (n + 1) < f n) : False := by
  suffices ∀ m n : ℕ, f n ≠ m from this (f 0) 0 rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hfn
    exact ih (f (n + 1)) (hfn ▸ hf n) (n + 1) rfl

private lemma definable₁_forall {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {Q : M → M → Prop} (hQ : DefinableRel₂ A L Q) :
    A.Definable₁ L {x : M | ∀ y : M, Q x y} := by
  rw [Set.Definable₁]
  refine (congr_arg (Set.Definable A L) (Set.ext fun v ↦ ?_)).mpr
    ((hQ.preimage_comp ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)]).forall_of_finite)
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h u ↦ h (u 0), fun h y ↦ h (fun _ ↦ y)⟩

private lemma finite_exists_maximal_rel {M : Type w} {R : M → M → Prop} [IsStrictOrder M R]
    {S : Set M} (hS : S.Finite) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, ¬ R m y := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hne).elim
  | @insert a t _ _ ih =>
    rcases Set.eq_empty_or_nonempty t with rfl | htne
    · exact ⟨a, mem_insert a ∅, fun y hy hay ↦
        (mem_insert_iff.mp hy).elim (fun h ↦ irrefl a (h ▸ hay)) (notMem_empty y)⟩
    · obtain ⟨m, hm, hmmax⟩ := ih htne
      exact if hma : R m a then
        ⟨a, mem_insert a t, fun y hy hay ↦ (mem_insert_iff.mp hy).elim
          (fun h ↦ irrefl a (h ▸ hay)) fun hyt ↦ hmmax y hyt (_root_.trans hma hay)⟩
      else
        ⟨m, mem_insert_of_mem a hm, fun y hy hmy ↦ (mem_insert_iff.mp hy).elim
          (fun h ↦ hma (h ▸ hmy)) fun hyt ↦ hmmax y hyt hmy⟩

private lemma lowerPart_eq_univ_of_isNormalized_isTypeOm {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {R : M → M → Prop} [IsStrictOrder M R]
    (hmin : L.IsMinimal M) (hOm : IsTypeOm R) (hnorm : IsNormalized R) :
    lowerPart R = Set.univ :=
  hnorm.elim (·.2) fun h ↦ h.elim
    (fun h ↦ (not_isTypeOm_and_isTypemO hmin ⟨hOm, h.1⟩).elim) fun h ↦ h.elim
    (fun h ↦ (not_isTypeOm_and_isTypeOmO hmin ⟨hOm, h.1⟩).elim)
    (fun h ↦ (not_isTypeZero_and_isTypeOm hmin ⟨h.1, hOm⟩).elim)

private lemma exists_mem_and_upperCone_subset_of_compl_finite {M : Type w} [Infinite M]
    {R : M → M → Prop} [IsStrictOrder M R] (hL : lowerPart R = Set.univ)
    {K : Set M} (hKc : Kᶜ.Finite) :
    ∃ a ∈ K, upperCone R a ⊆ K := by
  have hGc : (K ∩ ⋂ x ∈ Kᶜ, upperCone R x)ᶜ.Finite := by
    rw [compl_inter, compl_iInter₂]
    exact hKc.union (hKc.biUnion fun x _ ↦ mem_lowerPart_iff.mp (hL.symm ▸ mem_univ x))
  obtain ⟨a, haK, haInter⟩ := (Set.infinite_of_finite_compl hGc).nonempty
  refine ⟨a, haK, fun y hay ↦ Classical.byContradiction fun hyK ↦ ?_⟩
  have hya : R y a := mem_iInter₂.mp haInter y hyK
  exact irrefl a (_root_.trans hay hya)

private lemma isStrictOrder_prepend_set {M : Type w} (R : M → M → Prop) [IsStrictOrder M R]
    (U : Set M) :
    IsStrictOrder M (fun x y ↦ (x ∉ U ∧ y ∈ U) ∨ (x ∈ U ∧ y ∈ U ∧ R x y)) where
  irrefl x h := h.elim (fun h₁ ↦ h₁.1 h₁.2) (fun h₂ ↦ irrefl x h₂.2.2)
  trans _ _ _ hxy hyz := by
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, h₁⟩ <;> rcases hyz with ⟨hy', _⟩ | ⟨_, hz, h₂⟩
    exacts [(hy' hy).elim, Or.inl ⟨hx, hz⟩, (hy' hy).elim, Or.inr ⟨hx, hz, _root_.trans h₁ h₂⟩]

private lemma definableRel₂_prepend_set {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} (hR : DefinableRel₂ (Set.univ : Set M) L R)
    {U : Set M} (hU : (Set.univ : Set M).Definable₁ L U) :
    DefinableRel₂ (Set.univ : Set M) L
      (fun x y ↦ (x ∉ U ∧ y ∈ U) ∨ (x ∈ U ∧ y ∈ U ∧ R x y)) := by
  have hL : DefinableRel₂ (Set.univ : Set M) L (fun x _ ↦ x ∈ U) := by
    simpa [definableRel₂_iff_definable, Set.Definable₁] using
      hU.preimage_comp fun _ : Fin 1 ↦ (0 : Fin 2)
  have hR' : DefinableRel₂ (Set.univ : Set M) L (fun _ y ↦ y ∈ U) := by
    simpa [definableRel₂_iff_definable, Set.Definable₁] using
      hU.preimage_comp fun _ : Fin 1 ↦ (1 : Fin 2)
  exact (hL.not.and hR').or (hL.and (hR'.and hR))

end Helpers

/-! ### 2. Type Restrictions on Interpreted Linear Orders -/

section TypeLimits

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Any definable strict order on a minimal structure that interprets `(ℕ, <)` has `Type(ω)`. -/
theorem OrderInterprets.isTypeOm {R : M → M → Prop} (hmin : L.IsMinimal M)
    (hR : OrderInterprets L M R ℕ) : IsTypeOm R := by
  let _ : IsStrictOrder M R := hR.isStrictOrder
  have hdef : DefinableRel₂ (Set.univ : Set M) L R := hR.definableRel₂
  choose s hs using hR.surjective_levelMap
  have hasc : ∃ f : ℕ → M, ∀ i j : ℕ, i < j → R (f i) (f j) :=
    ⟨s, fun i j hij ↦ hR.levelMap_lt_iff.mp (by simpa [hs] using hij)⟩
  have hndesc : ¬ ∃ g : ℕ → M, ∀ i j : ℕ, i < j → R (g j) (g i) := fun ⟨g, hg⟩ ↦
    not_exists_nat_strictAnti (fun n ↦ hR.levelMap (g n)) fun n ↦
      hR.levelMap_lt_iff.mpr (hg n (n + 1) (Nat.lt_succ_self n))
  have hor := (exists_ascending_chain_iff hmin hdef).mp hasc
  have hnot := mt (exists_descending_chain_iff hmin hdef).mpr hndesc
  exact hor.resolve_right fun hOmO ↦ hnot (Or.inr hOmO)

/-- Any definable strict order on a minimal structure that interprets `(ℕ ⊕ₗ ℕᵒᵈ, <)` has
`Type(ω + ω*)`. -/
theorem OrderInterprets.isTypeOmO {R : M → M → Prop} (hmin : L.IsMinimal M)
    (hR : OrderInterprets L M R (ℕ ⊕ₗ ℕᵒᵈ)) : IsTypeOmO R := by
  let _ : IsStrictOrder M R := hR.isStrictOrder
  obtain ⟨hdef, _, π, hsurj, hπ⟩ := orderInterprets_iff_exists_surjective.mp hR
  choose s hs using hsurj
  have hasc : ∃ f : ℕ → M, ∀ i j : ℕ, i < j → R (f i) (f j) :=
    ⟨fun n ↦ s (Sum.inlₗ n), fun i j hij ↦ (hπ _ _).mpr (by
      simpa [hs, Sum.Lex.inl_lt_inl_iff] using hij)⟩
  have hdesc : ∃ g : ℕ → M, ∀ i j : ℕ, i < j → R (g j) (g i) :=
    ⟨fun n ↦ s (Sum.inrₗ (OrderDual.toDual n)), fun i j hij ↦ (hπ _ _).mpr (by
      simpa [hs, Sum.Lex.inr_lt_inr_iff] using hij)⟩
  rcases (exists_ascending_chain_iff hmin hdef).mp hasc with hOm | hOmO
  · rcases (exists_descending_chain_iff hmin hdef).mp hdesc with hmO | hOmO
    · exact (not_isTypeOm_and_isTypemO hmin ⟨hOm, hmO⟩).elim
    · exact hOmO
  · exact hOmO

private lemma pullback_orderInterprets_of_relIso {A B : Type*} [LinearOrder A] [LinearOrder B]
    {π : M → A} (hsurj : Function.Surjective π)
    (hker : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y))
    (hfun : ∀ {m : ℕ} (f : Language.strictOrder.Functions m),
      (Set.univ : Set M).Definable L
        {x : Fin (m + 1) → M |
          @Structure.funMap Language.strictOrder A (strictOrderStructure A) m f
            (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))})
    (hrel : ∀ {m : ℕ} (R : Language.strictOrder.Relations m),
      (Set.univ : Set M).Definable L
        {x : Fin m → M |
          @Structure.RelMap Language.strictOrder A (strictOrderStructure A) m R (π ∘ x)})
    {R' : A → A → Prop}
    (hR' : @DefinableRel₂ A (Set.univ : Set A) Language.strictOrder (strictOrderStructure A) R')
    (e : R' ≃r ((· < ·) : B → B → Prop)) :
    ∃ S : M → M → Prop, OrderInterprets L M S B := by
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  let S : M → M → Prop := fun x y ↦ R' (π x) (π y)
  have hS_def : DefinableRel₂ (Set.univ : Set M) L S :=
    DimOneInterprets.definable_preimage hsurj hker hfun hrel hR'
  have hiff : ∀ x y : M, S x y ↔ e (π x) < e (π y) := fun x y ↦ e.map_rel_iff.symm
  have hS_so : IsStrictOrder M S :=
    { irrefl := fun x hx ↦ lt_irrefl (e (π x)) ((hiff x x).mp hx)
      trans := fun x y z hxy hyz ↦
        (hiff x z).mpr (lt_trans ((hiff x y).mp hxy) ((hiff y z).mp hyz)) }
  exact ⟨S, orderInterprets_iff_exists_surjective.mpr
    ⟨hS_def, hS_so, e ∘ π, e.surjective.comp hsurj, hiff⟩⟩

/-- Every minimal structure that interprets an infinite linear order in dimension `1` interprets
either `(ℕ, <)` or `(ℕ ⊕ₗ ℕᵒᵈ, <)`. -/
theorem interpretsOmega_or_interpretsOmegaPlusDual_of_interpretsLinearOrder
    (hmin : L.IsMinimal M) (hint : InterpretsLinearOrder L M) :
    InterpretsOmega L M ∨ ∃ R : M → M → Prop, OrderInterprets L M R (ℕ ⊕ₗ ℕᵒᵈ) := by
  obtain ⟨A, instLinA, R₀, hinfA, hR₀⟩ := hint
  let instStrA : Language.strictOrder.Structure A := strictOrderStructure A
  have hdim : @DimOneInterprets L M _ Language.strictOrder A instStrA :=
    (dimOneInterprets_strictOrder_iff A).mpr ⟨R₀, hR₀⟩
  have hminA : @Language.IsMinimal Language.strictOrder A instStrA :=
    @isMinimal_of_dimOneInterprets L M _ Language.strictOrder A instStrA hmin hinfA hdim
  obtain ⟨π, hsurj, hker, hfun, hrel⟩ := hdim
  obtain ⟨R', hR'def, -, hcases⟩ := infinite_minimal_linearOrder_interdefinable hminA
  rcases hcases with h | h
  · obtain ⟨e⟩ := h
    exact Or.inl (pullback_orderInterprets_of_relIso hsurj hker hfun hrel hR'def e)
  · obtain ⟨e⟩ := h
    exact Or.inr (pullback_orderInterprets_of_relIso hsurj hker hfun hrel hR'def e)

/-- Suppose `(M, L)` is a minimal structure with an `M`-definable strict partial order `lt₀`
admitting an infinite chain, and suppose `M` interprets an infinite linear order. Then `M`
interprets `(ℕ, <)` if and only if `lt₀` is either `Type(ω)` or `Type(ω*)`. -/
theorem interpretsOmega_iff_isTypeOm_or_isTypemO {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hmin : L.IsMinimal M) (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain lt₀ C) (hint : InterpretsLinearOrder L M) :
    InterpretsOmega L M ↔ IsTypeOm lt₀ ∨ IsTypemO lt₀ := by
  constructor
  · rintro ⟨R, hR⟩
    let _ : IsStrictOrder M R := hR.isStrictOrder
    exact type_fixed_of_isTypeOm hmin hR.definableRel₂ hlt₀ hchain (hR.isTypeOm hmin)
  · intro htype
    rcases interpretsOmega_or_interpretsOmegaPlusDual_of_interpretsLinearOrder hmin hint with
      hOm | ⟨R, hR⟩
    · exact hOm
    · let _ : IsStrictOrder M R := hR.isStrictOrder
      have hOmO : IsTypeOmO lt₀ :=
        type_fixed_of_isTypeOmO hmin hR.definableRel₂ hlt₀ hchain (hR.isTypeOmO hmin)
      exact htype.elim (fun h ↦ (not_isTypeOm_and_isTypeOmO hmin ⟨h, hOmO⟩).elim)
        (fun h ↦ (not_isTypemO_and_isTypeOmO hmin ⟨h, hOmO⟩).elim)

/-- Suppose `(M, L)` is a minimal structure with an `M`-definable strict partial order `lt₀`
admitting an infinite chain, and suppose `M` interprets an infinite linear order. Then `M`
interprets `(ℕ ⊕ₗ ℕᵒᵈ, <)` if and only if `lt₀` is `Type(ω + ω*)`. -/
theorem interpretsOmegaPlusDual_iff_isTypeOmO {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hmin : L.IsMinimal M) (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain lt₀ C) (hint : InterpretsLinearOrder L M) :
    (∃ R : M → M → Prop, OrderInterprets L M R (ℕ ⊕ₗ ℕᵒᵈ)) ↔ IsTypeOmO lt₀ := by
  constructor
  · rintro ⟨R, hR⟩
    let _ : IsStrictOrder M R := hR.isStrictOrder
    exact type_fixed_of_isTypeOmO hmin hR.definableRel₂ hlt₀ hchain (hR.isTypeOmO hmin)
  · intro hOmO
    rcases interpretsOmega_or_interpretsOmegaPlusDual_of_interpretsLinearOrder hmin hint with
      ⟨R, hR⟩ | hOmO_int
    · let _ : IsStrictOrder M R := hR.isStrictOrder
      rcases type_fixed_of_isTypeOm hmin hR.definableRel₂ hlt₀ hchain (hR.isTypeOm hmin) with
        h | h
      · exact (not_isTypeOm_and_isTypeOmO hmin ⟨h, hOmO⟩).elim
      · exact (not_isTypemO_and_isTypeOmO hmin ⟨h, hOmO⟩).elim
    · exact hOmO_int

/-- Specialization of `interpretsOmega_iff_isTypeOm_or_isTypemO` to the ambient `<` of a
`StrictOrderedStructure`. -/
theorem interpretsOmega_iff_isTypeOm_or_isTypemO_lt [Language.IsStrictOrdered L] [LT M]
    [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)] (hmin : L.IsMinimal M)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C)
    (hint : InterpretsLinearOrder L M) :
    InterpretsOmega L M ↔
      IsTypeOm ((· < ·) : M → M → Prop) ∨ IsTypemO ((· < ·) : M → M → Prop) :=
  interpretsOmega_iff_isTypeOm_or_isTypemO hmin (definableRel₂_lt Set.univ) hchain hint

/-- Specialization of `interpretsOmegaPlusDual_iff_isTypeOmO` to the ambient `<` of a
`StrictOrderedStructure`. -/
theorem interpretsOmegaPlusDual_iff_isTypeOmO_lt [Language.IsStrictOrdered L] [LT M]
    [L.StrictOrderedStructure M] [IsStrictOrder M (· < ·)] (hmin : L.IsMinimal M)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain (· < ·) C)
    (hint : InterpretsLinearOrder L M) :
    (∃ R : M → M → Prop, OrderInterprets L M R (ℕ ⊕ₗ ℕᵒᵈ)) ↔
      IsTypeOmO ((· < ·) : M → M → Prop) :=
  interpretsOmegaPlusDual_iff_isTypeOmO hmin (definableRel₂_lt Set.univ) hchain hint

end TypeLimits

/-! ### 3. Definable Equivalence Relations with Infinitely Many Classes -/

section EquivAntichain

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- If `E` is an `M`-definable equivalence relation on a minimal structure `(M, L)` with
infinitely many classes and `lt₀` is any `M`-definable strict partial order on `M`, then every
`E`-class is finite and almost all elements have `lt₀`-antichain `E`-classes. -/
theorem finite_classes_and_eventually_isAntichain_of_infinite_quotient
    {E : Setoid M} (hmin : L.IsMinimal M) (hE : DefinableRel₂ (Set.univ : Set M) L E.r)
    [Infinite (Quotient E)] {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀) :
    (∀ a : M, {x : M | E.r x a}.Finite) ∧
      {a : M | IsAntichain lt₀ {x : M | E.r x a}}ᶜ.Finite := by
  classical
  have hfin : ∀ a : M, {x : M | E.r x a}.Finite := fun a ↦ by
    rcases hmin.2 {x : M | E.r x a} (hE.definable₁_left (mem_univ a)) with h | hc
    · exact h
    · exfalso
      refine Set.infinite_univ ((hc.image (Quotient.mk E)).insert (Quotient.mk E a) |>.subset ?_)
      intro q _
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact if hxa : E.r x a then
          (mem_insert_iff.mpr (Or.inl (Quotient.sound hxa)))
        else mem_insert_of_mem _ ⟨x, hxa, rfl⟩
  let maxSet : Set M := {a : M | ∀ b : M, ¬ (E.r a b ∧ lt₀ a b)}
  have hmax_def : (Set.univ : Set M).Definable₁ L maxSet :=
    definable₁_forall (hE.and hlt₀).not
  have hsurj_max : Quotient.mk E '' maxSet = Set.univ := by
    ext q
    simp only [mem_image, mem_univ, iff_true]
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨m, hm_mem, hm_max⟩ :=
      finite_exists_maximal_rel (R := lt₀) (hfin a) ⟨a, E.refl a⟩
    refine ⟨m, fun b ⟨hmb, hlt⟩ ↦ hm_max b (E.trans (E.symm hmb) hm_mem) hlt, ?_⟩
    exact Quotient.sound hm_mem
  have hmax_inf : maxSet.Infinite := fun hfin_max ↦
    Set.infinite_univ (hsurj_max ▸ hfin_max.image (Quotient.mk E))
  have hmax_cfin : maxSetᶜ.Finite := (hmin.2 maxSet hmax_def).resolve_left hmax_inf
  refine ⟨hfin, (hmax_cfin.biUnion fun x _ ↦ hfin x).subset fun a ha ↦ ?_⟩
  by_contra hnot_mem
  refine ha fun x hxa y hya _ hxy ↦ ?_
  have hx_not_max : x ∈ maxSetᶜ := fun hx_max ↦ hx_max y ⟨E.trans hxa (E.symm hya), hxy⟩
  exact hnot_mem (mem_biUnion hx_not_max (E.symm hxa))

/-- Quotient-level formulation of
`finite_classes_and_eventually_isAntichain_of_infinite_quotient`: all but finitely many classes
in `Quotient E` are `lt₀`-antichains. -/
theorem eventually_quotient_classes_isAntichain
    {E : Setoid M} (hmin : L.IsMinimal M) (hE : DefinableRel₂ (Set.univ : Set M) L E.r)
    [Infinite (Quotient E)] {lt₀ : M → M → Prop} [IsStrictOrder M lt₀]
    (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀) :
    {q : Quotient E |
      ∃ a : M, Quotient.mk E a = q ∧ ¬ IsAntichain lt₀ {x : M | E.r x a}}.Finite := by
  have hcfin :=
    (finite_classes_and_eventually_isAntichain_of_infinite_quotient hmin hE hlt₀).2
  refine (hcfin.image (Quotient.mk E)).subset ?_
  rintro _ ⟨a, rfl, hna⟩
  exact ⟨a, hna, rfl⟩

end EquivAntichain

/-! ### 4. Cofinite Extension and Uniqueness Up to Almost Equality -/

section OmegaExtendsAndUniqueness

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- If `lt₀` is a normalized `M`-definable strict partial order of `Type(ω)` on a minimal
structure `(M, L)` and `R` interprets `(ℕ, <)`, then `upperCone lt₀ a ⊆ upperCone R a` for
cofinitely many `a : M`. -/
theorem omega_extends_of_isNormalized {lt₀ R : M → M → Prop} [IsStrictOrder M lt₀]
    (hmin : L.IsMinimal M) (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀)
    (hOm : IsTypeOm lt₀) (hnorm : IsNormalized lt₀) (hR : OrderInterprets L M R ℕ) :
    {a : M | upperCone lt₀ a ⊆ upperCone R a}ᶜ.Finite := by
  classical
  have : Infinite M := hmin.1
  let _ : IsStrictOrder M R := hR.isStrictOrder
  have hL : lowerPart lt₀ = Set.univ :=
    lowerPart_eq_univ_of_isNormalized_isTypeOm hmin hOm hnorm
  let E : Setoid M := relIncompSetoid R hR.equivalence_relIncomp
  obtain ⟨iso⟩ := hR.2.choose_spec.choose_spec
  have : Infinite (Quotient E) := Infinite.of_injective iso.symm iso.symm.injective
  have hDc : {a : M | IsAntichain lt₀ (incompSet R a)}ᶜ.Finite :=
    (finite_classes_and_eventually_isAntichain_of_infinite_quotient (E := E) hmin
      hR.definableRel₂.relIncomp hlt₀).2
  let C : Set M := {a : M | ∃ b : M, lt₀ a b ∧ ¬ R a b}
  have hC_eq : {a : M | upperCone lt₀ a ⊆ upperCone R a}ᶜ = C := by
    ext a
    simp [C, upperCone_def, Set.subset_def]
  rw [hC_eq]
  have hCc_def : (Set.univ : Set M).Definable₁ L {a : M | ∀ b : M, ¬ (lt₀ a b ∧ ¬ R a b)} :=
    definable₁_forall (hlt₀.and hR.definableRel₂.not).not
  have hC_def : (Set.univ : Set M).Definable₁ L C := by
    have hC_compl : C = {a : M | ∀ b : M, ¬ (lt₀ a b ∧ ¬ R a b)}ᶜ := by
      ext a
      simp [C]
    rw [hC_compl]
    exact hCc_def.compl
  rcases hmin.2 C hC_def with hC_fin | hC_cfin
  · exact hC_fin
  · exfalso
    let K : Set M := C ∩ {a : M | IsAntichain lt₀ (incompSet R a)}
    have hKc : Kᶜ.Finite := by
      rw [compl_inter]
      exact hC_cfin.union hDc
    obtain ⟨a₀, ha₀K, ha₀_sub⟩ :=
      exists_mem_and_upperCone_subset_of_compl_finite (R := lt₀) hL hKc
    have hstep : ∀ x : M, x ∈ K → ∃ y : M, lt₀ x y ∧ R y x := fun x ⟨⟨y, hxy, hnRxy⟩, hxD⟩ ↦ by
      refine ⟨y, hxy, Classical.byContradiction fun hnRyx ↦ ?_⟩
      have hy_inc : y ∈ incompSet R x := relIncomp_iff.mpr ⟨hnRyx, hnRxy⟩
      have hx_inc : x ∈ incompSet R x := self_mem_incompSet R x
      have hne : x ≠ y := fun h ↦ by subst h; exact irrefl x hxy
      exact hxD hx_inc hy_inc hne hxy
    let Sub := {x : M // x ∈ K ∧ (x = a₀ ∨ lt₀ a₀ x)}
    let next : Sub → Sub := fun s ↦
      let h := hstep s.1 s.2.1
      have ha₀_lt : lt₀ a₀ h.choose :=
        s.2.2.elim (fun heq ↦ (congr_arg (lt₀ · h.choose) heq).mp h.choose_spec.1)
          (fun hlt ↦ _root_.trans hlt h.choose_spec.1)
      ⟨h.choose, ha₀_sub ha₀_lt, Or.inr ha₀_lt⟩
    let seq : ℕ → Sub := Nat.rec ⟨a₀, ha₀K, Or.inl rfl⟩ (fun _ s ↦ next s)
    have hdesc : ∀ n : ℕ, R (seq (n + 1)).1 (seq n).1 := fun n ↦
      (hstep (seq n).1 (seq n).2.1).choose_spec.2
    exact not_exists_nat_strictAnti (fun n ↦ hR.levelMap (seq n).1) fun n ↦
      hR.levelMap_lt_iff.mpr (hdesc n)

/-- Every strict order `R` interpreting `(ℕ, <)` on a minimal structure `(M, L)` extends any
`M`-definable strict partial order `lt₀` of `Type(ω)` on a cofinite subset of `M`. -/
theorem omega_extends_cofinite {lt₀ R : M → M → Prop} [IsStrictOrder M lt₀]
    (hmin : L.IsMinimal M) (hlt₀ : DefinableRel₂ (Set.univ : Set M) L lt₀)
    (hOm : IsTypeOm lt₀) (hR : OrderInterprets L M R ℕ) :
    ∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, lt₀ a b → R a b := by
  have hae : AlmostEqual lt₀ (normalization lt₀) := almostEqual_normalization hmin hlt₀
  have hOm' : IsTypeOm (normalization lt₀) := hae.isTypeOm_iff.mp hOm
  have hnorm' : IsNormalized (normalization lt₀) := isNormalized_normalization hmin hlt₀
  have hc₂ := omega_extends_of_isNormalized hmin (definableRel₂_normalization hlt₀) hOm' hnorm' hR
  obtain ⟨C₁, hC₁, hagree⟩ := hae
  refine ⟨C₁ ∩ {a : M | upperCone (normalization lt₀) a ⊆ upperCone R a}, ?_,
    fun a ⟨ha₁, ha₂⟩ b ⟨hb₁, _⟩ hab ↦ ha₂ ((hagree a ha₁ b hb₁).mp hab)⟩
  rw [compl_inter]
  exact hC₁.union hc₂

/-- Any two definable strict partial orders on a minimal structure that both interpret `(ℕ, <)`
are almost equal. -/
theorem almostEqual_of_orderInterprets_nat {R S : M → M → Prop} (hmin : L.IsMinimal M)
    (hR : OrderInterprets L M R ℕ) (hS : OrderInterprets L M S ℕ) :
    AlmostEqual R S := by
  let _ : IsStrictOrder M R := hR.isStrictOrder
  let _ : IsStrictOrder M S := hS.isStrictOrder
  obtain ⟨C₁, hC₁, hRS⟩ :=
    omega_extends_cofinite hmin hR.definableRel₂ (hR.isTypeOm hmin) hS
  obtain ⟨C₂, hC₂, hSR⟩ :=
    omega_extends_cofinite hmin hS.definableRel₂ (hS.isTypeOm hmin) hR
  refine ⟨C₁ ∩ C₂, ?_, fun a ha b hb ↦ ⟨hRS a ha.1 b hb.1, hSR a ha.2 b hb.2⟩⟩
  rw [compl_inter]
  exact hC₁.union hC₂

/-- Up to almost equality, any strict order `R` interpreting `(ℕ, <)` on a minimal structure is
the largest `M`-definable strict order of `Type(ω)`: every representative `R'` almost equal to `R`
extends every `M`-definable `Type(ω)` strict order `S` on a cofinite subset. -/
theorem greatest_almostEqual_of_orderInterprets_nat {R R' S : M → M → Prop}
    [IsStrictOrder M S] (hmin : L.IsMinimal M) (hR : OrderInterprets L M R ℕ)
    (hae : AlmostEqual R R') (hS : DefinableRel₂ (Set.univ : Set M) L S) (hOm : IsTypeOm S) :
    ∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, S a b → R' a b := by
  obtain ⟨C₁, hC₁, hSR⟩ := omega_extends_cofinite hmin hS hOm hR
  obtain ⟨C₂, hC₂, hRR'⟩ := hae
  refine ⟨C₁ ∩ C₂, ?_, fun a ha b hb hSab ↦ (hRR' a ha.2 b hb.2).mp (hSR a ha.1 b hb.1 hSab)⟩
  rw [compl_inter]
  exact hC₁.union hC₂

end OmegaExtendsAndUniqueness

/-! ### 5. Upper-Cone Strict Extension `R⁺` and Characterizations -/

section StrictPlusDefs

variable {M : Type*}

/-- The upper-cone strict extension `R⁺` of a binary relation `R`, defined by
`strictPlus R x y ↔ upperCone R y ⊂ upperCone R x`. -/
@[expose]
def strictPlus (R : M → M → Prop) (x y : M) : Prop :=
  upperCone R y ⊂ upperCone R x

/-- Definitional unfolding of `strictPlus`. -/
theorem strictPlus_def (R : M → M → Prop) :
    strictPlus R = fun x y ↦ upperCone R y ⊂ upperCone R x := rfl

/-- Propositional unfolding of `strictPlus`. -/
@[simp, grind =]
theorem strictPlus_iff {R : M → M → Prop} {x y : M} :
    strictPlus R x y ↔ upperCone R y ⊂ upperCone R x := Iff.rfl

/-- For any binary relation `R`, `strictPlus R` is a strict partial order. -/
instance isStrictOrder_strictPlus (R : M → M → Prop) : IsStrictOrder M (strictPlus R) where
  irrefl x h := ssubset_irrefl (upperCone R x) h
  trans _ _ _ hxy hyz := hyz.trans hxy

/-- When `R` is a strict partial order, `strictPlus R` extends `R`. -/
theorem le_strictPlus {R : M → M → Prop} [IsStrictOrder M R] {x y : M} (h : R x y) :
    strictPlus R x y := by
  rw [strictPlus_iff, ssubset_iff_subset_ne]
  refine ⟨fun z hyz ↦ _root_.trans h hyz, fun heq ↦ ?_⟩
  have hyy : y ∈ upperCone R y := heq ▸ h
  exact irrefl y hyy

/-- When `R` is a strict partial order of `Type(ω)`, `strictPlus R` also has `Type(ω)`. -/
theorem isTypeOm_strictPlus {R : M → M → Prop} [IsStrictOrder M R] (h : IsTypeOm R) :
    IsTypeOm (strictPlus R) :=
  h.subset fun _ ha_not_plus ha_low ↦
    ha_not_plus (ha_low.subset fun _ hnot_plus hRz ↦ hnot_plus (le_strictPlus hRz))

end StrictPlusDefs

section StrictPlusCharacterization

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- If `R` is `A`-definable in `L`, then `fun x y ↦ upperCone R y ⊆ upperCone R x` is
`A`-definable in `L`. -/
theorem definableRel₂_upperCone_subset {A : Set M} {R : M → M → Prop}
    (hR : DefinableRel₂ A L R) :
    DefinableRel₂ A L (fun x y ↦ upperCone R y ⊆ upperCone R x) := by
  rw [definableRel₂_iff_definable]
  have h₁ : A.Definable L {w : (Fin 2 ⊕ Fin 1) → M | R (w (Sum.inl 1)) (w (Sum.inr 0))} :=
    hR.preimage_comp ![Sum.inl (1 : Fin 2), Sum.inr (0 : Fin 1)]
  have h₂ : A.Definable L {w : (Fin 2 ⊕ Fin 1) → M | R (w (Sum.inl 0)) (w (Sum.inr 0))} :=
    hR.preimage_comp ![Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 1)]
  refine (congr_arg (Set.Definable A L) (Set.ext fun v ↦ ?_)).mpr
    ((h₁.compl.union h₂).forall_of_finite)
  simp only [mem_ofPred_eq, upperCone_def, Set.subset_def, mem_union, mem_compl_iff,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h u ↦ imp_iff_not_or.mp (h (u 0)),
    fun h z hz ↦ (h (fun _ ↦ z)).resolve_left (not_not.mpr hz)⟩

/-- If `R` is `A`-definable in `L`, then `strictPlus R` is `A`-definable in `L`. -/
theorem definableRel₂_strictPlus {A : Set M} {R : M → M → Prop}
    (hR : DefinableRel₂ A L R) : DefinableRel₂ A L (strictPlus R) := by
  have hsub := definableRel₂_upperCone_subset hR
  have heq : strictPlus R =
      fun x y ↦ upperCone R y ⊆ upperCone R x ∧ ¬ upperCone R x ⊆ upperCone R y := by
    ext x y
    exact ssubset_iff_subset_not_subset
  rw [heq]
  exact hsub.and hsub.swap.not

/-- Suppose `R` is a normalized `M`-definable strict partial order on a minimal structure `(M, L)`
of `Type(ω)` satisfying `R = strictPlus R`. Then `R` interprets `(ℕ, <)`. -/
theorem orderInterprets_nat_of_isNormalized_eq_strictPlus {R : M → M → Prop}
    [IsStrictOrder M R] (hmin : L.IsMinimal M) (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hOm : IsTypeOm R) (hnorm : IsNormalized R) (heq_plus : R = strictPlus R) :
    OrderInterprets L M R ℕ := by
  have : Infinite M := hmin.1
  have hL : lowerPart R = Set.univ :=
    lowerPart_eq_univ_of_isNormalized_isTypeOm hmin hOm hnorm
  have hant : ∀ x : M, IsAntichain R (incompSet R x) := fun x a ha b hb _ hab ↦ by
    have hFfin : (incompSet R x).Finite :=
      finite_incomp_of_mem_lowerPart (R := R) (hL.symm ▸ mem_univ x)
    let S₀ : Set M := {w : M | w ∈ incompSet R x ∧ R a w}
    obtain ⟨y, ⟨hy_inc, hay⟩, hymax₀⟩ :=
      finite_exists_maximal_rel (R := R) (S := S₀) (hFfin.subset fun _ hw ↦ hw.1) ⟨b, hb, hab⟩
    have hymax : ∀ w ∈ incompSet R x, ¬ R y w := fun w hw hyw ↦
      hymax₀ w ⟨hw, _root_.trans hay hyw⟩ hyw
    have hsub_yx : upperCone R y ⊆ upperCone R x := fun z hyz ↦ by
      by_contra hnxz
      have hnot_inc : ¬ RelIncomp R z x := fun hz_inc ↦ hymax z hz_inc hyz
      have hzx : R z x := (not_and_or.mp (mt relIncomp_iff.mpr hnot_inc)).elim not_not.mp
        fun h ↦ (hnxz (not_not.mp h)).elim
      exact (relIncomp_iff.mp hy_inc).1 (_root_.trans hyz hzx)
    have heq_yx : upperCone R y = upperCone R x := by
      by_contra hne
      have hplus : strictPlus R x y := ssubset_iff_subset_ne.mpr ⟨hsub_yx, hne⟩
      have hxy : R x y := heq_plus.symm ▸ hplus
      exact (relIncomp_iff.mp hy_inc).2 hxy
    have hplus_ax : strictPlus R a x := by
      have hplus_ay : strictPlus R a y := le_strictPlus hay
      simpa only [strictPlus_iff, heq_yx] using hplus_ay
    have hax : R a x := heq_plus.symm ▸ hplus_ax
    exact (relIncomp_iff.mp ha).1 hax
  have heq : Equivalence (RelIncomp R) :=
    equivalence_relIncomp_iff_forall_isAntichain_incompSet.mpr hant
  let Q := Quotient (relIncompSetoid R heq)
  let _ : LinearOrder Q := quotientLinearOrder R heq
  have hRQ : OrderInterprets L M R Q := ⟨hR, inferInstance, heq, ⟨RelIso.refl _⟩⟩
  obtain ⟨f, -, -, hflt⟩ :=
    exists_strict_ascending_chain_in_lowerPart (R := R) (hL.symm ▸ Set.infinite_univ)
  have hfinj : Function.Injective f := fun i j hij ↦
    (lt_trichotomy i j).elim (fun h ↦ (irrefl (f j) (hij ▸ hflt i j h)).elim)
      fun h ↦ h.elim id fun hgt ↦ (irrefl (f j) (hij ▸ hflt j i hgt)).elim
  have hchainR : ∃ C : Set M, C.Infinite ∧ IsChain R C := by
    refine ⟨Set.range f, Set.infinite_range_of_injective hfinj, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact (lt_trichotomy i j).elim (fun h ↦ Or.inl (hflt i j h)) fun h ↦
      h.elim (fun hij ↦ (hne (congr_arg f hij)).elim) (fun h ↦ Or.inr (hflt j i h))
  have : Infinite Q := (hRQ.infinite_iff_exists_infinite_chain).mpr hchainR
  have hminQ : @Language.IsMinimal Language.strictOrder Q (strictOrderStructure Q) :=
    @isMinimal_of_dimOneInterprets L M _ Language.strictOrder Q (strictOrderStructure Q) hmin
      ‹Infinite Q› ((dimOneInterprets_strictOrder_iff Q).mpr ⟨R, hRQ⟩)
  have hfin_iio : ∀ q : Q, {p : Q | p < q}.Finite := fun q ↦ by
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    refine ((finite_lowerCone_of_mem_lowerPart (R := R) (hL.symm ▸ mem_univ b)).image
      (Quotient.mk (relIncompSetoid R heq))).subset fun p hp ↦ ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    exact ⟨x, hp, rfl⟩
  have hLQ : lowerPart ((· < ·) : Q → Q → Prop) = Set.univ := by
    ext q
    simp only [mem_lowerPart_iff, mem_univ, iff_true]
    refine ((hfin_iio q).insert q).subset fun p hp ↦ ?_
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact mem_insert_of_mem _ hlt
    · exact mem_insert p _
    · exact (hp hgt).elim
  have hnormQ : IsNormalized ((· < ·) : Q → Q → Prop) :=
    Or.inl ⟨isTypeOm_iff.mpr (by simp [hLQ]), hLQ⟩
  rcases infinite_minimal_linearOrder_orderIso hminQ hnormQ with h | h | h
  · obtain ⟨e⟩ := h
    exact ⟨hR, inferInstance, heq, ⟨e.toRelIsoLT⟩⟩
  · obtain ⟨e⟩ := h
    exfalso
    let g : ℕ → Q := fun n ↦ e.symm (OrderDual.toDual (n + 1))
    have hginj : Function.Injective g := fun i j hij ↦ by
      have := OrderDual.toDual.injective (e.symm.injective hij)
      omega
    exact Set.infinite_range_of_injective hginj
      ((hfin_iio (e.symm (OrderDual.toDual 0))).subset
        (Set.range_subset_iff.mpr fun n ↦ e.symm.strictMono (Nat.succ_pos n)))
  · obtain ⟨e⟩ := h
    exfalso
    let g : ℕ → Q := fun n ↦ e.symm (Sum.inlₗ n)
    have hginj : Function.Injective g :=
      e.symm.injective.comp (toLex.injective.comp Sum.inl_injective)
    exact Set.infinite_range_of_injective hginj
      ((hfin_iio (e.symm (Sum.inrₗ (OrderDual.toDual 0)))).subset
        (Set.range_subset_iff.mpr fun n ↦ e.symm.strictMono (Sum.Lex.inl_lt_inr _ _)))

/-- Any strict order interpreting `(ℕ, <)` is a fixed point of `strictPlus`. -/
theorem OrderInterprets.eq_strictPlus {R : M → M → Prop} (hR : OrderInterprets L M R ℕ) :
    R = strictPlus R := by
  let _ : IsStrictOrder M R := hR.isStrictOrder
  ext x y
  refine ⟨le_strictPlus, fun hplus ↦ Classical.byContradiction fun hnRxy ↦ ?_⟩
  have hle : hR.levelMap y ≤ hR.levelMap x :=
    Nat.le_of_not_lt (mt hR.levelMap_lt_iff.mp hnRxy)
  have hsub : upperCone R x ⊆ upperCone R y := fun z hxz ↦
    hR.levelMap_lt_iff.mp (lt_of_le_of_lt hle (hR.levelMap_lt_iff.mpr hxz))
  exact (ssubset_iff_subset_not_subset.mp hplus).2 hsub

/-- For any normalized `M`-definable strict partial order `R` of `Type(ω)` on a minimal structure
`(M, L)`, `R` interprets `(ℕ, <)` if and only if `R = strictPlus R`. -/
theorem orderInterprets_nat_iff_eq_strictPlus {R : M → M → Prop} [IsStrictOrder M R]
    (hmin : L.IsMinimal M) (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hOm : IsTypeOm R) (hnorm : IsNormalized R) :
    OrderInterprets L M R ℕ ↔ R = strictPlus R :=
  ⟨fun h ↦ h.eq_strictPlus, orderInterprets_nat_of_isNormalized_eq_strictPlus hmin hR hOm hnorm⟩

/-- If `R₀` is an `M`-definable strict partial order of `Type(ω)` on a minimal structure `(M, L)`
whose `AlmostEqual`-class is maximal among `M`-definable `Type(ω)` strict partial orders, then its
`AlmostEqual`-class contains a representative `S` that interprets `(ℕ, <)`. -/
theorem exists_orderInterprets_nat_of_maximal_almostEqual {R₀ : M → M → Prop}
    [IsStrictOrder M R₀] (hmin : L.IsMinimal M) (hR₀ : DefinableRel₂ (Set.univ : Set M) L R₀)
    (hOm₀ : IsTypeOm R₀)
    (hmax : ∀ (T : M → M → Prop) [IsStrictOrder M T],
      DefinableRel₂ (Set.univ : Set M) L T → IsTypeOm T →
      (∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, R₀ a b → T a b) → AlmostEqual R₀ T) :
    ∃ S : M → M → Prop, AlmostEqual R₀ S ∧ OrderInterprets L M S ℕ := by
  have : Infinite M := hmin.1
  let R : M → M → Prop := normalization R₀
  let _ : IsStrictOrder M R := isStrictOrder_normalization R₀
  have hR_def : DefinableRel₂ (Set.univ : Set M) L R := definableRel₂_normalization hR₀
  have hae₀ : AlmostEqual R₀ R := almostEqual_normalization hmin hR₀
  have hOmR : IsTypeOm R := hae₀.isTypeOm_iff.mp hOm₀
  have hnormR : IsNormalized R := isNormalized_normalization hmin hR₀
  have hL : lowerPart R = Set.univ :=
    lowerPart_eq_univ_of_isNormalized_isTypeOm hmin hOmR hnormR
  have hext_plus : ∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, R₀ a b → strictPlus R a b := by
    obtain ⟨C₀, hC₀, hagree₀⟩ := hae₀
    exact ⟨C₀, hC₀, fun a ha b hb h₀ ↦ le_strictPlus ((hagree₀ a ha b hb).mp h₀)⟩
  have hae_plus : AlmostEqual R (strictPlus R) :=
    hae₀.symm.trans (hmax (strictPlus R) (definableRel₂_strictPlus hR_def)
      (isTypeOm_strictPlus hOmR) hext_plus)
  obtain ⟨C, hCc, hagree⟩ := hae_plus
  obtain ⟨a, _, ha_sub⟩ := exists_mem_and_upperCone_subset_of_compl_finite (R := R) hL hCc
  let U : Set M := upperCone R a
  have hUc : Uᶜ.Finite := mem_lowerPart_iff.mp (hL.symm ▸ mem_univ a)
  let S : M → M → Prop := fun x y ↦ (x ∉ U ∧ y ∈ U) ∨ (x ∈ U ∧ y ∈ U ∧ R x y)
  let _ : IsStrictOrder M S := isStrictOrder_prepend_set R U
  have hS_def : DefinableRel₂ (Set.univ : Set M) L S :=
    definableRel₂_prepend_set hR_def (hR_def.upperCone (mem_univ a))
  have haeRS : AlmostEqual R S :=
    ⟨U, hUc, fun x hx y hy ↦ ⟨fun h ↦ Or.inr ⟨hx, hy, h⟩,
      fun h ↦ h.elim (fun h₁ ↦ (h₁.1 hx).elim) (·.2.2)⟩⟩
  have hcone_notU : ∀ {x : M}, x ∉ U → upperCone S x = U := fun {x} hx ↦ by
    ext z
    exact ⟨fun h ↦ h.elim (·.2) (·.2.1), fun hz ↦ Or.inl ⟨hx, hz⟩⟩
  have hcone_U : ∀ {x : M}, x ∈ U → upperCone S x = upperCone R x := fun {x} hx ↦ by
    ext z
    exact ⟨fun h ↦ h.elim (fun h₁ ↦ (h₁.1 hx).elim) (·.2.2),
      fun hxz ↦ Or.inr ⟨hx, _root_.trans (r := R) hx hxz, hxz⟩⟩
  have hssub_U : ∀ {x : M}, x ∈ U → upperCone R x ⊂ U := fun {x} hx ↦
    ssubset_iff_subset_ne.mpr
      ⟨fun z hxz ↦ _root_.trans (r := R) hx hxz,
        fun heq ↦ irrefl (r := R) x (show x ∈ upperCone R x from heq.symm ▸ hx)⟩
  have hLS : lowerPart S = Set.univ := by
    ext x
    simp only [mem_lowerPart_iff, mem_univ, iff_true]
    by_cases hx : x ∈ U
    · change (upperCone S x)ᶜ.Finite
      rw [hcone_U hx]
      exact mem_lowerPart_iff.mp (hL.symm ▸ mem_univ x)
    · change (upperCone S x)ᶜ.Finite
      rw [hcone_notU hx]
      exact hUc
  have hOmS : IsTypeOm S := isTypeOm_iff.mpr (by simp [hLS])
  have hnormS : IsNormalized S := Or.inl ⟨hOmS, hLS⟩
  have heqS : S = strictPlus S := by
    ext x y
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · simp only [S, hx, hy, not_true_eq_false, false_and, true_and, false_or, strictPlus_iff,
        hcone_U hx, hcone_U hy]
      exact hagree x (ha_sub hx) y (ha_sub hy)
    · simp only [S, hx, hy, not_true_eq_false, and_false, false_and, or_self, strictPlus_iff,
        hcone_U hx, hcone_notU hy, false_iff]
      exact fun hssub ↦ (ssubset_iff_subset_not_subset.mp hssub).2 (hssub_U hx).subset
    · simp only [S, hx, hy, not_false_eq_true, and_self, false_and, or_false, strictPlus_iff,
        hcone_notU hx, hcone_U hy, true_iff]
      exact hssub_U hy
    · simp [S, hx, hy, strictPlus_iff, hcone_notU hx, hcone_notU hy]
  exact ⟨S, hae₀.trans haeRS,
    orderInterprets_nat_of_isNormalized_eq_strictPlus hmin hS_def hOmS hnormS heqS⟩

/-- Characterization of `(ℕ, <)`-interpretability via `AlmostEqual`-classes of `M`-definable
`Type(ω)` strict partial orders: any `R` interpreting `(ℕ, <)` has `Type(ω)` and its
`AlmostEqual`-class is greatest among `M`-definable `Type(ω)` strict orders; conversely, every
maximal `AlmostEqual`-class among `M`-definable `Type(ω)` strict orders contains a representative
interpreting `(ℕ, <)`. -/
theorem characterization_maximal_almostEqual_class (hmin : L.IsMinimal M) :
    (∀ {R : M → M → Prop}, OrderInterprets L M R ℕ →
      IsTypeOm R ∧ ∀ (S : M → M → Prop) [IsStrictOrder M S],
        DefinableRel₂ (Set.univ : Set M) L S → IsTypeOm S →
        ∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, S a b → R a b) ∧
    (∀ (R₀ : M → M → Prop) [IsStrictOrder M R₀],
      DefinableRel₂ (Set.univ : Set M) L R₀ → IsTypeOm R₀ →
      (∀ (T : M → M → Prop) [IsStrictOrder M T],
        DefinableRel₂ (Set.univ : Set M) L T → IsTypeOm T →
        (∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, R₀ a b → T a b) → AlmostEqual R₀ T) →
      ∃ S : M → M → Prop, AlmostEqual R₀ S ∧ OrderInterprets L M S ℕ) :=
  ⟨fun hR ↦ ⟨hR.isTypeOm hmin, fun _ _ hS hOmS ↦ omega_extends_cofinite hmin hS hOmS hR⟩,
    fun _ _ hR₀ hOm₀ hmax ↦ exists_orderInterprets_nat_of_maximal_almostEqual hmin hR₀ hOm₀ hmax⟩

end StrictPlusCharacterization

end Papers.arxiv_2609_36313
