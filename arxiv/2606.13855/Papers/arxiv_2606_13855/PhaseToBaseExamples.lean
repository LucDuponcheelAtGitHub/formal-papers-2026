module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, "From Phase
   Semantics to Base-extension Semantics (and back)", arXiv:2606.13855 (v2),
   https://arxiv.org/abs/2606.13855v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Order.Group.Multiset
public import Papers.arxiv_2606_13855.PhaseToBase

/-!
# Concrete Examples of the Phase-to-Base Construction

This module formalizes the two concrete benchmark examples of the map `(-)_\mathbb{B}` from
Section 3.1 of Ekaterina Piotrovskaya, *From Phase Semantics to Base-extension Semantics (and back)*
(`arXiv:2606.13855v2`), proved under standard Lean axioms:

- The additive natural-number phase space `(ℕ, +, 0)` with pole `⊥ = {0, 1}`
  (`natZeroOnePhaseSpace`, `isFact_natZeroOne_iff`), showing `Fact_ℕ = {∅, {0}, {0, 1}, ℕ}` and
  `D_ℕ = Fact_ℕ` for every valuation `v` (`natZeroOnePhaseModel`,
  `definableFacts_natZeroOnePhaseModel`), together with membership of the three example rules in
  `(natZeroOnePhaseModel v).toBase.rules` and proofs of the three resulting support judgments
  `∅ ⊩ {0}`, `⊥ ⊗ ℕ ⊩ ℕ`, and `{0} & ⊥ ⊩ {0}`.
- The powerset intersection monoid `(𝒫({a, b}), ∩, {a, b})` with pole `⊥ = {∅}`
  (`InterSet`, `powersetBoolPhaseSpace`, `isFact_powersetBool_iff`), showing
  `Fact_P = {{∅}, {∅, {a}}, {∅, {b}}, 𝒫({a, b})}`, and comparing:
  - the constant valuation `v₁(a) = 𝒫({a, b})` (`powersetBoolModel1`,
    `definableFacts_powersetBoolModel1`), whose definable facts are strictly
    `D_{P₁} = {{∅}, 𝒫({a, b})}`, with the example rule `L; ⊥ ⊢ ⊥ ⟹ L ⊢ 𝒫({a, b})` and resulting
    support `⊥^\bot ⊩ 𝒫({a, b})`; and
  - the constant valuation `v₂(a) = {∅, {a}}` (`powersetBoolModel2`,
    `definableFacts_powersetBoolModel2`), whose definable facts equal `Fact_P`, with the
    contraction rule for `{∅, {a}}` and resulting support `{∅, {a}} ⊩ {∅, {a}} ⊗ {∅, {a}}`.

## Main declarations

- `Papers.arxiv_2606_13855.natZeroOneBot`,
  `Papers.arxiv_2606_13855.natZeroOnePhaseSpace`,
  `Papers.arxiv_2606_13855.isFact_natZeroOne_iff`,
  `Papers.arxiv_2606_13855.natZeroOnePhaseModel`,
  `Papers.arxiv_2606_13855.definableFacts_natZeroOnePhaseModel`
- `Papers.arxiv_2606_13855.natZeroOne_rule1_mem`,
  `Papers.arxiv_2606_13855.natZeroOne_supports_zero_one`,
  `Papers.arxiv_2606_13855.natZeroOne_rule2_mem`,
  `Papers.arxiv_2606_13855.natZeroOne_supports_bot_tensor_top`,
  `Papers.arxiv_2606_13855.natZeroOne_rule3_mem`,
  `Papers.arxiv_2606_13855.natZeroOne_supports_one_with_bot`
- `Papers.arxiv_2606_13855.InterSet`,
  `Papers.arxiv_2606_13855.powersetBoolBot`,
  `Papers.arxiv_2606_13855.powersetBoolFactA`,
  `Papers.arxiv_2606_13855.powersetBoolFactB`,
  `Papers.arxiv_2606_13855.powersetBoolPhaseSpace`,
  `Papers.arxiv_2606_13855.isFact_powersetBool_iff`
- `Papers.arxiv_2606_13855.powersetBoolModel1`,
  `Papers.arxiv_2606_13855.definableFacts_powersetBoolModel1`,
  `Papers.arxiv_2606_13855.powersetBoolModel1_rule_mem`,
  `Papers.arxiv_2606_13855.powersetBoolModel1_supports_bot_perp_top`
- `Papers.arxiv_2606_13855.powersetBoolFactAFact`,
  `Papers.arxiv_2606_13855.powersetBoolModel2`,
  `Papers.arxiv_2606_13855.definableFacts_powersetBoolModel2`,
  `Papers.arxiv_2606_13855.powersetBoolModel2FactA`,
  `Papers.arxiv_2606_13855.powersetBoolModel2_ctrRule_mem`,
  `Papers.arxiv_2606_13855.powersetBoolModel2_supports_factA_tensor`

## Source correspondence

- `arxiv_main.tex`:
  - Example (`(ℕ, +, 0)` with `⊥ = {0, 1}`, lines 505–540):
    `natZeroOneBot`, `natZeroOnePhaseSpace`, `isFact_natZeroOne_iff`,
    `natZeroOnePhaseModel`, `definableFacts_natZeroOnePhaseModel`,
    `natZeroOne_rule1_mem`, `natZeroOne_supports_zero_one`,
    `natZeroOne_rule2_mem`, `natZeroOne_supports_bot_tensor_top`,
    `natZeroOne_rule3_mem`, `natZeroOne_supports_one_with_bot`
  - Example (`(𝒫({a, b}), ∩, {a, b})` with `⊥ = {∅}`, lines 542–566):
    `InterSet`, `powersetBoolBot`, `powersetBoolFactA`, `powersetBoolFactB`,
    `powersetBoolPhaseSpace`, `isFact_powersetBool_iff`,
    `powersetBoolModel1`, `definableFacts_powersetBoolModel1`,
    `powersetBoolModel1_rule_mem`, `powersetBoolModel1_supports_bot_perp_top`,
    `powersetBoolFactAFact`, `powersetBoolModel2`, `definableFacts_powersetBoolModel2`,
    `powersetBoolModel2FactA`, `powersetBoolModel2_ctrRule_mem`,
    `powersetBoolModel2_supports_factA_tensor`

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2606_13855

universe u

/-! ### Additive Natural Numbers `(ℕ, +, 0)` with `⊥ = {0, 1}` -/

/-- The pole `⊥ = {0, 1}` in `(ℕ, +, 0)`. -/
@[expose]
def natZeroOneBot : Set (Multiplicative ℕ) :=
  {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}

/-- In `(ℕ, +, 0)` with `⊥ = {0, 1}`, `{0, 1}^\bot = {0}`. -/
theorem phaseOrth_natZeroOne_bot :
    phaseOrth natZeroOneBot natZeroOneBot = {Multiplicative.ofAdd 0} := by
  ext m
  rcases Multiplicative.ofAdd.surjective m with ⟨k, rfl⟩
  simp only [mem_phaseOrth, natZeroOneBot, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, EmbeddingLike.apply_eq_iff_eq]
  change (k + 0 = 0 ∨ k + 0 = 1) ∧ (k + 1 = 0 ∨ k + 1 = 1) ↔ k = 0
  omega

/-- In `(ℕ, +, 0)` with `⊥ = {0, 1}`, `{0}^\bot = {0, 1}`. -/
theorem phaseOrth_natZeroOne_zero :
    phaseOrth natZeroOneBot ({Multiplicative.ofAdd 0} : Set (Multiplicative ℕ)) =
      natZeroOneBot := by
  ext m
  simp [natZeroOneBot]

/-- The phase space `(ℕ, +, 0)` with pole `⊥ = {0, 1}` and trivial submonoid `J = ⊥`. -/
@[expose]
def natZeroOnePhaseSpace : PhaseSpace (Multiplicative ℕ) where
  botSet := natZeroOneBot
  J := ⊥
  weak_idempotent := by
    intro j hj
    rw [Submonoid.mem_bot] at hj
    subst hj
    simp

/-- In `natZeroOnePhaseSpace`, `(Set.univ)^\bot = ∅`. -/
theorem orth_natZeroOne_univ :
    natZeroOnePhaseSpace.orth (Set.univ : Set (Multiplicative ℕ)) = ∅ := by
  ext m
  rcases Multiplicative.ofAdd.surjective m with ⟨k, rfl⟩
  simp only [PhaseSpace.mem_orth, Set.mem_univ, true_implies, Set.mem_empty_iff_false,
    iff_false, not_forall]
  use Multiplicative.ofAdd 2
  simp only [natZeroOnePhaseSpace, natZeroOneBot, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← ofAdd_add, EmbeddingLike.apply_eq_iff_eq]
  omega

/-- Complete classification of facts in `natZeroOnePhaseSpace`:
`Fact_ℕ = {∅, {0}, {0, 1}, ℕ}`. -/
theorem isFact_natZeroOne_iff (X : Set (Multiplicative ℕ)) :
    natZeroOnePhaseSpace.IsFact X ↔
      X = ∅ ∨ X = {Multiplicative.ofAdd 0} ∨ X = natZeroOneBot ∨ X = Set.univ := by
  constructor
  · intro hX
    rw [PhaseSpace.isFact_iff] at hX
    rw [← hX, PhaseSpace.biorth_def]
    suffices hY :
        ∀ Y : Set (Multiplicative ℕ),
          natZeroOnePhaseSpace.orth Y = ∅ ∨
            natZeroOnePhaseSpace.orth Y = {Multiplicative.ofAdd 0} ∨
            natZeroOnePhaseSpace.orth Y = natZeroOneBot ∨
            natZeroOnePhaseSpace.orth Y = Set.univ by
      rcases hY X with h | h | h | h
      · right; right; right
        rw [h, PhaseSpace.orth_empty]
      · right; right; left
        rw [h]
        exact phaseOrth_natZeroOne_zero
      · right; left
        rw [h]
        exact phaseOrth_natZeroOne_bot
      · left
        rw [h]
        exact orth_natZeroOne_univ
    intro Y
    by_cases hY0 : Y = ∅
    · subst hY0
      right; right; right
      exact natZeroOnePhaseSpace.orth_empty
    · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hY0
      by_cases hYsub0 : Y ⊆ {Multiplicative.ofAdd 0}
      · have hYeq0 : Y = {Multiplicative.ofAdd 0} :=
          Set.Subset.antisymm hYsub0
            (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hYsub0 hy)) ▸ hy))
        subst hYeq0
        right; right; left
        exact phaseOrth_natZeroOne_zero
      · by_cases hYsub01 : Y ⊆ natZeroOneBot
        · right; left
          ext m
          rcases Multiplicative.ofAdd.surjective m with ⟨k, rfl⟩
          have hex1 : Multiplicative.ofAdd 1 ∈ Y := by
            by_contra hnot1
            apply hYsub0
            intro z hz
            rcases hYsub01 hz with hz0 | hz1
            · exact Set.mem_singleton_iff.mpr hz0
            · exact False.elim (hnot1 (Set.mem_singleton_iff.mp hz1 ▸ hz))
          constructor
          · intro hm
            have h1 := hm (Multiplicative.ofAdd 1) hex1
            simp only [natZeroOnePhaseSpace, natZeroOneBot, Set.mem_insert_iff,
              Set.mem_singleton_iff, ← ofAdd_add, EmbeddingLike.apply_eq_iff_eq] at h1 ⊢
            omega
          · intro hk z hz
            rw [Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq] at hk
            subst hk
            change Multiplicative.ofAdd 0 * z ∈ natZeroOneBot
            rw [ofAdd_zero, one_mul]
            exact hYsub01 hz
        · left
          ext m
          rcases Multiplicative.ofAdd.surjective m with ⟨k, rfl⟩
          simp only [PhaseSpace.mem_orth, Set.mem_empty_iff_false, iff_false, not_forall]
          rw [Set.not_subset] at hYsub01
          rcases hYsub01 with ⟨z, hz, hznot⟩
          rcases Multiplicative.ofAdd.surjective z with ⟨l, rfl⟩
          refine ⟨Multiplicative.ofAdd l, hz, ?_⟩
          simp only [natZeroOnePhaseSpace, natZeroOneBot, Set.mem_insert_iff,
            Set.mem_singleton_iff, ← ofAdd_add, EmbeddingLike.apply_eq_iff_eq] at hznot ⊢
          omega
  · rintro (rfl | rfl | rfl | rfl)
    · rw [PhaseSpace.isFact_iff, PhaseSpace.biorth_empty]
      exact orth_natZeroOne_univ
    · rw [PhaseSpace.isFact_iff, PhaseSpace.biorth_def]
      change phaseOrth natZeroOneBot (phaseOrth natZeroOneBot {Multiplicative.ofAdd 0}) = _
      rw [phaseOrth_natZeroOne_zero, phaseOrth_natZeroOne_bot]
    · exact natZeroOnePhaseSpace.isFact_botSet
    · exact natZeroOnePhaseSpace.isFact_univ

/-- The phase model `(ℕ, ⊥ = {0, 1}, v)` for an arbitrary valuation `v`. -/
@[expose]
def natZeroOnePhaseModel {At : Type u} (v : At → natZeroOnePhaseSpace.Fact) :
    PhaseModel At (Multiplicative ℕ) where
  toPhaseSpace := natZeroOnePhaseSpace
  val := v

/-- For any choice of valuation `v`, every fact of `natZeroOnePhaseSpace` is definable
(`D_ℕ = Fact_ℕ`). -/
theorem definableFacts_natZeroOnePhaseModel {At : Type u}
    (v : At → natZeroOnePhaseSpace.Fact) :
    (natZeroOnePhaseModel v).definableFacts = Set.univ := by
  ext X
  simp only [Set.mem_univ, iff_true]
  rcases (isFact_natZeroOne_iff X).mp X.isFact with h | h | h | h
  · refine ⟨.zero, SetLike.ext' ?_⟩
    change natZeroOnePhaseSpace.orth Set.univ = X
    rw [orth_natZeroOne_univ, h]
  · refine ⟨.one, SetLike.ext' ?_⟩
    change phaseOrth natZeroOneBot natZeroOneBot = X
    rw [phaseOrth_natZeroOne_bot, h]
  · refine ⟨.bot, SetLike.ext' ?_⟩
    exact h.symm
  · refine ⟨.top, SetLike.ext' ?_⟩
    exact h.symm

/-- First example rule in `(natZeroOnePhaseModel v).toBase`: from `L ⊢ ∅` and `K; {0} ⊢ ⊥`,
conclude `L, K ⊢ ⊥`. -/
theorem natZeroOne_rule1_mem {At : Type u} (v : At → natZeroOnePhaseSpace.Fact)
    (L K : Multiset (natZeroOnePhaseModel v).DefinableFact) :
    (natZeroOnePhaseModel v).tensorRule [L]
        [PhaseModel.DefinableFact.zero (natZeroOnePhaseModel v)] K
        [PhaseModel.DefinableFact.one (natZeroOnePhaseModel v)] ∈
      (natZeroOnePhaseModel v).toBase.rules := by
  refine PhaseModel.IsPhaseToBaseRule.tensor [L]
    [PhaseModel.DefinableFact.zero (natZeroOnePhaseModel v)] K
    [PhaseModel.DefinableFact.one (natZeroOnePhaseModel v)] rfl
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_
  simp only [List.prod_singleton]
  change natZeroOnePhaseSpace.orth Set.univ ⊆ _
  rw [orth_natZeroOne_univ]
  exact Set.empty_subset _

/-- Resulting support statement from the first rule in `(natZeroOnePhaseModel v).toBase`:
`∅ ⊩_{P_\mathbb{B}} {0}`. -/
theorem natZeroOne_supports_zero_one {At : Type u} (v : At → natZeroOnePhaseSpace.Fact) :
    (natZeroOnePhaseModel v).toBase.ContextSupports
      {.atom (PhaseModel.DefinableFact.zero (natZeroOnePhaseModel v))} 0
      (.atom (PhaseModel.DefinableFact.one (natZeroOnePhaseModel v))) := by
  let P := natZeroOnePhaseModel v
  let z := PhaseModel.DefinableFact.zero P
  let o := PhaseModel.DefinableFact.one P
  rw [Base.contextSupports_singleton_iff]
  intro C hPC L hL
  rw [zero_add]
  rw [P.supports_atom_iff_derives_of_isExtension hPC] at hL ⊢
  apply P.derives_of_raa hPC
  have hrule : P.tensorRule [L] [z] {o.perp} [o] ∈ C.rules :=
    hPC.rules_subset (natZeroOne_rule1_mem v L {o.perp})
  have hd : C.Derives ([L].sum + {o.perp}) (PhaseModel.DefinableFact.bot P) := by
    refine .rule (P.tensorRule [L] [z] {o.perp} [o]) hrule ?_
    intro s hs
    simp only [PhaseModel.premises_tensorRule, List.zipWith, List.singleton_append, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simpa using hL
    · have hpair := (P.derives_toBase_pair_perp_bot o).mono hPC
      simpa [add_comm] using hpair
  simpa using hd

/-- Second example rule in `(natZeroOnePhaseModel v).toBase`: from `L₁ ⊢ ⊥`, `L₂ ⊢ ℕ`, and
`K; ℕ ⊢ ⊥`, conclude `L₁, L₂, K ⊢ ⊥`. -/
theorem natZeroOne_rule2_mem {At : Type u} (v : At → natZeroOnePhaseSpace.Fact)
    (L₁ L₂ K : Multiset (natZeroOnePhaseModel v).DefinableFact) :
    (natZeroOnePhaseModel v).tensorRule [L₁, L₂]
        [PhaseModel.DefinableFact.bot (natZeroOnePhaseModel v),
          PhaseModel.DefinableFact.top (natZeroOnePhaseModel v)] K
        [PhaseModel.DefinableFact.top (natZeroOnePhaseModel v)] ∈
      (natZeroOnePhaseModel v).toBase.rules := by
  refine PhaseModel.IsPhaseToBaseRule.tensor [L₁, L₂]
    [PhaseModel.DefinableFact.bot (natZeroOnePhaseModel v),
      PhaseModel.DefinableFact.top (natZeroOnePhaseModel v)] K
    [PhaseModel.DefinableFact.top (natZeroOnePhaseModel v)] rfl
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_
  simp only [List.prod_singleton]
  exact Set.subset_univ _

/-- Resulting support statement from the second rule in `(natZeroOnePhaseModel v).toBase`:
`⊥ ⊗ ℕ ⊩_{P_\mathbb{B}} ℕ`. -/
theorem natZeroOne_supports_bot_tensor_top {At : Type u} (v : At → natZeroOnePhaseSpace.Fact) :
    (natZeroOnePhaseModel v).toBase.ContextSupports
      {(Formula.atom (PhaseModel.DefinableFact.bot (natZeroOnePhaseModel v))).tensor
        (Formula.atom (PhaseModel.DefinableFact.top (natZeroOnePhaseModel v)))} 0
      (Formula.atom (PhaseModel.DefinableFact.top (natZeroOnePhaseModel v))) := by
  let P := natZeroOnePhaseModel v
  let b := PhaseModel.DefinableFact.bot P
  let t := PhaseModel.DefinableFact.top P
  rw [Base.contextSupports_singleton_iff]
  intro C hPC L hL
  rw [zero_add, P.supports_atom_iff_derives_of_isExtension hPC]
  apply P.derives_of_raa hPC
  rw [← P.toBase_bot, ← hPC.bot_eq, ← C.supports_bot_iff]
  rw [C.supports_tensor_iff] at hL
  refine hL C C.isExtension_refl {t.perp} ?_
  rw [C.contextSupports_pair_iff]
  intro D hCD L₁ L₂ h₁ h₂
  have hPD := hPC.trans hCD
  rw [P.supports_atom_iff_derives_of_isExtension hPD] at h₁ h₂
  rw [D.supports_bot_iff, hPD.bot_eq, P.toBase_bot]
  have hrule : P.tensorRule [L₁, L₂] [b, t] {t.perp} [t] ∈ D.rules :=
    hPD.rules_subset (natZeroOne_rule2_mem v L₁ L₂ {t.perp})
  have hd : D.Derives ([L₁, L₂].sum + {t.perp}) (PhaseModel.DefinableFact.bot P) := by
    refine .rule (P.tensorRule [L₁, L₂] [b, t] {t.perp} [t]) hrule ?_
    intro s hs
    simp only [PhaseModel.premises_tensorRule, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using h₁
    · simpa using h₂
    · have hpair := (P.derives_toBase_pair_perp_bot t).mono hPD
      simpa [add_comm] using hpair
  have heq : {t.perp} + L₁ + L₂ = [L₁, L₂].sum + {t.perp} := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    ac_rfl
  rwa [heq]

/-- Third example rule in `(natZeroOnePhaseModel v).toBase`: from `L ⊢ {0}`, `L ⊢ ⊥`, and
`K; {0} ⊢ ⊥`, conclude `L, K ⊢ ⊥`. -/
theorem natZeroOne_rule3_mem {At : Type u} (v : At → natZeroOnePhaseSpace.Fact)
    (L K : Multiset (natZeroOnePhaseModel v).DefinableFact) :
    (natZeroOnePhaseModel v).interRule L
        [PhaseModel.DefinableFact.one (natZeroOnePhaseModel v),
          PhaseModel.DefinableFact.bot (natZeroOnePhaseModel v)] K
        (PhaseModel.DefinableFact.one (natZeroOnePhaseModel v)) ∈
      (natZeroOnePhaseModel v).toBase.rules := by
  refine PhaseModel.IsPhaseToBaseRule.inter L
    [PhaseModel.DefinableFact.one (natZeroOnePhaseModel v),
      PhaseModel.DefinableFact.bot (natZeroOnePhaseModel v)] K
    (PhaseModel.DefinableFact.one (natZeroOnePhaseModel v)) (List.cons_ne_nil _ _) ?_
  intro m hm
  simp only [Set.mem_iInter, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hm
  exact hm.1

/-- Resulting support statement from the third rule in `(natZeroOnePhaseModel v).toBase`:
`{0} & ⊥ ⊩_{P_\mathbb{B}} {0}`. -/
theorem natZeroOne_supports_one_with_bot {At : Type u} (v : At → natZeroOnePhaseSpace.Fact) :
    (natZeroOnePhaseModel v).toBase.ContextSupports
      {(Formula.atom (PhaseModel.DefinableFact.one (natZeroOnePhaseModel v))).withOp
        (Formula.atom (PhaseModel.DefinableFact.bot (natZeroOnePhaseModel v)))} 0
      (Formula.atom (PhaseModel.DefinableFact.one (natZeroOnePhaseModel v))) := by
  let P := natZeroOnePhaseModel v
  let o := PhaseModel.DefinableFact.one P
  let b := PhaseModel.DefinableFact.bot P
  rw [Base.contextSupports_singleton_iff]
  intro C hPC L hL
  rw [C.supports_withOp_iff, P.supports_atom_iff_derives_of_isExtension hPC,
    P.supports_atom_iff_derives_of_isExtension hPC] at hL
  rw [zero_add, P.supports_atom_iff_derives_of_isExtension hPC]
  apply P.derives_of_raa hPC
  have hrule : P.interRule L [o, b] {o.perp} o ∈ C.rules :=
    hPC.rules_subset (natZeroOne_rule3_mem v L {o.perp})
  refine .rule (P.interRule L [o, b] {o.perp} o) hrule ?_
  intro s hs
  simp only [PhaseModel.premises_interRule, List.map, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simpa using hL.1
  · simpa using hL.2
  · have hpair := (P.derives_toBase_pair_perp_bot o).mono hPC
    simpa [add_comm] using hpair

/-! ### Powerset Intersection Monoid `(𝒫({a, b}), ∩, {a, b})` with `⊥ = {∅}` -/

/-- The intersection commutative monoid on `Set α` with identity `Set.univ` and product `(∩)`. -/
structure InterSet (α : Type u) where
  /-- The underlying subset. -/
  set : Set α

namespace InterSet

variable {α : Type u}

@[ext]
theorem ext {x y : InterSet α} (h : x.set = y.set) : x = y := by
  cases x
  cases y
  congr

instance : CommMonoid (InterSet α) where
  mul x y := ⟨x.set ∩ y.set⟩
  mul_assoc x y z := ext (Set.inter_assoc x.set y.set z.set)
  one := ⟨Set.univ⟩
  one_mul x := ext (Set.univ_inter x.set)
  mul_one x := ext (Set.inter_univ x.set)
  mul_comm x y := ext (Set.inter_comm x.set y.set)

@[simp, grind =]
theorem set_one : (1 : InterSet α).set = Set.univ := rfl

@[simp, grind =]
theorem set_mul (x y : InterSet α) : (x * y).set = x.set ∩ y.set := rfl

end InterSet

/-- The pole `⊥ = {∅}` in `(𝒫({false, true}), ∩, {false, true})`. -/
@[expose]
def powersetBoolBot : Set (InterSet Bool) :=
  {⟨∅⟩}

/-- The fact `{∅, {false}}` in `(𝒫({false, true}), ∩, {false, true})`. -/
@[expose]
def powersetBoolFactA : Set (InterSet Bool) :=
  {⟨∅⟩, ⟨{false}⟩}

/-- The fact `{∅, {true}}` in `(𝒫({false, true}), ∩, {false, true})`. -/
@[expose]
def powersetBoolFactB : Set (InterSet Bool) :=
  {⟨∅⟩, ⟨{true}⟩}

/-- In `(𝒫({false, true}), ∩)` with `⊥ = {∅}`, `{∅}^\bot = 𝒫({false, true})`. -/
theorem phaseOrth_powersetBool_bot :
    phaseOrth powersetBoolBot powersetBoolBot = Set.univ := by
  ext m
  simp only [mem_phaseOrth, powersetBoolBot, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rintro _ rfl
  exact InterSet.ext (Set.inter_empty _)

/-- In `(𝒫({false, true}), ∩)` with `⊥ = {∅}`, `𝒫({false, true})^\bot = {∅}`. -/
theorem phaseOrth_powersetBool_univ :
    phaseOrth powersetBoolBot (Set.univ : Set (InterSet Bool)) = powersetBoolBot := by
  ext m
  simp only [mem_phaseOrth, powersetBoolBot, Set.mem_univ, true_implies, Set.mem_singleton_iff]
  refine ⟨fun h ↦ by simpa using h 1, fun hm x ↦ ?_⟩
  rw [hm]
  exact InterSet.ext (Set.empty_inter x.set)

/-- In `(𝒫({false, true}), ∩)` with `⊥ = {∅}`, `{∅, {false}}^\bot = {∅, {true}}`. -/
theorem phaseOrth_powersetBool_factA :
    phaseOrth powersetBoolBot powersetBoolFactA = powersetBoolFactB := by
  ext ⟨s⟩
  simp only [mem_phaseOrth, powersetBoolBot, powersetBoolFactA, powersetBoolFactB,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  simp only [InterSet.ext_iff, InterSet.set_mul, Set.inter_empty, true_and]
  constructor
  · intro h
    by_cases ht : true ∈ s
    · right
      ext b
      cases b
      · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
        intro hf
        have hmem : false ∈ s ∩ {false} := ⟨hf, rfl⟩
        rw [h] at hmem
        exact hmem
      · simp [ht]
    · left
      ext b
      cases b
      · simp only [Set.mem_empty_iff_false, iff_false]
        intro hf
        have hmem : false ∈ s ∩ {false} := ⟨hf, rfl⟩
        rw [h] at hmem
        exact hmem
      · simp [ht]
  · rintro (rfl | rfl)
    · exact Set.empty_inter _
    · ext b
      cases b <;> simp

/-- In `(𝒫({false, true}), ∩)` with `⊥ = {∅}`, `{∅, {true}}^\bot = {∅, {false}}`. -/
theorem phaseOrth_powersetBool_factB :
    phaseOrth powersetBoolBot powersetBoolFactB = powersetBoolFactA := by
  ext ⟨s⟩
  simp only [mem_phaseOrth, powersetBoolBot, powersetBoolFactA, powersetBoolFactB,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  simp only [InterSet.ext_iff, InterSet.set_mul, Set.inter_empty, true_and]
  constructor
  · intro h
    by_cases hf : false ∈ s
    · right
      ext b
      cases b
      · simp [hf]
      · simp only [Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
        intro ht
        have hmem : true ∈ s ∩ {true} := ⟨ht, rfl⟩
        rw [h] at hmem
        exact hmem
    · left
      ext b
      cases b
      · simp [hf]
      · simp only [Set.mem_empty_iff_false, iff_false]
        intro ht
        have hmem : true ∈ s ∩ {true} := ⟨ht, rfl⟩
        rw [h] at hmem
        exact hmem
  · rintro (rfl | rfl)
    · exact Set.empty_inter _
    · ext b
      cases b <;> simp

/-- The phase space `(𝒫({false, true}), ∩, {false, true})` with pole `⊥ = {∅}`.
Since every element of `InterSet Bool` is idempotent (`x * x = x`), `J = ⊤` satisfies weak
idempotence. -/
@[expose]
def powersetBoolPhaseSpace : PhaseSpace (InterSet Bool) where
  botSet := powersetBoolBot
  J := ⊤
  weak_idempotent := by
    intro j _
    have hjj : j * j = j := InterSet.ext (Set.inter_self j.set)
    rw [hjj]

/-- Complete classification of facts in `powersetBoolPhaseSpace`:
`Fact_P = {{∅}, {∅, {a}}, {∅, {b}}, 𝒫({a, b})}`. -/
theorem isFact_powersetBool_iff (X : Set (InterSet Bool)) :
    powersetBoolPhaseSpace.IsFact X ↔
      X = powersetBoolBot ∨ X = powersetBoolFactA ∨
        X = powersetBoolFactB ∨ X = Set.univ := by
  constructor
  · intro hX
    rw [PhaseSpace.isFact_iff] at hX
    rw [← hX, PhaseSpace.biorth_def]
    suffices hY :
        ∀ Y : Set (InterSet Bool),
          powersetBoolPhaseSpace.orth Y = powersetBoolBot ∨
            powersetBoolPhaseSpace.orth Y = powersetBoolFactA ∨
            powersetBoolPhaseSpace.orth Y = powersetBoolFactB ∨
            powersetBoolPhaseSpace.orth Y = Set.univ by
      rcases hY X with h | h | h | h
      · right; right; right
        rw [h]
        exact phaseOrth_powersetBool_bot
      · right; right; left
        rw [h]
        exact phaseOrth_powersetBool_factA
      · right; left
        rw [h]
        exact phaseOrth_powersetBool_factB
      · left
        rw [h]
        exact phaseOrth_powersetBool_univ
    intro Y
    by_cases hfalse : ∀ y ∈ Y, false ∉ y.set <;> by_cases htrue : ∀ y ∈ Y, true ∉ y.set
    · right; right; right
      ext ⟨s⟩
      simp only [PhaseSpace.mem_orth, powersetBoolPhaseSpace, powersetBoolBot,
        Set.mem_singleton_iff, InterSet.ext_iff, InterSet.set_mul, Set.mem_univ, iff_true]
      intro y hy
      ext b
      cases b
      · simp [hfalse y hy]
      · simp [htrue y hy]
    · right; left
      ext ⟨s⟩
      simp only [PhaseSpace.mem_orth, powersetBoolPhaseSpace, powersetBoolBot,
        powersetBoolFactA, Set.mem_insert_iff, Set.mem_singleton_iff, InterSet.ext_iff,
        InterSet.set_mul]
      push Not at htrue
      rcases htrue with ⟨y₀, hy₀, hty₀⟩
      constructor
      · intro h
        by_cases hf : false ∈ s
        · right
          ext b
          cases b
          · simp [hf]
          · simp only [Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
            intro ht
            have hmem : true ∈ s ∩ y₀.set := ⟨ht, hty₀⟩
            rw [h y₀ hy₀] at hmem
            exact hmem
        · left
          ext b
          cases b
          · simp [hf]
          · simp only [Set.mem_empty_iff_false, iff_false]
            intro ht
            have hmem : true ∈ s ∩ y₀.set := ⟨ht, hty₀⟩
            rw [h y₀ hy₀] at hmem
            exact hmem
      · rintro (rfl | rfl) y hy
        · simp
        · ext b
          cases b
          · simp [hfalse y hy]
          · simp
    · right; right; left
      ext ⟨s⟩
      simp only [PhaseSpace.mem_orth, powersetBoolPhaseSpace, powersetBoolBot,
        powersetBoolFactB, Set.mem_insert_iff, Set.mem_singleton_iff, InterSet.ext_iff,
        InterSet.set_mul]
      push Not at hfalse
      rcases hfalse with ⟨y₀, hy₀, hfy₀⟩
      constructor
      · intro h
        by_cases ht : true ∈ s
        · right
          ext b
          cases b
          · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
            intro hf
            have hmem : false ∈ s ∩ y₀.set := ⟨hf, hfy₀⟩
            rw [h y₀ hy₀] at hmem
            exact hmem
          · simp [ht]
        · left
          ext b
          cases b
          · simp only [Set.mem_empty_iff_false, iff_false]
            intro hf
            have hmem : false ∈ s ∩ y₀.set := ⟨hf, hfy₀⟩
            rw [h y₀ hy₀] at hmem
            exact hmem
          · simp [ht]
      · rintro (rfl | rfl) y hy
        · simp
        · ext b
          cases b
          · simp
          · simp [htrue y hy]
    · left
      ext ⟨s⟩
      simp only [PhaseSpace.mem_orth, powersetBoolPhaseSpace, powersetBoolBot,
        Set.mem_singleton_iff, InterSet.ext_iff, InterSet.set_mul]
      push Not at hfalse htrue
      rcases hfalse with ⟨y₁, hy₁, hfy₁⟩
      rcases htrue with ⟨y₂, hy₂, hty₂⟩
      constructor
      · intro h
        ext b
        cases b
        · simp only [Set.mem_empty_iff_false, iff_false]
          intro hf
          have hmem : false ∈ s ∩ y₁.set := ⟨hf, hfy₁⟩
          rw [h y₁ hy₁] at hmem
          exact hmem
        · simp only [Set.mem_empty_iff_false, iff_false]
          intro ht
          have hmem : true ∈ s ∩ y₂.set := ⟨ht, hty₂⟩
          rw [h y₂ hy₂] at hmem
          exact hmem
      · rintro rfl y _
        simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact powersetBoolPhaseSpace.isFact_botSet
    · rw [PhaseSpace.isFact_iff, PhaseSpace.biorth_def]
      change phaseOrth powersetBoolBot (phaseOrth powersetBoolBot powersetBoolFactA) = _
      rw [phaseOrth_powersetBool_factA, phaseOrth_powersetBool_factB]
    · rw [PhaseSpace.isFact_iff, PhaseSpace.biorth_def]
      change phaseOrth powersetBoolBot (phaseOrth powersetBoolBot powersetBoolFactB) = _
      rw [phaseOrth_powersetBool_factB, phaseOrth_powersetBool_factA]
    · exact powersetBoolPhaseSpace.isFact_univ

/-- First phase model `P₁` on `powersetBoolPhaseSpace` with valuation `v₁(a) = 𝒫({a, b})` for all
atoms `a`. -/
@[expose]
def powersetBoolModel1 (At : Type u) : PhaseModel At (InterSet Bool) where
  toPhaseSpace := powersetBoolPhaseSpace
  val _ := PhaseSpace.Fact.top powersetBoolPhaseSpace

private theorem powersetBoolBot_mul_bot :
    powersetBoolBot * powersetBoolBot = powersetBoolBot := by
  ext ⟨s⟩
  simp only [Set.mem_mul, powersetBoolBot, Set.mem_singleton_iff, InterSet.ext_iff,
    InterSet.set_mul]
  exact ⟨by rintro ⟨⟨_⟩, rfl, ⟨_⟩, rfl, h⟩; simpa using h.symm,
    fun hs ↦ ⟨⟨∅⟩, rfl, ⟨∅⟩, rfl, by simp [hs]⟩⟩

private theorem powersetBoolBot_mul_univ :
    powersetBoolBot * (Set.univ : Set (InterSet Bool)) = powersetBoolBot := by
  ext ⟨s⟩
  simp only [Set.mem_mul, powersetBoolBot, Set.mem_singleton_iff, Set.mem_univ,
    InterSet.ext_iff, InterSet.set_mul, true_and]
  exact ⟨by rintro ⟨⟨_⟩, rfl, ⟨_⟩, h⟩; simpa using h.symm,
    fun hs ↦ ⟨⟨∅⟩, rfl, ⟨∅⟩, by simp [hs]⟩⟩

private theorem univ_mul_powersetBoolBot :
    (Set.univ : Set (InterSet Bool)) * powersetBoolBot = powersetBoolBot := by
  rw [mul_comm]
  exact powersetBoolBot_mul_univ

private theorem univ_mul_univ_interSet :
    (Set.univ : Set (InterSet Bool)) * Set.univ = Set.univ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, trivial, x, trivial, one_mul x⟩⟩

/-- In `powersetBoolModel1`, `{∅}` and `𝒫({a, b})` are closed under all phase operations, so
`D_{P₁} = {{∅}, 𝒫({a, b})}` and `{∅, {a}} ∉ D_{P₁}`. -/
theorem definableFacts_powersetBoolModel1 (At : Type u) (X : powersetBoolPhaseSpace.Fact) :
    X ∈ (powersetBoolModel1 At).definableFacts ↔
      (X : Set (InterSet Bool)) = powersetBoolBot ∨ (X : Set (InterSet Bool)) = Set.univ := by
  have hone : (PhaseSpace.Fact.one powersetBoolPhaseSpace : Set (InterSet Bool)) =
      Set.univ := phaseOrth_powersetBool_bot
  have hzero : (PhaseSpace.Fact.zero powersetBoolPhaseSpace : Set (InterSet Bool)) =
      powersetBoolBot := phaseOrth_powersetBool_univ
  have horth_bot : powersetBoolPhaseSpace.orth powersetBoolBot = Set.univ :=
    phaseOrth_powersetBool_bot
  have horth_univ : powersetBoolPhaseSpace.orth Set.univ = powersetBoolBot :=
    phaseOrth_powersetBool_univ
  have hbiorth_bot : powersetBoolPhaseSpace.biorth powersetBoolBot = powersetBoolBot :=
    powersetBoolPhaseSpace.biorth_botSet
  have hbiorth_univ : powersetBoolPhaseSpace.biorth Set.univ = Set.univ :=
    powersetBoolPhaseSpace.isFact_univ
  have hI : (powersetBoolModel1 At).toPhaseSpace.I = Set.univ := by
    rw [PhaseSpace.I_def]
    change (PhaseSpace.Fact.one powersetBoolPhaseSpace : Set (InterSet Bool)) ∩
      (powersetBoolPhaseSpace.J : Set (InterSet Bool)) = Set.univ
    rw [hone, Set.univ_inter]
    ext x
    simp [powersetBoolPhaseSpace]
  constructor
  · rintro ⟨A, rfl⟩
    suffices h :
        (((powersetBoolModel1 At).interp A : (powersetBoolModel1 At).toPhaseSpace.Fact) :
            Set (InterSet Bool)) = powersetBoolBot ∨
          (((powersetBoolModel1 At).interp A : (powersetBoolModel1 At).toPhaseSpace.Fact) :
            Set (InterSet Bool)) = Set.univ from h
    induction A with
    | atom _ => right; rfl
    | bot => left; rfl
    | one => right; exact hone
    | top => right; rfl
    | zero => left; exact hzero
    | perp A ih =>
      rw [PhaseModel.interp_perp, PhaseSpace.Fact.coe_perp]
      rcases ih with h | h
      · right; rw [h]; exact horth_bot
      · left; rw [h]; exact horth_univ
    | tensor A B ihA ihB =>
      rw [PhaseModel.interp_tensor, PhaseSpace.Fact.coe_tensor]
      rcases ihA with hA | hA <;> rcases ihB with hB | hB
      · left; rw [hA, hB, powersetBoolBot_mul_bot]; exact hbiorth_bot
      · left; rw [hA, hB, powersetBoolBot_mul_univ]; exact hbiorth_bot
      · left; rw [hA, hB, univ_mul_powersetBoolBot]; exact hbiorth_bot
      · right; rw [hA, hB, univ_mul_univ_interSet]; exact hbiorth_univ
    | parr A B ihA ihB =>
      rw [PhaseModel.interp_parr, PhaseSpace.Fact.coe_parr]
      rcases ihA with hA | hA <;> rcases ihB with hB | hB
      · left
        rw [hA, hB]
        change powersetBoolPhaseSpace.orth
          (powersetBoolPhaseSpace.orth powersetBoolBot *
            powersetBoolPhaseSpace.orth powersetBoolBot) = powersetBoolBot
        rw [horth_bot, univ_mul_univ_interSet, horth_univ]
      · right
        rw [hA, hB]
        change powersetBoolPhaseSpace.orth
          (powersetBoolPhaseSpace.orth powersetBoolBot *
            powersetBoolPhaseSpace.orth Set.univ) = Set.univ
        rw [horth_bot, horth_univ, univ_mul_powersetBoolBot, horth_bot]
      · right
        rw [hA, hB]
        change powersetBoolPhaseSpace.orth
          (powersetBoolPhaseSpace.orth Set.univ *
            powersetBoolPhaseSpace.orth powersetBoolBot) = Set.univ
        rw [horth_bot, horth_univ, powersetBoolBot_mul_univ, horth_bot]
      · right
        rw [hA, hB]
        change powersetBoolPhaseSpace.orth
          (powersetBoolPhaseSpace.orth Set.univ *
            powersetBoolPhaseSpace.orth Set.univ) = Set.univ
        rw [horth_univ, powersetBoolBot_mul_bot, horth_bot]
    | oplus A B ihA ihB =>
      rw [PhaseModel.interp_oplus, PhaseSpace.Fact.coe_oplus]
      rcases ihA with hA | hA <;> rcases ihB with hB | hB
      · left; rw [hA, hB, Set.union_self]; exact hbiorth_bot
      · right; rw [hA, hB, Set.union_univ]; exact hbiorth_univ
      · right; rw [hA, hB, Set.univ_union]; exact hbiorth_univ
      · right; rw [hA, hB, Set.union_self]; exact hbiorth_univ
    | withOp A B ihA ihB =>
      rw [PhaseModel.interp_withOp, PhaseSpace.Fact.coe_withOp]
      rcases ihA with hA | hA <;> rcases ihB with hB | hB
      · left; rw [hA, hB, Set.inter_self]
      · left; rw [hA, hB, Set.inter_univ]
      · left; rw [hA, hB, Set.univ_inter]
      · right; rw [hA, hB, Set.inter_self]
    | bang A ih =>
      rw [PhaseModel.interp_bang, PhaseSpace.Fact.coe_bang, hI, Set.inter_univ,
        ((powersetBoolModel1 At).interp A).biorth_coe]
      exact ih
    | quest A ih =>
      rw [PhaseModel.interp_quest, PhaseSpace.Fact.coe_quest, hI, Set.inter_univ,
        ← PhaseSpace.biorth_def, ((powersetBoolModel1 At).interp A).biorth_coe]
      exact ih
  · rintro (h | h)
    · refine ⟨.bot, SetLike.ext' h.symm⟩
    · refine ⟨.top, SetLike.ext' h.symm⟩

/-- In `powersetBoolModel1 At`, `𝒫({a, b})^\bot = {∅} = ⊥`. -/
theorem powersetBoolModel1_top_perp (At : Type u) :
    (PhaseModel.DefinableFact.top (powersetBoolModel1 At)).perp =
      PhaseModel.DefinableFact.bot (powersetBoolModel1 At) := by
  apply Subtype.ext
  apply SetLike.ext'
  exact phaseOrth_powersetBool_univ

/-- Example rule in `(powersetBoolModel1 At).toBase`: from `L; ⊥ ⊢ ⊥`, conclude `L ⊢ 𝒫({a, b})`. -/
theorem powersetBoolModel1_rule_mem (At : Type u)
    (L : Multiset (powersetBoolModel1 At).DefinableFact) :
    (⟨[⟨L, {PhaseModel.DefinableFact.bot (powersetBoolModel1 At)},
          PhaseModel.DefinableFact.bot (powersetBoolModel1 At)⟩],
        L, PhaseModel.DefinableFact.top (powersetBoolModel1 At)⟩ :
      Rule (powersetBoolModel1 At).DefinableFact) ∈
      (powersetBoolModel1 At).toBase.rules := by
  have hr :
      (powersetBoolModel1 At).raaRule L (PhaseModel.DefinableFact.top (powersetBoolModel1 At)) ∈
        (powersetBoolModel1 At).toBase.rules :=
    PhaseModel.IsPhaseToBaseRule.raa L (PhaseModel.DefinableFact.top (powersetBoolModel1 At))
  have heq :
      (powersetBoolModel1 At).raaRule L (PhaseModel.DefinableFact.top (powersetBoolModel1 At)) =
        ⟨[⟨L, {PhaseModel.DefinableFact.bot (powersetBoolModel1 At)},
            PhaseModel.DefinableFact.bot (powersetBoolModel1 At)⟩],
          L, PhaseModel.DefinableFact.top (powersetBoolModel1 At)⟩ := by
    refine Rule.ext ?_ rfl rfl
    simp [PhaseModel.premises_raaRule, powersetBoolModel1_top_perp]
  rwa [heq] at hr

/-- Resulting support statement in `(powersetBoolModel1 At).toBase`:
`⊥^\bot ⊩_{(P₁)_\mathbb{B}} 𝒫({a, b})`. -/
theorem powersetBoolModel1_supports_bot_perp_top (At : Type u) :
    (powersetBoolModel1 At).toBase.ContextSupports
      {(Formula.atom (PhaseModel.DefinableFact.bot (powersetBoolModel1 At))).perp} 0
      (Formula.atom (PhaseModel.DefinableFact.top (powersetBoolModel1 At))) := by
  let P₁ := powersetBoolModel1 At
  let b := PhaseModel.DefinableFact.bot P₁
  let t := PhaseModel.DefinableFact.top P₁
  rw [Base.contextSupports_singleton_iff]
  intro C hPC L hL
  rw [C.supports_perp_iff, C.contextSupports_singleton_iff] at hL
  have hbot : C.Derives (L + {b}) b := by
    have hsup := hL C C.isExtension_refl {b} (C.supports_singleton_atom b)
    rw [C.supports_bot_iff, hPC.bot_eq, P₁.toBase_bot] at hsup
    exact hsup
  rw [zero_add, P₁.supports_atom_iff_derives_of_isExtension hPC]
  refine .rule ⟨[⟨L, {b}, b⟩], L, t⟩ (hPC.rules_subset (powersetBoolModel1_rule_mem At L)) ?_
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  exact hbot

/-- The fact `{∅, {false}}` as a `powersetBoolPhaseSpace.Fact`. -/
@[expose]
def powersetBoolFactAFact : powersetBoolPhaseSpace.Fact :=
  ⟨powersetBoolFactA, (isFact_powersetBool_iff powersetBoolFactA).mpr (Or.inr (Or.inl rfl))⟩

/-- Second phase model `P₂` on `powersetBoolPhaseSpace` with valuation `v₂(a) = {∅, {a}}` for all
atoms `a`. -/
@[expose]
def powersetBoolModel2 (At : Type u) : PhaseModel At (InterSet Bool) where
  toPhaseSpace := powersetBoolPhaseSpace
  val _ := powersetBoolFactAFact

/-- In `powersetBoolModel2` (with nonempty atom type `At`), every fact of
`powersetBoolPhaseSpace` is definable (`D_{P₂} = Fact_P`). -/
theorem definableFacts_powersetBoolModel2 {At : Type u} [Nonempty At] :
    (powersetBoolModel2 At).definableFacts = Set.univ := by
  classical
  let a₀ : At := Classical.arbitrary At
  ext X
  simp only [Set.mem_univ, iff_true]
  rcases (isFact_powersetBool_iff X).mp X.isFact with h | h | h | h
  · refine ⟨.bot, SetLike.ext' h.symm⟩
  · refine ⟨.atom a₀, SetLike.ext' h.symm⟩
  · refine ⟨(Formula.atom a₀).perp, SetLike.ext' ?_⟩
    change phaseOrth powersetBoolBot powersetBoolFactA = X
    rw [phaseOrth_powersetBool_factA, h]
  · refine ⟨.top, SetLike.ext' h.symm⟩

/-- The definable fact `{∅, {false}}` in `powersetBoolModel2 At` for a nonempty atom type `At`. -/
@[expose]
def powersetBoolModel2FactA {At : Type u} [Nonempty At] :
    (powersetBoolModel2 At).DefinableFact :=
  ⟨powersetBoolFactAFact, Nonempty.elim ‹Nonempty At› (fun a ↦ ⟨Formula.atom a, rfl⟩)⟩

/-- Contraction rule in `(powersetBoolModel2 At).toBase`: from `L ⊢ {∅, {a}}` and
`K; {∅, {a}}, {∅, {a}} ⊢ ⊥`, conclude `L, K ⊢ ⊥`. -/
theorem powersetBoolModel2_ctrRule_mem {At : Type u} [Nonempty At]
    (L K : Multiset (powersetBoolModel2 At).DefinableFact) :
    Rule.ctr L K (powersetBoolModel2FactA (At := At))
        (PhaseModel.DefinableFact.bot (powersetBoolModel2 At)) ∈
      (powersetBoolModel2 At).toBase.rules := by
  let P₂ := powersetBoolModel2 At
  let fA : P₂.DefinableFact := powersetBoolModel2FactA
  have hsub :
      (([fA].prod : P₂.DefinableFact) : Set (InterSet Bool)) ⊆
        ([fA, fA].prod : P₂.DefinableFact) := by
    simp only [List.prod_cons, List.prod_nil, mul_one, PhaseModel.DefinableFact.mul_eq_tensor]
    intro x hx
    apply powersetBoolPhaseSpace.subset_biorth
    exact ⟨x, hx, x, hx, InterSet.ext (Set.inter_self x.set)⟩
  have hrule : P₂.IsPhaseToBaseRule (P₂.tensorRule [L] [fA] K [fA, fA]) :=
    .tensor [L] [fA] K [fA, fA] rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hsub
  have heq :
      P₂.tensorRule [L] [fA] K [fA, fA] =
        Rule.ctr L K fA (PhaseModel.DefinableFact.bot P₂) := by
    refine Rule.ext rfl ?_ rfl
    simp [PhaseModel.conclusionCtx_tensorRule]
  rwa [heq] at hrule

/-- Resulting support statement in `(powersetBoolModel2 At).toBase`:
`{∅, {a}} ⊩_{(P₂)_\mathbb{B}} {∅, {a}} ⊗ {∅, {a}}`. -/
theorem powersetBoolModel2_supports_factA_tensor {At : Type u} [Nonempty At] :
    (powersetBoolModel2 At).toBase.ContextSupports
      {Formula.atom (powersetBoolModel2FactA (At := At))} 0
      ((Formula.atom (powersetBoolModel2FactA (At := At))).tensor
        (Formula.atom (powersetBoolModel2FactA (At := At)))) := by
  let P₂ := powersetBoolModel2 At
  let fA : P₂.DefinableFact := powersetBoolModel2FactA
  rw [Base.contextSupports_singleton_iff]
  intro C hPC L hL
  rw [zero_add, C.supports_tensor_iff]
  intro D hCD K hK
  have hPD := hPC.trans hCD
  rw [P₂.supports_atom_iff_derives_of_isExtension hPC] at hL
  rw [D.contextSupports_pair_iff] at hK
  have hKbot : D.Derives (K + (fA ::ₘ {fA})) (PhaseModel.DefinableFact.bot P₂) := by
    have hsup := hK D D.isExtension_refl {fA} {fA}
      (D.supports_singleton_atom fA) (D.supports_singleton_atom fA)
    rw [D.supports_bot_iff, hPD.bot_eq, P₂.toBase_bot] at hsup
    have heq : K + (fA ::ₘ {fA}) = K + {fA} + {fA} := by
      simp only [← Multiset.singleton_add]
      ac_rfl
    rwa [heq]
  rw [D.supports_bot_iff, hPD.bot_eq, P₂.toBase_bot]
  have hrule : Rule.ctr L K fA (PhaseModel.DefinableFact.bot P₂) ∈ D.rules :=
    hPD.rules_subset (powersetBoolModel2_ctrRule_mem L K)
  refine .rule (Rule.ctr L K fA (PhaseModel.DefinableFact.bot P₂)) hrule ?_
  intro s hs
  simp only [Rule.premises_ctr, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simpa using hL.mono hCD
  · exact hKbot

end Papers.arxiv_2606_13855
