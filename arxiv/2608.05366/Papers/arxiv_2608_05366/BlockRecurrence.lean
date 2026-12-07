module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo Junior,
   "Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups", arXiv:2608.05366v2,
   https://arxiv.org/abs/2608.05366v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05366.Orbits
public import Papers.arxiv_2608_05366.PottsAndPolarization

/-!
# One-Block Estimate and Conditional Exact Recurrence

This module formalizes Sections 4.2 and 4.3 of Pellegrino and Raposo (`arXiv:2608.05366`),
identifying block characters with cyclic characters of bounded interaction order, proving Parseval
and `ℓ_p` coefficient bounds on nondecreasing block indices, establishing the one-block estimate
(`lem:one-block-estimate`), and deducing the exact recurrence conditional on `BddAbove`.

## Main declarations

* `parseval_and_order_for_linear_comb_on_block`: Parseval identity, `HasInteractionOrderLE`, and
  `ℓ_p` lower bound for nondecreasing block-affine linear combinations.
* `one_block_estimate_of_bddAbove`: upper bound on each Blei block norm `Q_S` conditional on
  `BddAbove (bhIntRatios m q)` (`\label{lem:one-block-estimate}`).
* `exact_recursion_of_bddAbove`: exact recurrence conditional on `BddAbove (bhIntRatios m q)`.

## Source correspondence

* `DOC-20260820-WA0036_final_black_no_ref_thanks.tex`:
  `\label{lem:one-block-estimate}`, `\label{eq:QS-final}`, `\label{prop:exact-recursion}`,
  `\label{eq:exact-recursion}`.
-/

namespace Papers.arxiv_2608_05366

public section

noncomputable section

open Finset
open scoped BigOperators Papers.arxiv_2608_05366

/-! ### Block characters as cyclic characters and Parseval/BH reductions -/

private lemma blockChar_eq_cyclicChar_of_isBlockAffine {A : Type*} [Fintype A]
    {N q : ℕ} [NeZero q] {i : OrderedIndex A N q} (hi : IsBlockAffine i) :
    ∃ α : Fin N → ZMod q,
      (∀ x : Fin N → CyclicGroup q,
        (∏ r : A, cyclicEmbed x (i r)) = cyclicChar α x) ∧
      interactionOrder α ≤ Fintype.card A ∧
      ∀ (j : Fin N) (u : Fin (q - 1)),
        (∃ r : A, i r = some (j, u)) ↔
          ∃ hj : α j ≠ 0, nonZeroResidue (α j) hj = u := by
  classical
  have hi_aff := (isBlockAffine_iff i).mp hi
  let α : Fin N → ZMod q := fun j ↦
    if h : ∃ r : A, ∃ u : Fin (q - 1), i r = some (j, u) then
      (((h.choose_spec.choose.val + 1 : ℕ) : ZMod q))
    else 0
  have hmem : ∀ (j : Fin N) (u : Fin (q - 1)),
      (∃ r : A, i r = some (j, u)) ↔ ∃ hj : α j ≠ 0, nonZeroResidue (α j) hj = u := by
    intro j u
    constructor
    · rintro ⟨r, hr⟩
      have hex : ∃ r' : A, ∃ u' : Fin (q - 1), i r' = some (j, u') := ⟨r, u, hr⟩
      have hch : i hex.choose = some (j, hex.choose_spec.choose) := hex.choose_spec.choose_spec
      have hr_eq : hex.choose = r :=
        hi_aff hex.choose r (j, hex.choose_spec.choose) (j, u) hch hr rfl
      have hsome : some (j, hex.choose_spec.choose) = some (j, u) := by
        rw [← hch, hr_eq, hr]
      have hu_eq : hex.choose_spec.choose = u := congrArg Prod.snd (Option.some.inj hsome)
      have hαj : α j = (((u.val + 1 : ℕ) : ZMod q)) := by
        dsimp only [α]
        rw [dite_eq_left hex, hu_eq]
      have hlt : u.val + 1 < q := by
        have := u.isLt
        have hq0 : q ≠ 0 := NeZero.ne q
        omega
      have hval : (α j).val = u.val + 1 := by
        rw [hαj, ZMod.val_natCast_of_lt hlt]
      have hjne : α j ≠ 0 := by
        intro h0
        rw [h0, ZMod.val_zero] at hval
        omega
      refine ⟨hjne, ?_⟩
      ext
      rw [nonZeroResidue_def, hval]
      omega
    · rintro ⟨hj, rfl⟩
      by_cases hex : ∃ r : A, ∃ u' : Fin (q - 1), i r = some (j, u')
      · have hαj : α j = (((hex.choose_spec.choose.val + 1 : ℕ) : ZMod q)) := by
          dsimp only [α]; rw [dite_eq_left hex]
        have hlt : hex.choose_spec.choose.val + 1 < q := by
          have := hex.choose_spec.choose.isLt
          have hq0 : q ≠ 0 := NeZero.ne q
          omega
        have hval : (α j).val = hex.choose_spec.choose.val + 1 := by
          rw [hαj, ZMod.val_natCast_of_lt hlt]
        have hres : nonZeroResidue (α j) hj = hex.choose_spec.choose := by
          ext; rw [nonZeroResidue_def, hval]; omega
        rw [hres]
        exact ⟨hex.choose, hex.choose_spec.choose_spec⟩
      · exfalso
        apply hj
        dsimp only [α]
        rw [dite_eq_right hex]
  have hsupp_card : interactionOrder α ≤ Fintype.card A := by
    rw [interactionOrder_def]
    let fMap : charSupp α → A := fun j ↦
      (hmem j.1 (nonZeroResidue (α j.1) (mem_charSupp.mp j.2))).mpr
        ⟨mem_charSupp.mp j.2, rfl⟩ |>.choose
    have hfMap_inj : Function.Injective fMap := by
      intro j₁ j₂ heq
      have hspec₁ : i (fMap j₁) = some (j₁.1, nonZeroResidue (α j₁.1) (mem_charSupp.mp j₁.2)) :=
        ((hmem j₁.1 _).mpr ⟨mem_charSupp.mp j₁.2, rfl⟩).choose_spec
      have hspec₂ : i (fMap j₂) = some (j₂.1, nonZeroResidue (α j₂.1) (mem_charSupp.mp j₂.2)) :=
        ((hmem j₂.1 _).mpr ⟨mem_charSupp.mp j₂.2, rfl⟩).choose_spec
      rw [← heq, hspec₁, Option.some.injEq] at hspec₂
      exact Subtype.ext (congrArg Prod.fst hspec₂)
    calc (charSupp α).card = Fintype.card (charSupp α) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card A := Fintype.card_le_of_injective fMap hfMap_inj
  refine ⟨α, fun x ↦ ?_, hsupp_card, hmem⟩
  let S_supp := Finset.univ.filter (fun r : A ↦ i r ≠ none)
  have hprod_supp :
      (∏ r : A, cyclicEmbed x (i r)) = ∏ r ∈ S_supp, cyclicEmbed x (i r) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun r _ hnot ↦ ?_
    have hr : i r = none := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [hr, cyclicEmbed_none]
  have hchar_supp :
      cyclicChar α x = ∏ j ∈ charSupp α, toComplex (x j) ^ (α j).val := by
    rw [cyclicChar_def, charSupp_def]
    symm
    refine Finset.prod_subset (Finset.filter_subset _ Finset.univ) fun j _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    rw [hnot, ZMod.val_zero, pow_zero]
  rw [hprod_supp, hchar_supp]
  rcases Finset.eq_empty_or_nonempty S_supp with h_empty | ⟨r₀, hr₀⟩
  · rw [h_empty, Finset.prod_empty]
    have hsupp_empty : charSupp α = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨r, hr⟩ := (hmem j (nonZeroResidue (α j) (mem_charSupp.mp hj))).mpr
        ⟨mem_charSupp.mp hj, rfl⟩
      have hrmem : r ∈ S_supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩
      rw [h_empty] at hrmem
      exact Finset.notMem_empty r hrmem
    rw [hsupp_empty, Finset.prod_empty]
  · have hne₀ : i r₀ ≠ none := (Finset.mem_filter.mp hr₀).2
    obtain ⟨⟨j₀, _⟩, _⟩ := Option.ne_none_iff_exists'.mp hne₀
    let coord : A → Fin N := fun r ↦ Option.elim (i r) j₀ Prod.fst
    have hcoord_some : ∀ {r : A} {j : Fin N} {u : Fin (q - 1)},
        i r = some (j, u) → coord r = j := fun hr ↦ by
      simp [coord, hr]
    refine Finset.prod_bij (fun r _ ↦ coord r) ?_ ?_ ?_ ?_
    · intro r hr
      have hr_ne := (Finset.mem_filter.mp hr).2
      obtain ⟨⟨j, u⟩, hj⟩ := Option.ne_none_iff_exists'.mp hr_ne
      rw [hcoord_some hj, mem_charSupp]
      exact ((hmem j u).mp ⟨r, hj⟩).1
    · intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨⟨j₁, u₁⟩, h₁⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hr₁).2
      obtain ⟨⟨j₂, u₂⟩, h₂⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hr₂).2
      rw [hcoord_some h₁, hcoord_some h₂] at heq
      exact hi_aff r₁ r₂ (j₁, u₁) (j₂, u₂) h₁ h₂ heq
    · intro j hj
      obtain ⟨r, hr⟩ := (hmem j (nonZeroResidue (α j) (mem_charSupp.mp hj))).mpr
        ⟨mem_charSupp.mp hj, rfl⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩, hcoord_some hr⟩
    · intro r hr
      obtain ⟨⟨j, u⟩, hj⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hr).2
      have ⟨_, hu⟩ := (hmem j u).mp ⟨r, hj⟩
      rw [hj, hcoord_some hj, cyclicEmbed_some, ← hu, val_nonZeroResidue_add_one]

lemma isBlockAffine_of_combine_isBlockAffine {d N q : ℕ} (S : Finset (Fin d))
    {iS : OrderedIndex S N q} {jSc : OrderedIndex {r : Fin d // r ∉ S} N q}
    (haff : IsBlockAffine (combineOrderedIndex S iS jSc)) :
    IsBlockAffine iS ∧ IsBlockAffine jSc := by
  have haff' := (isBlockAffine_iff _).mp haff
  rw [isBlockAffine_iff, isBlockAffine_iff]
  refine ⟨fun r₁ r₂ p₁ p₂ h₁ h₂ hp ↦ ?_, fun r₁ r₂ p₁ p₂ h₁ h₂ hp ↦ ?_⟩
  · have h1' : combineOrderedIndex S iS jSc r₁.1 = some p₁ := by
      simp [combineOrderedIndex_def, r₁.2, h₁]
    have h2' : combineOrderedIndex S iS jSc r₂.1 = some p₂ := by
      simp [combineOrderedIndex_def, r₂.2, h₂]
    exact Subtype.ext (haff' r₁.1 r₂.1 p₁ p₂ h1' h2' hp)
  · have h1' : combineOrderedIndex S iS jSc r₁.1 = some p₁ := by
      simp [combineOrderedIndex_def, r₁.2, h₁]
    have h2' : combineOrderedIndex S iS jSc r₂.1 = some p₂ := by
      simp [combineOrderedIndex_def, r₂.2, h₂]
    exact Subtype.ext (haff' r₁.1 r₂.1 p₁ p₂ h1' h2' hp)

lemma isBlockAffine_of_twoBlockCoeff_ne_zero {d N q : ℕ} [NeZero q]
    {S : Finset (Fin d)} {f : (Fin N → CyclicGroup q) → ℂ}
    {iS : OrderedIndex S N q} {jSc : OrderedIndex {r : Fin d // r ∉ S} N q}
    (hne : twoBlockCoeff S f iS jSc ≠ 0) :
    IsBlockAffine iS ∧ IsBlockAffine jSc := by
  apply isBlockAffine_of_combine_isBlockAffine S
  by_contra hnot
  apply hne
  rw [twoBlockCoeff_def, orbitConstantCoeff_eq_zero_of_not_isBlockAffine f hnot, mul_zero]

private lemma prod_blockChar_injective_of_isNondecreasing {A : Type*} [LinearOrder A]
    [Finite A] {N q : ℕ} [NeZero q] {i₁ i₂ : OrderedIndex A N q}
    (hi₁ : IsNondecreasingIndex i₁) (hi₂ : IsNondecreasingIndex i₂)
    (haff₁ : IsBlockAffine i₁) (haff₂ : IsBlockAffine i₂)
    (α₁ α₂ : Fin N → ZMod q)
    (hmem₁ : ∀ (j : Fin N) (u : Fin (q - 1)),
      (∃ r : A, i₁ r = some (j, u)) ↔ ∃ hj : α₁ j ≠ 0, nonZeroResidue (α₁ j) hj = u)
    (hmem₂ : ∀ (j : Fin N) (u : Fin (q - 1)),
      (∃ r : A, i₂ r = some (j, u)) ↔ ∃ hj : α₂ j ≠ 0, nonZeroResidue (α₂ j) hj = u)
    (hα : α₁ = α₂) : i₁ = i₂ := by
  classical
  let _instF : Fintype A := Fintype.ofFinite A
  have hi₁' := (isNondecreasingIndex_iff i₁).mp hi₁
  have hi₂' := (isNondecreasingIndex_iff i₂).mp hi₂
  have haff₁' := (isBlockAffine_iff i₁).mp haff₁
  have haff₂' := (isBlockAffine_iff i₂).mp haff₂
  have hcode_eq : ∀ s : DecoratedSymbol N q,
      (Finset.univ.filter (fun r : A ↦ i₁ r = s)).card =
        (Finset.univ.filter (fun r : A ↦ i₂ r = s)).card := by
    intro s
    cases s with
    | none =>
      have hcard_ne : ∀ (i : OrderedIndex A N q)
          (haff : ∀ r₁ r₂ p₁ p₂, i r₁ = some p₁ → i r₂ = some p₂ → p₁.1 = p₂.1 → r₁ = r₂)
          (α : Fin N → ZMod q)
          (hmem : ∀ j u, (∃ r : A, i r = some (j, u)) ↔
            ∃ hj : α j ≠ 0, nonZeroResidue (α j) hj = u),
          (Finset.univ.filter (fun r : A ↦ i r ≠ none)).card = interactionOrder α := by
        intro i haff α hmem
        rw [interactionOrder_def]
        rcases Finset.eq_empty_or_nonempty (Finset.univ.filter (fun r : A ↦ i r ≠ none)) with
            h_empty | ⟨r₀, hr₀⟩
        · rw [h_empty, Finset.card_empty]
          symm
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj
          obtain ⟨r, hr⟩ := (hmem j (nonZeroResidue (α j) (mem_charSupp.mp hj))).mpr
            ⟨mem_charSupp.mp hj, rfl⟩
          have hm : r ∈ Finset.univ.filter (fun r : A ↦ i r ≠ none) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩
          rw [h_empty] at hm
          exact Finset.notMem_empty r hm
        · obtain ⟨⟨j₀, _⟩, _⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hr₀).2
          let coord : A → Fin N := fun r ↦ Option.elim (i r) j₀ Prod.fst
          have hcoord_some : ∀ {r : A} {j : Fin N} {u : Fin (q - 1)},
              i r = some (j, u) → coord r = j := fun hr ↦ by simp [coord, hr]
          refine Finset.card_bij (fun r _ ↦ coord r) ?_ ?_ ?_
          · intro r hr
            obtain ⟨⟨j, u⟩, hj⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hr).2
            rw [hcoord_some hj, mem_charSupp]
            exact ((hmem j u).mp ⟨r, hj⟩).1
          · intro r₁ hr₁ r₂ hr₂ heq
            obtain ⟨⟨j₁, u₁⟩, h₁⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hr₁).2
            obtain ⟨⟨j₂, u₂⟩, h₂⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hr₂).2
            rw [hcoord_some h₁, hcoord_some h₂] at heq
            exact haff r₁ r₂ (j₁, u₁) (j₂, u₂) h₁ h₂ heq
          · intro j hj
            obtain ⟨r, hr⟩ := (hmem j (nonZeroResidue (α j) (mem_charSupp.mp hj))).mpr
              ⟨mem_charSupp.mp hj, rfl⟩
            exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩, hcoord_some hr⟩
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun r : A ↦ i₁ r = none)
      have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun r : A ↦ i₂ r = none)
      have hc1 : (Finset.univ.filter (fun r : A ↦ ¬ i₁ r = none)).card = interactionOrder α₁ :=
        hcard_ne i₁ haff₁' α₁ hmem₁
      have hc2 : (Finset.univ.filter (fun r : A ↦ ¬ i₂ r = none)).card = interactionOrder α₂ :=
        hcard_ne i₂ haff₂' α₂ hmem₂
      rw [hc1] at h1
      rw [hc2, ← hα] at h2
      omega
    | some p =>
      rcases p with ⟨j, u⟩
      have hex₁ : (∃ r : A, i₁ r = some (j, u)) ↔ (∃ r : A, i₂ r = some (j, u)) := by
        rw [hmem₁ j u, hmem₂ j u, hα]
      have hc_le1 : (Finset.univ.filter (fun r : A ↦ i₁ r = some (j, u))).card ≤ 1 :=
        Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
          haff₁' r₁ r₂ (j, u) (j, u) (Finset.mem_filter.mp hr₁).2
            (Finset.mem_filter.mp hr₂).2 rfl
      have hc_le2 : (Finset.univ.filter (fun r : A ↦ i₂ r = some (j, u))).card ≤ 1 :=
        Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
          haff₂' r₁ r₂ (j, u) (j, u) (Finset.mem_filter.mp hr₁).2
            (Finset.mem_filter.mp hr₂).2 rfl
      by_cases hex : ∃ r : A, i₁ r = some (j, u)
      · have hex' : ∃ r : A, i₂ r = some (j, u) := hex₁.mp hex
        rcases hex with ⟨r₁, hr₁⟩
        rcases hex' with ⟨r₂, hr₂⟩
        have hpos1 : 0 < (Finset.univ.filter (fun r : A ↦ i₁ r = some (j, u))).card :=
          Finset.card_pos.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩⟩
        have hpos2 : 0 < (Finset.univ.filter (fun r : A ↦ i₂ r = some (j, u))).card :=
          Finset.card_pos.mpr ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂⟩⟩
        omega
      · have hnot' : ¬ ∃ r : A, i₂ r = some (j, u) := fun h ↦ hex (hex₁.mpr h)
        have h01 : (Finset.univ.filter (fun r : A ↦ i₁ r = some (j, u))).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ h ↦ hex ⟨r, h⟩)
        have h02 : (Finset.univ.filter (fun r : A ↦ i₂ r = some (j, u))).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ h ↦ hnot' ⟨r, h⟩)
        omega
  have hle_eq : ∀ x : ℕ,
      (Finset.univ.filter (fun r : A ↦ symbolCode (i₁ r) ≤ x)).card =
        (Finset.univ.filter (fun r : A ↦ symbolCode (i₂ r) ≤ x)).card := by
    intro x
    let Ssym := Finset.univ.filter (fun s : DecoratedSymbol N q ↦ symbolCode s ≤ x)
    have hsplit : ∀ i : OrderedIndex A N q,
        (Finset.univ.filter (fun r : A ↦ symbolCode (i r) ≤ x)).card =
          ∑ s ∈ Ssym, (Finset.univ.filter (fun r : A ↦ i r = s)).card := by
      intro i
      rw [← Finset.card_biUnion]
      · congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Ssym]
        constructor
        · intro hrx; exact ⟨i r, hrx, rfl⟩
        · rintro ⟨s, hs, rfl⟩; exact hs
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        rw [Finset.mem_filter] at hr₁ hr₂
        exact hne (hr₁.2.symm.trans hr₂.2)
    rw [hsplit i₁, hsplit i₂]
    exact Finset.sum_congr rfl fun s _ ↦ hcode_eq s
  let e : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  have hfin_eq : ∀ (i : OrderedIndex A N q), Monotone (fun r ↦ symbolCode (i r)) →
      ∀ (r : A) (x : ℕ),
      symbolCode (i r) ≤ x ↔
        (e.symm r).val < (Finset.univ.filter (fun k : A ↦ symbolCode (i k) ≤ x)).card := by
    intro i hi r x
    constructor
    · intro hrx
      have hsub : Finset.univ.filter (fun k : A ↦ (e.symm k).val < (e.symm r).val + 1) ⊆
          Finset.univ.filter (fun k : A ↦ symbolCode (i k) ≤ x) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hkr : e.symm k ≤ e.symm r := Fin.le_def.mpr (by omega)
        have hkr' : k ≤ r := by simpa using e.monotone hkr
        exact (hi hkr').trans hrx
      have hcard_lt :
          (Finset.univ.filter (fun k : A ↦ (e.symm k).val < (e.symm r).val + 1)).card =
            (e.symm r).val + 1 := by
        trans (Finset.range ((e.symm r).val + 1)).card
        · refine Finset.card_nbij (fun k ↦ (e.symm k).val) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk)
          · intro a _ b _ hab
            exact e.symm.injective (Fin.ext hab)
          · intro m hm
            rw [Finset.mem_coe, Finset.mem_range] at hm
            refine ⟨e ⟨m, by have := (e.symm r).isLt; omega⟩, Finset.mem_coe.mpr ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
              exact hm
            · simp [e.symm_apply_apply]
        · exact Finset.card_range _
      have hle := Finset.card_le_card hsub
      rw [hcard_lt] at hle
      omega
    · intro hlt
      by_contra hnot
      push Not at hnot
      have hsub : Finset.univ.filter (fun k : A ↦ symbolCode (i k) ≤ x) ⊆
          Finset.univ.filter (fun k : A ↦ (e.symm k).val < (e.symm r).val) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hge
        have hrk : e.symm r ≤ e.symm k := Fin.le_def.mpr (by omega)
        have hrk' : r ≤ k := by simpa using e.monotone hrk
        have hmono_rk : symbolCode (i r) ≤ symbolCode (i k) := hi hrk'
        exact Nat.not_le.mpr hnot (hmono_rk.trans hk)
      have hcard_lt :
          (Finset.univ.filter (fun k : A ↦ (e.symm k).val < (e.symm r).val)).card =
            (e.symm r).val := by
        trans (Finset.range (e.symm r).val).card
        · refine Finset.card_nbij (fun k ↦ (e.symm k).val) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk)
          · intro a _ b _ hab
            exact e.symm.injective (Fin.ext hab)
          · intro m hm
            rw [Finset.mem_coe, Finset.mem_range] at hm
            refine ⟨e ⟨m, by have := (e.symm r).isLt; omega⟩, Finset.mem_coe.mpr ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
              exact hm
            · simp [e.symm_apply_apply]
        · exact Finset.card_range _
      have hle := Finset.card_le_card hsub
      rw [hcard_lt] at hle
      omega
  funext r
  apply symbolCode_injective
  apply le_antisymm
  · rw [hfin_eq i₁ hi₁' r (symbolCode (i₂ r)), hle_eq (symbolCode (i₂ r)),
      ← hfin_eq i₂ hi₂' r (symbolCode (i₂ r))]
  · rw [hfin_eq i₂ hi₂' r (symbolCode (i₁ r)), ← hle_eq (symbolCode (i₁ r)),
      ← hfin_eq i₁ hi₁' r (symbolCode (i₁ r))]

/-- Parseval identity, interaction-order bound, and `ℓ_p` Fourier lower bound for linear
combinations of block characters indexed by nondecreasing block-affine tuples. -/
theorem parseval_and_order_for_linear_comb_on_block {A : Type*} [Fintype A] [LinearOrder A]
    [DecidableEq A] {N q : ℕ} [NeZero q]
    (c : {i : OrderedIndex A N q // IsNondecreasingIndex i} → ℂ)
    (hc : ∀ i, c i ≠ 0 → IsBlockAffine i.1) :
    let g : (Fin N → CyclicGroup q) → ℂ := fun y ↦
      ∑ i : {i : OrderedIndex A N q // IsNondecreasingIndex i},
        c i * ∏ r : A, cyclicEmbed y (i.1 r)
    HasInteractionOrderLE (Fintype.card A) g ∧
      cyclicExpectReal (fun y ↦ ‖g y‖ ^ 2) =
        ∑ i : {i : OrderedIndex A N q // IsNondecreasingIndex i}, ‖c i‖ ^ 2 ∧
      (∀ (p : ℝ), 0 < p →
        (∑ i : {i : OrderedIndex A N q // IsNondecreasingIndex i}, ‖c i‖ ^ p) ^ (1 / p) ≤
          fourierLpNorm p g) := by
  classical
  let αOf (i : {i : OrderedIndex A N q // IsNondecreasingIndex i}) : Fin N → ZMod q :=
    if h : IsBlockAffine i.1 then (blockChar_eq_cyclicChar_of_isBlockAffine h).choose else 0
  have hchar (i : {i : OrderedIndex A N q // IsNondecreasingIndex i}) (h : IsBlockAffine i.1) :
      (∀ y : Fin N → CyclicGroup q,
        (∏ r : A, cyclicEmbed y (i.1 r)) = cyclicChar (αOf i) y) ∧
      interactionOrder (αOf i) ≤ Fintype.card A ∧
      ∀ (j : Fin N) (u : Fin (q - 1)),
        (∃ r : A, i.1 r = some (j, u)) ↔
          ∃ hj : αOf i j ≠ 0, nonZeroResidue (αOf i j) hj = u := by
    dsimp only [αOf]
    rw [dite_eq_left h]
    exact (blockChar_eq_cyclicChar_of_isBlockAffine h).choose_spec
  have hinj : ∀ i₁ i₂, IsBlockAffine i₁.1 → IsBlockAffine i₂.1 → αOf i₁ = αOf i₂ → i₁ = i₂ := by
    intro i₁ i₂ h₁ h₂ hα
    exact Subtype.ext (prod_blockChar_injective_of_isNondecreasing i₁.2 i₂.2 h₁ h₂
      (αOf i₁) (αOf i₂) (hchar i₁ h₁).2.2 (hchar i₂ h₂).2.2 hα)
  let cF : (Fin N → ZMod q) → ℂ := fun β ↦
    if h : ∃ i, IsBlockAffine i.1 ∧ αOf i = β then c h.choose else 0
  have hg_eq : ∀ y : Fin N → CyclicGroup q,
      (∑ i : {i : OrderedIndex A N q // IsNondecreasingIndex i},
        c i * ∏ r : A, cyclicEmbed y (i.1 r)) =
      ∑ β : Fin N → ZMod q, cF β * cyclicChar β y := by
    intro y
    let affSet := Finset.univ.filter
      (fun i : {i : OrderedIndex A N q // IsNondecreasingIndex i} ↦ IsBlockAffine i.1)
    let imgSet := affSet.image αOf
    have hlhs : (∑ i : {i : OrderedIndex A N q // IsNondecreasingIndex i},
        c i * ∏ r : A, cyclicEmbed y (i.1 r)) =
        ∑ i ∈ affSet, c i * cyclicChar (αOf i) y := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : {i : OrderedIndex A N q // IsNondecreasingIndex i} ↦ IsBlockAffine i.1)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ IsBlockAffine i.1),
          c i * ∏ r : A, cyclicEmbed y (i.1 r) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : ¬ IsBlockAffine i.1 := (Finset.mem_filter.mp hi).2
        have hci : c i = 0 := by
          by_contra hne
          exact hnot (hc i hne)
        rw [hci, zero_mul]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(hchar i (Finset.mem_filter.mp hi).2).1 y]
    have hrhs : (∑ β : Fin N → ZMod q, cF β * cyclicChar β y) =
        ∑ β ∈ imgSet, cF β * cyclicChar β y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot ↦ ?_
      have hnot_ex : ¬ ∃ i, IsBlockAffine i.1 ∧ αOf i = β := by
        rintro ⟨i, hi, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      dsimp only [cF]
      rw [dite_eq_right hnot_ex, zero_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun i _ ↦ αOf i) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_image_of_mem αOf hi
    · intro i₁ hi₁ i₂ hi₂ heq
      exact hinj i₁ i₂ (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 heq
    · intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · intro i hi
      have hex : ∃ i', IsBlockAffine i'.1 ∧ αOf i' = αOf i :=
        ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      dsimp only [cF]
      rw [dite_eq_left hex]
      have hch_eq : hex.choose = i :=
        hinj hex.choose i hex.choose_spec.1 (Finset.mem_filter.mp hi).2 hex.choose_spec.2
      rw [hch_eq]
  have hcoeff : ∀ β : Fin N → ZMod q,
      fourierCoeff (fun y ↦ ∑ i, c i * ∏ r : A, cyclicEmbed y (i.1 r)) β = cF β := by
    intro β
    have hfun : (fun y ↦ ∑ i : {i : OrderedIndex A N q // IsNondecreasingIndex i},
        c i * ∏ r : A, cyclicEmbed y (i.1 r)) =
        fun y ↦ ∑ γ : Fin N → ZMod q, cF γ * cyclicChar γ y := funext hg_eq
    rw [hfun, fourierCoeff_linear_comb]
  refine ⟨?_, ?_, ?_⟩
  · rw [HasInteractionOrderLE_def]
    intro β hβ
    rw [hcoeff]
    by_cases hex : ∃ i, IsBlockAffine i.1 ∧ αOf i = β
    · exfalso
      rcases hex with ⟨i, hi, rfl⟩
      exact absurd (hchar i hi).2.1 (not_le.mpr hβ)
    · dsimp only [cF]; rw [dite_eq_right hex]
  · rw [parseval_cyclic]
    simp_rw [hcoeff]
    let affSet := Finset.univ.filter
      (fun i : {i : OrderedIndex A N q // IsNondecreasingIndex i} ↦ IsBlockAffine i.1)
    let imgSet := affSet.image αOf
    have hlhs : ∑ β : Fin N → ZMod q, ‖cF β‖ ^ 2 = ∑ β ∈ imgSet, ‖cF β‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot ↦ ?_
      have hnot_ex : ¬ ∃ i, IsBlockAffine i.1 ∧ αOf i = β := by
        rintro ⟨i, hi, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      dsimp only [cF]
      rw [dite_eq_right hnot_ex, norm_zero, zero_pow (by norm_num)]
    have hrhs : ∑ i : {i : OrderedIndex A N q // IsNondecreasingIndex i}, ‖c i‖ ^ 2 =
        ∑ i ∈ affSet, ‖c i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ ?_
      have hnot_aff : ¬ IsBlockAffine i.1 :=
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hci : c i = 0 := by
        by_contra hne
        exact hnot_aff (hc i hne)
      rw [hci, norm_zero, zero_pow (by norm_num)]
    rw [hlhs, hrhs]
    symm
    refine Finset.sum_bij (fun i _ ↦ αOf i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_image_of_mem αOf hi
    · intro i₁ hi₁ i₂ hi₂ heq
      exact hinj i₁ i₂ (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 heq
    · intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · intro i hi
      have hex : ∃ i', IsBlockAffine i'.1 ∧ αOf i' = αOf i :=
        ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      dsimp only [cF]
      rw [dite_eq_left hex]
      have hch_eq : hex.choose = i :=
        hinj hex.choose i hex.choose_spec.1 (Finset.mem_filter.mp hi).2 hex.choose_spec.2
      rw [hch_eq]
  · intro p hp
    rw [fourierLpNorm_def]
    simp_rw [hcoeff]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
    let affSet := Finset.univ.filter
      (fun i : {i : OrderedIndex A N q // IsNondecreasingIndex i} ↦ IsBlockAffine i.1)
    let imgSet := affSet.image αOf
    have hlhs : ∑ i : {i : OrderedIndex A N q // IsNondecreasingIndex i}, ‖c i‖ ^ p =
        ∑ i ∈ affSet, ‖c i‖ ^ p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ ?_
      have hnot_aff : ¬ IsBlockAffine i.1 :=
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hci : c i = 0 := by
        by_contra hne
        exact hnot_aff (hc i hne)
      rw [hci, norm_zero, Real.zero_rpow hp.ne']
    have hrhs_le : ∑ β ∈ imgSet, ‖cF β‖ ^ p ≤ ∑ β : Fin N → ZMod q, ‖cF β‖ ^ p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    refine le_trans ?_ hrhs_le
    rw [hlhs]
    refine le_of_eq ?_
    refine Finset.sum_bij (fun i _ ↦ αOf i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_image_of_mem αOf hi
    · intro i₁ hi₁ i₂ hi₂ heq
      exact hinj i₁ i₂ (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 heq
    · intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · intro i hi
      have hex : ∃ i', IsBlockAffine i'.1 ∧ αOf i' = αOf i :=
        ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      dsimp only [cF]
      rw [dite_eq_left hex]
      have hch_eq : hex.choose = i :=
        hinj hex.choose i hex.choose_spec.1 (Finset.mem_filter.mp hi).2 hex.choose_spec.2
      rw [hch_eq]

lemma cyclicLpNorm_sq_eq_cyclicExpectReal {N q : ℕ} [NeZero q]
    (g : (Fin N → CyclicGroup q) → ℂ) :
    cyclicLpNorm 2 g ^ 2 = cyclicExpectReal (fun y ↦ ‖g y‖ ^ 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) N
  have hnn : 0 ≤ cyclicExpectReal (fun x ↦ ‖g x‖ ^ (2 : ℝ)) := by
    rw [cyclicExpectReal_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le
  rw [cyclicLpNorm_def]
  simp only [Real.rpow_two] at hnn ⊢
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num

/-! ### Block estimate and conditional exact recurrence -/

private lemma symmMultilinearForm_split_perm {N q d m : ℕ} [NeZero q] (hmd : m ≤ d)
    (f : (Fin N → CyclicGroup q) → ℂ) (S : Finset (Fin d)) (hS : S.card = m)
    (x y : Fin N → CyclicGroup q) :
    symmMultilinearForm d f (fun r : Fin d ↦ if r ∈ S then cyclicEmbed x else cyclicEmbed y) =
      symmMultilinearForm d f
        (fun k : Fin d ↦ if k.val < m then cyclicEmbed x else cyclicEmbed y) := by
  classical
  let R : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ k.val < m)
  have hR_card : R.card = m := by
    trans (Finset.range m).card
    · refine Finset.card_nbij (fun k ↦ k.val) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      · intro a _ b _ h; exact Fin.ext h
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        exact ⟨⟨r, Nat.lt_of_lt_of_le hr hmd⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hr⟩), rfl⟩
    · exact Finset.card_range _
  have hc_compl : (Finset.univ \ S).card = (Finset.univ \ R).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_sdiff_of_subset (Finset.subset_univ R), hS, hR_card]
  let eS : S ≃ R := Fintype.equivOfCardEq (by simp [hS, hR_card])
  let eSc : ({k : Fin d // k ∈ Finset.univ \ S}) ≃
      ({k : Fin d // k ∈ Finset.univ \ R}) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc_compl)
  let τ : Equiv.Perm (Fin d) :=
    { toFun := fun k ↦ if hk : k ∈ S then (eS ⟨k, hk⟩).1 else
        (eSc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1
      invFun := fun k ↦ if hk : k ∈ R then (eS.symm ⟨k, hk⟩).1 else
        (eSc.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1
      left_inv := fun k ↦ by
        dsimp only
        by_cases hk : k ∈ S
        · rw [dite_eq_left hk, dite_eq_left (eS ⟨k, hk⟩).2]
          exact congrArg Subtype.val (eS.symm_apply_apply ⟨k, hk⟩)
        · have hnotR : (eSc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1 ∉ R :=
            (Finset.mem_sdiff.mp (eSc ⟨k, _⟩).2).2
          rw [dite_eq_right hk, dite_eq_right hnotR]
          exact congrArg Subtype.val
            (eSc.symm_apply_apply ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩)
      right_inv := fun k ↦ by
        dsimp only
        by_cases hk : k ∈ R
        · rw [dite_eq_left hk, dite_eq_left (eS.symm ⟨k, hk⟩).2]
          exact congrArg Subtype.val (eS.apply_symm_apply ⟨k, hk⟩)
        · have hnotS : (eSc.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1 ∉ S :=
            (Finset.mem_sdiff.mp (eSc.symm ⟨k, _⟩).2).2
          rw [dite_eq_right hk, dite_eq_right hnotS]
          exact congrArg Subtype.val
            (eSc.apply_symm_apply ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩) }
  rw [← symmMultilinearForm_symm d f _ τ.symm]
  congr 1
  ext k
  by_cases hk : k ∈ R
  · have hk_lt : k.val < m := (Finset.mem_filter.mp hk).2
    have hτ_mem : τ.symm k ∈ S := by
      dsimp [τ]; rw [dite_eq_left hk]; exact (eS.symm ⟨k, hk⟩).2
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ_mem h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)]
  · have hk_not : ¬ k.val < m := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hτ_not : τ.symm k ∉ S := by
      dsimp [τ]; rw [dite_eq_right hk]
      exact (Finset.mem_sdiff.mp (eSc.symm ⟨k, _⟩).2).2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hτ_not),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk_not)]

private def blockCharCombFn {N q d : ℕ} [NeZero q]
    (S : Finset (Fin d)) (f : (Fin N → CyclicGroup q) → ℂ)
    (iS : {i : OrderedIndex S N q // IsNondecreasingIndex i})
    (y : Fin N → CyclicGroup q) : ℂ :=
  ∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
    twoBlockCoeff S f iS.1 jSc.1 * ∏ r : {r : Fin d // r ∉ S}, cyclicEmbed y (jSc.1 r)

private def blockHalfEvalFn {N q d : ℕ}
    (S : Finset (Fin d)) (g : {i : OrderedIndex S N q // IsNondecreasingIndex i} → ℂ)
    (x : Fin N → CyclicGroup q) : ℂ :=
  ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
    g iS * ∏ r : S, cyclicEmbed x (iS.1 r)

private lemma one_block_pointwise_bound {N q d m : ℕ} [NeZero q] (hN : 1 ≤ N)
    (hm1 : 1 ≤ m) (hmd : m ≤ d) (hbdd : BddAbove (bhIntRatios m q))
    (S : Finset (Fin d)) (hS : S.card = m)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f)
    (y : Fin N → CyclicGroup q) :
    ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
        ‖blockCharCombFn S f iS y‖ ^ bhExponent m ≤
      (bhInt m q * polarizationConst d m * cyclicSupNorm f) ^ bhExponent m := by
  have hpm_pos : 0 < bhExponent m := bhExponent_pos hm1
  let c : {i : OrderedIndex S N q // IsNondecreasingIndex i} → ℂ := fun iS ↦
    blockCharCombFn S f iS y
  have hhy_eq : ∀ x : Fin N → CyclicGroup q,
      blockHalfEvalFn S c x = symmMultilinearForm d f
        (fun r : Fin d ↦ if r ∈ S then cyclicEmbed x else cyclicEmbed y) := by
    intro x
    rw [mixed_evaluation_identity S f x y]
    refine Finset.sum_congr rfl fun iS _ ↦ ?_
    dsimp only [blockHalfEvalFn, c, blockCharCombFn]
    rw [Finset.sum_mul, blockChar_def]
    refine Finset.sum_congr rfl fun jSc _ ↦ ?_
    rw [compBlockChar_def]
    ring
  have hhy_props := parseval_and_order_for_linear_comb_on_block
    (A := S) (N := N) (q := q) c (fun iS hne ↦ by
      by_contra hnot
      apply hne
      dsimp only [c, blockCharCombFn]
      refine Finset.sum_eq_zero fun jSc _ ↦ ?_
      have h0 : twoBlockCoeff S f iS.1 jSc.1 = 0 := by
        by_contra hne2
        exact hnot (isBlockAffine_of_twoBlockCoeff_ne_zero hne2).1
      rw [h0, zero_mul])
  change HasInteractionOrderLE (Fintype.card S) (blockHalfEvalFn S c) ∧
      cyclicExpectReal (fun x ↦ ‖blockHalfEvalFn S c x‖ ^ 2) =
        ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i}, ‖c iS‖ ^ 2 ∧
      (∀ (p : ℝ), 0 < p →
        (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i}, ‖c iS‖ ^ p) ^ (1 / p) ≤
          fourierLpNorm p (blockHalfEvalFn S c)) at hhy_props
  have hcard_S : Fintype.card S = m := by rw [Fintype.card_coe, hS]
  have hhy_ord : HasInteractionOrderLE m (blockHalfEvalFn S c) := hcard_S ▸ hhy_props.1
  have hlp_le : (∑ iS, ‖c iS‖ ^ bhExponent m) ^ (1 / bhExponent m) ≤
      fourierLpNorm (bhExponent m) (blockHalfEvalFn S c) :=
    hhy_props.2.2 (bhExponent m) hpm_pos
  have hbh := fourierLpNorm_le_bhInt_mul hm1 hN hbdd hhy_ord
  have hpol : cyclicSupNorm (blockHalfEvalFn S c) ≤ polarizationConst d m * cyclicSupNorm f := by
    rw [cyclicSupNorm_def]
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    rw [hhy_eq x, symmMultilinearForm_split_perm hmd f S hS x y]
    exact qary_mixed_polarization hmd hf x y
  have hBH_nn : 0 ≤ bhInt m q := by
    rw [bhInt_def]
    exact le_trans zero_le_one (le_csSup hbdd (one_mem_bhIntRatios hm1))
  have hcomb : (∑ iS, ‖c iS‖ ^ bhExponent m) ^ (1 / bhExponent m) ≤
      bhInt m q * polarizationConst d m * cyclicSupNorm f := by
    calc (∑ iS, ‖c iS‖ ^ bhExponent m) ^ (1 / bhExponent m)
        ≤ fourierLpNorm (bhExponent m) (blockHalfEvalFn S c) := hlp_le
      _ ≤ bhInt m q * cyclicSupNorm (blockHalfEvalFn S c) := hbh
      _ ≤ bhInt m q * (polarizationConst d m * cyclicSupNorm f) :=
          mul_le_mul_of_nonneg_left hpol hBH_nn
      _ = bhInt m q * polarizationConst d m * cyclicSupNorm f := by ring
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
    hcomb hpm_pos.le
  rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hpm_pos.ne', Real.rpow_one] at hrpow

private lemma block_char_comb_props {N q d m : ℕ} [NeZero q]
    (S : Finset (Fin d)) (hS : S.card = m)
    (f : (Fin N → CyclicGroup q) → ℂ)
    (iS : {i : OrderedIndex S N q // IsNondecreasingIndex i}) :
    HasInteractionOrderLE (d - m) (blockCharCombFn S f iS) ∧
      cyclicLpNorm 2 (blockCharCombFn S f iS) ^ 2 =
        ∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
          ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2 := by
  have hcard_Sc : Fintype.card {r : Fin d // r ∉ S} = d - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  have hp := parseval_and_order_for_linear_comb_on_block
    (A := {r : Fin d // r ∉ S}) (N := N) (q := q)
    (fun jSc ↦ twoBlockCoeff S f iS.1 jSc.1)
    (fun jSc hne ↦ (isBlockAffine_of_twoBlockCoeff_ne_zero hne).2)
  change HasInteractionOrderLE (Fintype.card {r : Fin d // r ∉ S}) (blockCharCombFn S f iS) ∧
      cyclicExpectReal (fun y ↦ ‖blockCharCombFn S f iS y‖ ^ 2) =
        ∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
          ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2 ∧
      _ at hp
  refine ⟨hcard_Sc ▸ hp.1, ?_⟩
  rw [cyclicLpNorm_sq_eq_cyclicExpectReal]
  exact hp.2.1

private lemma one_block_potts_iS_bound {N q d m : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hm2 : 2 ≤ m) (hmd : m < d)
    (S : Finset (Fin d)) (hS : S.card = m)
    (f : (Fin N → CyclicGroup q) → ℂ)
    (iS : {i : OrderedIndex S N q // IsNondecreasingIndex i}) :
    (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
        ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ (bhExponent m / 2) ≤
      ((((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ)))) ^ bhExponent m *
        cyclicExpectReal (fun y ↦ ‖blockCharCombFn S f iS y‖ ^ bhExponent m) := by
  have hm1 : 1 ≤ m := by omega
  have hpm_pos : 0 < bhExponent m := bhExponent_pos hm1
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
  have hF_nn : 0 ≤ (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) :=
    Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  obtain ⟨hg_ord, hg_l2sq⟩ := block_char_comb_props S hS f iS
  have hpotts := potts_recurrence_factor hq hm2 hmd hg_ord
  have hl2_nn : 0 ≤ cyclicLpNorm 2 (blockCharCombFn S f iS) := by
    rw [cyclicLpNorm_def, cyclicExpectReal_def]
    exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (by positivity)) _
  have hsum_nn : 0 ≤
      ∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
        ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt_eq :
      (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
        ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ ((1 : ℝ) / 2) =
        cyclicLpNorm 2 (blockCharCombFn S f iS) := by
    rw [← hg_l2sq, ← Real.rpow_natCast (cyclicLpNorm 2 (blockCharCombFn S f iS)) 2,
      ← Real.rpow_mul hl2_nn]
    norm_num
  have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _)
    (hsqrt_eq.symm ▸ hpotts) hpm_pos.le
  rw [← Real.rpow_mul hsum_nn] at hpow_le
  have hexp_eq : ((1 : ℝ) / 2) * bhExponent m = bhExponent m / 2 := by ring
  rw [hexp_eq] at hpow_le
  refine hpow_le.trans_eq ?_
  have hexp_nn : 0 ≤ cyclicExpectReal (fun y ↦ ‖blockCharCombFn S f iS y‖ ^ bhExponent m) := by
    rw [cyclicExpectReal_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by positivity)
  rw [cyclicLpNorm_def, Real.mul_rpow hF_nn (Real.rpow_nonneg hexp_nn _),
    ← Real.rpow_mul hexp_nn, one_div_mul_cancel hpm_pos.ne', Real.rpow_one]

/-- **Estimate of one block** (`\label{lem:one-block-estimate}`, `\label{eq:QS-final}`):
assuming `BddAbove (bhIntRatios m q)`, for `2 ≤ m < d`, `q ≥ 2`, `1 ≤ N`, `|S| = m`, and
`f ∈ V_{≤ d}(C_q^N)`,
`Q_S ≤ choose d m * ((m+1)/(m-1))^{γ_q (d - m)} * BH^{int}_{m,q} * A_{d,m} * ‖f‖_∞`. -/
theorem one_block_estimate_of_bddAbove {N q d m : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 1 ≤ N)
    (hm2 : 2 ≤ m) (hmd : m < d) (hbdd : BddAbove (bhIntRatios m q))
    (S : Finset (Fin d)) (hS : S.card = m)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f) :
    blockOrbitL2Norm m S f ≤
      (d.choose m : ℝ) *
        (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) *
        bhInt m q * polarizationConst d m * cyclicSupNorm f := by
  have hm1 : 1 ≤ m := by omega
  have hpm_pos : 0 < bhExponent m := bhExponent_pos hm1
  have hpol_nn : 0 ≤ polarizationConst d m := by
    rw [polarizationConst_def]
    exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  let Q₀ : ℝ :=
    (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
      (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
        ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ (bhExponent m / 2)) ^ (1 / bhExponent m)
  have hQS_le_Q₀ : blockOrbitL2Norm m S f ≤ (d.choose m : ℝ) * Q₀ := by
    rw [blockOrbitL2Norm_def]
    have hch_nn : (0 : ℝ) ≤ (d.choose m : ℝ) := Nat.cast_nonneg _
    have hsum_le :
        (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
          (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
            ‖orbitConstantCoeff d f (combineOrderedIndex S iS.1 jSc.1)‖ ^ 2) ^
            (bhExponent m / 2)) ≤
        ((d.choose m : ℝ) ^ bhExponent m) *
          ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
            (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
              ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ (bhExponent m / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun iS _ ↦ ?_
      have hinner :
          ∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
            ‖orbitConstantCoeff d f (combineOrderedIndex S iS.1 jSc.1)‖ ^ 2 ≤
          (d.choose m : ℝ) ^ 2 *
            ∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
              ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun jSc _ ↦ ?_
        have hb := norm_orbitConstantCoeff_le_choose_mul_twoBlockCoeff S hS f iS.1 jSc.1
        rw [← mul_pow]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (mul_nonneg hch_nn (norm_nonneg _))]
          exact hb)
      have hpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hinner (by positivity : 0 ≤ bhExponent m / 2)
      refine hpow.trans_eq ?_
      rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Real.rpow_natCast (d.choose m : ℝ) 2, ← Real.rpow_mul hch_nn]
      congr 2
      ring_nf
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      hsum_le (by positivity : 0 ≤ 1 / bhExponent m)
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hch_nn _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
      ← Real.rpow_mul hch_nn, mul_one_div_cancel hpm_pos.ne', Real.rpow_one]
  let F : ℝ := (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ)))
  have hF_nn : 0 ≤ F := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
    exact Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hFubini :
      Q₀ ≤ F * (bhInt m q * polarizationConst d m * cyclicSupNorm f) := by
    have hsum_iS :
        ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
          (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
            ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ (bhExponent m / 2) ≤
        F ^ bhExponent m *
          cyclicExpectReal (fun y ↦ ∑ iS, ‖blockCharCombFn S f iS y‖ ^ bhExponent m) := by
      have h1 :
          ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
            (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
              ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ (bhExponent m / 2) ≤
          ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
            F ^ bhExponent m *
              cyclicExpectReal (fun y ↦ ‖blockCharCombFn S f iS y‖ ^ bhExponent m) :=
        Finset.sum_le_sum fun iS _ ↦ one_block_potts_iS_bound hq hm2 hmd S hS f iS
      refine h1.trans_eq ?_
      rw [← Finset.mul_sum]
      congr 1
      simp only [cyclicExpectReal_def, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
    have hexp_pt :
        cyclicExpectReal (fun y ↦ ∑ iS, ‖blockCharCombFn S f iS y‖ ^ bhExponent m) ≤
          (bhInt m q * polarizationConst d m * cyclicSupNorm f) ^ bhExponent m := by
      rw [cyclicExpectReal_def]
      have hq_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) N
      rw [div_le_iff₀ hq_pos]
      have h1 :
          ∑ y : Fin N → CyclicGroup q,
            ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
              ‖blockCharCombFn S f iS y‖ ^ bhExponent m ≤
          ∑ _y : Fin N → CyclicGroup q,
            (bhInt m q * polarizationConst d m * cyclicSupNorm f) ^ bhExponent m :=
        Finset.sum_le_sum fun y _ ↦ one_block_pointwise_bound hN hm1 hmd.le hbdd S hS hf y
      refine h1.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        card_cyclicGroup, nsmul_eq_mul, mul_comm, Nat.cast_pow]
    have hBH_nn : 0 ≤ bhInt m q := by
      rw [bhInt_def]
      exact le_trans zero_le_one (le_csSup hbdd (one_mem_bhIntRatios hm1))
    have hB_nn : 0 ≤ bhInt m q * polarizationConst d m * cyclicSupNorm f :=
      mul_nonneg (mul_nonneg hBH_nn hpol_nn) (cyclicSupNorm_nonneg f)
    have hrhs_le :
        F ^ bhExponent m *
            cyclicExpectReal (fun y ↦ ∑ iS, ‖blockCharCombFn S f iS y‖ ^ bhExponent m) ≤
        (F * (bhInt m q * polarizationConst d m * cyclicSupNorm f)) ^ bhExponent m := by
      rw [Real.mul_rpow hF_nn hB_nn]
      exact mul_le_mul_of_nonneg_left hexp_pt (Real.rpow_nonneg hF_nn _)
    have hpow_Q₀ : (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
          (∑ jSc : {j : OrderedIndex {r : Fin d // r ∉ S} N q // IsNondecreasingIndex j},
            ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ (bhExponent m / 2)) ≤
        (F * (bhInt m q * polarizationConst d m * cyclicSupNorm f)) ^ bhExponent m :=
      hsum_iS.trans hrhs_le
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      hpow_Q₀ (by positivity : 0 ≤ 1 / bhExponent m)
    have hprod_nn : 0 ≤ F * (bhInt m q * polarizationConst d m * cyclicSupNorm f) :=
      mul_nonneg hF_nn hB_nn
    rwa [← Real.rpow_mul hprod_nn, mul_one_div_cancel hpm_pos.ne', Real.rpow_one] at hrpow
  calc blockOrbitL2Norm m S f
      ≤ (d.choose m : ℝ) * Q₀ := hQS_le_Q₀
    _ ≤ (d.choose m : ℝ) * (F * (bhInt m q * polarizationConst d m * cyclicSupNorm f)) :=
        mul_le_mul_of_nonneg_left hFubini (Nat.cast_nonneg _)
    _ = (d.choose m : ℝ) * F * bhInt m q * polarizationConst d m * cyclicSupNorm f := by ring

lemma exact_recursion_of_bddAbove {q d m : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hm2 : 2 ≤ m) (hmd : 2 * m ≤ d) (hbdd_m : BddAbove (bhIntRatios m q)) :
    BddAbove (bhIntRatios d q) ∧
      bhInt d q ≤
        bhInt m q * (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) *
          ((2 * d).choose (2 * m) : ℝ) := by
  have hm_lt_d : m < d := by omega
  have hm1 : 1 ≤ m := by omega
  have hd1 : 1 ≤ d := by omega
  have hpol_id := (qary_combinatorial_identity (d := d) (m := m) hm_lt_d.le).2
  let M : ℝ :=
    bhInt m q * (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) *
      ((2 * d).choose (2 * m) : ℝ)
  have hbound : ∀ {N : ℕ} (f : (Fin N → CyclicGroup q) → ℂ),
      1 ≤ N → HasInteractionOrderLE d f →
        fourierLpNorm (bhExponent d) f ≤ M * cyclicSupNorm f := by
    intro N f hN hf
    have hblei := blei_reduction_recurrence hm1 hm_lt_d.le hf
    let Bsets : Finset (Finset (Fin d)) := Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = m)
    have hBsets_card : Bsets.card = d.choose m := by
      have heq : Bsets = Finset.powersetCard m Finset.univ := by
        ext S; simp [Bsets, Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hch_pos : (0 : ℝ) < d.choose m := Nat.cast_pos.mpr (Nat.choose_pos hm_lt_d.le)
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
    have hBH_nn : 0 ≤ bhInt m q := by
      rw [bhInt_def]
      exact le_trans zero_le_one (le_csSup hbdd_m (one_mem_bhIntRatios hm1))
    have hF_nn : 0 ≤ (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) :=
      Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    have hpol_nn : 0 ≤ polarizationConst d m := by
      rw [polarizationConst_def]
      exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    let B_S : ℝ :=
      (d.choose m : ℝ) *
        (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) *
        bhInt m q * polarizationConst d m * cyclicSupNorm f
    have hB_S_eq : B_S = M * cyclicSupNorm f := by
      dsimp only [B_S, M]
      rw [hpol_id]
      have hdm : (d.choose m : ℝ) ≠ 0 := hch_pos.ne'
      field_simp [hdm]
    have hB_S_nn : 0 ≤ B_S := by
      dsimp only [B_S]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hF_nn) hBH_nn)
        hpol_nn) (cyclicSupNorm_nonneg f)
    have hprod_le : ∏ S ∈ Bsets, blockOrbitL2Norm m S f ≤ B_S ^ Bsets.card := by
      calc ∏ S ∈ Bsets, blockOrbitL2Norm m S f
          ≤ ∏ _S ∈ Bsets, B_S :=
            Finset.prod_le_prod₀ (fun S _ ↦ blockOrbitL2Norm_nonneg m S f) fun S hS ↦
              one_block_estimate_of_bddAbove hq hN hm2 hm_lt_d hbdd_m S
                (Finset.mem_filter.mp hS).2 hf
        _ = B_S ^ Bsets.card := Finset.prod_const _
    refine hblei.trans ?_
    have hrpow := Real.rpow_le_rpow (Finset.prod_nonneg fun S _ ↦ blockOrbitL2Norm_nonneg m S f)
      hprod_le (by positivity : 0 ≤ 1 / (d.choose m : ℝ))
    refine hrpow.trans_eq ?_
    rw [hBsets_card, ← Real.rpow_natCast B_S (d.choose m), ← Real.rpow_mul hB_S_nn,
      mul_one_div_cancel hch_pos.ne', Real.rpow_one, hB_S_eq]
  have hbdd_d : BddAbove (bhIntRatios d q) := by
    refine ⟨M, ?_⟩
    intro C hC
    rcases (mem_bhIntRatios_iff).mp hC with ⟨N, f, hN, hf0, hf, rfl⟩
    have hsup_pos : 0 < cyclicSupNorm f :=
      lt_of_le_of_ne (cyclicSupNorm_nonneg f) (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
    exact (div_le_iff₀ hsup_pos).mpr (hbound f hN hf)
  refine ⟨hbdd_d, ?_⟩
  rw [bhInt_def]
  exact csSup_le ⟨1, one_mem_bhIntRatios hd1⟩ (fun C hC ↦ by
    rcases (mem_bhIntRatios_iff).mp hC with ⟨N, f, hN, hf0, hf, rfl⟩
    have hsup_pos : 0 < cyclicSupNorm f :=
      lt_of_le_of_ne (cyclicSupNorm_nonneg f) (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
    exact (div_le_iff₀ hsup_pos).mpr (hbound f hN hf))

end

end

end Papers.arxiv_2608_05366
