module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07547.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Substitution-Ball Intersection Cardinalities and Closed-Form Polynomials

This module formalizes Lemma 1 and the $s = 2$ closed-form polynomials
and monotonicity inequalities (Eqs. (4)–(5), `\label{xxx-SBN}` and `\label{xxp-case2}`) from
Section II.A of Wentu Song, Kui Cai, and Tony Q. S. Quek, *On the Sequence Reconstruction Problem
for the Single-Deletion Two-Substitution Channel*, `arXiv:2601.07547v2`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2601_07547.lem_sub_int_size_of_le`,
  `Papers.arxiv_2601_07547.lem_sub_int_size_of_gt`,
  `Papers.arxiv_2601_07547.lem_sub_int_size`,
  `Papers.arxiv_2601_07547.card_subBallInter_eq_xi`:
  exact cardinality of $B^{\mathrm{S}}_s(\bm u, \bm u')$ in terms of $d = d_{\mathrm{H}}(\bm u,
  \bm u')$.
* `Papers.arxiv_2601_07547.xi0_two_sub_one_mul_two`,
  `Papers.arxiv_2601_07547.xi_one_two_int`, `Papers.arxiv_2601_07547.xi_two_two_int`,
  `Papers.arxiv_2601_07547.xi_three_two`, `Papers.arxiv_2601_07547.xi_four_two`:
  closed-form polynomials for $\xi^{q,n-1}_{0,2}$ and $\xi^{q,n-1}_{d,2}$ ($d \in \{1,2,3,4\}$)
  together with binary specializations and strict monotonicity for $n > 3$.

## Source correspondence

* Section II.A, Lemma 1 (`\label{lem-sub-int-size}`, lines 334–378):
  `lem_sub_int_size_of_le`, `subBallInter_eq_empty_of_gt`, `lem_sub_int_size_of_gt`,
  `lem_sub_int_size`, `card_subBallInter_eq_xi`.
* Section II.A, Eqs. (4)–(5) (`\label{xxx-SBN}`, lines 396–417):
  `xi0_two_mul_two`, `xi0_two_sub_one_mul_two`, `xi_one_two_eq`, `xi_one_two_int`, `xi_one_two`,
  `xi_two_two_eq`, `xi_two_two_int`, `xi_two_two`, `xi_three_two`, `xi_four_two`,
  `xi_two_one_two`, `xi_two_two_two`, `xi_two_three_two`, `xi_two_four_two`,
  `xi_one_two_lt_xi0`, `xi_two_two_lt_xi_one_two`, `xi_two_two_le_xi_one_two`,
  `xi_three_two_lt_xi_two_two`, `xi_three_two_le_xi_two_two`, `xi_four_two_lt_xi_three_two`,
  `xi_four_two_le_xi_three_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Lemma 1: Cardinality of Substitution-Ball Intersections -/

private noncomputable def subInterFiber {n q : ℕ} (u u' : Fin n → Fin q)
    (A₁ A₂ A₃ : Finset (Fin n)) : Finset (Fin n → Fin q) :=
  Fintype.piFinset fun l : Fin n ↦
    if l ∈ A₁ then {u l}
    else if l ∈ A₂ then {u' l}
    else if l ∈ diffSupp u u' then (Finset.univ.erase (u' l)).erase (u l)
    else if l ∈ A₃ then Finset.univ.erase (u l)
    else {u l}

private lemma mem_subInterFiber_iff {n q : ℕ} {u u' : Fin n → Fin q}
    {A₁ A₂ A₃ : Finset (Fin n)} (hA₁ : A₁ ⊆ diffSupp u u')
    (hA₂ : A₂ ⊆ diffSupp u u' \ A₁) (hA₃ : A₃ ⊆ (diffSupp u u')ᶜ)
    (v : Fin n → Fin q) :
    v ∈ subInterFiber u u' A₁ A₂ A₃ ↔
      (diffSupp u u').filter (fun l ↦ v l = u l) = A₁ ∧
        (diffSupp u u').filter (fun l ↦ v l = u' l) = A₂ ∧
        (diffSupp u u')ᶜ.filter (fun l ↦ v l ≠ u l) = A₃ := by
  rw [subInterFiber, Fintype.mem_piFinset]
  constructor
  · intro hv
    refine ⟨?_, ?_, ?_⟩
    · ext l; rw [Finset.mem_filter]
      by_cases hlS : l ∈ diffSupp u u'
      · simp only [hlS, true_and]
        have hvl := hv l; have hne : u l ≠ u' l := mem_diffSupp.mp hlS
        by_cases h1 : l ∈ A₁
        · simp only [h1, ↓reduceIte, Finset.mem_singleton] at hvl; simp [h1, hvl]
        · by_cases h2 : l ∈ A₂
          · simp only [h1, ↓reduceIte, h2, Finset.mem_singleton] at hvl; simp [h1, hvl, hne.symm]
          · simp only [h1, ↓reduceIte, h2, hlS, Finset.mem_erase, ne_eq] at hvl; simp [h1, hvl.1]
      · simp only [hlS, false_and, false_iff]; exact fun h1 ↦ hlS (hA₁ h1)
    · ext l; rw [Finset.mem_filter]
      by_cases hlS : l ∈ diffSupp u u'
      · simp only [hlS, true_and]
        have hvl := hv l; have hne : u l ≠ u' l := mem_diffSupp.mp hlS
        by_cases h1 : l ∈ A₁
        · have hnot2 : l ∉ A₂ := fun h2 ↦ (Finset.mem_sdiff.mp (hA₂ h2)).2 h1
          simp only [h1, ↓reduceIte, Finset.mem_singleton] at hvl; simp [hnot2, hvl, hne]
        · by_cases h2 : l ∈ A₂
          · simp only [h1, ↓reduceIte, h2, Finset.mem_singleton] at hvl; simp [h2, hvl]
          · simp only [h1, ↓reduceIte, h2, hlS, Finset.mem_erase, ne_eq] at hvl; simp [h2, hvl.2.1]
      · simp only [hlS, false_and, false_iff]
        exact fun h2 ↦ hlS (Finset.mem_sdiff.mp (hA₂ h2)).1
    · ext l; rw [Finset.mem_filter, Finset.mem_compl]
      by_cases hlS : l ∈ diffSupp u u'
      · simp only [hlS, not_true_eq_false, false_and, false_iff]
        exact fun h3 ↦ (Finset.mem_compl.mp (hA₃ h3)) hlS
      · simp only [hlS, not_false_eq_true, true_and]
        have hvl := hv l
        have hnot1 : l ∉ A₁ := fun h1 ↦ hlS (hA₁ h1)
        have hnot2 : l ∉ A₂ := fun h2 ↦ hlS (Finset.mem_sdiff.mp (hA₂ h2)).1
        by_cases h3 : l ∈ A₃
        · simp only [hnot1, ↓reduceIte, hnot2, hlS, h3, Finset.mem_erase, ne_eq,
            Finset.mem_univ, and_true] at hvl; simp [h3, hvl]
        · simp only [hnot1, ↓reduceIte, hnot2, hlS, h3, Finset.mem_singleton] at hvl
          simp [h3, hvl]
  · rintro ⟨rfl, rfl, rfl⟩ l
    by_cases h1 : l ∈ (diffSupp u u').filter (fun l ↦ v l = u l)
    · simp only [h1, ↓reduceIte, Finset.mem_singleton]; exact (Finset.mem_filter.mp h1).2
    · simp only [h1, ↓reduceIte]
      by_cases h2 : l ∈ (diffSupp u u').filter (fun l ↦ v l = u' l)
      · simp only [h2, ↓reduceIte, Finset.mem_singleton]; exact (Finset.mem_filter.mp h2).2
      · simp only [h2, ↓reduceIte]
        by_cases hlS : l ∈ diffSupp u u'
        · simp only [hlS, ↓reduceIte, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
          simp only [Finset.mem_filter, hlS, true_and] at h1 h2; exact ⟨h1, h2⟩
        · simp only [hlS, ↓reduceIte]
          by_cases h3 : l ∈ (diffSupp u u')ᶜ.filter (fun l ↦ v l ≠ u l)
          · simp only [h3, ↓reduceIte, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
            exact (Finset.mem_filter.mp h3).2
          · simp only [h3, ↓reduceIte, Finset.mem_singleton]
            simp only [Finset.mem_filter, Finset.mem_compl, hlS, not_false_eq_true,
              true_and, not_ne_iff] at h3; exact h3

private lemma hammingDist_of_mem_subInterFiber {n q : ℕ} {u u' : Fin n → Fin q}
    {A₁ A₂ A₃ : Finset (Fin n)} (hA₁ : A₁ ⊆ diffSupp u u')
    (hA₂ : A₂ ⊆ diffSupp u u' \ A₁) (hA₃ : A₃ ⊆ (diffSupp u u')ᶜ)
    {v : Fin n → Fin q} (hv : v ∈ subInterFiber u u' A₁ A₂ A₃) :
    hammingDist u v = (diffSupp u u').card - A₁.card + A₃.card ∧
      hammingDist u' v = (diffSupp u u').card - A₂.card + A₃.card := by
  obtain ⟨hD₁, hD₂, hD₃⟩ := (mem_subInterFiber_iff hA₁ hA₂ hA₃ v).mp hv
  have hA₂_sub : A₂ ⊆ diffSupp u u' := hA₂.trans Finset.sdiff_subset
  constructor
  · have heq : Finset.univ.filter (fun l ↦ u l ≠ v l) = (diffSupp u u' \ A₁) ∪ A₃ := by
      ext l; rw [← hD₁, ← hD₃]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_compl, ne_comm (a := u l)]; tauto
    rw [hammingDist, heq, Finset.card_union_of_disjoint, Finset.card_sdiff_of_subset hA₁]
    exact Finset.disjoint_left.mpr fun l hl1 hl2 ↦
      (Finset.mem_compl.mp (hA₃ hl2)) (Finset.mem_sdiff.mp hl1).1
  · have heq : Finset.univ.filter (fun l ↦ u' l ≠ v l) = (diffSupp u u' \ A₂) ∪ A₃ := by
      ext l; rw [← hD₂, ← hD₃]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_compl, mem_diffSupp, not_ne_iff]
      by_cases hl : u l = u' l <;> simp [hl, ne_comm]
    rw [hammingDist, heq, Finset.card_union_of_disjoint, Finset.card_sdiff_of_subset hA₂_sub]
    exact Finset.disjoint_left.mpr fun l hl1 hl2 ↦
      (Finset.mem_compl.mp (hA₃ hl2)) (Finset.mem_sdiff.mp hl1).1

private lemma card_subInterFiber {n q : ℕ} {u u' : Fin n → Fin q}
    {A₁ A₂ A₃ : Finset (Fin n)} (hA₁ : A₁ ⊆ diffSupp u u')
    (hA₂ : A₂ ⊆ diffSupp u u' \ A₁) (hA₃ : A₃ ⊆ (diffSupp u u')ᶜ) :
    (subInterFiber u u' A₁ A₂ A₃).card =
      (q - 2) ^ ((diffSupp u u').card - A₁.card - A₂.card) * (q - 1) ^ A₃.card := by
  rw [subInterFiber, Fintype.card_piFinset]
  let R := (diffSupp u u' \ A₁) \ A₂
  have hfactor : ∀ l : Fin n,
      (if l ∈ A₁ then ({u l} : Finset (Fin q))
        else if l ∈ A₂ then {u' l}
        else if l ∈ diffSupp u u' then (Finset.univ.erase (u' l)).erase (u l)
        else if l ∈ A₃ then Finset.univ.erase (u l)
        else {u l}).card =
      (if l ∈ R then q - 2 else 1) * (if l ∈ A₃ then q - 1 else 1) := by
    intro l
    by_cases h1 : l ∈ A₁
    · have hnotR : l ∉ R := fun hR ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR).1).2 h1
      have hnot3 : l ∉ A₃ := fun h3 ↦ (Finset.mem_compl.mp (hA₃ h3)) (hA₁ h1)
      simp [h1, hnotR, hnot3]
    · by_cases h2 : l ∈ A₂
      · have hnotR : l ∉ R := fun hR ↦ (Finset.mem_sdiff.mp hR).2 h2
        have hnot3 : l ∉ A₃ := fun h3 ↦
          (Finset.mem_compl.mp (hA₃ h3)) (Finset.mem_sdiff.mp (hA₂ h2)).1
        simp [h1, h2, hnotR, hnot3]
      · by_cases hlS : l ∈ diffSupp u u'
        · have hR : l ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hlS, h1⟩, h2⟩
          have hnot3 : l ∉ A₃ := fun h3 ↦ (Finset.mem_compl.mp (hA₃ h3)) hlS
          have hmem_er : u l ∈ (Finset.univ : Finset (Fin q)).erase (u' l) :=
            Finset.mem_erase.mpr ⟨mem_diffSupp.mp hlS, Finset.mem_univ _⟩
          simp only [h1, ↓reduceIte, h2, hlS, hR, hnot3, mul_one]
          rw [Finset.card_erase_of_mem hmem_er,
            Finset.card_erase_of_mem (Finset.mem_univ (u' l)),
            Finset.card_univ, Fintype.card_fin]; omega
        · have hnotR : l ∉ R := fun hR ↦ hlS (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR).1).1
          by_cases h3 : l ∈ A₃
          · simp only [h1, ↓reduceIte, h2, hlS, h3, hnotR, one_mul]
            rw [Finset.card_erase_of_mem (Finset.mem_univ (u l)),
              Finset.card_univ, Fintype.card_fin]
          · simp [h1, h2, hlS, h3, hnotR]
  rw [Finset.prod_congr rfl fun l _ ↦ hfactor l, Finset.prod_mul_distrib]
  simp_rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  rw [show R.card = (diffSupp u u').card - A₁.card - A₂.card by
    rw [Finset.card_sdiff_of_subset hA₂, Finset.card_sdiff_of_subset hA₁]]

private noncomputable def subInterLayer {n q : ℕ} (u u' : Fin n → Fin q) (s i j : ℕ) :
    Finset (Fin n → Fin q) :=
  let S := diffSupp u u'
  (S.powersetCard i).biUnion fun A₁ ↦
    ((S \ A₁).powersetCard j).biUnion fun A₂ ↦
      (Finset.range (s + min i j - S.card + 1)).biUnion fun k ↦
        (Sᶜ.powersetCard k).biUnion fun A₃ ↦
          subInterFiber u u' A₁ A₂ A₃

private lemma mem_subInterLayer_iff {n q : ℕ} (u u' : Fin n → Fin q) (s i j : ℕ)
    (v : Fin n → Fin q) :
    v ∈ subInterLayer u u' s i j ↔
      ((diffSupp u u').filter (fun l ↦ v l = u l)).card = i ∧
        ((diffSupp u u').filter (fun l ↦ v l = u' l)).card = j ∧
        ((diffSupp u u')ᶜ.filter (fun l ↦ v l ≠ u l)).card ≤
          s + min i j - (diffSupp u u').card := by
  let S := diffSupp u u'
  let D₁ := S.filter (fun l ↦ v l = u l)
  let D₂ := S.filter (fun l ↦ v l = u' l)
  let D₃ := Sᶜ.filter (fun l ↦ v l ≠ u l)
  have hD₁ : D₁ ⊆ S := Finset.filter_subset _ _
  have hD₂ : D₂ ⊆ S \ D₁ := fun l hl ↦ by
    rw [Finset.mem_filter] at hl; rw [Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨hl.1, fun h1 ↦ (mem_diffSupp.mp hl.1) (h1.2.symm.trans hl.2)⟩
  have hD₃ : D₃ ⊆ Sᶜ := Finset.filter_subset _ _
  simp only [subInterLayer, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨A₁, ⟨hA₁, hA₁c⟩, A₂, ⟨hA₂, hA₂c⟩, k, hk, A₃, ⟨hA₃, hA₃c⟩, hv⟩
    obtain ⟨rfl, rfl, rfl⟩ := (mem_subInterFiber_iff hA₁ hA₂ hA₃ v).mp hv
    exact ⟨hA₁c, hA₂c, hA₃c.trans_le hk⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨D₁, ⟨hD₁, h1⟩, D₂, ⟨hD₂, h2⟩, D₃.card, h3, D₃, ⟨hD₃, rfl⟩,
      (mem_subInterFiber_iff hD₁ hD₂ hD₃ v).mpr ⟨rfl, rfl, rfl⟩⟩

private lemma card_subInterLayer {n q : ℕ} (u u' : Fin n → Fin q) (s i j : ℕ) :
    (subInterLayer u u' s i j).card =
      (diffSupp u u').card.choose i * ((diffSupp u u').card - i).choose j *
        eta q n (diffSupp u u').card s i j := by
  let S := diffSupp u u'
  let d := S.card
  have hSc : Sᶜ.card = n - d := by rw [Finset.card_compl, Fintype.card_fin]
  rw [subInterLayer, Finset.card_biUnion]
  · have hA₁ : ∀ A₁ ∈ S.powersetCard i,
        (((S \ A₁).powersetCard j).biUnion fun A₂ ↦
          (Finset.range (s + min i j - d + 1)).biUnion fun k ↦
            (Sᶜ.powersetCard k).biUnion fun A₃ ↦ subInterFiber u u' A₁ A₂ A₃).card =
          (d - i).choose j * eta q n d s i j := by
      intro A₁ hA₁_mem
      obtain ⟨hA₁_sub, hA₁_card⟩ := Finset.mem_powersetCard.mp hA₁_mem
      rw [Finset.card_biUnion]
      · have hA₂ : ∀ A₂ ∈ (S \ A₁).powersetCard j,
            ((Finset.range (s + min i j - d + 1)).biUnion fun k ↦
              (Sᶜ.powersetCard k).biUnion fun A₃ ↦ subInterFiber u u' A₁ A₂ A₃).card =
              eta q n d s i j := by
          intro A₂ hA₂_mem
          obtain ⟨hA₂_sub, hA₂_card⟩ := Finset.mem_powersetCard.mp hA₂_mem
          rw [Finset.card_biUnion]
          · have hk : ∀ k ∈ Finset.range (s + min i j - d + 1),
                ((Sᶜ.powersetCard k).biUnion fun A₃ ↦ subInterFiber u u' A₁ A₂ A₃).card =
                (q - 2) ^ (d - i - j) * ((n - d).choose k * (q - 1) ^ k) := by
              intro k _
              rw [Finset.card_biUnion]
              · have hA₃ : ∀ A₃ ∈ Sᶜ.powersetCard k,
                    (subInterFiber u u' A₁ A₂ A₃).card = (q - 2) ^ (d - i - j) * (q - 1) ^ k := by
                  intro A₃ hA₃_mem
                  obtain ⟨hA₃_sub, hA₃_card⟩ := Finset.mem_powersetCard.mp hA₃_mem
                  rw [card_subInterFiber hA₁_sub hA₂_sub hA₃_sub, hA₁_card, hA₂_card, hA₃_card]
                rw [Finset.sum_congr rfl hA₃, Finset.sum_const, Finset.card_powersetCard,
                  hSc, smul_eq_mul]; ring
              · intro A₃ hA₃ B₃ hB₃ hne
                obtain ⟨hA₃_sub, _⟩ := Finset.mem_powersetCard.mp hA₃
                obtain ⟨hB₃_sub, _⟩ := Finset.mem_powersetCard.mp hB₃
                refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
                exact (((mem_subInterFiber_iff hA₁_sub hA₂_sub hA₃_sub v).mp hv1).2.2).symm.trans
                  (((mem_subInterFiber_iff hA₁_sub hA₂_sub hB₃_sub v).mp hv2).2.2)
            rw [Finset.sum_congr rfl hk, ← Finset.mul_sum, eta_def]
          · intro k₁ _ k₂ _ hne
            refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
            simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at hv1 hv2
            rcases hv1 with ⟨A₃, ⟨hA₃_sub, hA₃_card⟩, hv1⟩
            rcases hv2 with ⟨B₃, ⟨hB₃_sub, hB₃_card⟩, hv2⟩
            have h1 := ((mem_subInterFiber_iff hA₁_sub hA₂_sub hA₃_sub v).mp hv1).2.2
            have h2 := ((mem_subInterFiber_iff hA₁_sub hA₂_sub hB₃_sub v).mp hv2).2.2
            rw [← hA₃_card, ← h1, h2, hB₃_card]
        rw [Finset.sum_congr rfl hA₂, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset hA₁_sub, hA₁_card, smul_eq_mul]
      · intro A₂ hA₂ B₂ hB₂ hne
        obtain ⟨hA₂_sub, _⟩ := Finset.mem_powersetCard.mp hA₂
        obtain ⟨hB₂_sub, _⟩ := Finset.mem_powersetCard.mp hB₂
        refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at hv1 hv2
        rcases hv1 with ⟨_, _, A₃, ⟨hA₃_sub, _⟩, hv1⟩
        rcases hv2 with ⟨_, _, B₃, ⟨hB₃_sub, _⟩, hv2⟩
        exact (((mem_subInterFiber_iff hA₁_sub hA₂_sub hA₃_sub v).mp hv1).2.1).symm.trans
          (((mem_subInterFiber_iff hA₁_sub hB₂_sub hB₃_sub v).mp hv2).2.1)
    rw [Finset.sum_congr rfl hA₁, Finset.sum_const, Finset.card_powersetCard,
      smul_eq_mul, mul_assoc]
  · intro A₁ hA₁ B₁ hB₁ hne
    obtain ⟨hA₁_sub, _⟩ := Finset.mem_powersetCard.mp hA₁
    obtain ⟨hB₁_sub, _⟩ := Finset.mem_powersetCard.mp hB₁
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at hv1 hv2
    rcases hv1 with ⟨A₂, ⟨hA₂_sub, _⟩, _, _, A₃, ⟨hA₃_sub, _⟩, hv1⟩
    rcases hv2 with ⟨B₂, ⟨hB₂_sub, _⟩, _, _, B₃, ⟨hB₃_sub, _⟩, hv2⟩
    exact (((mem_subInterFiber_iff hA₁_sub hA₂_sub hA₃_sub v).mp hv1).1).symm.trans
      (((mem_subInterFiber_iff hB₁_sub hB₂_sub hB₃_sub v).mp hv2).1)

/-- When $1 \le d_{\mathrm{H}}(\bm u, \bm u') = d \le 2s$, the intersection of the
$s$-substitution balls around $\bm u$ and $\bm u'$ has exact cardinality $\xi^{q,n}_{d,s}$. -/
theorem lem_sub_int_size_of_le {n q : ℕ} {u u' : Fin n → Fin q} {d s : ℕ}
    (hd : hammingDist u u' = d) (hd1 : 1 ≤ d) (hds : d ≤ 2 * s) :
    (subBallInter s u u').card = xi q n d s := by
  have hScard : (diffSupp u u').card = d := (card_diffSupp_eq_hammingDist u u').trans hd
  have hpart_mem : ∀ v : Fin n → Fin q,
      ((diffSupp u u').filter (fun l ↦ v l = u l)).card +
        ((diffSupp u u').filter (fun l ↦ v l = u' l)).card ≤ d ∧
        (v ∈ subBallInter s u u' ↔
          d - ((diffSupp u u').filter (fun l ↦ v l = u l)).card +
            ((diffSupp u u')ᶜ.filter (fun l ↦ v l ≠ u l)).card ≤ s ∧
          d - ((diffSupp u u').filter (fun l ↦ v l = u' l)).card +
            ((diffSupp u u')ᶜ.filter (fun l ↦ v l ≠ u l)).card ≤ s) := by
    intro v
    have hD₁ : (diffSupp u u').filter (fun l ↦ v l = u l) ⊆ diffSupp u u' :=
      Finset.filter_subset _ _
    have hD₂ : (diffSupp u u').filter (fun l ↦ v l = u' l) ⊆
        diffSupp u u' \ (diffSupp u u').filter (fun l ↦ v l = u l) := fun l hl ↦ by
      rw [Finset.mem_filter] at hl; rw [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨hl.1, fun h1 ↦ (mem_diffSupp.mp hl.1) (h1.2.symm.trans hl.2)⟩
    have hD₃ : (diffSupp u u')ᶜ.filter (fun l ↦ v l ≠ u l) ⊆ (diffSupp u u')ᶜ :=
      Finset.filter_subset _ _
    have hv_mem := (mem_subInterFiber_iff hD₁ hD₂ hD₃ v).mpr ⟨rfl, rfl, rfl⟩
    obtain ⟨hdu, hdu'⟩ := hammingDist_of_mem_subInterFiber hD₁ hD₂ hD₃ hv_mem
    have hle := Finset.card_le_card hD₂
    rw [Finset.card_sdiff_of_subset hD₁, hScard] at hle
    have hcard_le : ((diffSupp u u').filter (fun l ↦ v l = u l)).card ≤ d := by
      rw [← hScard]; exact Finset.card_le_card hD₁
    refine ⟨by omega, ?_⟩
    rw [mem_subBallInter, hdu, hdu', hScard]
  rcases le_or_gt d s with hle_s | hgt_s
  · have heq : subBallInter s u u' =
        (Finset.Icc 0 d).biUnion fun i ↦
          (Finset.Icc 0 (d - i)).biUnion fun j ↦ subInterLayer u u' s i j := by
      ext v
      obtain ⟨hij_le, hv_iff⟩ := hpart_mem v
      rw [hv_iff, Finset.mem_biUnion]
      simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_biUnion,
        mem_subInterLayer_iff, hScard]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨_, by omega, _, by omega, rfl, rfl, by omega⟩, ?_⟩
      rintro ⟨i, hi, j, hj, rfl, rfl, hk⟩; omega
    have hcond : 1 ≤ d ∧ d ≤ s := ⟨hd1, hle_s⟩
    rw [heq, xi_def]
    simp only [hcond, and_self, ↓reduceIte]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [card_subInterLayer, hScard]
      · intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
        rw [mem_subInterLayer_iff] at hv1 hv2
        exact hv1.2.1.symm.trans hv2.2.1
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
      simp only [Finset.mem_biUnion, mem_subInterLayer_iff] at hv1 hv2
      rcases hv1 with ⟨_, _, h1, _, _⟩; rcases hv2 with ⟨_, _, h2, _, _⟩
      exact h1.symm.trans h2
  · have heq : subBallInter s u u' =
        (Finset.Icc (d - s) s).biUnion fun i ↦
          (Finset.Icc (d - s) (d - i)).biUnion fun j ↦ subInterLayer u u' s i j := by
      ext v
      obtain ⟨hij_le, hv_iff⟩ := hpart_mem v
      rw [hv_iff, Finset.mem_biUnion]
      simp only [Finset.mem_Icc, Finset.mem_biUnion, mem_subInterLayer_iff, hScard]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨_, ⟨by omega, by omega⟩, _, ⟨by omega, by omega⟩,
        rfl, rfl, by omega⟩, ?_⟩
      rintro ⟨i, ⟨hi1, hi2⟩, j, ⟨hj1, hj2⟩, rfl, rfl, hk⟩; omega
    have hnot1 : ¬ (1 ≤ d ∧ d ≤ s) := fun h ↦ not_le_of_gt hgt_s h.2
    have hcond2 : s < d ∧ d ≤ 2 * s := ⟨hgt_s, hds⟩
    rw [heq, xi_def]
    simp only [hnot1, hcond2, and_self, ↓reduceIte]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [card_subInterLayer, hScard]
      · intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
        rw [mem_subInterLayer_iff] at hv1 hv2
        exact hv1.2.1.symm.trans hv2.2.1
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
      simp only [Finset.mem_biUnion, mem_subInterLayer_iff] at hv1 hv2
      rcases hv1 with ⟨_, _, h1, _, _⟩; rcases hv2 with ⟨_, _, h2, _, _⟩
      exact h1.symm.trans h2

/-- When $d_{\mathrm{H}}(\bm u, \bm u') \ge 2s + 1$, the $s$-substitution balls around $\bm u$
and $\bm u'$ are disjoint. -/
theorem subBallInter_eq_empty_of_gt {n q : ℕ} {u u' : Fin n → Fin q} {d s : ℕ}
    (hd : hammingDist u u' = d) (hgt : 2 * s + 1 ≤ d) :
    subBallInter s u u' = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_subBallInter] at hv
  have htri := hammingDist_triangle u v u'
  rw [hammingDist_comm v u'] at htri; omega

/-- When $d_{\mathrm{H}}(\bm u, \bm u') = d \ge 2s + 1$, the intersection of the $s$-substitution
balls around $\bm u$ and $\bm u'$ has cardinality $0$. -/
theorem lem_sub_int_size_of_gt {n q : ℕ} {u u' : Fin n → Fin q} {d s : ℕ}
    (hd : hammingDist u u' = d) (hgt : 2 * s + 1 ≤ d) :
    (subBallInter s u u').card = 0 := by
  rw [subBallInter_eq_empty_of_gt hd hgt, Finset.card_empty]

/-- Cardinality of the pairwise $s$-substitution ball intersection
$B^{\mathrm{S}}_s(\bm u, \bm u')$ for any $\bm u, \bm u' \in \Sigma_q^n$ at Hamming distance
$d_{\mathrm{H}}(\bm u, \bm u') = d \ge 1$. -/
theorem lem_sub_int_size {n q : ℕ} {u u' : Fin n → Fin q} {d : ℕ} (s : ℕ)
    (hd : hammingDist u u' = d) (hd1 : 1 ≤ d) :
    (subBallInter s u u').card = if d ≤ 2 * s then xi q n d s else 0 := by
  split_ifs with hds
  · exact lem_sub_int_size_of_le hd hd1 hds
  · exact lem_sub_int_size_of_gt hd (by omega)

theorem card_subBallInter_eq_xi {n q : ℕ} {u u' : Fin n → Fin q} {d : ℕ} (s : ℕ)
    (hd : hammingDist u u' = d) (hd1 : 1 ≤ d) :
    (subBallInter s u u').card = xi q n d s := by
  rw [lem_sub_int_size s hd hd1]
  split_ifs with hds
  · rfl
  · rw [xi_def]
    have h1 : ¬ (1 ≤ d ∧ d ≤ s) := by omega
    have h2 : ¬ (s < d ∧ d ≤ 2 * s) := by omega
    simp [h1, h2]

/-! ### Equations (4) and (5): Closed-Form Polynomials at $s = 2$ and Monotonicity -/

private lemma sum_Icc_zero_one (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 0 1, f i = f 0 + f 1 := by
  rw [show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma sum_Icc_zero_two (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 0 2, f i = f 0 + (f 1 + f 2) := by
  rw [show Finset.Icc 0 2 = insert 0 {1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

private lemma sum_Icc_one_two (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]

private lemma sum_range_two (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]

private lemma sum_range_three (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ, sum_range_two]

/-- Expansion of $\xi^{q,m}_{0,2}$:
$2 \xi^{q,m}_{0,2} = 2 + 2 m (q - 1) + m (m - 1) (q - 1)^2$. -/
theorem xi0_two_mul_two (q m : ℕ) :
    xi0 q m 2 * 2 = 2 + 2 * m * (q - 1) + m * (m - 1) * (q - 1) ^ 2 := by
  rw [xi0_def, sum_range_three, Nat.choose_zero_right, Nat.choose_one_right,
    pow_zero, pow_one, mul_one]
  have h2 : m.choose 2 * (q - 1) ^ 2 * 2 = (m.choose 2 * 2) * (q - 1) ^ 2 := by ring
  rw [add_mul, add_mul, h2, Nat.choose_two_right, Nat.div_two_mul_two_of_even
    (Nat.even_mul_pred_self m)]
  ring

/-- Polynomial identity for $2 \xi^{q,n-1}_{0,2}$ in $\mathbb{Z}$:
$2 \xi^{q,n-1}_{0,2} = (q - 1)^2 n^2 - (3q - 5)(q - 1) n + 2(q^2 - 3q + 3)$. -/
theorem xi0_two_sub_one_mul_two {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ((xi0 q (n - 1) 2 : ℕ) : ℤ) * 2 =
      ((q : ℤ) - 1) ^ 2 * (n : ℤ) ^ 2 -
        (3 * (q : ℤ) - 5) * ((q : ℤ) - 1) * (n : ℤ) +
        2 * ((q : ℤ) ^ 2 - 3 * (q : ℤ) + 3) := by
  have hnat := congrArg (Nat.cast : ℕ → ℤ) (xi0_two_mul_two q (n - 1))
  push_cast at hnat
  rw [hnat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub hn]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num; ring
  · rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub hn]; push_cast; ring

/-- General length-$m$ closed form for $\xi^{q,m}_{1,2}$:
$\xi^{q,m}_{1,2} = q (1 + (m - 1)(q - 1))$ for $q \ge 2$. -/
theorem xi_one_two_eq {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    xi q m 1 2 = q * (1 + (m - 1) * (q - 1)) := by
  have hcond : 1 ≤ 1 ∧ 1 ≤ 2 := by decide
  rw [xi_def]; simp only [hcond, and_self, ↓reduceIte]; rw [sum_Icc_zero_one]
  change (∑ j ∈ Finset.Icc 0 1, (1 : ℕ).choose 0 * (1 : ℕ).choose j * eta q m 1 2 0 j) +
      (∑ j ∈ Finset.Icc 0 0, (1 : ℕ).choose 1 * (0 : ℕ).choose j * eta q m 1 2 1 j) =
    q * (1 + (m - 1) * (q - 1))
  rw [sum_Icc_zero_one, Finset.Icc_self, Finset.sum_singleton]
  simp_rw [eta_def]
  change (1 * ((q - 2) ^ 1 * ∑ k ∈ Finset.range 2, (m - 1).choose k * (q - 1) ^ k) +
      1 * ((q - 2) ^ 0 * ∑ k ∈ Finset.range 2, (m - 1).choose k * (q - 1) ^ k)) +
    1 * ((q - 2) ^ 0 * ∑ k ∈ Finset.range 2, (m - 1).choose k * (q - 1) ^ k) =
    q * (1 + (m - 1) * (q - 1))
  rw [sum_range_two]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, mul_one, one_mul]
  zify [hq]; ring

/-- Closed-form polynomial for $\xi^{q,n-1}_{1,2}$ in $\mathbb{Z}$ ($d = 1$):
$\xi^{q,n-1}_{1,2} = q(q - 1)n - 2q^2 + 3q$. -/
theorem xi_one_two_int {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    ((xi q (n - 1) 1 2 : ℕ) : ℤ) =
      (q : ℤ) * ((q : ℤ) - 1) * (n : ℤ) - 2 * (q : ℤ) ^ 2 + 3 * (q : ℤ) := by
  rw [xi_one_two_eq hq (n - 1)]; push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ q)]
  push_cast; ring

/-- Closed-form polynomial for $\xi^{q,n-1}_{1,2}$ in $\mathbb{N}$ ($d = 1$):
$\xi^{q,n-1}_{1,2} = q(q - 1)n + 3q - 2q^2$. -/
theorem xi_one_two {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    xi q (n - 1) 1 2 = q * (q - 1) * n + 3 * q - 2 * q ^ 2 := by
  have hint := xi_one_two_int hq hn
  have hq1 : 1 ≤ q := by omega
  have hle : 2 * q ^ 2 ≤ q * (q - 1) * n + 3 * q := by
    zify [hq1]
    have : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) - 1) * ((n : ℤ) - 2) + (q : ℤ) := by
      have : (0 : ℤ) ≤ (q : ℤ) - 1 := by omega
      have : (0 : ℤ) ≤ (n : ℤ) - 2 := by omega
      nlinarith
    linarith
  zify [hle, hq1]; linarith

/-- General length-$m$ closed form for $\xi^{q,m}_{2,2}$:
$\xi^{q,m}_{2,2} = q^2 + 2(m - 2)(q - 1)$ for $q \ge 2$. -/
theorem xi_two_two_eq {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    xi q m 2 2 = q ^ 2 + 2 * (m - 2) * (q - 1) := by
  have hcond : 1 ≤ 2 ∧ 2 ≤ 2 := by decide
  rw [xi_def]; simp only [hcond, and_self, ↓reduceIte]; rw [sum_Icc_zero_two]
  change (∑ j ∈ Finset.Icc 0 2, (2 : ℕ).choose 0 * (2 : ℕ).choose j * eta q m 2 2 0 j) +
      ((∑ j ∈ Finset.Icc 0 1, (2 : ℕ).choose 1 * (1 : ℕ).choose j * eta q m 2 2 1 j) +
        (∑ j ∈ Finset.Icc 0 0, (2 : ℕ).choose 2 * (0 : ℕ).choose j * eta q m 2 2 2 j)) =
    q ^ 2 + 2 * (m - 2) * (q - 1)
  rw [sum_Icc_zero_two, sum_Icc_zero_one, Finset.Icc_self, Finset.sum_singleton]
  simp_rw [eta_def]
  change (1 * ((q - 2) ^ 2 * ∑ k ∈ Finset.range 1, (m - 2).choose k * (q - 1) ^ k) +
      (2 * ((q - 2) ^ 1 * ∑ k ∈ Finset.range 1, (m - 2).choose k * (q - 1) ^ k) +
        1 * ((q - 2) ^ 0 * ∑ k ∈ Finset.range 1, (m - 2).choose k * (q - 1) ^ k))) +
    ((2 * ((q - 2) ^ 1 * ∑ k ∈ Finset.range 1, (m - 2).choose k * (q - 1) ^ k) +
      2 * ((q - 2) ^ 0 * ∑ k ∈ Finset.range 2, (m - 2).choose k * (q - 1) ^ k)) +
      1 * ((q - 2) ^ 0 * ∑ k ∈ Finset.range 1, (m - 2).choose k * (q - 1) ^ k)) =
    q ^ 2 + 2 * (m - 2) * (q - 1)
  rw [Finset.range_one, Finset.sum_singleton, sum_range_two]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, mul_one, one_mul]
  zify [hq]; ring

/-- Closed-form polynomial for $\xi^{q,n-1}_{2,2}$ in $\mathbb{Z}$ ($d = 2$):
$\xi^{q,n-1}_{2,2} = 2(q - 1)n + q^2 - 6q + 6$. -/
theorem xi_two_two_int {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) :
    ((xi q (n - 1) 2 2 : ℕ) : ℤ) =
      2 * ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) ^ 2 - 6 * (q : ℤ) + 6 := by
  rw [xi_two_two_eq hq (n - 1)]; push_cast
  rw [Nat.cast_sub (by omega : 2 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ q)]
  push_cast; ring

/-- Closed-form polynomial for $\xi^{q,n-1}_{2,2}$ in $\mathbb{N}$ ($d = 2$):
$\xi^{q,n-1}_{2,2} = 2(q - 1)n + q ^ 2 + 6 - 6q$. -/
theorem xi_two_two {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) :
    xi q (n - 1) 2 2 = 2 * (q - 1) * n + q ^ 2 + 6 - 6 * q := by
  have hint := xi_two_two_int hq hn
  have hq1 : 1 ≤ q := by omega
  have hle : 6 * q ≤ 2 * (q - 1) * n + q ^ 2 + 6 := by
    zify [hq1]
    have : (0 : ℤ) ≤ 2 * ((q : ℤ) - 1) * ((n : ℤ) - 3) + ((q : ℤ) - 2) ^ 2 + 2 * (q : ℤ) - 2 := by
      have : (0 : ℤ) ≤ (q : ℤ) - 1 := by omega
      have : (0 : ℤ) ≤ (n : ℤ) - 3 := by omega
      nlinarith
    linarith
  zify [hle, hq1]; linarith

/-- Closed form for $\xi^{q,m}_{3,2}$ ($d = 3$): $\xi^{q,m}_{3,2} = 6q - 6$ for $q \ge 2$. -/
theorem xi_three_two {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    xi q m 3 2 = 6 * q - 6 := by
  have hnot1 : ¬ (1 ≤ 3 ∧ 3 ≤ 2) := by decide
  have hcond2 : 2 < 3 ∧ 3 ≤ 2 * 2 := by decide
  rw [xi_def]; simp only [hnot1, hcond2, and_self, ↓reduceIte]
  change ∑ i ∈ Finset.Icc 1 2, ∑ j ∈ Finset.Icc 1 (3 - i),
    (3 : ℕ).choose i * (3 - i).choose j * eta q m 3 2 i j = 6 * q - 6
  rw [sum_Icc_one_two]
  change (∑ j ∈ Finset.Icc 1 2, (3 : ℕ).choose 1 * (2 : ℕ).choose j * eta q m 3 2 1 j) +
      (∑ j ∈ Finset.Icc 1 1, (3 : ℕ).choose 2 * (1 : ℕ).choose j * eta q m 3 2 2 j) =
    6 * q - 6
  rw [sum_Icc_one_two, Finset.Icc_self, Finset.sum_singleton]
  simp_rw [eta_def]
  change (6 * ((q - 2) ^ 1 * ∑ k ∈ Finset.range 1, (m - 3).choose k * (q - 1) ^ k) +
      3 * ((q - 2) ^ 0 * ∑ k ∈ Finset.range 1, (m - 3).choose k * (q - 1) ^ k)) +
    3 * ((q - 2) ^ 0 * ∑ k ∈ Finset.range 1, (m - 3).choose k * (q - 1) ^ k) =
    6 * q - 6
  rw [Finset.range_one, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, pow_zero, pow_one, mul_one]
  omega

/-- Closed form for $\xi^{q,m}_{4,2}$ ($d = 4$): $\xi^{q,m}_{4,2} = 6$. -/
theorem xi_four_two (q m : ℕ) :
    xi q m 4 2 = 6 := by
  have hnot1 : ¬ (1 ≤ 4 ∧ 4 ≤ 2) := by decide
  have hcond2 : 2 < 4 ∧ 4 ≤ 2 * 2 := by decide
  rw [xi_def]; simp only [hnot1, hcond2, and_self, ↓reduceIte]
  change ∑ i ∈ Finset.Icc 2 2, ∑ j ∈ Finset.Icc 2 (4 - i),
    (4 : ℕ).choose i * (4 - i).choose j * eta q m 4 2 i j = 6
  rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton]
  simp_rw [eta_def]
  change 6 * ((q - 2) ^ 0 * ∑ k ∈ Finset.range 1, (m - 4).choose k * (q - 1) ^ k) = 6
  rw [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, pow_zero]
  ring

/-- Binary specialization ($q = 2$) at $d = 1$:
$\xi^{2,n-1}_{1,2} = 2(n - 1)$ for $n \ge 2$. -/
theorem xi_two_one_two {n : ℕ} (hn : 2 ≤ n) :
    xi 2 (n - 1) 1 2 = 2 * (n - 1) := by
  rw [xi_one_two (by decide) hn]; omega

/-- Binary specialization ($q = 2$) at $d = 2$:
$\xi^{2,n-1}_{2,2} = 2(n - 1)$ for $n \ge 3$. -/
theorem xi_two_two_two {n : ℕ} (hn : 3 ≤ n) :
    xi 2 (n - 1) 2 2 = 2 * (n - 1) := by
  rw [xi_two_two (by decide) hn]; omega

/-- Binary specialization ($q = 2$) at $d = 3$:
$\xi^{2,n-1}_{3,2} = 6$. -/
theorem xi_two_three_two (n : ℕ) :
    xi 2 (n - 1) 3 2 = 6 := by
  rw [xi_three_two (by decide)]

/-- Binary specialization ($q = 2$) at $d = 4$:
$\xi^{2,n-1}_{4,2} = 6$. -/
theorem xi_two_four_two (n : ℕ) :
    xi 2 (n - 1) 4 2 = 6 :=
  xi_four_two 2 (n - 1)

/-- Strict inequality $\xi^{q,n-1}_{1,2} < \xi^{q,n-1}_{0,2}$ for $q \ge 2$ and $n > 3$. -/
theorem xi_one_two_lt_xi0 {q n : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n) :
    xi q (n - 1) 1 2 < xi0 q (n - 1) 2 := by
  zify
  have h0 := xi0_two_sub_one_mul_two (q := q) (n := n) hq (by omega)
  have h1 := xi_one_two_int (q := q) (n := n) hq (by omega)
  have hdiff : ((xi0 q (n - 1) 2 : ℕ) : ℤ) * 2 - ((xi q (n - 1) 1 2 : ℕ) : ℤ) * 2 =
      ((q : ℤ) - 1) ^ 2 * (((n : ℤ) - 2) * ((n : ℤ) - 3)) := by
    rw [h0, h1]; ring
  have hq1 : (1 : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := by
    have : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
    nlinarith
  have hn23 : (2 : ℤ) ≤ ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
    have : (2 : ℤ) ≤ (n : ℤ) - 2 := by omega
    have : (1 : ℤ) ≤ (n : ℤ) - 3 := by omega
    nlinarith
  nlinarith

/-- Strict inequality $\xi^{q,n-1}_{2,2} < \xi^{q,n-1}_{1,2}$ for $q > 2$ and $n > 3$. -/
theorem xi_two_two_lt_xi_one_two {q n : ℕ} (hq : 3 ≤ q) (hn : 4 ≤ n) :
    xi q (n - 1) 2 2 < xi q (n - 1) 1 2 := by
  zify
  have h1 := xi_one_two_int (q := q) (n := n) (by omega) (by omega)
  have h2 := xi_two_two_int (q := q) (n := n) (by omega) (by omega)
  have hdiff : ((xi q (n - 1) 1 2 : ℕ) : ℤ) - ((xi q (n - 1) 2 2 : ℕ) : ℤ) =
      ((q : ℤ) - 2) * ((q : ℤ) - 1) * ((n : ℤ) - 3) := by
    rw [h1, h2]; ring
  have hq2 : (1 : ℤ) ≤ ((q : ℤ) - 2) * ((q : ℤ) - 1) := by
    have : (1 : ℤ) ≤ (q : ℤ) - 2 := by omega
    have : (2 : ℤ) ≤ (q : ℤ) - 1 := by omega
    nlinarith
  have hn3 : (1 : ℤ) ≤ (n : ℤ) - 3 := by omega
  nlinarith

/-- Non-strict inequality $\xi^{q,n-1}_{2,2} \le \xi^{q,n-1}_{1,2}$ for $q \ge 2$ and $n \ge 3$. -/
theorem xi_two_two_le_xi_one_two {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) :
    xi q (n - 1) 2 2 ≤ xi q (n - 1) 1 2 := by
  zify
  have h1 := xi_one_two_int (q := q) (n := n) hq (by omega)
  have h2 := xi_two_two_int (q := q) (n := n) hq hn
  have hdiff : ((xi q (n - 1) 1 2 : ℕ) : ℤ) - ((xi q (n - 1) 2 2 : ℕ) : ℤ) =
      ((q : ℤ) - 2) * ((q : ℤ) - 1) * ((n : ℤ) - 3) := by
    rw [h1, h2]; ring
  have hq2 : (0 : ℤ) ≤ ((q : ℤ) - 2) * ((q : ℤ) - 1) := by
    have : (0 : ℤ) ≤ (q : ℤ) - 2 := by omega
    have : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
    nlinarith
  have hn3 : (0 : ℤ) ≤ (n : ℤ) - 3 := by omega
  nlinarith

/-- Strict inequality $\xi^{q,n-1}_{3,2} < \xi^{q,n-1}_{2,2}$ for $q > 2$ and $n > 3$. -/
theorem xi_three_two_lt_xi_two_two {q n : ℕ} (hq : 3 ≤ q) (hn : 4 ≤ n) :
    xi q (n - 1) 3 2 < xi q (n - 1) 2 2 := by
  zify
  have h2 := xi_two_two_int (q := q) (n := n) (by omega) (by omega)
  rw [xi_three_two (by omega)]
  zify [(by omega : 6 ≤ 6 * q)]
  have hq1 : (2 : ℤ) ≤ (q : ℤ) - 1 := by omega
  have hn3 : (1 : ℤ) ≤ (n : ℤ) - 3 := by omega
  nlinarith

/-- Non-strict inequality $\xi^{q,n-1}_{3,2} \le \xi^{q,n-1}_{2,2}$ for $q \ge 2$ and $n > 3$. -/
theorem xi_three_two_le_xi_two_two {q n : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n) :
    xi q (n - 1) 3 2 ≤ xi q (n - 1) 2 2 := by
  zify
  have h2 := xi_two_two_int (q := q) (n := n) hq (by omega)
  rw [xi_three_two hq]
  zify [(by omega : 6 ≤ 6 * q)]
  have hq1 : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
  have hn3 : (1 : ℤ) ≤ (n : ℤ) - 3 := by omega
  nlinarith

/-- Strict inequality $\xi^{q,n-1}_{4,2} < \xi^{q,n-1}_{3,2}$ for $q > 2$. -/
theorem xi_four_two_lt_xi_three_two {q : ℕ} (hq : 3 ≤ q) (n : ℕ) :
    xi q (n - 1) 4 2 < xi q (n - 1) 3 2 := by
  rw [xi_four_two, xi_three_two (by omega)]; omega

/-- Non-strict inequality $\xi^{q,n-1}_{4,2} \le \xi^{q,n-1}_{3,2}$ for $q \ge 2$. -/
theorem xi_four_two_le_xi_three_two {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    xi q (n - 1) 4 2 ≤ xi q (n - 1) 3 2 := by
  rw [xi_four_two, xi_three_two hq]; omega


end Papers.arxiv_2601_07547
