module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, "A Fast Hierarchical
   Splitting Approach for Non-Adaptive Learning of Random Hypergraphs", arXiv:2605.09970 (v2),
   https://arxiv.org/abs/2605.09970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Papers.arxiv_2605_09970.LevelHypergraph

/-!
# Edge-Monotone Appendix A Counting Envelopes and Strong Typicality

This module defines edge-monotone upper bounds for the structural quantities of
`Papers.«arxiv-2605.09970».LevelHypergraph` following Appendix B
(`\label{sec:appendix_lemm_typical}`)
of Pham and Ta (arXiv:2605.09970v2), together with the downward-closed typicality envelope
`IsStrongUpperTypical`:

1. **Candidate triple sets and edge-monotone counters**:
   `crossTwoCand` and `nu2Upper` (`|T|`), `cand11` and `deg11Upper` (`X_i^{(1,1)}`), `cand12` and
   `deg12Upper` (`X_i^{(1,2)}`), and `cand21` and `deg21Upper` (`X_{i_1,i_2}^{(2,1)}`), each
   expressed as `#(H.edges ∩ S)` for a fixed candidate set `S` of `3`-element vertex subsets.
2. **Crossing-edge and strong typicality envelopes**:
   `levelEdgeUpper` upper-bounding `#(levelHypergraph H ℓ).edges` and `IsStrongUpperTypical`,
   which is monotone under `H₁.edges ⊆ H₂.edges` and implies both `IsUpperTypical` and `IsTypical`.

## Main declarations

- `Papers.«arxiv-2605.09970».crossTwoCand`, `Papers.«arxiv-2605.09970».nu2Upper`,
  `Papers.«arxiv-2605.09970».nu2_le_nu2Upper`, `Papers.«arxiv-2605.09970».card_crossTwoCand_le`:
  crossing-two-block edge envelope.
- `Papers.«arxiv-2605.09970».cand11`, `Papers.«arxiv-2605.09970».deg11Upper`,
  `Papers.«arxiv-2605.09970».deg11Block_le_deg11Upper`, `Papers.«arxiv-2605.09970».card_cand11_le`:
  `(1, 1)`-degree envelope.
- `Papers.«arxiv-2605.09970».cand12`, `Papers.«arxiv-2605.09970».deg12Upper`,
  `Papers.«arxiv-2605.09970».deg12Block_le_deg12Upper`, `Papers.«arxiv-2605.09970».card_cand12_le`:
  `(1, 2)`-degree envelope.
- `Papers.«arxiv-2605.09970».cand21`, `Papers.«arxiv-2605.09970».deg21Upper`,
  `Papers.«arxiv-2605.09970».deg21Pair_le_deg21Upper`, `Papers.«arxiv-2605.09970».card_cand21_le`:
  `(2, 1)`-degree envelope.
- `Papers.«arxiv-2605.09970».levelEdgeUpper`,
  `Papers.«arxiv-2605.09970».IsStrongUpperTypical`,
  `Papers.«arxiv-2605.09970».IsStrongUpperTypical.mono`,
  `Papers.«arxiv-2605.09970».IsStrongUpperTypical.isUpperTypical`,
  `Papers.«arxiv-2605.09970».IsStrongUpperTypical.isTypical`: monotone upper-typical envelope.

## Source correspondence

- `appendix.tex`:
  - Section B (`\label{sec:appendix_lemm_typical}`): `nu2Upper`, `deg11Upper`, `deg12Upper`,
    `deg21Upper`, and their candidate-set cardinality bounds.
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2605_09970

/-! ### 1. Edge-monotone Appendix A counting variables -/

section MonotoneEnvelopes

variable {L : ℕ}

/-- Helper: any `3`-element subset `e` of `A ∪ B` (with `A, B` disjoint) that is contained in
neither `A` nor `B` lies in the image of `(A.powersetCard 2 ×ˢ B.powersetCard 1) ∪
(A.powersetCard 1 ×ˢ B.powersetCard 2)` under union. -/
private lemma subset_union_mem_two_one {α : Type*} [DecidableEq α] {A B e : Finset α}
    (hdisj : Disjoint A B) (he3 : #e = 3) (hsub : e ⊆ A ∪ B)
    (hnA : ¬ e ⊆ A) (hnB : ¬ e ⊆ B) :
    e ∈ ((A.powersetCard 2 ×ˢ B.powersetCard 1).image (fun p ↦ p.1 ∪ p.2)) ∪
        ((A.powersetCard 1 ×ˢ B.powersetCard 2).image (fun p ↦ p.1 ∪ p.2)) := by
  have heq : e ∩ A ∪ e ∩ B = e := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  have hdisj_e : Disjoint (e ∩ A) (e ∩ B) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum : #(e ∩ A) + #(e ∩ B) = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj_e, heq, he3]
  have hA_ne : (e ∩ A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hnB
    intro x hx
    have hxAB := hsub hx
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · exact absurd (Finset.mem_inter.mpr ⟨hx, hxA⟩) (hemp ▸ Finset.notMem_empty x)
    · exact hxB
  have hB_ne : (e ∩ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hnA
    intro x hx
    have hxAB := hsub hx
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · exact hxA
    · exact absurd (Finset.mem_inter.mpr ⟨hx, hxB⟩) (hemp ▸ Finset.notMem_empty x)
  have hA_pos : 1 ≤ #(e ∩ A) := Finset.card_pos.mpr hA_ne
  have hB_pos : 1 ≤ #(e ∩ B) := Finset.card_pos.mpr hB_ne
  have hcases : (#(e ∩ A) = 2 ∧ #(e ∩ B) = 1) ∨ (#(e ∩ A) = 1 ∧ #(e ∩ B) = 2) := by omega
  rcases hcases with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e ∩ A, e ∩ B), ?_, heq⟩)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h2⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h1⟩⟩
  · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e ∩ A, e ∩ B), ?_, heq⟩)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h1⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h2⟩⟩

private lemma card_two_one_union_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    #(((A.powersetCard 2 ×ˢ B.powersetCard 1).image (fun p ↦ p.1 ∪ p.2)) ∪
      ((A.powersetCard 1 ×ˢ B.powersetCard 2).image (fun p ↦ p.1 ∪ p.2))) ≤
      (#A).choose 2 * #B + #A * (#B).choose 2 := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Nat.choose_one_right]
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Nat.choose_one_right]

private lemma choose_two_mul_add_eq (s : ℕ) :
    s.choose 2 * s + s * s.choose 2 = s ^ 2 * (s - 1) := by
  have h1 : 2 * s.choose 2 = s * (s - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  calc s.choose 2 * s + s * s.choose 2
      = (2 * s.choose 2) * s := by ring
    _ = (s * (s - 1)) * s := by rw [h1]
    _ = s ^ 2 * (s - 1) := by ring

/-- Helper: any `3`-element subset `e` meeting each of `A`, `B`, `C` lies in the image of
`(A ×ˢ B) ×ˢ C` under `fun ((u, v), w) ↦ {u, v, w}`. -/
private lemma subset_mem_triple_image {α : Type*} [DecidableEq α] {A B C e : Finset α}
    (he3 : #e = 3) (hA : (e ∩ A).Nonempty) (hB : (e ∩ B).Nonempty) (hC : (e ∩ C).Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    e ∈ (((A ×ˢ B) ×ˢ C).image (fun p ↦ ({p.1.1, p.1.2, p.2} : Finset α))) := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hB
  obtain ⟨w, hw⟩ := hC
  have hu_e : u ∈ e := (Finset.mem_inter.mp hu).1
  have hu_A : u ∈ A := (Finset.mem_inter.mp hu).2
  have hv_e : v ∈ e := (Finset.mem_inter.mp hv).1
  have hv_B : v ∈ B := (Finset.mem_inter.mp hv).2
  have hw_e : w ∈ e := (Finset.mem_inter.mp hw).1
  have hw_C : w ∈ C := (Finset.mem_inter.mp hw).2
  have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hAB hu_A (h ▸ hv_B)
  have huw : u ≠ w := fun h ↦ Finset.disjoint_left.mp hAC hu_A (h ▸ hw_C)
  have hvw : v ≠ w := fun h ↦ Finset.disjoint_left.mp hBC hv_B (h ▸ hw_C)
  have hsub : ({u, v, w} : Finset α) ⊆ e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : #({u, v, w} : Finset α) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
    simp [huv, huw]
  have heq : ({u, v, w} : Finset α) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, he3])
  refine Finset.mem_image.mpr ⟨((u, v), w), ?_, heq⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu_A, hv_B⟩, hw_C⟩

/-- Candidate `3`-element vertex sets crossing two distinct level-`ℓ` blocks (`S` in Appendix A). -/
noncomputable def crossTwoCand (L ℓ : ℕ) : Finset (Finset (Fin (3 ^ L))) :=
  @Finset.filter _
    (fun e : Finset (Fin (3 ^ L)) ↦ ∃ i j : Fin (3 ^ ℓ), i ≠ j ∧
      e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j ∧ ¬ e ⊆ blockSet L ℓ i ∧ ¬ e ⊆ blockSet L ℓ j)
    (Classical.decPred _) (Finset.univ.powersetCard 3)

lemma mem_crossTwoCand_iff {L ℓ : ℕ} {e : Finset (Fin (3 ^ L))} :
    e ∈ crossTwoCand L ℓ ↔ #e = 3 ∧ ∃ i j : Fin (3 ^ ℓ), i ≠ j ∧
      e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j ∧ ¬ e ⊆ blockSet L ℓ i ∧ ¬ e ⊆ blockSet L ℓ j := by
  rw [crossTwoCand, (@Finset.mem_filter _ _ (Classical.decPred _) _), Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and]

lemma card_eq_three_of_mem_crossTwoCand {L ℓ : ℕ} {e : Finset (Fin (3 ^ L))}
    (he : e ∈ crossTwoCand L ℓ) : #e = 3 :=
  (mem_crossTwoCand_iff.mp he).1

/-- Edge-monotone upper bound `|T|` on `nu2 H ℓ` (`appendix.tex`, Section B). -/
noncomputable def nu2Upper (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) : ℕ :=
  #(H.edges ∩ crossTwoCand L ℓ)

lemma nu2Upper_mono {H₁ H₂ : UniformHypergraph 3 (Fin (3 ^ L))} (hsub : H₁.edges ⊆ H₂.edges)
    (ℓ : ℕ) : nu2Upper H₁ ℓ ≤ nu2Upper H₂ ℓ :=
  Finset.card_le_card (Finset.inter_subset_inter_right hsub)

lemma nu2_le_nu2Upper (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    nu2 H ℓ ≤ nu2Upper H ℓ := by
  classical
  rw [nu2_def, nu2Upper]
  let defPairs := @Finset.filter _
    (fun P : Finset (Fin (3 ^ ℓ)) ↦ ∃ i j, P = {i, j} ∧ IsDefectivePair H ℓ i j ∧
      ¬ IsDefectiveBlock H ℓ i ∧ ¬ IsDefectiveBlock H ℓ j)
    (Classical.decPred _) (Finset.univ.powersetCard 2)
  change #defPairs ≤ #(H.edges ∩ crossTwoCand L ℓ)
  have hex : ∀ P : Finset (Fin (3 ^ ℓ)), P ∈ defPairs →
      ∃ e ∈ H.edges ∩ crossTwoCand L ℓ, e.image (blockOf L ℓ) = P := by
    intro P hP
    obtain ⟨_, i, j, rfl, ⟨e, heH, hesub⟩, hi_nd, hj_nd⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hP
    have hni : ¬ e ⊆ blockSet L ℓ i := fun h ↦ hi_nd ⟨e, heH, h⟩
    have hnj : ¬ e ⊆ blockSet L ℓ j := fun h ↦ hj_nd ⟨e, heH, h⟩
    have hij : i ≠ j := by
      intro hEq
      subst hEq
      apply hni
      simpa using hesub
    have he_cand : e ∈ crossTwoCand L ℓ :=
      mem_crossTwoCand_iff.mpr ⟨H.edge_card e heH, i, j, hij, hesub, hni, hnj⟩
    have himg : e.image (blockOf L ℓ) = {i, j} := by
      have himg_sub : e.image (blockOf L ℓ) ⊆ {i, j} := by
        intro b hb
        obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hb
        rcases Finset.mem_union.mp (hesub hve) with hvi | hvj
        · simp [mem_blockSet_iff.mp hvi]
        · simp [mem_blockSet_iff.mp hvj]
      have hcard_le : #(e.image (blockOf L ℓ)) ≤ 2 :=
        (Finset.card_le_card himg_sub).trans (Finset.card_pair hij).le
      have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e heH]; decide)
      have hcard_pos : 0 < #(e.image (blockOf L ℓ)) := Finset.card_pos.mpr (he_ne.image _)
      have hne1 : #(e.image (blockOf L ℓ)) ≠ 1 := by
        intro h1
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
        have he_b : e ⊆ blockSet L ℓ b := by
          intro v hve
          have hmem : blockOf L ℓ v ∈ ({b} : Finset (Fin (3 ^ ℓ))) :=
            hb ▸ Finset.mem_image_of_mem _ hve
          exact mem_blockSet_iff.mpr (Finset.mem_singleton.mp hmem)
        have hb_mem : b ∈ ({i, j} : Finset (Fin (3 ^ ℓ))) :=
          himg_sub (hb ▸ Finset.mem_singleton_self b)
        rcases Finset.mem_insert.mp hb_mem with rfl | hb_j
        · exact hni he_b
        · rw [Finset.mem_singleton.mp hb_j] at he_b
          exact hnj he_b
      have hcard_eq : #(e.image (blockOf L ℓ)) = 2 := by omega
      exact Finset.eq_of_subset_of_card_le himg_sub
        (by rw [hcard_eq, Finset.card_pair hij])
    exact ⟨e, Finset.mem_inter.mpr ⟨heH, he_cand⟩, himg⟩
  let f : Finset (Fin (3 ^ ℓ)) → Finset (Fin (3 ^ L)) := fun P ↦
    if hP : P ∈ defPairs then (hex P hP).choose else ∅
  refine Finset.card_le_card_of_injOn f (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ hEq ↦ ?_)
  · dsimp only [f]
    rw [dite_eq_left (Finset.mem_coe.mp hP)]
    exact (hex P hP).choose_spec.1
  · dsimp only [f] at hEq
    rw [dite_eq_left (Finset.mem_coe.mp hP₁), dite_eq_left (Finset.mem_coe.mp hP₂)] at hEq
    rw [← (hex P₁ hP₁).choose_spec.2, ← (hex P₂ hP₂).choose_spec.2, hEq]

lemma card_crossTwoCand_le {L ℓ : ℕ} (hℓL : ℓ ≤ L) :
    #(crossTwoCand L ℓ) ≤ (3 ^ ℓ).choose 2 * ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1)) := by
  let pairCand : Finset (Fin (3 ^ ℓ)) → Finset (Finset (Fin (3 ^ L))) := fun P ↦
    @Finset.filter _
      (fun e : Finset (Fin (3 ^ L)) ↦ ∃ i j : Fin (3 ^ ℓ), P = {i, j} ∧ i ≠ j ∧
        e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j ∧ ¬ e ⊆ blockSet L ℓ i ∧ ¬ e ⊆ blockSet L ℓ j)
      (Classical.decPred _) (Finset.univ.powersetCard 3)
  have hsub : crossTwoCand L ℓ ⊆ (Finset.univ.powersetCard 2).biUnion pairCand := by
    intro e he
    obtain ⟨he3, i, j, hij, hesub, hni, hnj⟩ := mem_crossTwoCand_iff.mp he
    refine Finset.mem_biUnion.mpr ⟨{i, j}, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    · refine (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ?_
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he3⟩,
        i, j, rfl, hij, hesub, hni, hnj⟩
  have hpair_le : ∀ P ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))).powersetCard 2,
      #(pairCand P) ≤ (3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1) := by
    intro P hP
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
    have hpsub : pairCand {i, j} ⊆
        (((blockSet L ℓ i).powersetCard 2 ×ˢ (blockSet L ℓ j).powersetCard 1).image
          (fun p ↦ p.1 ∪ p.2)) ∪
        (((blockSet L ℓ i).powersetCard 1 ×ˢ (blockSet L ℓ j).powersetCard 2).image
          (fun p ↦ p.1 ∪ p.2)) := by
      intro e he
      obtain ⟨he_pow, i', j', hEq, hi'j', hesub, hni', hnj'⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _).mp he
      have he3 : #e = 3 := (Finset.mem_powersetCard.mp he_pow).2
      have hi'_mem : i' ∈ ({i, j} : Finset (Fin (3 ^ ℓ))) :=
        hEq ▸ Finset.mem_insert_self i' {j'}
      have hj'_mem : j' ∈ ({i, j} : Finset (Fin (3 ^ ℓ))) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j')
      have hor : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi'_mem hj'_mem
        rcases hi'_mem with rfl | rfl <;> rcases hj'_mem with rfl | rfl
        · exact absurd rfl hi'j'
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hi'j'
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact subset_union_mem_two_one (disjoint_blockSet L ℓ hij) he3 hesub hni' hnj'
      · have hmem := subset_union_mem_two_one (disjoint_blockSet L ℓ hij.symm) he3 hesub hni' hnj'
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨b, a⟩, hba, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨a, b⟩, Finset.mem_product.mpr ⟨(Finset.mem_product.mp hba).2,
              (Finset.mem_product.mp hba).1⟩, Finset.union_comm a b⟩)
        · rcases Finset.mem_image.mp h2 with ⟨⟨b, a⟩, hba, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨a, b⟩, Finset.mem_product.mpr ⟨(Finset.mem_product.mp hba).2,
              (Finset.mem_product.mp hba).1⟩, Finset.union_comm a b⟩)
    refine (Finset.card_le_card hpsub).trans
      ((card_two_one_union_le (blockSet L ℓ i) (blockSet L ℓ j)).trans ?_)
    rw [card_blockSet hℓL i, card_blockSet hℓL j, choose_two_mul_add_eq]
  have h1 : #(crossTwoCand L ℓ) ≤ ∑ P ∈ Finset.univ.powersetCard 2, #(pairCand P) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ P ∈ Finset.univ.powersetCard 2, #(pairCand P) ≤
      ∑ _P ∈ Finset.univ.powersetCard 2, ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1)) :=
    Finset.sum_le_sum hpair_le
  have h3 : ∑ _P ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))).powersetCard 2,
      ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1)) =
      (3 ^ ℓ).choose 2 * ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1)) := by
    simp [Finset.sum_const, smul_eq_mul]
  exact (h1.trans h2).trans_eq h3

/-- Candidate `3`-element vertex sets for `deg11Block` (`S_i` in Appendix A). -/
noncomputable def cand11 (L ℓ : ℕ) (i : Fin (3 ^ ℓ)) : Finset (Finset (Fin (3 ^ L))) :=
  @Finset.filter _
    (fun e : Finset (Fin (3 ^ L)) ↦ ∃ j : Fin (3 ^ ℓ), j ≠ i ∧
      e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j ∧ ¬ e ⊆ blockSet L ℓ i ∧ ¬ e ⊆ blockSet L ℓ j)
    (Classical.decPred _) (Finset.univ.powersetCard 3)

lemma mem_cand11_iff {L ℓ : ℕ} {i : Fin (3 ^ ℓ)} {e : Finset (Fin (3 ^ L))} :
    e ∈ cand11 L ℓ i ↔ #e = 3 ∧ ∃ j : Fin (3 ^ ℓ), j ≠ i ∧
      e ⊆ blockSet L ℓ i ∪ blockSet L ℓ j ∧ ¬ e ⊆ blockSet L ℓ i ∧ ¬ e ⊆ blockSet L ℓ j := by
  rw [cand11, (@Finset.mem_filter _ _ (Classical.decPred _) _), Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and]

lemma card_eq_three_of_mem_cand11 {L ℓ : ℕ} {i : Fin (3 ^ ℓ)} {e : Finset (Fin (3 ^ L))}
    (he : e ∈ cand11 L ℓ i) : #e = 3 :=
  (mem_cand11_iff.mp he).1

/-- Edge-monotone upper bound `X_i^{(1,1)}` on `deg11Block H ℓ i` (`appendix.tex`, Section B). -/
noncomputable def deg11Upper (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i : Fin (3 ^ ℓ)) : ℕ :=
  #(H.edges ∩ cand11 L ℓ i)

lemma deg11Upper_mono {H₁ H₂ : UniformHypergraph 3 (Fin (3 ^ L))} (hsub : H₁.edges ⊆ H₂.edges)
    (ℓ : ℕ) (i : Fin (3 ^ ℓ)) : deg11Upper H₁ ℓ i ≤ deg11Upper H₂ ℓ i :=
  Finset.card_le_card (Finset.inter_subset_inter_right hsub)

lemma deg11Block_le_deg11Upper {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ : ℕ}
    {i : Fin (3 ^ ℓ)} (hi_nd : ¬ IsDefectiveBlock H ℓ i) :
    deg11Block H ℓ i ≤ deg11Upper H ℓ i := by
  classical
  rw [deg11Block_def, deg11Upper]
  let nbrs := @Finset.filter _
    (fun j : Fin (3 ^ ℓ) ↦ IsDefectivePair H ℓ i j ∧ ¬ IsDefectiveBlock H ℓ j)
    (Classical.decPred _) (Finset.univ.erase i)
  change #nbrs ≤ #(H.edges ∩ cand11 L ℓ i)
  have hex : ∀ j : Fin (3 ^ ℓ), j ∈ nbrs →
      ∃ e ∈ H.edges ∩ cand11 L ℓ i, e.image (blockOf L ℓ) = {i, j} := by
    intro j hj
    obtain ⟨hj_erase, ⟨e, heH, hesub⟩, hj_nd⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj_erase).1
    have hni : ¬ e ⊆ blockSet L ℓ i := fun h ↦ hi_nd ⟨e, heH, h⟩
    have hnj : ¬ e ⊆ blockSet L ℓ j := fun h ↦ hj_nd ⟨e, heH, h⟩
    have he_cand : e ∈ cand11 L ℓ i :=
      mem_cand11_iff.mpr ⟨H.edge_card e heH, j, hji, hesub, hni, hnj⟩
    have himg : e.image (blockOf L ℓ) = {i, j} := by
      have himg_sub : e.image (blockOf L ℓ) ⊆ {i, j} := by
        intro b hb
        obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hb
        rcases Finset.mem_union.mp (hesub hve) with hvi | hvj
        · simp [mem_blockSet_iff.mp hvi]
        · simp [mem_blockSet_iff.mp hvj]
      have hcard_le : #(e.image (blockOf L ℓ)) ≤ 2 :=
        (Finset.card_le_card himg_sub).trans (Finset.card_pair hji.symm).le
      have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e heH]; decide)
      have hcard_pos : 0 < #(e.image (blockOf L ℓ)) := Finset.card_pos.mpr (he_ne.image _)
      have hne1 : #(e.image (blockOf L ℓ)) ≠ 1 := by
        intro h1
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
        have he_b : e ⊆ blockSet L ℓ b := by
          intro v hve
          have hmem : blockOf L ℓ v ∈ ({b} : Finset (Fin (3 ^ ℓ))) :=
            hb ▸ Finset.mem_image_of_mem _ hve
          exact mem_blockSet_iff.mpr (Finset.mem_singleton.mp hmem)
        have hb_mem : b ∈ ({i, j} : Finset (Fin (3 ^ ℓ))) :=
          himg_sub (hb ▸ Finset.mem_singleton_self b)
        rcases Finset.mem_insert.mp hb_mem with rfl | hb_j
        · exact hni he_b
        · rw [Finset.mem_singleton.mp hb_j] at he_b
          exact hnj he_b
      have hcard_eq : #(e.image (blockOf L ℓ)) = 2 := by omega
      exact Finset.eq_of_subset_of_card_le himg_sub
        (by rw [hcard_eq, Finset.card_pair hji.symm])
    exact ⟨e, Finset.mem_inter.mpr ⟨heH, he_cand⟩, himg⟩
  let f : Fin (3 ^ ℓ) → Finset (Fin (3 ^ L)) := fun j ↦
    if hj : j ∈ nbrs then (hex j hj).choose else ∅
  refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_)
  · dsimp only [f]
    rw [dite_eq_left (Finset.mem_coe.mp hj)]
    exact (hex j hj).choose_spec.1
  · dsimp only [f] at hEq
    rw [dite_eq_left (Finset.mem_coe.mp hj₁), dite_eq_left (Finset.mem_coe.mp hj₂)] at hEq
    have hji₁ : j₁ ≠ i :=
      (Finset.mem_erase.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hj₁).1).1
    have himg_eq : ({i, j₁} : Finset (Fin (3 ^ ℓ))) = {i, j₂} := by
      rw [← (hex j₁ hj₁).choose_spec.2, ← (hex j₂ hj₂).choose_spec.2, hEq]
    have hj₁_in : j₁ ∈ ({i, j₂} : Finset (Fin (3 ^ ℓ))) :=
      himg_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    rcases Finset.mem_insert.mp hj₁_in with h1 | h2
    · exact absurd h1 hji₁
    · exact Finset.mem_singleton.mp h2

lemma card_cand11_le {L ℓ : ℕ} (hℓL : ℓ ≤ L) (i : Fin (3 ^ ℓ)) :
    #(cand11 L ℓ i) ≤ (3 ^ ℓ - 1) * ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1)) := by
  let A := blockSet L ℓ i
  let blockCand : Fin (3 ^ ℓ) → Finset (Finset (Fin (3 ^ L))) := fun j ↦
    let B := blockSet L ℓ j
    ((A.powersetCard 2 ×ˢ B.powersetCard 1).image (fun p ↦ p.1 ∪ p.2)) ∪
    ((A.powersetCard 1 ×ˢ B.powersetCard 2).image (fun p ↦ p.1 ∪ p.2))
  have hsub : cand11 L ℓ i ⊆ (Finset.univ.erase i).biUnion blockCand := by
    intro e he
    obtain ⟨he3, j, hji, hesub, hni, hnj⟩ := mem_cand11_iff.mp he
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
    exact subset_union_mem_two_one (disjoint_blockSet L ℓ hji.symm) he3 hesub hni hnj
  have h1 : #(cand11 L ℓ i) ≤ ∑ j ∈ Finset.univ.erase i, #(blockCand j) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ j ∈ Finset.univ.erase i, #(blockCand j) ≤
      ∑ _j ∈ Finset.univ.erase i, ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine (card_two_one_union_le A (blockSet L ℓ j)).trans ?_
    rw [card_blockSet hℓL i, card_blockSet hℓL j, choose_two_mul_add_eq]
  have h3 : ∑ _j ∈ Finset.univ.erase i, ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1)) =
      (3 ^ ℓ - 1) * ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1)) := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  exact (h1.trans h2).trans_eq h3

/-- Candidate `3`-element vertex sets for `deg12Block` (`S_i^{(1,2)}` in Appendix A). -/
noncomputable def cand12 (L ℓ : ℕ) (i : Fin (3 ^ ℓ)) : Finset (Finset (Fin (3 ^ L))) :=
  @Finset.filter _
    (fun e : Finset (Fin (3 ^ L)) ↦ ∃ j₁ j₂ : Fin (3 ^ ℓ),
      j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂ ∧
      (e ∩ blockSet L ℓ i).Nonempty ∧ (e ∩ blockSet L ℓ j₁).Nonempty ∧
      (e ∩ blockSet L ℓ j₂).Nonempty)
    (Classical.decPred _) (Finset.univ.powersetCard 3)

lemma mem_cand12_iff {L ℓ : ℕ} {i : Fin (3 ^ ℓ)} {e : Finset (Fin (3 ^ L))} :
    e ∈ cand12 L ℓ i ↔ #e = 3 ∧ ∃ j₁ j₂ : Fin (3 ^ ℓ),
      j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂ ∧
      (e ∩ blockSet L ℓ i).Nonempty ∧ (e ∩ blockSet L ℓ j₁).Nonempty ∧
      (e ∩ blockSet L ℓ j₂).Nonempty := by
  rw [cand12, (@Finset.mem_filter _ _ (Classical.decPred _) _), Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and]

lemma card_eq_three_of_mem_cand12 {L ℓ : ℕ} {i : Fin (3 ^ ℓ)} {e : Finset (Fin (3 ^ L))}
    (he : e ∈ cand12 L ℓ i) : #e = 3 :=
  (mem_cand12_iff.mp he).1

/-- Edge-monotone upper bound `X_i^{(1,2)}` on `deg12Block H ℓ i` (`appendix.tex`, Section B). -/
noncomputable def deg12Upper (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i : Fin (3 ^ ℓ)) : ℕ :=
  #(H.edges ∩ cand12 L ℓ i)

lemma deg12Upper_mono {H₁ H₂ : UniformHypergraph 3 (Fin (3 ^ L))} (hsub : H₁.edges ⊆ H₂.edges)
    (ℓ : ℕ) (i : Fin (3 ^ ℓ)) : deg12Upper H₁ ℓ i ≤ deg12Upper H₂ ℓ i :=
  Finset.card_le_card (Finset.inter_subset_inter_right hsub)

lemma deg12Block_le_deg12Upper (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i : Fin (3 ^ ℓ)) : deg12Block H ℓ i ≤ deg12Upper H ℓ i := by
  classical
  rw [deg12Block_def, deg12Upper]
  let pairs := @Finset.filter _
    (fun P : Finset (Fin (3 ^ ℓ)) ↦ ∃ j₁ j₂, P = {j₁, j₂} ∧ IsDefectiveTriple H ℓ i j₁ j₂ ∧
      ¬ IsDefectivePair H ℓ i j₁ ∧ ¬ IsDefectivePair H ℓ i j₂ ∧ ¬ IsDefectivePair H ℓ j₁ j₂)
    (Classical.decPred _) ((Finset.univ.erase i).powersetCard 2)
  change #pairs ≤ #(H.edges ∩ cand12 L ℓ i)
  have hex : ∀ P : Finset (Fin (3 ^ ℓ)), P ∈ pairs →
      ∃ e ∈ H.edges ∩ cand12 L ℓ i, (e.image (blockOf L ℓ)).erase i = P := by
    intro P hP
    obtain ⟨hP_pow, j₁, j₂, rfl, ⟨e, heH, hesub⟩, hnij₁, hnij₂, hnj₁₂⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hP
    have hsub_erase : ({j₁, j₂} : Finset (Fin (3 ^ ℓ))) ⊆ Finset.univ.erase i :=
      (Finset.mem_powersetCard.mp hP_pow).1
    have hj₁_i : j₁ ≠ i :=
      (Finset.mem_erase.mp (hsub_erase (Finset.mem_insert_self j₁ {j₂}))).1
    have hj₂_i : j₂ ≠ i :=
      (Finset.mem_erase.mp (hsub_erase (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)))).1
    have hj₁₂ : j₁ ≠ j₂ := by
      intro hEq
      subst hEq
      apply hnij₁
      refine ⟨e, heH, ?_⟩
      simpa using hesub
    have h_ne_i : (e ∩ blockSet L ℓ i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hnj₁₂
      refine ⟨e, heH, fun v hve ↦ ?_⟩
      rcases Finset.mem_union.mp (hesub hve) with h12 | hj₂
      · rcases Finset.mem_union.mp h12 with hi | hj₁
        · exact absurd (Finset.mem_inter.mpr ⟨hve, hi⟩) (hemp ▸ Finset.notMem_empty v)
        · exact Finset.mem_union_left _ hj₁
      · exact Finset.mem_union_right _ hj₂
    have h_ne_j₁ : (e ∩ blockSet L ℓ j₁).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hnij₂
      refine ⟨e, heH, fun v hve ↦ ?_⟩
      rcases Finset.mem_union.mp (hesub hve) with h12 | hj₂
      · rcases Finset.mem_union.mp h12 with hi | hj₁
        · exact Finset.mem_union_left _ hi
        · exact absurd (Finset.mem_inter.mpr ⟨hve, hj₁⟩) (hemp ▸ Finset.notMem_empty v)
      · exact Finset.mem_union_right _ hj₂
    have h_ne_j₂ : (e ∩ blockSet L ℓ j₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hnij₁
      refine ⟨e, heH, fun v hve ↦ ?_⟩
      rcases Finset.mem_union.mp (hesub hve) with h12 | hj₂
      · exact h12
      · exact absurd (Finset.mem_inter.mpr ⟨hve, hj₂⟩) (hemp ▸ Finset.notMem_empty v)
    have he_cand : e ∈ cand12 L ℓ i :=
      mem_cand12_iff.mpr ⟨H.edge_card e heH, j₁, j₂, hj₁_i, hj₂_i, hj₁₂,
        h_ne_i, h_ne_j₁, h_ne_j₂⟩
    have himg : e.image (blockOf L ℓ) = insert i {j₁, j₂} := by
      have himg_sub : e.image (blockOf L ℓ) ⊆ insert i {j₁, j₂} := by
        intro b hb
        obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hb
        rcases Finset.mem_union.mp (hesub hve) with h12 | hj₂
        · rcases Finset.mem_union.mp h12 with hi | hj₁
          · simp [mem_blockSet_iff.mp hi]
          · simp [mem_blockSet_iff.mp hj₁]
        · simp [mem_blockSet_iff.mp hj₂]
      have hsup : insert i {j₁, j₂} ⊆ e.image (blockOf L ℓ) := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · obtain ⟨v, hv⟩ := h_ne_i
          exact Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1,
            mem_blockSet_iff.mp (Finset.mem_inter.mp hv).2⟩
        · obtain ⟨v, hv⟩ := h_ne_j₁
          exact Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1,
            mem_blockSet_iff.mp (Finset.mem_inter.mp hv).2⟩
        · obtain ⟨v, hv⟩ := h_ne_j₂
          exact Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1,
            mem_blockSet_iff.mp (Finset.mem_inter.mp hv).2⟩
      exact Finset.Subset.antisymm himg_sub hsup
    have herase : (e.image (blockOf L ℓ)).erase i = {j₁, j₂} := by
      rw [himg, Finset.erase_insert]
      simp [hj₁_i.symm, hj₂_i.symm]
    exact ⟨e, Finset.mem_inter.mpr ⟨heH, he_cand⟩, herase⟩
  let f : Finset (Fin (3 ^ ℓ)) → Finset (Fin (3 ^ L)) := fun P ↦
    if hP : P ∈ pairs then (hex P hP).choose else ∅
  refine Finset.card_le_card_of_injOn f (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ hEq ↦ ?_)
  · dsimp only [f]
    rw [dite_eq_left (Finset.mem_coe.mp hP)]
    exact (hex P hP).choose_spec.1
  · dsimp only [f] at hEq
    rw [dite_eq_left (Finset.mem_coe.mp hP₁), dite_eq_left (Finset.mem_coe.mp hP₂)] at hEq
    rw [← (hex P₁ hP₁).choose_spec.2, ← (hex P₂ hP₂).choose_spec.2, hEq]

lemma card_cand12_le {L ℓ : ℕ} (hℓL : ℓ ≤ L) (i : Fin (3 ^ ℓ)) :
    #(cand12 L ℓ i) ≤ (3 ^ ℓ - 1).choose 2 * (3 ^ (L - ℓ)) ^ 3 := by
  let A := blockSet L ℓ i
  let pairCand : Finset (Fin (3 ^ ℓ)) → Finset (Finset (Fin (3 ^ L))) := fun P ↦
    @Finset.filter _
      (fun e : Finset (Fin (3 ^ L)) ↦ ∃ j₁ j₂ : Fin (3 ^ ℓ), P = {j₁, j₂} ∧
        j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂ ∧
        (e ∩ blockSet L ℓ i).Nonempty ∧ (e ∩ blockSet L ℓ j₁).Nonempty ∧
        (e ∩ blockSet L ℓ j₂).Nonempty)
      (Classical.decPred _) (Finset.univ.powersetCard 3)
  have hsub : cand12 L ℓ i ⊆ ((Finset.univ.erase i).powersetCard 2).biUnion pairCand := by
    intro e he
    obtain ⟨he3, j₁, j₂, hj₁_i, hj₂_i, hj₁₂, hni, hnj₁, hnj₂⟩ := mem_cand12_iff.mp he
    refine Finset.mem_biUnion.mpr ⟨{j₁, j₂}, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, Finset.card_pair hj₁₂⟩
      rcases Finset.mem_insert.mp hx with hx1 | hx2
      · rw [hx1]; exact Finset.mem_erase.mpr ⟨hj₁_i, Finset.mem_univ j₁⟩
      · rw [Finset.mem_singleton.mp hx2]
        exact Finset.mem_erase.mpr ⟨hj₂_i, Finset.mem_univ j₂⟩
    · refine (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ?_
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he3⟩,
        j₁, j₂, rfl, hj₁_i, hj₂_i, hj₁₂, hni, hnj₁, hnj₂⟩
  have hpair_le : ∀ P ∈ (Finset.univ.erase i).powersetCard 2,
      #(pairCand P) ≤ (3 ^ (L - ℓ)) ^ 3 := by
    intro P hP
    obtain ⟨j₁, j₂, hj₁₂, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
    let B := blockSet L ℓ j₁
    let C := blockSet L ℓ j₂
    have hpsub : pairCand {j₁, j₂} ⊆
        (((A ×ˢ B) ×ˢ C).image (fun p ↦ ({p.1.1, p.1.2, p.2} : Finset (Fin (3 ^ L))))) := by
      intro e he
      obtain ⟨he_pow, a₁, a₂, hEq, ha₁_i, ha₂_i, ha₁₂, hni, hna₁, hna₂⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _).mp he
      have he3 : #e = 3 := (Finset.mem_powersetCard.mp he_pow).2
      have ha₁_mem : a₁ ∈ ({j₁, j₂} : Finset (Fin (3 ^ ℓ))) :=
        hEq ▸ Finset.mem_insert_self a₁ {a₂}
      have ha₂_mem : a₂ ∈ ({j₁, j₂} : Finset (Fin (3 ^ ℓ))) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
      have hor : (a₁ = j₁ ∧ a₂ = j₂) ∨ (a₁ = j₂ ∧ a₂ = j₁) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_mem ha₂_mem
        rcases ha₁_mem with rfl | rfl <;> rcases ha₂_mem with rfl | rfl
        · exact absurd rfl ha₁₂
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl ha₁₂
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact subset_mem_triple_image he3 hni hna₁ hna₂
          (disjoint_blockSet L ℓ ha₁_i.symm)
          (disjoint_blockSet L ℓ ha₂_i.symm)
          (disjoint_blockSet L ℓ ha₁₂)
      · exact subset_mem_triple_image he3 hni hna₂ hna₁
          (disjoint_blockSet L ℓ ha₂_i.symm)
          (disjoint_blockSet L ℓ ha₁_i.symm)
          (disjoint_blockSet L ℓ ha₁₂.symm)
    refine (Finset.card_le_card hpsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_product,
      card_blockSet hℓL i, card_blockSet hℓL j₁, card_blockSet hℓL j₂]
    ring_nf
    exact le_rfl
  have h1 : #(cand12 L ℓ i) ≤ ∑ P ∈ (Finset.univ.erase i).powersetCard 2, #(pairCand P) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ P ∈ (Finset.univ.erase i).powersetCard 2, #(pairCand P) ≤
      ∑ _P ∈ (Finset.univ.erase i).powersetCard 2, (3 ^ (L - ℓ)) ^ 3 :=
    Finset.sum_le_sum hpair_le
  have h3 : ∑ _P ∈ (Finset.univ.erase i).powersetCard 2, (3 ^ (L - ℓ)) ^ 3 =
      (3 ^ ℓ - 1).choose 2 * (3 ^ (L - ℓ)) ^ 3 := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  exact (h1.trans h2).trans_eq h3

/-- Candidate `3`-element vertex sets for `deg21Pair` (`S_{i₁,i₂}^{(2,1)}` in Appendix A). -/
noncomputable def cand21 (L ℓ : ℕ) (i₁ i₂ : Fin (3 ^ ℓ)) : Finset (Finset (Fin (3 ^ L))) :=
  @Finset.filter _
    (fun e : Finset (Fin (3 ^ L)) ↦ ∃ j : Fin (3 ^ ℓ), j ≠ i₁ ∧ j ≠ i₂ ∧
      (e ∩ blockSet L ℓ i₁).Nonempty ∧ (e ∩ blockSet L ℓ i₂).Nonempty ∧
      (e ∩ blockSet L ℓ j).Nonempty)
    (Classical.decPred _) (Finset.univ.powersetCard 3)

lemma mem_cand21_iff {L ℓ : ℕ} {i₁ i₂ : Fin (3 ^ ℓ)} {e : Finset (Fin (3 ^ L))} :
    e ∈ cand21 L ℓ i₁ i₂ ↔ #e = 3 ∧ ∃ j : Fin (3 ^ ℓ), j ≠ i₁ ∧ j ≠ i₂ ∧
      (e ∩ blockSet L ℓ i₁).Nonempty ∧ (e ∩ blockSet L ℓ i₂).Nonempty ∧
      (e ∩ blockSet L ℓ j).Nonempty := by
  rw [cand21, (@Finset.mem_filter _ _ (Classical.decPred _) _), Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and]

lemma card_eq_three_of_mem_cand21 {L ℓ : ℕ} {i₁ i₂ : Fin (3 ^ ℓ)} {e : Finset (Fin (3 ^ L))}
    (he : e ∈ cand21 L ℓ i₁ i₂) : #e = 3 :=
  (mem_cand21_iff.mp he).1

lemma cand21_comm (L ℓ : ℕ) (i₁ i₂ : Fin (3 ^ ℓ)) :
    cand21 L ℓ i₁ i₂ = cand21 L ℓ i₂ i₁ := by
  ext e
  simp only [mem_cand21_iff]
  constructor <;> (rintro ⟨he, j, h1, h2, hn1, hn2, hnj⟩; exact ⟨he, j, h2, h1, hn2, hn1, hnj⟩)

/-- Edge-monotone upper bound `X_{i₁,i₂}^{(2,1)}` on `deg21Pair H ℓ i₁ i₂` (`appendix.tex`). -/
noncomputable def deg21Upper (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ)
    (i₁ i₂ : Fin (3 ^ ℓ)) : ℕ :=
  #(H.edges ∩ cand21 L ℓ i₁ i₂)

lemma deg21Upper_comm (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) (i₁ i₂ : Fin (3 ^ ℓ)) :
    deg21Upper H ℓ i₁ i₂ = deg21Upper H ℓ i₂ i₁ := by
  simp only [deg21Upper, cand21_comm]

lemma deg21Upper_mono {H₁ H₂ : UniformHypergraph 3 (Fin (3 ^ L))} (hsub : H₁.edges ⊆ H₂.edges)
    (ℓ : ℕ) (i₁ i₂ : Fin (3 ^ ℓ)) : deg21Upper H₁ ℓ i₁ i₂ ≤ deg21Upper H₂ ℓ i₁ i₂ :=
  Finset.card_le_card (Finset.inter_subset_inter_right hsub)

lemma deg21Pair_le_deg21Upper {H : UniformHypergraph 3 (Fin (3 ^ L))} {ℓ : ℕ}
    {i₁ i₂ : Fin (3 ^ ℓ)} (hn12 : ¬ IsDefectivePair H ℓ i₁ i₂) :
    deg21Pair H ℓ i₁ i₂ ≤ deg21Upper H ℓ i₁ i₂ := by
  classical
  rw [deg21Pair_def, deg21Upper]
  let nbrs := @Finset.filter _
    (fun j : Fin (3 ^ ℓ) ↦ IsDefectiveTriple H ℓ i₁ i₂ j ∧
      ¬ IsDefectivePair H ℓ i₁ j ∧ ¬ IsDefectivePair H ℓ i₂ j)
    (Classical.decPred _) ((Finset.univ.erase i₁).erase i₂)
  change #nbrs ≤ #(H.edges ∩ cand21 L ℓ i₁ i₂)
  have hex : ∀ j : Fin (3 ^ ℓ), j ∈ nbrs →
      ∃ e ∈ H.edges ∩ cand21 L ℓ i₁ i₂, e.image (blockOf L ℓ) = {i₁, i₂, j} := by
    intro j hj
    obtain ⟨hj_erase, ⟨e, heH, hesub⟩, hnij₁, hnij₂⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hj
    have hj_i₂ : j ≠ i₂ := (Finset.mem_erase.mp hj_erase).1
    have hj_i₁ : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj_erase).2).1
    have h_ne_i₁ : (e ∩ blockSet L ℓ i₁).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hnij₂
      refine ⟨e, heH, fun v hve ↦ ?_⟩
      rcases Finset.mem_union.mp (hesub hve) with h12 | hj_mem
      · rcases Finset.mem_union.mp h12 with hi₁ | hi₂
        · exact absurd (Finset.mem_inter.mpr ⟨hve, hi₁⟩) (hemp ▸ Finset.notMem_empty v)
        · exact Finset.mem_union_left _ hi₂
      · exact Finset.mem_union_right _ hj_mem
    have h_ne_i₂ : (e ∩ blockSet L ℓ i₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hnij₁
      refine ⟨e, heH, fun v hve ↦ ?_⟩
      rcases Finset.mem_union.mp (hesub hve) with h12 | hj_mem
      · rcases Finset.mem_union.mp h12 with hi₁ | hi₂
        · exact Finset.mem_union_left _ hi₁
        · exact absurd (Finset.mem_inter.mpr ⟨hve, hi₂⟩) (hemp ▸ Finset.notMem_empty v)
      · exact Finset.mem_union_right _ hj_mem
    have h_ne_j : (e ∩ blockSet L ℓ j).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hn12
      refine ⟨e, heH, fun v hve ↦ ?_⟩
      rcases Finset.mem_union.mp (hesub hve) with h12 | hj_mem
      · exact h12
      · exact absurd (Finset.mem_inter.mpr ⟨hve, hj_mem⟩) (hemp ▸ Finset.notMem_empty v)
    have he_cand : e ∈ cand21 L ℓ i₁ i₂ :=
      mem_cand21_iff.mpr ⟨H.edge_card e heH, j, hj_i₁, hj_i₂, h_ne_i₁, h_ne_i₂, h_ne_j⟩
    have himg : e.image (blockOf L ℓ) = {i₁, i₂, j} := by
      have himg_sub : e.image (blockOf L ℓ) ⊆ {i₁, i₂, j} := by
        intro b hb
        obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hb
        rcases Finset.mem_union.mp (hesub hve) with h12 | hj_mem
        · rcases Finset.mem_union.mp h12 with hi₁ | hi₂
          · simp [mem_blockSet_iff.mp hi₁]
          · simp [mem_blockSet_iff.mp hi₂]
        · simp [mem_blockSet_iff.mp hj_mem]
      have hsup : ({i₁, i₂, j} : Finset (Fin (3 ^ ℓ))) ⊆ e.image (blockOf L ℓ) := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · obtain ⟨v, hv⟩ := h_ne_i₁
          exact Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1,
            mem_blockSet_iff.mp (Finset.mem_inter.mp hv).2⟩
        · obtain ⟨v, hv⟩ := h_ne_i₂
          exact Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1,
            mem_blockSet_iff.mp (Finset.mem_inter.mp hv).2⟩
        · obtain ⟨v, hv⟩ := h_ne_j
          exact Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1,
            mem_blockSet_iff.mp (Finset.mem_inter.mp hv).2⟩
      exact Finset.Subset.antisymm himg_sub hsup
    exact ⟨e, Finset.mem_inter.mpr ⟨heH, he_cand⟩, himg⟩
  let f : Fin (3 ^ ℓ) → Finset (Fin (3 ^ L)) := fun j ↦
    if hj : j ∈ nbrs then (hex j hj).choose else ∅
  refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_)
  · dsimp only [f]
    rw [dite_eq_left (Finset.mem_coe.mp hj)]
    exact (hex j hj).choose_spec.1
  · dsimp only [f] at hEq
    rw [dite_eq_left (Finset.mem_coe.mp hj₁), dite_eq_left (Finset.mem_coe.mp hj₂)] at hEq
    have hj₁_erase := ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hj₁).1
    have hj₁_i₂ : j₁ ≠ i₂ := (Finset.mem_erase.mp hj₁_erase).1
    have hj₁_i₁ : j₁ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁_erase).2).1
    have himg_eq : ({i₁, i₂, j₁} : Finset (Fin (3 ^ ℓ))) = {i₁, i₂, j₂} := by
      rw [← (hex j₁ hj₁).choose_spec.2, ← (hex j₂ hj₂).choose_spec.2, hEq]
    have hj₁_in : j₁ ∈ ({i₁, i₂, j₂} : Finset (Fin (3 ^ ℓ))) :=
      himg_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁_in
    rcases hj₁_in with h1 | h2 | h3
    · exact absurd h1 hj₁_i₁
    · exact absurd h2 hj₁_i₂
    · exact h3

lemma card_cand21_le {L ℓ : ℕ} (hℓL : ℓ ≤ L) {i₁ i₂ : Fin (3 ^ ℓ)} (hi₁₂ : i₁ ≠ i₂) :
    #(cand21 L ℓ i₁ i₂) ≤ (3 ^ ℓ - 2) * (3 ^ (L - ℓ)) ^ 3 := by
  let A := blockSet L ℓ i₁
  let B := blockSet L ℓ i₂
  let blockCand : Fin (3 ^ ℓ) → Finset (Finset (Fin (3 ^ L))) := fun j ↦
    ((A ×ˢ B) ×ˢ blockSet L ℓ j).image (fun p ↦ ({p.1.1, p.1.2, p.2} : Finset (Fin (3 ^ L))))
  let rem := (Finset.univ.erase i₁).erase i₂
  have hsub : cand21 L ℓ i₁ i₂ ⊆ rem.biUnion blockCand := by
    intro e he
    obtain ⟨he3, j, hj_i₁, hj_i₂, hni₁, hni₂, hnj⟩ := mem_cand21_iff.mp he
    refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨hj_i₂, Finset.mem_erase.mpr ⟨hj_i₁, Finset.mem_univ j⟩⟩
    · exact subset_mem_triple_image he3 hni₁ hni₂ hnj
        (disjoint_blockSet L ℓ hi₁₂)
        (disjoint_blockSet L ℓ hj_i₁.symm)
        (disjoint_blockSet L ℓ hj_i₂.symm)
  have hrem_card : #rem = 3 ^ ℓ - 2 := by
    have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩
    rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]
    rfl
  have h1 : #(cand21 L ℓ i₁ i₂) ≤ ∑ j ∈ rem, #(blockCand j) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ j ∈ rem, #(blockCand j) ≤ ∑ _j ∈ rem, (3 ^ (L - ℓ)) ^ 3 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product,
      card_blockSet hℓL i₁, card_blockSet hℓL i₂, card_blockSet hℓL j]
    ring_nf
    exact le_rfl
  have h3 : ∑ _j ∈ rem, (3 ^ (L - ℓ)) ^ 3 = (3 ^ ℓ - 2) * (3 ^ (L - ℓ)) ^ 3 := by
    rw [Finset.sum_const, smul_eq_mul, hrem_card]
  exact (h1.trans h2).trans_eq h3

/-- Edge-monotone crossing-edge envelope upper-bounding `#(levelHypergraph H ℓ).edges`. -/
noncomputable def levelEdgeUpper (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) : ℝ :=
  ((3 ^ ℓ - 1).choose 2 : ℝ) * (nu1 H ℓ : ℝ) +
    ((3 ^ ℓ - 2 : ℕ) : ℝ) * (nu2Upper H ℓ : ℝ) + (#H.edges : ℝ)

lemma levelEdgeUpper_def (H : UniformHypergraph 3 (Fin (3 ^ L))) (ℓ : ℕ) :
    levelEdgeUpper H ℓ =
      ((3 ^ ℓ - 1).choose 2 : ℝ) * (nu1 H ℓ : ℝ) +
        ((3 ^ ℓ - 2 : ℕ) : ℝ) * (nu2Upper H ℓ : ℝ) + (#H.edges : ℝ) := rfl

lemma nu1_mono {H₁ H₂ : UniformHypergraph 3 (Fin (3 ^ L))} (hsub : H₁.edges ⊆ H₂.edges)
    (ℓ : ℕ) : nu1 H₁ ℓ ≤ nu1 H₂ ℓ := by
  rw [nu1_def, nu1_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  obtain ⟨hi_univ, e, heH₁, hesub⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _).mp hi
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨hi_univ, e, hsub heH₁, hesub⟩

lemma levelEdgeUpper_mono {H₁ H₂ : UniformHypergraph 3 (Fin (3 ^ L))}
    (hsub : H₁.edges ⊆ H₂.edges) (ℓ : ℕ) :
    levelEdgeUpper H₁ ℓ ≤ levelEdgeUpper H₂ ℓ := by
  unfold levelEdgeUpper
  exact add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nu1_mono hsub ℓ)) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nu2Upper_mono hsub ℓ)) (Nat.cast_nonneg _)))
    (Nat.cast_le.mpr (Finset.card_le_card hsub))

lemma card_levelHypergraph_edges_le_levelEdgeUpper (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (ℓ : ℕ) : (#(levelHypergraph H ℓ).edges : ℝ) ≤ levelEdgeUpper H ℓ := by
  have hnat := card_levelHypergraph_edges_le H ℓ
  have hnu2 := nu2_le_nu2Upper H ℓ
  have htot : #(levelHypergraph H ℓ).edges ≤
      (3 ^ ℓ - 1).choose 2 * nu1 H ℓ + (3 ^ ℓ - 2) * nu2Upper H ℓ + #H.edges :=
    hnat.trans (by gcongr)
  exact (Nat.cast_le.mpr htot).trans_eq (by simp [levelEdgeUpper])

/-- Edge-monotone upper-typical envelope: implies `IsUpperTypical` and is closed downward under
`H₁.edges ⊆ H₂.edges` (used for general-`n` dummy-vertex padding). -/
def IsStrongUpperTypical (θ mBar ε : ℝ) (H : UniformHypergraph 3 (Fin (3 ^ L))) : Prop :=
  (#H.edges : ℝ) ≤ (1 + ε) * mBar ∧
    ∀ ℓ : ℕ, minLevel mBar ≤ ℓ → ℓ ≤ L →
      levelEdgeUpper H ℓ ≤ eMax θ mBar ∧
      (nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ ∧
      (nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ ∧
      (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar) ∧
      (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar) ∧
      (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ → (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max mBar)

lemma isStrongUpperTypical_def (θ mBar ε : ℝ) (H : UniformHypergraph 3 (Fin (3 ^ L))) :
    IsStrongUpperTypical θ mBar ε H ↔
      (#H.edges : ℝ) ≤ (1 + ε) * mBar ∧
        ∀ ℓ : ℕ, minLevel mBar ≤ ℓ → ℓ ≤ L →
          levelEdgeUpper H ℓ ≤ eMax θ mBar ∧
          (nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ ∧
          (nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ ∧
          (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar) ∧
          (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar) ∧
          (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ → (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max mBar) :=
  Iff.rfl

lemma IsStrongUpperTypical.mono {θ mBar ε : ℝ} {H₁ H₂ : UniformHypergraph 3 (Fin (3 ^ L))}
    (hsub : H₁.edges ⊆ H₂.edges) (h₂ : IsStrongUpperTypical θ mBar ε H₂) :
    IsStrongUpperTypical θ mBar ε H₁ := by
  refine ⟨?_, fun ℓ hmin hℓL ↦ ?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans h₂.1
  · obtain ⟨hE, hnu1, hnu2, hd11, hd12, hd21⟩ := h₂.2 ℓ hmin hℓL
    refine ⟨(levelEdgeUpper_mono hsub ℓ).trans hE,
      (Nat.cast_le.mpr (nu1_mono hsub ℓ)).trans hnu1,
      (Nat.cast_le.mpr (nu2Upper_mono hsub ℓ)).trans hnu2,
      fun i ↦ (Nat.cast_le.mpr (deg11Upper_mono hsub ℓ i)).trans (hd11 i),
      fun i ↦ (Nat.cast_le.mpr (deg12Upper_mono hsub ℓ i)).trans (hd12 i),
      fun i₁ i₂ hi ↦ (Nat.cast_le.mpr (deg21Upper_mono hsub ℓ i₁ i₂)).trans (hd21 i₁ i₂ hi)⟩

private lemma natCast_sup_le_real {α : Type*} (S : Finset α) (f : α → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x ∈ S, (f x : ℝ) ≤ B) : ((S.sup f : ℕ) : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hB
  · obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_sup S hne f
    rw [heq]
    exact hf x hx

lemma IsStrongUpperTypical.isUpperTypical {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} (h : IsStrongUpperTypical θ mBar ε H) :
    IsUpperTypical θ mBar ε H := by
  refine ⟨h.1, fun ℓ hmin hℓL ↦ ?_⟩
  obtain ⟨hE, hnu1, hnu2, hd11, hd12, hd21⟩ := h.2 ℓ hmin hℓL
  let i₀ : Fin (3 ^ ℓ) := ⟨0, Nat.pow_pos (by decide)⟩
  have hd11_nn : 0 ≤ d11Max mBar := (Nat.cast_nonneg _).trans (hd11 i₀)
  have hd12_nn : 0 ≤ d12Max mBar := (Nat.cast_nonneg _).trans (hd12 i₀)
  have hd21_nn : 0 ≤ d21Max mBar := hd11_nn
  refine ⟨(card_levelHypergraph_edges_le_levelEdgeUpper H ℓ).trans hE, hnu1, ?_, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (nu2_le_nu2Upper H ℓ)).trans hnu2
  · rw [deg11_def]
    refine natCast_sup_le_real _ _ hd11_nn fun i hi ↦ ?_
    have hi_nd := ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hi).2
    exact (Nat.cast_le.mpr (deg11Block_le_deg11Upper hi_nd)).trans (hd11 i)
  · rw [deg12_def]
    refine natCast_sup_le_real _ _ hd12_nn fun i _ ↦ ?_
    exact (Nat.cast_le.mpr (deg12Block_le_deg12Upper H ℓ i)).trans (hd12 i)
  · rw [deg21_def]
    refine natCast_sup_le_real _ _ hd21_nn fun p hp ↦ ?_
    obtain ⟨hp12, hn12⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hp).2
    exact (Nat.cast_le.mpr (deg21Pair_le_deg21Upper hn12)).trans (hd21 p.1 p.2 hp12)

lemma IsStrongUpperTypical.isTypical {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))} (hlow : (1 - ε) * mBar ≤ (#H.edges : ℝ))
    (h : IsStrongUpperTypical θ mBar ε H) : IsTypical θ mBar ε H :=
  ⟨⟨hlow, h.1⟩, h.isUpperTypical.2⟩

end MonotoneEnvelopes

end Papers.arxiv_2605_09970
