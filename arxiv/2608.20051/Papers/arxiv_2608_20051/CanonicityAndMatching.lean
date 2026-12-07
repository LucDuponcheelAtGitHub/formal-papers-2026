module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Jónás, "A Canonical m-Atomic
   Decomposition of Bipartite Graphs via a Grid Model", arXiv:2608.20051,
   https://arxiv.org/abs/2608.20051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20051.CoreIntersections
public import Papers.arxiv_2608_20051.EmbeddedDigraphs
public import Papers.arxiv_2608_20051.ExcessiveComponents

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Matching Factorization, E-Block Intersection, Core SCC Invariance, and Canonical Uniqueness

This module formalizes singleton collapse on excessive bricks, matching factorization across
arbitrary excessive decompositions, the intersection characterization of the $E$-block,
choice-independence of the core embedded strongly connected components, and canonical uniqueness
of the excessive decomposition in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2608_20051.ExcessiveDecomp.eq_singleton_of_isExcessive`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.maxMatchingSize_eq_sum`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.isMaxGridMatching_iff`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.isForbiddenDot_of_ne`: singleton collapse on
  excessive bricks, matching factorization, and forbidden inter-block dots for arbitrary excessive
  decompositions.
- `Papers.arxiv_2608_20051.ExcessiveDecomp.top_isAdmissibleIdeal_of_eBlock`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.iInter_eBlock_row_col_eq`: intersection
  characterization of the $E$-block even when $D$ is absent.
- `Papers.arxiv_2608_20051.ExcessiveDecomp.core_isEmbeddingBrick`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.core_scc_eq_cBlocks`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.core_scc_invariant`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.core_scc_of_maxGridMatching`: SCC invariance on the
  core brick.
- `Papers.arxiv_2608_20051.ExcessiveDecomp.core_row_col_eq_sdiff`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.canonical_unique`,
  `Papers.arxiv_2608_20051.excessiveDecompWith_canonical_unique`: canonical uniqueness of the
  excessive decomposition.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 6 (Corollary 6.5, lines 1431--1438): $E$-block intersection without $D$.
- Section 8 (Corollary 8.14, Theorem 8.15, lines 1800--1825): choice-independence of embedded
  SCCs and canonical uniqueness.
- Section 9 (Lemma 9.1, lines 1841--1853): matching factorization.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20051

section MatchingFactorization

variable {V : Type*}

private lemma foldr_union_mem_aux {α : Type*} [DecidableEq V] (f : α → Finset V)
    (l : List α) (v : V) : v ∈ l.foldr (fun B acc ↦ f B ∪ acc) ∅ ↔ ∃ B ∈ l, v ∈ f B := by
  induction l <;> simp [*]

private lemma foldr_union_card_aux {α : Type*} [DecidableEq V] (f : α → Finset V)
    (l : List α) (hpw : l.Pairwise (fun B₁ B₂ ↦ Disjoint (f B₁) (f B₂))) :
    (l.foldr (fun B acc ↦ f B ∪ acc) ∅).card = (l.map (fun B ↦ (f B).card)).sum := by
  induction l with
  | nil => simp
  | cons B tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hpw
    have hdisj : Disjoint (f B) (tl.foldr (fun B' acc ↦ f B' ∪ acc) ∅) :=
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        let ⟨B', hB', hv'⟩ := (foldr_union_mem_aux f tl v).mp hv₂
        Finset.disjoint_left.mp (hd B' hB') hv₁ hv'
    simp only [List.foldr_cons, Finset.card_union_of_disjoint hdisj, List.map_cons, List.sum_cons,
      ih htl]

private lemma eq_of_isBrickSeqPartition_singleton {T₀ B : Brick V}
    (hpart : IsBrickSeqPartition T₀ [B]) : B = T₀ :=
  IsSubBrick.antisymm (hpart.isSubBrick List.mem_cons_self)
    ⟨fun y hy ↦ let ⟨_, hB', hyB'⟩ := (hpart.2.2.1 y).mp hy; List.mem_singleton.mp hB' ▸ hyB',
     fun x hx ↦ let ⟨_, hB', hxB'⟩ := (hpart.2.2.2 x).mp hx; List.mem_singleton.mp hB' ▸ hxB'⟩

private lemma not_prefix_cBlocks_of_isExcessive {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hexc : IsExcessive G T₀)
    {l₁ l₂ : List (Brick V)} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) (hbtf : IsBTF G T₀ (l₁ ++ l₂))
    (hsub : ∀ C ∈ l₁, C ∈ dec.cBlocks)
    (hpw : l₁.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col)) : False := by
  classical
  obtain ⟨_, hR, hC, hhole⟩ := hbtf.split_hole hl₁ hl₂
  have hR₁_sub : l₁.foldr (fun (B : Brick V) acc ↦ B.row ∪ acc) ∅ ⊆ T₀.row := fun y hy ↦
    let ⟨B, hB, hyB⟩ := (foldr_union_mem_aux Brick.row l₁ y).mp hy
    (hbtf.1.isSubBrick (List.mem_append_left _ hB)).1 hyB
  have hdisj : Disjoint (l₁.foldr (fun B acc ↦ B.col ∪ acc) ∅)
      (T₀.row \ l₁.foldr (fun B acc ↦ B.row ∪ acc) ∅) :=
    Finset.disjoint_left.mpr fun x hxC hxR ↦
      let ⟨B, hB, hxB⟩ := (foldr_union_mem_aux Brick.col l₁ x).mp hxC
      T₀.notMem_row_of_mem_col ((hbtf.1.isSubBrick (List.mem_append_left _ hB)).2 hxB)
        (Finset.mem_sdiff.mp hxR).1
  let V₀ : Brick V := ⟨T₀.row \ l₁.foldr (fun B acc ↦ B.row ∪ acc) ∅,
    l₁.foldr (fun B acc ↦ B.col ∪ acc) ∅, hR, hC, hdisj⟩
  have hcard : (l₁.foldr (fun (B : Brick V) acc ↦ B.col ∪ acc) ∅).card =
      (l₁.foldr (fun (B : Brick V) acc ↦ B.row ∪ acc) ∅).card := by
    rw [foldr_union_card_aux Brick.col l₁ (hpw.imp (·.2)),
      foldr_union_card_aux Brick.row l₁ (hpw.imp (·.1))]
    congr 1; exact List.map_congr_left fun C hC ↦ (dec.cBlocks_spec C (hsub C hC)).1
  have hv_lt := (isExcessive_iff_forall_isHole_vcount_lt_long G T₀).mp hexc V₀ (hhole hR hC hdisj)
  rw [T₀.long_of_le hle, Brick.vcount_def] at hv_lt
  dsimp only [V₀] at hv_lt
  rw [Finset.card_sdiff_of_subset hR₁_sub, hcard] at hv_lt
  have := Finset.card_le_card hR₁_sub; omega

/-- Every `ExcessiveDecomp G T₀` of an excessive vertically oriented brick `T₀` collapses to a
single block `[T₀]`: `dBlock = none`, and either `T₀.IsBalanced ∧ cBlocks = [T₀] ∧ eBlock = none`
or `T₀.IsVertical ∧ cBlocks = [] ∧ eBlock = some T₀`. -/
theorem ExcessiveDecomp.eq_singleton_of_isExcessive {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hexc : IsExcessive G T₀) :
    dec.dBlock = none ∧ dec.toList = [T₀] ∧
      ((T₀.IsBalanced ∧ dec.cBlocks = [T₀] ∧ dec.eBlock = none) ∨
        (T₀.IsVertical ∧ dec.cBlocks = [] ∧ dec.eBlock = some T₀)) := by
  have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
    rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
  have hD : dec.dBlock = none := Option.eq_none_iff_forall_ne_some.mpr fun D hD' ↦
    hnd (dec.dBlock_isSome_iff.mp (by simp [hD']))
  have hpwC : dec.cBlocks.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col) :=
    (List.pairwise_append.mp (List.pairwise_append.mp dec.isBTF.1.2.1).1).2.1
  by_cases hbal : T₀.IsBalanced
  · have hE : dec.eBlock = none := Option.eq_none_iff_forall_ne_some.mpr fun E hE' ↦
      (dec.eBlock_isSome_iff.mp (by simp [hE'])).elim (· hbal) hnd
    have hbtf_c : IsBTF G T₀ dec.cBlocks := by simpa [hD, hE] using dec.isBTF
    have hc_len : dec.cBlocks.length = 1 := by
      by_contra hne1
      have := List.length_pos_of_ne_nil hbtf_c.1.ne_nil
      exact not_prefix_cBlocks_of_isExcessive dec hle hexc (by simp [hbtf_c.1.ne_nil])
        (List.ne_nil_of_length_pos (by simp; omega))
        ((List.take_append_drop 1 dec.cBlocks).symm ▸ hbtf_c)
        (fun _ h ↦ List.mem_of_mem_take h) (hpwC.sublist (List.take_sublist 1 _))
    obtain ⟨C, hC⟩ := List.length_eq_one_iff.mp hc_len
    obtain rfl := eq_of_isBrickSeqPartition_singleton (B := C) (hC ▸ hbtf_c.1)
    exact ⟨hD, by simp [ExcessiveDecomp.toList_def, hD, hE, hC], Or.inl ⟨hbal, hC, hE⟩⟩
  · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (dec.eBlock_isSome_iff.mpr (Or.inl hbal))
    have hc_nil : dec.cBlocks = [] := by_contra fun hneC ↦
      not_prefix_cBlocks_of_isExcessive dec hle hexc hneC (List.cons_ne_nil E [])
        (by simpa [hD, hE] using dec.isBTF) (fun _ h ↦ h) hpwC
    rw [eq_of_isBrickSeqPartition_singleton (B := E)
      (by simpa [hD, hc_nil, hE] using dec.isBTF.1)] at hE
    have hver : T₀.IsVertical := by
      rw [Brick.isBalanced_iff] at hbal; rw [Brick.isVertical_iff]; omega
    exact ⟨hD, by simp [ExcessiveDecomp.toList_def, hD, hc_nil, hE], Or.inr ⟨hver, hc_nil, hE⟩⟩

private lemma ExcessiveDecomp.block_maxMatchingSize_eq_small {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B)
    {B : Brick V} (hB : B ∈ dec.toList) : maxMatchingSize G B = B.small := by
  have hnd : ¬ IsDeficient G B := fun hd ↦ by
    have := isExcessive_iff.mp (dec.forall_isExcessive B hB); rw [isDeficient_iff] at hd; omega
  exact (maxMatchingSize_eq_small_iff_satisfiesHoleCondition (hno_blocks B hB)).mpr
    ((satisfiesHoleCondition_iff_not_isDeficient G B).mpr hnd)

/-- Additive matching number across an arbitrary `ExcessiveDecomp`: `maxMatchingSize G T₀`
equals both `(dec.toList.map Brick.small).sum` and `(dec.toList.map (maxMatchingSize G)).sum`. -/
theorem ExcessiveDecomp.maxMatchingSize_eq_sum {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    maxMatchingSize G T₀ = (dec.toList.map Brick.small).sum ∧
      maxMatchingSize G T₀ = (dec.toList.map (maxMatchingSize G)).sum := by
  have hmap : dec.toList.map (maxMatchingSize G) = dec.toList.map Brick.small :=
    List.map_congr_left fun B hB ↦ dec.block_maxMatchingSize_eq_small hno_blocks hB
  suffices h : maxMatchingSize G T₀ = (dec.toList.map Brick.small).sum from ⟨h, by rw [hmap, h]⟩
  have hno := dec.noIsolated hno_blocks
  by_cases hexc : IsExcessive G T₀
  · have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
      rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
    have hm := (maxMatchingSize_eq_small_iff_satisfiesHoleCondition hno).mpr
      ((satisfiesHoleCondition_iff_not_isDeficient G T₀).mpr hnd)
    rw [hm, (dec.eq_singleton_of_isExcessive hle hexc).2.1, List.map_singleton, List.sum_singleton]
  · have hnu := maxMatchingSize_eq_small_sub_deficit hno hexc
    rw [T₀.small_of_le hle] at hnu
    have hsum_col := dec.isBTF.1.sum_col_card
    have hcsum : (dec.cBlocks.map Brick.small).sum = (dec.cBlocks.map (·.col.card)).sum := by
      congr 1; exact List.map_congr_left fun C hC ↦ C.small_of_le (dec.cBlocks_spec C hC).1.le
    have hes : (dec.eBlock.toList.map Brick.small).sum =
        (dec.eBlock.toList.map (·.col.card)).sum := by
      cases hE : dec.eBlock <;> simp [hE, Brick.small_of_le, fun h ↦ (dec.eBlock_spec _ h).1.le]
    rw [ExcessiveDecomp.toList_def]
    simp only [List.map_append, List.sum_append] at hsum_col ⊢
    cases hD : dec.dBlock with
    | none =>
      have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
        have := dec.dBlock_isSome_iff.mpr hd; simp [hD] at this
      have hdef0 : (deficit G T₀).toNat = 0 := by rw [isDeficient_iff, deficit_def] at *; omega
      simp only [hD, Option.toList_none, List.map_nil, List.sum_nil, zero_add] at hsum_col ⊢
      omega
    | some D =>
      have hDsp := dec.dBlock_spec D hD
      have hDimb := D.imb_of_ge hDsp.1.le
      have hDs : D.small = D.row.card := D.small_of_ge hDsp.1.le
      simp only [hD, Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at hsum_col ⊢
      omega

private lemma isForbiddenDot_of_admissibleIdeal {G : SimpleGraph V}
    {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hne : ¬ IsExcessive G T₀) (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B)
    (J : LowerSet (CBlockPoset dec)) (hJ : IsAdmissibleIdeal dec J) {cell : V × V}
    (hrow : cell.1 ∈ neighborsInRow G T₀ (idealColSet dec J))
    (hcol : cell.2 ∈ T₀.col ∧ cell.2 ∉ idealColSet dec J) (hd : HasDot G cell) :
    IsForbiddenDot G T₀ cell := by
  classical
  have hmh := idealHole_isMaxHole dec hle hne hno_blocks J hJ
  refine (isForbiddenDot_of_mem_remoteMate (dec.noIsolated hno_blocks) hne hmh ?_ ?_ hd).1
  · rwa [remoteMate_row, idealHole_row, Finset.sdiff_sdiff_eq_self (neighborsInRow_subset G T₀ _)]
  · rwa [remoteMate_col, idealHole_col, Finset.mem_sdiff]

/-- Every dot joining distinct blocks `B₁ ≠ B₂` in an arbitrary `ExcessiveDecomp` (`NoIsolated`
blocks) is forbidden (`IsForbiddenDot G T₀ cell`). -/
theorem ExcessiveDecomp.isForbiddenDot_of_ne {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) {B₁ B₂ : Brick V}
    (hB₁ : B₁ ∈ dec.toList) (hB₂ : B₂ ∈ dec.toList) (hne : B₁ ≠ B₂)
    {cell : V × V} (hr : cell.1 ∈ B₁.row) (hc : cell.2 ∈ B₂.col) (hd : HasDot G cell) :
    IsForbiddenDot G T₀ cell := by
  classical
  by_cases hexc : IsExcessive G T₀
  · have hto := (dec.eq_singleton_of_isExcessive hle hexc).2.1
    rw [hto] at hB₁ hB₂
    exact (hne ((List.mem_singleton.mp hB₁).trans (List.mem_singleton.mp hB₂).symm)).elim
  · have hbtf : IsBTF G T₀ dec.toList := ExcessiveDecomp.toList_def dec ▸ dec.isBTF
    have hpart := hbtf.1; have hpw := ((isBTF_iff_pairwise G T₀ dec.toList).mp hbtf).2
    rcases (dec.mem_toList_iff B₁).mp hB₁ with hD | ⟨k, hkEq⟩ | hE
    · refine isForbiddenDot_of_admissibleIdeal dec hle hexc hno_blocks ⊥
        (isAdmissibleIdeal_of_dBlock_isSome (by simp [hD]) ⊥) ?_
        ⟨(hpart.isSubBrick hB₂).2 hc, ?_⟩ hd
      · rw [mem_neighborsInRow_idealColSet dec hno_blocks]; exact Or.inl ⟨B₁, hD, hr⟩
      · rw [mem_idealColSet]; rintro (⟨D', hD', hcD'⟩ | ⟨_, hp, _⟩)
        · obtain rfl : D' = B₁ := Option.some.inj (hD'.symm.trans hD)
          exact hne (hpart.eq_of_mem_col hB₁ hB₂ hcD' hc)
        · exact LowerSet.notMem_bot hp
    · have hnotD : ∀ D, dec.dBlock = some D → B₂ ≠ D := fun D hD hEq ↦ by
        subst hEq
        have hpwD : (B₂ :: (dec.cBlocks ++ dec.eBlock.toList)).Pairwise
            (fun X Y ↦ ∀ x ∈ X.col, ∀ y ∈ Y.row, ¬ G.Adj x y) := by
          simpa [ExcessiveDecomp.toList_def, hD] using hpw
        exact (List.pairwise_cons.mp hpwD).1 B₁
          (List.mem_append_left _ (hkEq ▸ List.getElem_mem k.2)) cell.2 hc cell.1 hr hd
      let J : LowerSet (CBlockPoset dec) :=
        ⟨{p : CBlockPoset dec | p.val.1 ≤ k.1}, fun _ _ hle' hp ↦
          (CBlockPoset.le_implies_val_le hle').trans hp⟩
      have hkJ : (⟨k⟩ : CBlockPoset dec) ∈ J := show k.1 ≤ k.1 from le_rfl
      have hnot_le : ∀ m : Fin dec.cBlocks.length, B₂ = dec.cBlocks[m.1] → k.1 < m.1 := by
        intro m hmEq; by_contra! hle'
        have hlt : m.1 < k.1 := Nat.lt_of_le_of_ne hle' fun h ↦ hne (hkEq.trans (by simp [hmEq, h]))
        have hpwC := (List.pairwise_append.mp
          (List.pairwise_append.mp (ExcessiveDecomp.toList_def dec ▸ hpw)).1).2.1
        exact (List.pairwise_iff_getElem.mp hpwC) m.1 k.1 m.2 k.2 hlt
          cell.2 (hmEq ▸ hc) cell.1 (hkEq ▸ hr) hd
      have hJ : IsAdmissibleIdeal dec J := by
        rw [isAdmissibleIdeal_iff]
        refine ⟨fun _ ↦ ⟨⟨k⟩, hkJ⟩, fun hE huniv ↦ ?_⟩
        rcases (dec.mem_toList_iff B₂).mp hB₂ with hD₂ | ⟨m, hmEq⟩ | hE₂
        · exact hnotD B₂ hD₂ rfl
        · have hm := hnot_le m hmEq
          have : (⟨m⟩ : CBlockPoset dec) ∈ J := (Set.eq_univ_iff_forall.mp huniv) ⟨m⟩
          change m.1 ≤ k.1 at this; omega
        · simp [hE] at hE₂
      refine isForbiddenDot_of_admissibleIdeal dec hle hexc hno_blocks J hJ
        ?_ ⟨(hpart.isSubBrick hB₂).2 hc, ?_⟩ hd
      · rw [mem_neighborsInRow_idealColSet dec hno_blocks]; exact Or.inr ⟨⟨k⟩, hkJ, hkEq ▸ hr⟩
      · intro hx
        rcases (dec.mem_toList_iff B₂).mp hB₂ with hD₂ | ⟨m, hmEq⟩ | hE₂
        · exact hnotD B₂ hD₂ rfl
        · have hm := hnot_le m hmEq
          have hmJ : m.1 ≤ k.1 := (mem_idealColSet_of_cBlock_col (hmEq ▸ hc)).mp hx; omega
        · exact notMem_idealColSet_of_mem_eCol hE₂ hc hx
    · have hpwE : ((dec.dBlock.toList ++ dec.cBlocks) ++ [B₁]).Pairwise
          (fun X Y ↦ ∀ x ∈ X.col, ∀ y ∈ Y.row, ¬ G.Adj x y) := by
        simpa [ExcessiveDecomp.toList_def, hE] using hpw
      have hpwE' := (List.pairwise_append.mp hpwE).2.2
      rcases (dec.mem_toList_iff B₂).mp hB₂ with hD₂ | ⟨m, rfl⟩ | hE₂
      · exact (hpwE' B₂ (List.mem_append_left _ (Option.mem_toList.mpr hD₂))
          B₁ List.mem_cons_self cell.2 hc cell.1 hr hd).elim
      · exact (hpwE' _ (List.mem_append_right _ (List.getElem_mem m.2))
          B₁ List.mem_cons_self cell.2 hc cell.1 hr hd).elim
      · exact (hne (Option.some.inj (hE.symm.trans hE₂))).elim

private lemma card_eq_sum_inter_blocks [DecidableEq V] {blocks : List (Brick V)}
    (hpw : blocks.Pairwise fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col)
    {M : Finset (V × V)} (hcov : ∀ cell ∈ M, ∃ B ∈ blocks, cell.1 ∈ B.row ∧ cell.2 ∈ B.col) :
    M.card = (blocks.map fun B ↦ (M ∩ (B.row ×ˢ B.col)).card).sum := by
  induction blocks generalizing M with
  | nil =>
    obtain rfl : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
      let ⟨_, hB, _⟩ := hcov c hc; List.not_mem_nil hB
    simp
  | cons B tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hpw
    let Mtl := M.filter fun c ↦ ¬ (c.1 ∈ B.row ∧ c.2 ∈ B.col)
    have hMB_eq : M ∩ (B.row ×ˢ B.col) = M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col := by
      ext c; simp [Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
    have hsplit : M.card = (M ∩ (B.row ×ˢ B.col)).card + Mtl.card := by
      rw [hMB_eq]; exact (Finset.card_filter_add_card_filter_not _).symm
    have hMtl_cov : ∀ c ∈ Mtl, ∃ B' ∈ tl, c.1 ∈ B'.row ∧ c.2 ∈ B'.col := fun c hc ↦
      let ⟨hcm, hn⟩ := Finset.mem_filter.mp hc
      let ⟨B', hB', hr, hcB⟩ := hcov c hcm
      (List.mem_cons.mp hB').elim (fun h ↦ (hn ⟨h ▸ hr, h ▸ hcB⟩).elim) fun h ↦ ⟨B', h, hr, hcB⟩
    have hfilt_eq : ∀ B' ∈ tl, M ∩ (B'.row ×ˢ B'.col) = Mtl ∩ (B'.row ×ˢ B'.col) :=
      fun B' hB' ↦ by
        ext c; simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_filter, Mtl]
        exact ⟨fun ⟨hc, hr, hcB⟩ ↦ ⟨⟨hc, fun ⟨hrB, _⟩ ↦
            Finset.disjoint_left.mp (hd B' hB').1 hrB hr⟩, hr, hcB⟩,
          fun ⟨⟨hc, _⟩, hr, hcB⟩ ↦ ⟨hc, hr, hcB⟩⟩
    rw [hsplit, List.map_cons, List.sum_cons, ih htl hMtl_cov]
    congr 2; exact List.map_congr_left fun B' hB' ↦ by rw [hfilt_eq B' hB']

private lemma sum_map_le_of_le {α : Type*} (f g : α → ℕ) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | a :: tl, hle => by
    have := hle a List.mem_cons_self
    have := sum_map_le_of_le f g tl fun b hb ↦ hle b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; omega

private lemma forall_eq_of_sum_map_eq {α : Type*} (f g : α → ℕ) :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum = (l.map g).sum → ∀ a ∈ l, f a = g a
  | [], _, _, _, h => (List.not_mem_nil h).elim
  | a :: tl, hle, hsum, x, hx => by
    have h1 := hle a List.mem_cons_self
    have htl : ∀ b ∈ tl, f b ≤ g b := fun b hb ↦ hle b (List.mem_cons_of_mem a hb)
    have hle_tl := sum_map_le_of_le f g tl htl
    simp only [List.map_cons, List.sum_cons] at hsum
    exact (List.mem_cons.mp hx).elim (· ▸ by omega) (forall_eq_of_sum_map_eq f g htl (by omega) x)

/-- Block-wise maximum-matching characterization for an arbitrary `ExcessiveDecomp`
(`NoIsolated` blocks): `M` is a maximum grid matching of `T₀` iff `M` uses no inter-block dots
and restricts on every `B ∈ dec.toList` to a maximum grid matching of `B`. -/
theorem ExcessiveDecomp.isMaxGridMatching_iff [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) (M : Finset (V × V)) :
    IsMaxGridMatching G T₀ M ↔
      (∀ B ∈ dec.toList, IsMaxGridMatching G B (M ∩ (B.row ×ˢ B.col))) ∧
        ∀ cell ∈ M, ∃ B ∈ dec.toList, cell.1 ∈ B.row ∧ cell.2 ∈ B.col := by
  have hpart : IsBrickSeqPartition T₀ dec.toList := ExcessiveDecomp.toList_def dec ▸ dec.isBTF.1
  have hsum_nu := (dec.maxMatchingSize_eq_sum hle hno_blocks).2
  constructor
  · intro hM
    have hcov : ∀ cell ∈ M, ∃ B ∈ dec.toList, cell.1 ∈ B.row ∧ cell.2 ∈ B.col := fun cell hc ↦ by
      have hcT := hM.1.1 cell hc
      obtain ⟨B₁, hB₁, hr⟩ := (hpart.2.2.1 cell.1).mp hcT.1
      obtain ⟨B₂, hB₂, hcB⟩ := (hpart.2.2.2 cell.2).mp hcT.2.1
      by_cases hEq : B₁ = B₂
      · exact ⟨B₁, hB₁, hr, hEq ▸ hcB⟩
      · exact ((dec.isForbiddenDot_of_ne hle hno_blocks hB₁ hB₂ hEq hr hcB hcT.2.2).2.2.2
          M hM hc).elim
    have hgm : ∀ B ∈ dec.toList, IsGridMatching G B (M ∩ (B.row ×ˢ B.col)) := fun B _ ↦
      ⟨fun c hc ↦ let ⟨hcM, hrc⟩ := Finset.mem_inter.mp hc
          ⟨(Finset.mem_product.mp hrc).1, (Finset.mem_product.mp hrc).2, (hM.1.1 c hcM).2.2⟩,
        fun c₁ hc₁ c₂ hc₂ hne ↦ hM.1.2 c₁ (Finset.mem_inter.mp hc₁).1
          c₂ (Finset.mem_inter.mp hc₂).1 hne⟩
    have hcard_eq := card_eq_sum_inter_blocks hpart.2.1 hcov
    rw [hM.card_eq_maxMatchingSize, hsum_nu] at hcard_eq
    have heq := forall_eq_of_sum_map_eq _ _
      (fun B hB ↦ (hgm B hB).card_le_maxMatchingSize) hcard_eq.symm
    exact ⟨fun B hB ↦ (isMaxGridMatching_iff_card_eq (hgm B hB)).mpr (heq B hB), hcov⟩
  · rintro ⟨hblocks, hcov⟩
    have hgm : IsGridMatching G T₀ M := ⟨fun c hc ↦
      let ⟨B, hB, hr, hcB⟩ := hcov c hc
      ⟨(hpart.isSubBrick hB).1 hr, (hpart.isSubBrick hB).2 hcB,
        ((hblocks B hB).1.1 c (Finset.mem_inter.mpr ⟨hc, Finset.mem_product.mpr ⟨hr, hcB⟩⟩)).2.2⟩,
      fun c₁ hc₁ c₂ hc₂ hne ↦ by
        obtain ⟨B₁, hB₁, hr₁, hc₁B⟩ := hcov c₁ hc₁
        obtain ⟨B₂, hB₂, hr₂, hc₂B⟩ := hcov c₂ hc₂
        by_cases hEq : B₁ = B₂
        · subst hEq; exact (hblocks B₁ hB₁).1.2
            c₁ (Finset.mem_inter.mpr ⟨hc₁, Finset.mem_product.mpr ⟨hr₁, hc₁B⟩⟩)
            c₂ (Finset.mem_inter.mpr ⟨hc₂, Finset.mem_product.mpr ⟨hr₂, hc₂B⟩⟩) hne
        · have hdisj := hpart.disjoint_of_mem_ne hB₁ hB₂ hEq
          exact ⟨fun heqr ↦ Finset.disjoint_left.mp hdisj.1 hr₁ (heqr ▸ hr₂),
            fun heqc ↦ Finset.disjoint_left.mp hdisj.2 hc₁B (heqc ▸ hc₂B)⟩⟩
    refine (isMaxGridMatching_iff_card_eq hgm).mpr ?_
    rw [card_eq_sum_inter_blocks hpart.2.1 hcov, hsum_nu]
    congr 1; exact List.map_congr_left fun B hB ↦ (hblocks B hB).card_eq_maxMatchingSize

end MatchingFactorization

section EBlockIntersection

variable {V : Type*}

/-- When `¬ IsExcessive G T₀` and `dec.eBlock = some E`, the top ideal `⊤` of `CBlockPoset dec` is
always admissible (`IsAdmissibleIdeal dec ⊤`). -/
theorem ExcessiveDecomp.top_isAdmissibleIdeal_of_eBlock {G : SimpleGraph V} {T₀ E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hne : ¬ IsExcessive G T₀) (hE : dec.eBlock = some E) :
    IsAdmissibleIdeal dec ⊤ := by
  rw [isAdmissibleIdeal_iff]
  refine ⟨fun hD ↦ ?_, fun hE' ↦ by simp [hE] at hE'⟩
  by_cases hc_nil : dec.cBlocks = []
  · obtain rfl := eq_of_isBrickSeqPartition_singleton
      (by simpa [ExcessiveDecomp.toList_def, hD, hc_nil, hE] using dec.isBTF.1)
    exact (hne (dec.eBlock_spec E hE).2.1).elim
  · exact ⟨⟨⟨0, List.length_pos_of_ne_nil hc_nil⟩⟩, LowerSet.mem_top⟩

/-- Intersection characterization of `E` even when `D = none`: under `¬ IsExcessive G T₀`,
`E.row` is the intersection of all maximum-hole row sets and `E.col` is the intersection of all
minimum-covering-brick column sets. -/
theorem ExcessiveDecomp.iInter_eBlock_row_col_eq {G : SimpleGraph V} {T₀ E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀)
    (hE : dec.eBlock = some E) (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    (⋂ V₀ : {V₀ : Brick V // IsMaxHole G T₀ V₀}, (V₀.1.row : Set V)) = (E.row : Set V) ∧
      (⋂ U : {U : Brick V // IsMinCoveringBrick G T₀ U}, (U.1.col : Set V)) = (E.col : Set V) := by
  classical
  have htop := dec.top_isAdmissibleIdeal_of_eBlock hne hE
  let Vt : {V₀ : Brick V // IsMaxHole G T₀ V₀} :=
    ⟨idealHole dec hno_blocks ⊤ htop, idealHole_isMaxHole dec hle hne hno_blocks ⊤ htop⟩
  have hVt_row : Vt.1.row = E.row := by
    ext y; rw [idealHole_row, Finset.mem_sdiff, mem_sdiff_neighborsInRow_idealColSet dec hno_blocks]
    simp [hE]
  have hUt_col : (maxHoleEquivMinCoveringBrick G T₀ Vt).1.col = E.col := by
    change (remoteMate T₀ Vt.1 Vt.2.1.1).col = E.col
    rw [remoteMate_col, idealHole_col]; ext x; rw [Finset.mem_sdiff, mem_idealColSet]
    refine ⟨fun ⟨hxC, hnx⟩ ↦ ?_, fun hxE ↦ ⟨(dec.isBTF.1.isSubBrick (dec.eBlock_mem_toList hE)).2
      hxE, fun h ↦ notMem_idealColSet_of_mem_eCol hE hxE (mem_idealColSet.mpr h)⟩⟩
    obtain ⟨B, hB, hxB⟩ := (dec.isBTF.1.2.2.2 x).mp hxC
    rcases (dec.mem_toList_iff B).mp hB with hB_D | ⟨i, rfl⟩ | hB_E
    · exact (hnx (Or.inl ⟨B, hB_D, hxB⟩)).elim
    · exact (hnx (Or.inr ⟨⟨i⟩, LowerSet.mem_top, hxB⟩)).elim
    · exact Option.some.inj (hE.symm.trans hB_E) ▸ hxB
  have hsurj : ∀ V₀ : {V₀ : Brick V // IsMaxHole G T₀ V₀},
      ∃ J hJ, V₀.1 = idealHole dec hno_blocks J hJ := fun V₀ ↦
    let ⟨⟨J, hJ⟩, hVeq⟩ := (idealHoleEquiv dec hle hne hno_blocks).surjective V₀
    ⟨J, hJ, by simpa [idealHoleEquiv_apply] using congrArg Subtype.val hVeq.symm⟩
  refine ⟨Set.ext fun y ↦ ?_, Set.ext fun x ↦ ?_⟩ <;> simp only [Set.mem_iInter, Finset.mem_coe]
  · refine ⟨fun h ↦ hVt_row ▸ h Vt, fun hy V₀ ↦ ?_⟩
    obtain ⟨J, hJ, hV₀⟩ := hsurj V₀
    rw [hV₀, idealHole_row, Finset.mem_sdiff]
    exact (mem_sdiff_neighborsInRow_idealColSet dec hno_blocks J y).mpr (Or.inr ⟨E, hE, hy⟩)
  · refine ⟨fun h ↦ hUt_col ▸ h (maxHoleEquivMinCoveringBrick G T₀ Vt), fun hx U ↦ ?_⟩
    let V₀ := (maxHoleEquivMinCoveringBrick G T₀).symm U
    have hUeq : U.1 = remoteMate T₀ V₀.1 V₀.2.1.1 :=
      congrArg Subtype.val ((maxHoleEquivMinCoveringBrick G T₀).apply_symm_apply U).symm
    obtain ⟨J, hJ, hV₀⟩ := hsurj V₀
    rw [hUeq, remoteMate_col, hV₀, idealHole_col, Finset.mem_sdiff]
    exact ⟨(dec.isBTF.1.isSubBrick (dec.eBlock_mem_toList hE)).2 hx,
      notMem_idealColSet_of_mem_eCol hE hx⟩

end EBlockIntersection

section CoreSCCInvariance

variable {V : Type*}

/-- Every `C ∈ dec.cBlocks` (`NoIsolated` blocks) is balanced and atomic, and `dec.coreBrick hneC`
is a balanced, isolated-free embedding brick. -/
theorem ExcessiveDecomp.core_isEmbeddingBrick {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hneC : dec.cBlocks ≠ [])
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    let C₀ := dec.coreBrick hneC
    C₀.IsBalanced ∧ NoIsolated G C₀ ∧ IsEmbeddingBrick G C₀ ∧
      (∀ B ∈ dec.cBlocks, B.IsBalanced ∧ IsAtomic G B) := by
  classical
  let C₀ := dec.coreBrick hneC
  obtain ⟨_, hbal, hbtf⟩ := dec.coreBrick_properties hneC
  have hpart := hbtf.1
  have hc_no : ∀ B ∈ dec.cBlocks, NoIsolated G B := fun B hB ↦ hno_blocks B
    (by rw [ExcessiveDecomp.toList_def]; exact List.mem_append_left _ (List.mem_append_right _ hB))
  have hnoC : NoIsolated G C₀ :=
    ⟨fun x hx ↦ let ⟨B, hB, hxB⟩ := (hpart.2.2.2 x).mp hx
      let ⟨y, hyB, hadj⟩ := (hc_no B hB).1 x hxB; ⟨y, (hpart.isSubBrick hB).1 hyB, hadj⟩,
     fun y hy ↦ let ⟨B, hB, hyB⟩ := (hpart.2.2.1 y).mp hy
      let ⟨x, hxB, hadj⟩ := (hc_no B hB).2 y hyB; ⟨x, (hpart.isSubBrick hB).2 hxB, hadj⟩⟩
  have hba : ∀ B ∈ dec.cBlocks, B.IsBalanced ∧ IsAtomic G B := fun B hB ↦
    let ⟨hBbal, hBexc⟩ := dec.cBlocks_spec B hB
    ⟨hBbal, (hBexc.isAtomic_of_isBalanced hBbal (hc_no B hB)).2⟩
  have hcb_nd : ∀ B ∈ dec.cBlocks, ∃ M : Finset (V × V),
      IsGridMatching G B M ∧ M.card = B.col.card := fun B hB ↦ by
    have hBnd : ¬ IsDeficient G B := fun hd ↦ by
      have := isExcessive_iff.mp (dec.cBlocks_spec B hB).2; rw [isDeficient_iff] at hd; omega
    obtain ⟨M, hM, hc⟩ := (exists_isGridMatching_card_small_iff_satisfiesHoleCondition
      (hc_no B hB)).mpr ((satisfiesHoleCondition_iff_not_isDeficient G B).mpr hBnd)
    exact ⟨M, hM, hc.trans (B.small_of_le (dec.cBlocks_spec B hB).1.le)⟩
  have hex_all : ∀ l : List (Brick V), (∀ B ∈ l, B ∈ dec.cBlocks) →
      l.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col) →
      ∃ M : Finset (V × V), IsGridMatching G C₀ M ∧
        (∀ c ∈ M, ∃ B ∈ l, c.1 ∈ B.row ∧ c.2 ∈ B.col) ∧ M.card = (l.map (·.col.card)).sum := by
    intro l hsub hpw; induction l with
    | nil => exact ⟨∅, isGridMatching_empty G C₀, fun _ h ↦ (Finset.notMem_empty _ h).elim, rfl⟩
    | cons B tl ih =>
      obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hpw
      obtain ⟨Mtl, hMtl, hcov_tl, hcard_tl⟩ :=
        ih (fun B' hB' ↦ hsub B' (List.mem_cons_of_mem B hB')) htl
      have hBmem := hsub B List.mem_cons_self
      obtain ⟨MB, hMB, hMBc⟩ := hcb_nd B hBmem
      have hdisj : Disjoint MB Mtl := Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
        let ⟨B', hB', hr', _⟩ := hcov_tl c hc₂
        Finset.disjoint_left.mp (hd B' hB').1 (hMB.1 c hc₁).1 hr'
      have hcross {c₁ c₂} (h₁ : c₁ ∈ MB) (h₂ : c₂ ∈ Mtl) : c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 :=
        let ⟨B', hB', hr', hc'⟩ := hcov_tl c₂ h₂
        ⟨fun e ↦ Finset.disjoint_left.mp (hd B' hB').1 (hMB.1 c₁ h₁).1 (e ▸ hr'),
         fun e ↦ Finset.disjoint_left.mp (hd B' hB').2 (hMB.1 c₁ h₁).2.1 (e ▸ hc')⟩
      refine ⟨MB ∪ Mtl, ⟨fun c hc ↦ (Finset.mem_union.mp hc).elim
          (fun h ↦ (hMB.mono (hpart.isSubBrick hBmem)).1 c h) (fun h ↦ hMtl.1 c h),
          fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩,
        fun c hc ↦ (Finset.mem_union.mp hc).elim
          (fun h ↦ ⟨B, List.mem_cons_self, (hMB.1 c h).1, (hMB.1 c h).2.1⟩)
          (fun h ↦ let ⟨B', hB', hr, hc'⟩ := hcov_tl c h
            ⟨B', List.mem_cons_of_mem B hB', hr, hc'⟩),
        by rw [Finset.card_union_of_disjoint hdisj, List.map_cons, List.sum_cons, hMBc, hcard_tl]⟩
      rcases Finset.mem_union.mp hc₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hc₂ with h₂ | h₂
      · exact hMB.2 c₁ h₁ c₂ h₂ hne
      · exact hcross h₁ h₂
      · exact ⟨(hcross h₂ h₁).1.symm, (hcross h₂ h₁).2.symm⟩
      · exact hMtl.2 c₁ h₁ c₂ h₂ hne
  obtain ⟨MC, hMC, -, hMCc⟩ := hex_all dec.cBlocks (fun _ h ↦ h) hpart.2.1
  rw [hpart.sum_col_card] at hMCc
  exact ⟨hbal, hnoC, isEmbeddingBrick_of_isGridMatching_card_col hbal hMC hMCc, hba⟩

/-- Corollary 8.14 (brick-level correspondence): for any perfect grid
matching `M_C` of `C₀ := dec.coreBrick hneC`, the SCC bricks of `embeddedDigraph G C₀ M_C` are
precisely the blocks of `dec.cBlocks`. -/
theorem ExcessiveDecomp.core_scc_eq_cBlocks {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hneC : dec.cBlocks ≠ [])
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) {M_C : Finset (V × V)}
    (hM_C : IsGridMatching G (dec.coreBrick hneC) M_C)
    (hc : M_C.card = (dec.coreBrick hneC).col.card) (B : Brick V) :
    B ∈ dec.cBlocks ↔
      ∃ C : @Quiver.StronglyConnectedComponent (dec.coreBrick hneC).col
        ⟨(embeddedDigraph G (dec.coreBrick hneC) M_C).AdjHom⟩,
        sccBrick (dec.coreBrick_properties hneC).2.1 hM_C hc C = B :=
  mem_blocks_iff_exists_sccBrick (dec.coreBrick_properties hneC).2.1 hM_C hc
    (dec.coreBrick_properties hneC).2.2 (dec.core_isEmbeddingBrick hneC hno_blocks).2.2.2 B

/-- Corollary 8.14 (maximum-matching version): any two maximum grid matchings
`M₁, M₂` of `C₀ := dec.coreBrick hneC` have `M₁.card = C₀.col.card`, `M₂.card = C₀.col.card`,
and identical SCC bricks and SCC column sets (all coinciding with `dec.cBlocks`). -/
theorem ExcessiveDecomp.core_scc_invariant {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hneC : dec.cBlocks ≠ [])
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) {M₁ M₂ : Finset (V × V)}
    (hM₁ : IsMaxGridMatching G (dec.coreBrick hneC) M₁)
    (hM₂ : IsMaxGridMatching G (dec.coreBrick hneC) M₂) :
    let C₀ := dec.coreBrick hneC
    let hbal := (dec.coreBrick_properties hneC).2.1
    ∃ (hc₁ : M₁.card = C₀.col.card) (hc₂ : M₂.card = C₀.col.card),
      (∀ B : Brick V,
        (∃ C : @Quiver.StronglyConnectedComponent C₀.col ⟨(embeddedDigraph G C₀ M₁).AdjHom⟩,
            sccBrick hbal hM₁.1 hc₁ C = B) ↔ B ∈ dec.cBlocks) ∧
      (∀ B : Brick V,
        (∃ C : @Quiver.StronglyConnectedComponent C₀.col ⟨(embeddedDigraph G C₀ M₂).AdjHom⟩,
            sccBrick hbal hM₂.1 hc₂ C = B) ↔ B ∈ dec.cBlocks) ∧
      (∀ S : Finset V,
        (∃ C : @Quiver.StronglyConnectedComponent C₀.col ⟨(embeddedDigraph G C₀ M₁).AdjHom⟩,
            sccCols G C₀ M₁ C = S) ↔
          ∃ C : @Quiver.StronglyConnectedComponent C₀.col ⟨(embeddedDigraph G C₀ M₂).AdjHom⟩,
            sccCols G C₀ M₂ C = S) := by
  let C₀ := dec.coreBrick hneC
  obtain ⟨hbal, hnoC, hemb, hba⟩ := dec.core_isEmbeddingBrick hneC hno_blocks
  have hnu : maxMatchingSize G C₀ = C₀.col.card :=
    ((maxMatchingSize_eq_small_iff_satisfiesHoleCondition hnoC).mpr
      ((satisfiesHoleCondition_iff_not_isDeficient G C₀).mpr
        (isEmbeddingBrick_iff.mp hemb).2)).trans (C₀.small_of_le hbal.le)
  have hc₁ : M₁.card = C₀.col.card := hM₁.card_eq_maxMatchingSize.trans hnu
  have hc₂ : M₂.card = C₀.col.card := hM₂.card_eq_maxMatchingSize.trans hnu
  have hbtf := (dec.coreBrick_properties hneC).2.2
  refine ⟨hc₁, hc₂, fun B ↦ (dec.core_scc_eq_cBlocks hneC hno_blocks hM₁.1 hc₁ B).symm,
    fun B ↦ (dec.core_scc_eq_cBlocks hneC hno_blocks hM₂.1 hc₂ B).symm, fun S ↦ ?_⟩
  rw [← mem_scc_iff_of_isBTF_balanced_atomic hbal hM₁.1 hc₁ hbtf hba S,
    ← mem_scc_iff_of_isBTF_balanced_atomic hbal hM₂.1 hc₂ hbtf hba S]

/-- Restricting any maximum grid matching `M₀` of `T₀` to `C₀ := dec.coreBrick hneC` yields a
perfect (and maximum) grid matching `M₀ ∩ (C₀.row ×ˢ C₀.col)` of `C₀` whose embedded-digraph
SCC bricks are precisely `dec.cBlocks`. -/
theorem ExcessiveDecomp.core_scc_of_maxGridMatching [DecidableEq V] {G : SimpleGraph V}
    {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hneC : dec.cBlocks ≠ []) (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B)
    {M₀ : Finset (V × V)} (hM₀ : IsMaxGridMatching G T₀ M₀) :
    let C₀ := dec.coreBrick hneC
    let M_C := M₀ ∩ (C₀.row ×ˢ C₀.col)
    let hbal := (dec.coreBrick_properties hneC).2.1
    ∃ (hMC : IsGridMatching G C₀ M_C) (hc : M_C.card = C₀.col.card),
      IsMaxGridMatching G C₀ M_C ∧ ∀ B : Brick V, B ∈ dec.cBlocks ↔
        ∃ C : @Quiver.StronglyConnectedComponent C₀.col ⟨(embeddedDigraph G C₀ M_C).AdjHom⟩,
          sccBrick hbal hMC hc C = B := by
  let C₀ := dec.coreBrick hneC
  let M_C := M₀ ∩ (C₀.row ×ˢ C₀.col)
  obtain ⟨_, hbal, hbtfC⟩ := dec.coreBrick_properties hneC
  have hpartC := hbtfC.1
  obtain ⟨hblocks, hcov⟩ := (dec.isMaxGridMatching_iff hle hno_blocks M₀).mp hM₀
  have hMC_gm : IsGridMatching G C₀ M_C :=
    ⟨fun c hc ↦ let ⟨hcM, hrc⟩ := Finset.mem_inter.mp hc
        ⟨(Finset.mem_product.mp hrc).1, (Finset.mem_product.mp hrc).2, (hM₀.1.1 c hcM).2.2⟩,
      fun c₁ hc₁ c₂ hc₂ hne ↦ hM₀.1.2 c₁ (Finset.mem_inter.mp hc₁).1
        c₂ (Finset.mem_inter.mp hc₂).1 hne⟩
  have hcovC : ∀ c ∈ M_C, ∃ B ∈ dec.cBlocks, c.1 ∈ B.row ∧ c.2 ∈ B.col := fun c hc ↦ by
    obtain ⟨hcM, hrc⟩ := Finset.mem_inter.mp hc
    obtain ⟨B, hB, hr, hcB⟩ := hcov c hcM
    rcases (dec.mem_toList_iff B).mp hB with hD | ⟨i, rfl⟩ | hE
    · obtain ⟨B', hB', hyB'⟩ := (hpartC.2.2.1 c.1).mp (Finset.mem_product.mp hrc).1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB'
      exact ((dec.dBlock_ne_cBlock hD ⟨j, hj⟩) (dec.isBTF.1.eq_of_mem_row hB
        (dec.cBlock_mem_toList ⟨j, hj⟩) hr hyB')).elim
    · exact ⟨dec.cBlocks[i.1], List.getElem_mem i.2, hr, hcB⟩
    · obtain ⟨B', hB', hyB'⟩ := (hpartC.2.2.1 c.1).mp (Finset.mem_product.mp hrc).1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB'
      exact ((dec.cBlock_ne_eBlock ⟨j, hj⟩ hE) (dec.isBTF.1.eq_of_mem_row
        (dec.cBlock_mem_toList ⟨j, hj⟩) hB hyB' hr)).elim
  have hMC_card : M_C.card = C₀.col.card := by
    rw [card_eq_sum_inter_blocks hpartC.2.1 hcovC, ← hpartC.sum_col_card]
    congr 1; refine List.map_congr_left fun B hB ↦ ?_
    have hfilt : M_C ∩ (B.row ×ˢ B.col) = M₀ ∩ (B.row ×ˢ B.col) := by
      ext c; simp only [M_C, Finset.mem_inter, Finset.mem_product]
      exact ⟨fun ⟨⟨hcM, _⟩, hr, hcB⟩ ↦ ⟨hcM, hr, hcB⟩,
        fun ⟨hcM, hr, hcB⟩ ↦ ⟨⟨hcM, (hpartC.isSubBrick hB).1 hr,
          (hpartC.isSubBrick hB).2 hcB⟩, hr, hcB⟩⟩
    have hBmem : B ∈ dec.toList := by
      rw [ExcessiveDecomp.toList_def]; exact List.mem_append_left _ (List.mem_append_right _ hB)
    rw [hfilt, (hblocks B hBmem).card_eq_maxMatchingSize,
      dec.block_maxMatchingSize_eq_small hno_blocks hBmem,
      B.small_of_le (dec.cBlocks_spec B hB).1.le]
  exact ⟨hMC_gm, hMC_card, ⟨hMC_gm, fun M' hM' ↦ hM'.card_le_col.trans hMC_card.symm.le⟩,
    dec.core_scc_eq_cBlocks hneC hno_blocks hMC_gm hMC_card⟩

end CoreSCCInvariance

section CanonicalUniqueness

variable {V : Type*}

/-- The row and column sets of `dec.coreBrick hneC` are the complements in `T₀` of the `D`- and
`E`-blocks. -/
theorem ExcessiveDecomp.core_row_col_eq_sdiff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hneC : dec.cBlocks ≠ []) :
    let C₀ := dec.coreBrick hneC
    (∀ y, y ∈ C₀.row ↔ y ∈ T₀.row ∧ (∀ D, dec.dBlock = some D → y ∉ D.row) ∧
        (∀ E, dec.eBlock = some E → y ∉ E.row)) ∧
      (∀ x, x ∈ C₀.col ↔ x ∈ T₀.col ∧ (∀ D, dec.dBlock = some D → x ∉ D.col) ∧
        (∀ E, dec.eBlock = some E → x ∉ E.col)) := by
  have hpart := dec.isBTF.1; have hpartC := (dec.coreBrick_properties hneC).2.2.1
  refine ⟨fun y ↦ ⟨fun hy ↦ ?_, fun ⟨hyT, hnD, hnE⟩ ↦ ?_⟩,
      fun x ↦ ⟨fun hx ↦ ?_, fun ⟨hxT, hnD, hnE⟩ ↦ ?_⟩⟩
  · obtain ⟨C, hC, hyC⟩ := (hpartC.2.2.1 y).mp hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC; have hCm := dec.cBlock_mem_toList ⟨i, hi⟩
    exact ⟨(hpart.isSubBrick hCm).1 hyC,
      fun D hD hyD ↦ (dec.dBlock_ne_cBlock hD ⟨i, hi⟩)
        (hpart.eq_of_mem_row (dec.dBlock_mem_toList hD) hCm hyD hyC),
      fun E hE hyE ↦ (dec.cBlock_ne_eBlock ⟨i, hi⟩ hE)
        (hpart.eq_of_mem_row hCm (dec.eBlock_mem_toList hE) hyC hyE)⟩
  · obtain ⟨B, hB, hyB⟩ := (hpart.2.2.1 y).mp hyT
    rcases (dec.mem_toList_iff B).mp hB with hD | ⟨i, rfl⟩ | hE
    · exact (hnD B hD hyB).elim
    · exact (hpartC.2.2.1 y).mpr ⟨_, List.getElem_mem i.2, hyB⟩
    · exact (hnE B hE hyB).elim
  · obtain ⟨C, hC, hxC⟩ := (hpartC.2.2.2 x).mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC; have hCm := dec.cBlock_mem_toList ⟨i, hi⟩
    exact ⟨(hpart.isSubBrick hCm).2 hxC,
      fun D hD hxD ↦ (dec.dBlock_ne_cBlock hD ⟨i, hi⟩)
        (hpart.eq_of_mem_col (dec.dBlock_mem_toList hD) hCm hxD hxC),
      fun E hE hxE ↦ (dec.cBlock_ne_eBlock ⟨i, hi⟩ hE)
        (hpart.eq_of_mem_col hCm (dec.eBlock_mem_toList hE) hxC hxE)⟩
  · obtain ⟨B, hB, hxB⟩ := (hpart.2.2.2 x).mp hxT
    rcases (dec.mem_toList_iff B).mp hB with hD | ⟨i, rfl⟩ | hE
    · exact (hnD B hD hxB).elim
    · exact (hpartC.2.2.2 x).mpr ⟨_, List.getElem_mem i.2, hxB⟩
    · exact (hnE B hE hxB).elim

private lemma sccBrick_exists_congr {G : SimpleGraph V} {C₁ C₂ : Brick V} (hEq : C₁ = C₂)
    {M : Finset (V × V)} (hbal₁ : C₁.IsBalanced) (hM₁ : IsGridMatching G C₁ M)
    (hc₁ : M.card = C₁.col.card) (hbal₂ : C₂.IsBalanced) (hM₂ : IsGridMatching G C₂ M)
    (hc₂ : M.card = C₂.col.card) (B : Brick V) :
    (∃ C : @Quiver.StronglyConnectedComponent C₁.col ⟨(embeddedDigraph G C₁ M).AdjHom⟩,
        sccBrick hbal₁ hM₁ hc₁ C = B) ↔
      ∃ C : @Quiver.StronglyConnectedComponent C₂.col ⟨(embeddedDigraph G C₂ M).AdjHom⟩,
        sccBrick hbal₂ hM₂ hc₂ C = B := by subst hEq; rfl

/-- Theorem 8.15 (`GridModelFinal_rev.tex:1808-1810`): any two `ExcessiveDecomp G T₀`
(`T₀.col.card ≤ T₀.row.card`, isolated-free blocks) have identical `D`-block, identical
`E`-block, and `C`-blocks agreeing up to permutation. -/
theorem ExcessiveDecomp.canonical_unique {G : SimpleGraph V} {T₀ : Brick V}
    (dec₁ dec₂ : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno₁ : ∀ B ∈ dec₁.toList, NoIsolated G B) (hno₂ : ∀ B ∈ dec₂.toList, NoIsolated G B) :
    dec₁.dBlock = dec₂.dBlock ∧ dec₁.eBlock = dec₂.eBlock ∧ dec₁.cBlocks.Perm dec₂.cBlocks := by
  by_cases hexc : IsExcessive G T₀
  · obtain ⟨hD₁, _, hc₁⟩ := dec₁.eq_singleton_of_isExcessive hle hexc
    obtain ⟨hD₂, _, hc₂⟩ := dec₂.eq_singleton_of_isExcessive hle hexc
    rcases hc₁ with ⟨hb₁, hcb₁, he₁⟩ | ⟨hv₁, hcb₁, he₁⟩ <;>
      rcases hc₂ with ⟨hb₂, hcb₂, he₂⟩ | ⟨hv₂, hcb₂, he₂⟩
    · simp [hD₁, hD₂, he₁, he₂, hcb₁, hcb₂]
    · rw [Brick.isBalanced_iff] at hb₁; rw [Brick.isVertical_iff] at hv₂; omega
    · rw [Brick.isVertical_iff] at hv₁; rw [Brick.isBalanced_iff] at hb₂; omega
    · simp [hD₁, hD₂, he₁, he₂, hcb₁, hcb₂]
  · have hDE : dec₁.dBlock = dec₂.dBlock ∧ dec₁.eBlock = dec₂.eBlock := by
      by_cases hisDef : IsDeficient G T₀
      · obtain ⟨D₁, hD₁⟩ := Option.isSome_iff_exists.mp (dec₁.dBlock_isSome_iff.mpr hisDef)
        obtain ⟨D₂, hD₂⟩ := Option.isSome_iff_exists.mp (dec₂.dBlock_isSome_iff.mpr hisDef)
        obtain ⟨E₁, hE₁⟩ :=
          Option.isSome_iff_exists.mp (dec₁.eBlock_isSome_iff.mpr (Or.inr hisDef))
        obtain ⟨E₂, hE₂⟩ :=
          Option.isSome_iff_exists.mp (dec₂.eBlock_isSome_iff.mpr (Or.inr hisDef))
        have mh₁ := dec₁.iInter_maxHole_eq hle hD₁ hE₁ hno₁
        have mh₂ := dec₂.iInter_maxHole_eq hle hD₂ hE₂ hno₂
        have mc₁ := dec₁.iInter_minCoveringBrick_eq hle hD₁ hE₁ hno₁
        have mc₂ := dec₂.iInter_minCoveringBrick_eq hle hD₂ hE₂ hno₂
        exact ⟨by rw [hD₁, hD₂, Brick.ext (Finset.coe_injective (mc₁.1.symm.trans mc₂.1))
              (Finset.coe_injective (mh₁.2.1.symm.trans mh₂.2.1))],
          by rw [hE₁, hE₂, Brick.ext (Finset.coe_injective (mh₁.1.symm.trans mh₂.1))
              (Finset.coe_injective (mc₁.2.1.symm.trans mc₂.2.1))]⟩
      · have hD₁ : dec₁.dBlock = none := Option.eq_none_iff_forall_ne_some.mpr fun D hD ↦
          hisDef (dec₁.dBlock_isSome_iff.mp (by simp [hD]))
        have hD₂ : dec₂.dBlock = none := Option.eq_none_iff_forall_ne_some.mpr fun D hD ↦
          hisDef (dec₂.dBlock_isSome_iff.mp (by simp [hD]))
        refine ⟨hD₁.trans hD₂.symm, ?_⟩
        by_cases hbal : T₀.IsBalanced
        · have hE₁ : dec₁.eBlock = none := Option.eq_none_iff_forall_ne_some.mpr fun E hE ↦
            (dec₁.eBlock_isSome_iff.mp (by simp [hE])).elim (· hbal) hisDef
          have hE₂ : dec₂.eBlock = none := Option.eq_none_iff_forall_ne_some.mpr fun E hE ↦
            (dec₂.eBlock_isSome_iff.mp (by simp [hE])).elim (· hbal) hisDef
          exact hE₁.trans hE₂.symm
        · obtain ⟨E₁, hE₁⟩ :=
            Option.isSome_iff_exists.mp (dec₁.eBlock_isSome_iff.mpr (Or.inl hbal))
          obtain ⟨E₂, hE₂⟩ :=
            Option.isSome_iff_exists.mp (dec₂.eBlock_isSome_iff.mpr (Or.inl hbal))
          have ie₁ := dec₁.iInter_eBlock_row_col_eq hle hexc hE₁ hno₁
          have ie₂ := dec₂.iInter_eBlock_row_col_eq hle hexc hE₂ hno₂
          rw [hE₁, hE₂, Brick.ext (Finset.coe_injective (ie₁.1.symm.trans ie₂.1))
            (Finset.coe_injective (ie₁.2.symm.trans ie₂.2))]
    refine ⟨hDE.1, hDE.2, ?_⟩
    have hsub (d₁ d₂ : ExcessiveDecomp G T₀) (hD : d₁.dBlock = d₂.dBlock)
        (hE : d₁.eBlock = d₂.eBlock) (hnil : d₂.cBlocks = []) : d₁.cBlocks = [] :=
      by_contra fun hne ↦ by
        obtain ⟨x, hx⟩ := (d₁.coreBrick hne).col_nonempty
        obtain ⟨hxT, hnD, hnE⟩ := ((d₁.core_row_col_eq_sdiff hne).2 x).mp hx
        obtain ⟨B, hB, hxB⟩ := (d₂.isBTF.1.2.2.2 x).mp hxT
        rcases (d₂.mem_toList_iff B).mp hB with hBD | ⟨i, _⟩ | hBE
        · exact hnD B (hD ▸ hBD) hxB
        · exact absurd i.2 (by simp [hnil])
        · exact hnE B (hE ▸ hBE) hxB
    have hnil_iff : dec₁.cBlocks = [] ↔ dec₂.cBlocks = [] :=
      ⟨hsub dec₂ dec₁ hDE.1.symm hDE.2.symm, hsub dec₁ dec₂ hDE.1 hDE.2⟩
    by_cases hc₁ : dec₁.cBlocks = []
    · rw [hc₁, hnil_iff.mp hc₁]
    · have hc₂ : dec₂.cBlocks ≠ [] := fun h ↦ hc₁ (hnil_iff.mpr h)
      have hrc₁ := dec₁.core_row_col_eq_sdiff hc₁; have hrc₂ := dec₂.core_row_col_eq_sdiff hc₂
      have hCeq : dec₁.coreBrick hc₁ = dec₂.coreBrick hc₂ := by
        apply Brick.ext <;> ext v <;> simp [hrc₁.1, hrc₂.1, hrc₁.2, hrc₂.2, hDE.1, hDE.2]
      obtain ⟨_, hnoC₁, hemb₁, _⟩ := dec₁.core_isEmbeddingBrick hc₁ hno₁
      obtain ⟨M_C, hMC₁, hMCc₁⟩ := hemb₁.exists_perfectGridMatching hnoC₁
      have hMC₂ : IsGridMatching G (dec₂.coreBrick hc₂) M_C := hCeq ▸ hMC₁
      have hMCc₂ : M_C.card = (dec₂.coreBrick hc₂).col.card := hCeq ▸ hMCc₁
      refine (List.perm_ext_iff_of_nodup dec₁.cBlocks_nodup dec₂.cBlocks_nodup).mpr fun B ↦ ?_
      rw [dec₁.core_scc_eq_cBlocks hc₁ hno₁ hMC₁ hMCc₁ B,
        dec₂.core_scc_eq_cBlocks hc₂ hno₂ hMC₂ hMCc₂ B]
      exact sccBrick_exists_congr hCeq _ hMC₁ hMCc₁ _ hMC₂ hMCc₂ B

/-- Algorithm-independence of `excessiveDecompWith`: any two oracles `𝒜₁, 𝒜₂` produce identical
`D`- and `E`-blocks and permuted `C`-blocks. -/
theorem excessiveDecompWith_canonical_unique {G : SimpleGraph V} (𝒜₁ 𝒜₂ : MaxHoleAlg G)
    {T₀ : Brick V} (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    let dec₁ := (excessiveDecompWith 𝒜₁ hle).1
    let dec₂ := (excessiveDecompWith 𝒜₂ hle).1
    dec₁.dBlock = dec₂.dBlock ∧ dec₁.eBlock = dec₂.eBlock ∧
      dec₁.cBlocks.Perm dec₂.cBlocks :=
  ExcessiveDecomp.canonical_unique _ _ hle
    (forall_noIsolated_excessiveDecompWith 𝒜₁ hle hno)
    (forall_noIsolated_excessiveDecompWith 𝒜₂ hle hno)

end CanonicalUniqueness

end Papers.arxiv_2608_20051
