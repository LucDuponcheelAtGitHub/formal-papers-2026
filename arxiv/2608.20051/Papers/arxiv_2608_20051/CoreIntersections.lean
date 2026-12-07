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

public import Papers.arxiv_2608_20051.PosetAndLattice

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core Intersections, Geometric BTF Auxiliary Partitions, and Boundary Counterexamples

This module formalizes the exact intersections of all maximum holes, minimum covering bricks,
MPISs, and MPCSs when both $D$ and $E$ are present, the hole
`E.row × D.col`, the geometric auxiliary BTF partition (`aux_partition_of_ideal`), and the two
`Fin 6` boundary counterexamples (`liminalPoset_counterexample`, `dRowECol_counterexample`) in
Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2608_20051.ExcessiveDecomp.mem_maxHole_of_dBlock_of_eBlock`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.iInter_maxHole_eq`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.iInter_minCoveringBrick_eq`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.iInter_mpis_and_mpcs_eq`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.brick_eRow_dCol_isHole`,
  `Papers.arxiv_2608_20051.IsMaxHole.aux_partition_of_ideal`: exact intersections and
  geometric auxiliary BTF partitions.
- `Papers.arxiv_2608_20051.liminalPoset_counterexample`,
  `Papers.arxiv_2608_20051.dRowECol_counterexample`: `Fin 6` counterexamples to the unqualified
  liminal bijection/lattice claims and Remark 8.12(b).

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`, Section 8
(Theorem 8.11, Remarks 8.12(a)--(b), and Remark 8.13, lines 1712--1798).

## Formalization Notes

- Section 8 (Propositions 8.7--8.8, Corollary 8.9, Remark 8.10, `arXiv:2608.20051` lines
  1640--1710): on `liminalPosetBrick` (`Fin 6`, balanced liminal), `LowerSet` has `5` ideals vs.
  `3` MHs/MPISs, `⊥` and `⊤` are inadmissible, and `{0, 1, 5}` and `{0, 2, 4}` have no join
  (`liminalPoset_counterexample`).
- Section 8 (Remark 8.12(b), `arXiv:2608.20051` lines 1787--1792): `E.row × D.col` is always a
  hole (`brick_eRow_dCol_isHole`), yet edges may join `E.col` to `D.row`
  (`dRowECol_counterexample` on `Fin 6`).
-/

public section

namespace Papers.arxiv_2608_20051

section IntersectionsAndGeometry

variable {V : Type*}

/-- Every maximum hole of `T₀` contains `E.row × D.col` when both `D` and `E` are present. -/
theorem ExcessiveDecomp.mem_maxHole_of_dBlock_of_eBlock {G : SimpleGraph V} {T₀ D E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hD : dec.dBlock = some D) (hE : dec.eBlock = some E)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) {V₀ : Brick V} (hmh : IsMaxHole G T₀ V₀) :
    E.row ⊆ V₀.row ∧ D.col ⊆ V₀.col := by
  classical
  have hne := (dec.dBlock_isSome_iff.mp (by simp [hD])).not_isExcessive
  obtain ⟨⟨J, hJ⟩, hVeq⟩ := (idealHoleEquiv dec hle hne hno_blocks).surjective ⟨V₀, hmh⟩
  have hV₀ : V₀ = idealHole dec hno_blocks J hJ := by
    simpa [idealHoleEquiv_apply] using congrArg Subtype.val hVeq.symm
  rw [hV₀]
  exact ⟨fun y hy ↦ by
      rw [idealHole_row, Finset.mem_sdiff]
      exact (mem_sdiff_neighborsInRow_idealColSet dec hno_blocks J y).mpr (Or.inr ⟨E, hE, hy⟩),
    fun x hx ↦ by rw [idealHole_col, mem_idealColSet]; exact Or.inl ⟨D, hD, hx⟩⟩

private lemma bot_top_idealHoles {G : SimpleGraph V} {T₀ D E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hD : dec.dBlock = some D) (hE : dec.eBlock = some E)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    ∃ (Vbot Vtop : {V₀ : Brick V // IsMaxHole G T₀ V₀}),
      Vbot.1.col = D.col ∧ Vtop.1.row = E.row ∧
      (maxHoleEquivMinCoveringBrick G T₀ Vbot).1.row = D.row ∧
      (maxHoleEquivMinCoveringBrick G T₀ Vtop).1.col = E.col := by
  classical
  have hne := (dec.dBlock_isSome_iff.mp (by simp [hD])).not_isExcessive
  have hDs : dec.dBlock.isSome := by simp [hD]
  let Vb : {V₀ : Brick V // IsMaxHole G T₀ V₀} := ⟨idealHole dec hno_blocks ⊥
    (isAdmissibleIdeal_of_dBlock_isSome hDs ⊥), idealHole_isMaxHole dec hle hne hno_blocks ⊥ _⟩
  let Vt : {V₀ : Brick V // IsMaxHole G T₀ V₀} := ⟨idealHole dec hno_blocks ⊤
    (isAdmissibleIdeal_of_dBlock_isSome hDs ⊤), idealHole_isMaxHole dec hle hne hno_blocks ⊤ _⟩
  refine ⟨Vb, Vt, by ext x; simp [Vb, mem_idealColSet, hD],
    by ext y; rw [idealHole_row, Finset.mem_sdiff,
      mem_sdiff_neighborsInRow_idealColSet dec hno_blocks]; simp [hE], ?_, ?_⟩
  · change (remoteMate T₀ Vb.1 Vb.2.1.1).row = D.row
    rw [remoteMate_row, idealHole_row, Finset.sdiff_sdiff_eq_self (neighborsInRow_subset G T₀ _)]
    ext y; rw [mem_neighborsInRow_idealColSet dec hno_blocks]; simp [hD]
  · change (remoteMate T₀ Vt.1 Vt.2.1.1).col = E.col
    rw [remoteMate_col, idealHole_col]; ext x; rw [Finset.mem_sdiff, mem_idealColSet]
    refine ⟨fun ⟨hxC, hnx⟩ ↦ ?_, fun hxE ↦
        ⟨(dec.isBTF.1.isSubBrick (dec.eBlock_mem_toList hE)).2 hxE,
        fun h ↦ notMem_idealColSet_of_mem_eCol hE hxE (mem_idealColSet.mpr h)⟩⟩
    obtain ⟨B, hB, hxB⟩ := (dec.isBTF.1.2.2.2 x).mp hxC
    rcases (dec.mem_toList_iff B).mp hB with hB_D | ⟨i, rfl⟩ | hB_E
    · exact (hnx (Or.inl ⟨B, hB_D, hxB⟩)).elim
    · exact (hnx (Or.inr ⟨⟨i⟩, LowerSet.mem_top, hxB⟩)).elim
    · exact Option.some.inj (hE.symm.trans hB_E) ▸ hxB

private lemma iInter_brick_prod_eq {α : Type*} (f g : α → Finset V) (A B : Finset V)
    (u₁ u₂ : α) (h₁ : f u₁ = A) (h₂ : g u₂ = B) (hmem : ∀ u, A ⊆ f u ∧ B ⊆ g u) :
    (⋂ u, (f u : Set V)) = (A : Set V) ∧ (⋂ u, (g u : Set V)) = (B : Set V) ∧
      (⋂ u, ((f u ×ˢ g u : Finset (V × V)) : Set (V × V))) =
        ((A ×ˢ B : Finset (V × V)) : Set (V × V)) := by
  refine ⟨Set.ext fun y ↦ ?_, Set.ext fun x ↦ ?_, Set.ext fun ⟨y, x⟩ ↦ ?_⟩ <;>
    simp only [Set.mem_iInter, Finset.mem_coe, Finset.mem_product]
  · exact ⟨fun h ↦ h₁ ▸ h u₁, fun hy u ↦ (hmem u).1 hy⟩
  · exact ⟨fun h ↦ h₂ ▸ h u₂, fun hx u ↦ (hmem u).2 hx⟩
  · exact ⟨fun h ↦ ⟨h₁ ▸ (h u₁).1, h₂ ▸ (h u₂).2⟩,
      fun ⟨hy, hx⟩ u ↦ ⟨(hmem u).1 hy, (hmem u).2 hx⟩⟩

/-- Theorem 8.11 (1): intersection of all maximum holes equals `E.row × D.col`. -/
theorem ExcessiveDecomp.iInter_maxHole_eq {G : SimpleGraph V} {T₀ D E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hD : dec.dBlock = some D) (hE : dec.eBlock = some E)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    (⋂ V₀ : {V₀ : Brick V // IsMaxHole G T₀ V₀}, (V₀.1.row : Set V)) = (E.row : Set V) ∧
      (⋂ V₀ : {V₀ : Brick V // IsMaxHole G T₀ V₀}, (V₀.1.col : Set V)) = (D.col : Set V) ∧
      (⋂ V₀ : {V₀ : Brick V // IsMaxHole G T₀ V₀},
          ((V₀.1.row ×ˢ V₀.1.col : Finset (V × V)) : Set (V × V))) =
        ((E.row ×ˢ D.col : Finset (V × V)) : Set (V × V)) :=
  let ⟨Vb, Vt, hb, ht, _, _⟩ := bot_top_idealHoles dec hle hD hE hno_blocks
  iInter_brick_prod_eq (fun V₀ ↦ V₀.1.row) (fun V₀ ↦ V₀.1.col) E.row D.col Vt Vb ht hb
    fun V₀ ↦ dec.mem_maxHole_of_dBlock_of_eBlock hle hD hE hno_blocks V₀.2

/-- Theorem 8.11 (2): intersection of all minimum covering bricks equals `D.row × E.col`. -/
theorem ExcessiveDecomp.iInter_minCoveringBrick_eq {G : SimpleGraph V} {T₀ D E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hD : dec.dBlock = some D) (hE : dec.eBlock = some E)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    (⋂ U : {U : Brick V // IsMinCoveringBrick G T₀ U}, (U.1.row : Set V)) = (D.row : Set V) ∧
      (⋂ U : {U : Brick V // IsMinCoveringBrick G T₀ U}, (U.1.col : Set V)) = (E.col : Set V) ∧
      (⋂ U : {U : Brick V // IsMinCoveringBrick G T₀ U},
          ((U.1.row ×ˢ U.1.col : Finset (V × V)) : Set (V × V))) =
        ((D.row ×ˢ E.col : Finset (V × V)) : Set (V × V)) := by
  classical
  have hne := (dec.dBlock_isSome_iff.mp (by simp [hD])).not_isExcessive
  obtain ⟨Vb, Vt, _, _, hUb, hUt⟩ := bot_top_idealHoles dec hle hD hE hno_blocks
  refine iInter_brick_prod_eq (fun U ↦ U.1.row) (fun U ↦ U.1.col) D.row E.col
    (maxHoleEquivMinCoveringBrick G T₀ Vb) (maxHoleEquivMinCoveringBrick G T₀ Vt) hUb hUt fun U ↦ ?_
  let V₀ := (maxHoleEquivMinCoveringBrick G T₀).symm U
  have hUeq : U.1 = remoteMate T₀ V₀.1 V₀.2.1.1 :=
    congrArg Subtype.val ((maxHoleEquivMinCoveringBrick G T₀).apply_symm_apply U).symm
  obtain ⟨⟨J, hJ⟩, hVeq⟩ := (idealHoleEquiv dec hle hne hno_blocks).surjective V₀
  have hV₀ : V₀.1 = idealHole dec hno_blocks J hJ := by
    simpa [idealHoleEquiv_apply] using congrArg Subtype.val hVeq.symm
  rw [hUeq, remoteMate_row, remoteMate_col, hV₀, idealHole_row, idealHole_col,
    Finset.sdiff_sdiff_eq_self (neighborsInRow_subset G T₀ _)]
  exact ⟨fun y hy ↦ (mem_neighborsInRow_idealColSet dec hno_blocks J y).mpr (Or.inl ⟨D, hD, hy⟩),
    fun x hx ↦ Finset.mem_sdiff.mpr
      ⟨(dec.isBTF.1.isSubBrick (dec.eBlock_mem_toList hE)).2 hx,
        notMem_idealColSet_of_mem_eCol hE hx⟩⟩

private lemma pcsEquivCoveringBrick_symm_verts {G : SimpleGraph V} {T₀ : Brick V}
    (U : {U : Brick V // IsCoveringBrick G T₀ U}) :
    ((pcsEquivCoveringBrick G T₀).symm U).1 = U.1.verts := by
  have h := congrArg (fun x ↦ x.1.verts) ((pcsEquivCoveringBrick G T₀).apply_symm_apply U)
  rwa [pcsEquivCoveringBrick_apply_verts] at h

private lemma exists_minCoveringBrick_verts_eq {G : SimpleGraph V} {T₀ : Brick V} {L : Finset V}
    (hL : IsMinProperVertexCover G T₀ L) :
    ∃ U : {U : Brick V // IsMinCoveringBrick G T₀ U}, U.1.verts = L := by
  let U := pcsEquivCoveringBrick G T₀ ⟨L, hL.1⟩
  refine ⟨⟨U.1, U.2, fun U' hU' ↦ ?_⟩, pcsEquivCoveringBrick_apply_verts G T₀ ⟨L, hL.1⟩⟩
  let L' := (pcsEquivCoveringBrick G T₀).symm ⟨U', hU'⟩
  rw [← Brick.card_verts_eq_vcount, ← Brick.card_verts_eq_vcount,
    pcsEquivCoveringBrick_apply_verts G T₀ ⟨L, hL.1⟩, ← pcsEquivCoveringBrick_symm_verts ⟨U', hU'⟩]
  exact hL.2 L'.1 L'.2

private lemma isMinProperVertexCover_of_minCoveringBrick {G : SimpleGraph V} {T₀ : Brick V}
    (U : {U : Brick V // IsMinCoveringBrick G T₀ U}) :
    ∃ L : {L : Finset V // IsMinProperVertexCover G T₀ L}, L.1 = U.1.verts := by
  let L := (pcsEquivCoveringBrick G T₀).symm ⟨U.1, U.2.1⟩
  have hLv : L.1 = U.1.verts := pcsEquivCoveringBrick_symm_verts ⟨U.1, U.2.1⟩
  refine ⟨⟨L.1, L.2, fun L' hL' ↦ ?_⟩, hLv⟩
  have hv := pcsEquivCoveringBrick_apply_verts G T₀ ⟨L', hL'⟩
  dsimp only at hv; rw [hLv, Brick.card_verts_eq_vcount, ← hv, Brick.card_verts_eq_vcount]
  exact U.2.2 _ (pcsEquivCoveringBrick G T₀ ⟨L', hL'⟩).2

/-- Remark 8.12(a) of Theorem 8.11: common vertices of all MPISs and MPCSs. -/
theorem ExcessiveDecomp.iInter_mpis_and_mpcs_eq {G : SimpleGraph V} {T₀ D E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hD : dec.dBlock = some D) (hE : dec.eBlock = some E)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    (⋂ I : {I : Finset V // IsMaxProperIndepSet G T₀ I}, (I.1 : Set V)) =
        (D.col : Set V) ∪ (E.row : Set V) ∧
      (⋂ L : {L : Finset V // IsMinProperVertexCover G T₀ L}, (L.1 : Set V)) =
        (D.row : Set V) ∪ (E.col : Set V) := by
  obtain ⟨Vb, Vt, hb, ht, hUb, hUt⟩ := bot_top_idealHoles dec hle hD hE hno_blocks
  have hmc := dec.iInter_minCoveringBrick_eq hle hD hE hno_blocks
  refine ⟨?_, ?_⟩
  · ext v; simp only [Set.mem_iInter, Finset.mem_coe, Set.mem_union]
    refine ⟨fun hv ↦ ?_, fun hv I ↦ ?_⟩
    · have hvb := hv ((mpisEquivMaxHole G T₀).symm Vb)
      have hvt := hv ((mpisEquivMaxHole G T₀).symm Vt)
      rw [mpisEquivMaxHole_symm_apply, Brick.mem_verts] at hvb hvt
      exact hvb.elim (fun h ↦ Or.inl (hb ▸ h)) fun hvR ↦ hvt.elim
        (fun hC ↦ (T₀.notMem_row_of_mem_col (Vt.2.1.1.2.subset hC) (Vb.2.1.1.1.subset hvR)).elim)
        (fun h ↦ Or.inr (ht ▸ h))
    · rw [← mpisEquivMaxHole_apply_verts G T₀ I, Brick.mem_verts]
      have hm := dec.mem_maxHole_of_dBlock_of_eBlock hle hD hE hno_blocks
        (mpisEquivMaxHole G T₀ I).2
      exact hv.elim (fun h ↦ Or.inl (hm.2 h)) (fun h ↦ Or.inr (hm.1 h))
  · ext v; simp only [Set.mem_iInter, Finset.mem_coe, Set.mem_union]
    refine ⟨fun hv ↦ ?_, fun hv L ↦ ?_⟩
    · obtain ⟨Lb, hLb⟩ := isMinProperVertexCover_of_minCoveringBrick
        (maxHoleEquivMinCoveringBrick G T₀ Vb)
      obtain ⟨Lt, hLt⟩ := isMinProperVertexCover_of_minCoveringBrick
        (maxHoleEquivMinCoveringBrick G T₀ Vt)
      have hvb := hLb ▸ hv Lb; have hvt := hLt ▸ hv Lt
      rw [Brick.mem_verts] at hvb hvt
      exact hvt.elim (fun h ↦ Or.inr (hUt ▸ h)) fun hvR ↦ hvb.elim
        (fun hC ↦ (T₀.notMem_row_of_mem_col ((maxHoleEquivMinCoveringBrick G T₀ Vb).2.1.1.2.subset
          hC) ((maxHoleEquivMinCoveringBrick G T₀ Vt).2.1.1.1.subset hvR)).elim)
        (fun h ↦ Or.inl (hUb ▸ h))
    · obtain ⟨U, hUv⟩ := exists_minCoveringBrick_verts_eq L.2
      rw [← hUv, Brick.mem_verts]
      exact hv.elim (fun hR ↦ Or.inr (Set.mem_iInter.mp (hmc.1.symm ▸ Finset.mem_coe.mpr hR) U))
        fun hC ↦ Or.inl (Set.mem_iInter.mp (hmc.2.1.symm ▸ Finset.mem_coe.mpr hC) U)

/-- Remark 8.12(b) of Theorem 8.11: `E.row × D.col` is always a hole in `T₀`
(so no edges join `D.col` to `E.row`; edges may still join `E.col` to `D.row`, see
`dRowECol_counterexample`). -/
theorem ExcessiveDecomp.brick_eRow_dCol_isHole {G : SimpleGraph V} {T₀ D E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hD : dec.dBlock = some D) (hE : dec.eBlock = some E) :
    (∃ hd : Disjoint D.col E.row,
      IsHole G T₀ ⟨E.row, D.col, E.row_nonempty, D.col_nonempty, hd⟩) ∧
      ∀ x ∈ D.col, ∀ y ∈ E.row, ¬ G.Adj x y := by
  have hsubD := dec.isBTF.1.isSubBrick (dec.dBlock_mem_toList hD)
  have hsubE := dec.isBTF.1.isSubBrick (dec.eBlock_mem_toList hE)
  have hno_adj : ∀ x ∈ D.col, ∀ y ∈ E.row, ¬ G.Adj x y := fun x hx y hy hadj ↦
    (List.pairwise_append.mp ((isBTF_iff_pairwise G T₀ _).mp dec.isBTF).2).2.2
      D (by simp [hD]) E (by simp [hE]) x hx y hy hadj
  obtain ⟨yD, hyD⟩ := D.row_nonempty; obtain ⟨xE, hxE⟩ := E.col_nonempty
  exact ⟨⟨T₀.disjoint.mono hsubD.2 hsubE.1,
    ⟨(Finset.ssubset_iff_of_subset hsubE.1).mpr ⟨yD, hsubD.1 hyD, fun h ↦
        (dec.dBlock_ne_eBlock hD hE) (dec.isBTF.1.eq_of_mem_row
          (dec.dBlock_mem_toList hD) (dec.eBlock_mem_toList hE) hyD h)⟩,
      (Finset.ssubset_iff_of_subset hsubD.2).mpr ⟨xE, hsubE.2 hxE, fun h ↦
        (dec.dBlock_ne_eBlock hD hE) (dec.isBTF.1.eq_of_mem_col
          (dec.dBlock_mem_toList hD) (dec.eBlock_mem_toList hE) h hxE)⟩⟩,
    hno_adj⟩, hno_adj⟩

/-- Geometric interpretation (`line 1795`): for `V_J = idealHole dec hno_blocks J hJ`,
`vertAux` is in BTF via `dec.dBlock.toList ++ cBlocksInIdeal dec J` and `horizAux` is in BTF via
`cBlocksNotInIdeal dec J ++ dec.eBlock.toList`. -/
theorem IsMaxHole.aux_partition_of_ideal {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) (J : LowerSet (CBlockPoset dec))
    (hJ : IsAdmissibleIdeal dec J) :
    let V_J := idealHole dec hno_blocks J hJ
    let hp : IsProperBrick V_J T₀ := (idealHole_isMaxHole dec hle hne hno_blocks J hJ).isProperBrick
    IsBTF G (vertAux T₀ V_J hp) (dec.dBlock.toList ++ cBlocksInIdeal dec J) ∧
      IsBTF G (horizAux T₀ V_J hp) (cBlocksNotInIdeal dec J ++ dec.eBlock.toList) ∧
      dec.cBlocks.Perm (cBlocksInIdeal dec J ++ cBlocksNotInIdeal dec J) ∧
      IsBTF G T₀ ((dec.dBlock.toList ++ cBlocksInIdeal dec J) ++
        (cBlocksNotInIdeal dec J ++ dec.eBlock.toList)) := by
  classical
  let V_J := idealHole dec hno_blocks J hJ
  have hp : IsProperBrick V_J T₀ := (idealHole_isMaxHole dec hle hne hno_blocks J hJ).isProperBrick
  obtain ⟨hperm, hbtf_full⟩ := cBlocksInIdeal_perm_and_isBTF dec J
  have hbtf_assoc : IsBTF G T₀ ((dec.dBlock.toList ++ cBlocksInIdeal dec J) ++
      (cBlocksNotInIdeal dec J ++ dec.eBlock.toList)) := by
    simpa only [List.append_assoc] using hbtf_full
  have hpw0 := (isBTF_iff_pairwise G T₀ _).mp hbtf_assoc
  obtain ⟨hpw_d1, hpw_d2, hcross_d⟩ := List.pairwise_append.mp hpw0.1.2.1
  obtain ⟨hpw_b1, hpw_b2, _⟩ := List.pairwise_append.mp hpw0.2
  have hvR : ∀ y, y ∈ (vertAux T₀ V_J hp).row ↔
      ∃ B ∈ dec.dBlock.toList ++ cBlocksInIdeal dec J, y ∈ B.row := fun y ↦ by
    rw [vertAux_row, idealHole_row, Finset.sdiff_sdiff_eq_self (neighborsInRow_subset G T₀ _),
      mem_neighborsInRow_idealColSet dec hno_blocks J, mem_dBlock_cIn_iff]
  have hvC : ∀ x, x ∈ (vertAux T₀ V_J hp).col ↔
      ∃ B ∈ dec.dBlock.toList ++ cBlocksInIdeal dec J, x ∈ B.col := fun x ↦ by
    rw [vertAux_col, idealHole_col, mem_idealColSet, mem_dBlock_cIn_iff]
  have hhR : ∀ y, y ∈ (horizAux T₀ V_J hp).row ↔
      ∃ B ∈ cBlocksNotInIdeal dec J ++ dec.eBlock.toList, y ∈ B.row := fun y ↦ by
    rw [horizAux_row, idealHole_row, Finset.mem_sdiff,
      mem_sdiff_neighborsInRow_idealColSet dec hno_blocks J]
    simp only [List.mem_append, Option.mem_toList, mem_cBlocksNotInIdeal_exists]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hy⟩ ↦ ⟨_, Or.inl ⟨i, hi, rfl⟩, hy⟩)
        fun ⟨E, hE, hy⟩ ↦ ⟨E, Or.inr hE, hy⟩,
      fun ⟨B, hB, hy⟩ ↦ hB.elim (fun ⟨i, hi, hEq⟩ ↦ Or.inl ⟨i, hi, hEq ▸ hy⟩)
        fun hE ↦ Or.inr ⟨B, hE, hy⟩⟩
  have hhC : ∀ x, x ∈ (horizAux T₀ V_J hp).col ↔
      ∃ B ∈ cBlocksNotInIdeal dec J ++ dec.eBlock.toList, x ∈ B.col := fun x ↦ by
    rw [horizAux_col, Finset.mem_sdiff, ← vertAux_col T₀ V_J hp, hvC, hpw0.1.2.2.2 x]
    simp only [List.mem_append]
    exact ⟨fun ⟨⟨B, hB, hx⟩, hn⟩ ↦ hB.elim (fun h₁ ↦ (hn ⟨B, h₁, hx⟩).elim) fun h₂ ↦ ⟨B, h₂, hx⟩,
      fun ⟨B, h₂, hx⟩ ↦ ⟨⟨B, Or.inr h₂, hx⟩, fun ⟨B', h₁, hx'⟩ ↦ Finset.disjoint_left.mp
        (hcross_d B' (List.mem_append.mpr h₁) B (List.mem_append.mpr h₂)).2 hx' hx⟩⟩
  exact ⟨(isBTF_iff_pairwise G _ _).mpr ⟨⟨fun B hB ↦ ⟨fun y hy ↦ (hvR y).mpr ⟨B, hB, hy⟩,
      fun x hx ↦ (hvC x).mpr ⟨B, hB, hx⟩⟩, hpw_d1, hvR, hvC⟩, hpw_b1⟩,
    (isBTF_iff_pairwise G _ _).mpr ⟨⟨fun B hB ↦ ⟨fun y hy ↦ (hhR y).mpr ⟨B, hB, hy⟩,
      fun x hx ↦ (hhC x).mpr ⟨B, hB, hx⟩⟩, hpw_d2, hhR, hhC⟩, hpw_b2⟩,
    hperm, hbtf_assoc⟩

end IntersectionsAndGeometry

section Counterexamples

/-- Connected $3 \times 3$ balanced liminal bipartite graph on `Fin 6` (`col = {0, 1, 2}`,
`row = {3, 4, 5}`, edges `0—3, 1—4, 2—5, 1—3, 2—3`). -/
def liminalPosetGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 3 ∨ v = 5))) ∨
    ((v = 0 ∧ u = 3) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel liminalPosetGraph.Adj := fun u v ↦ inferInstanceAs (Decidable (
  ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 3 ∨ v = 5))) ∨
  ((v = 0 ∧ u = 3) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5)))))

/-- Ambient $3 \times 3$ balanced brick on `Fin 6` (`row = {3, 4, 5}`, `col = {0, 1, 2}`). -/
def liminalPosetBrick : Brick (Fin 6) := ⟨{3, 4, 5}, {0, 1, 2}, by decide, by decide, by decide⟩

private def lC0 : Brick (Fin 6) := ⟨{3}, {0}, by decide, by decide, by decide⟩
private def lC1 : Brick (Fin 6) := ⟨{4}, {1}, by decide, by decide, by decide⟩
private def lC2 : Brick (Fin 6) := ⟨{5}, {2}, by decide, by decide, by decide⟩

private lemma liminal_alphaP_eq : alphaP liminalPosetGraph liminalPosetBrick = 3 := by
  have hle : alphaP liminalPosetGraph liminalPosetBrick ≤ 3 := alphaP_le_iff.mpr fun V₀ hV₀ ↦ by
    have hall : ∀ r ∈ ({3, 4, 5} : Finset (Fin 6)).powerset,
        ∀ c ∈ ({0, 1, 2} : Finset (Fin 6)).powerset, r ⊂ {3, 4, 5} → c ⊂ {0, 1, 2} →
        (∀ x ∈ c, ∀ y ∈ r, ¬ liminalPosetGraph.Adj x y) → r.card + c.card ≤ 3 := by decide
    exact hall V₀.row (Finset.mem_powerset.mpr hV₀.1.1.subset)
      V₀.col (Finset.mem_powerset.mpr hV₀.1.2.subset) hV₀.1.1 hV₀.1.2 hV₀.2
  have hh : IsHole liminalPosetGraph liminalPosetBrick
      ⟨{4, 5}, {0}, by decide, by decide, by decide⟩ := by
    rw [isHole_iff, isProperBrick_iff, isDotFree_iff]; decide
  have hv : 3 ≤ alphaP liminalPosetGraph liminalPosetBrick :=
    (by rw [Brick.vcount_def]; decide :
      (⟨{4, 5}, {0}, by decide, by decide, by decide⟩ : Brick (Fin 6)).vcount = 3) ▸
      hh.vcount_le_alphaP
  omega

private lemma liminal_char_eq : characteristic liminalPosetGraph liminalPosetBrick = 0 := by
  rw [characteristic_def, Brick.long_def, liminal_alphaP_eq]; decide

/-- Excessive decomposition `[lC0, lC1, lC2]` of `liminalPosetBrick`. -/
def liminalPosetDecomp : ExcessiveDecomp liminalPosetGraph liminalPosetBrick where
  dBlock := none
  cBlocks := [lC0, lC1, lC2]
  eBlock := none
  dBlock_isSome_iff := by simp only [Option.isSome_none, isDeficient_iff, liminal_char_eq]; decide
  dBlock_spec _ h := by simp at h
  cBlocks_spec C hC := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> exact ⟨by rw [Brick.isBalanced_iff]; decide,
      (by rw [isCompleteBipartiteBrick_def]; decide : IsCompleteBipartiteBrick _ _).isExcessive⟩
  eBlock_isSome_iff := by
    simp only [Option.isSome_none, isDeficient_iff, liminal_char_eq, Brick.isBalanced_iff]; decide
  eBlock_spec _ h := by simp at h
  isBTF := (isBTF_iff_pairwise _ _ _).mpr ⟨⟨fun B hB ↦ by
      simp only [Option.toList_none, List.nil_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl <;> rw [isSubBrick_iff] <;> decide,
    by decide, fun y ↦ by fin_cases y <;> decide, fun x ↦ by fin_cases x <;> decide⟩, by decide⟩

private def lp (k : Fin 3) : CBlockPoset liminalPosetDecomp := ⟨⟨k.1, k.2⟩⟩

private lemma liminal_poset_le_iff (p q : CBlockPoset liminalPosetDecomp) :
    p ≤ q ↔ p.val.1 = 0 ∨ p = q := by
  constructor
  · intro hpq; rw [CBlockPoset.le_def] at hpq
    induction hpq with
    | refl => exact Or.inr rfl
    | @tail b c _ hbc ih =>
      have h0 : b.val.1 = 0 := by
        obtain ⟨hlt, y, hy, x, hx, hadj⟩ := greenEdge_iff.mp hbc
        rcases b with ⟨⟨vb, hvb⟩⟩; rcases c with ⟨⟨vc, hvc⟩⟩
        have hvb0 : vb = 0 ∨ vb = 1 ∨ vb = 2 := by have : vb < 3 := hvb; omega
        have hvc0 : vc = 0 ∨ vc = 1 ∨ vc = 2 := by have : vc < 3 := hvc; omega
        rcases hvb0 with rfl | rfl | rfl <;> rcases hvc0 with rfl | rfl | rfl <;>
          simp_all [liminalPosetDecomp, lC0, lC1, lC2, liminalPosetGraph]
      exact ih.elim Or.inl fun h ↦ h ▸ Or.inl h0
  · rintro (h0 | rfl)
    · rcases q with ⟨⟨vq, hvq⟩⟩
      have hvq0 : vq = 0 ∨ vq = 1 ∨ vq = 2 := by have : vq < 3 := hvq; omega
      rcases hvq0 with rfl | rfl | rfl
      · exact le_of_eq (CBlockPoset.ext (Fin.ext h0))
      · exact CBlockPoset.le_of_greenEdge (greenEdge_iff.mpr ⟨by simp [Fin.lt_def, h0], 3,
          by simp [h0, liminalPosetDecomp, lC0], 1, by simp [liminalPosetDecomp, lC1], by decide⟩)
      · exact CBlockPoset.le_of_greenEdge (greenEdge_iff.mpr ⟨by simp [Fin.lt_def, h0], 3,
          by simp [h0, liminalPosetDecomp, lC0], 2, by simp [liminalPosetDecomp, lC2], by decide⟩)
    · exact le_rfl

private def limI : Fin 5 → LowerSet (CBlockPoset liminalPosetDecomp)
  | 0 => ⊥
  | 1 => ⟨{p | p.val.1 = 0},
      fun ⦃a b⦄ hab hb ↦ (liminal_poset_le_iff b a).mp hab |>.elim id (· ▸ hb)⟩
  | 2 => ⟨{p | p.val.1 = 0 ∨ p.val.1 = 1},
      fun ⦃a b⦄ hab hb ↦ (liminal_poset_le_iff b a).mp hab |>.elim Or.inl (· ▸ hb)⟩
  | 3 => ⟨{p | p.val.1 = 0 ∨ p.val.1 = 2},
      fun ⦃a b⦄ hab hb ↦ (liminal_poset_le_iff b a).mp hab |>.elim Or.inl (· ▸ hb)⟩
  | 4 => ⊤

private lemma mem_limI (k : Fin 5) (p : CBlockPoset liminalPosetDecomp) :
    p ∈ limI k ↔ match k with
      | 0 => False | 1 => p.val.1 = 0 | 2 => p.val.1 = 0 ∨ p.val.1 = 1
      | 3 => p.val.1 = 0 ∨ p.val.1 = 2 | 4 => True := by
  fin_cases k <;> rfl

private noncomputable def limLowerEquiv : LowerSet (CBlockPoset liminalPosetDecomp) ≃ Fin 5 where
  toFun J := by
    classical
    exact if lp 0 ∈ J then if lp 1 ∈ J then if lp 2 ∈ J then 4 else 2
      else if lp 2 ∈ J then 3 else 1 else 0
  invFun := limI
  left_inv J := by
    classical
    ext ⟨⟨v, hv⟩⟩
    have hv0 : v = 0 ∨ v = 1 ∨ v = 2 := by have : v < 3 := hv; omega
    have h01 : lp 0 ≤ lp 1 := (liminal_poset_le_iff (lp 0) (lp 1)).mpr (Or.inl rfl)
    have h02 : lp 0 ≤ lp 2 := (liminal_poset_le_iff (lp 0) (lp 2)).mpr (Or.inl rfl)
    change { val := ⟨v, hv⟩ } ∈ ↑(limI (if lp 0 ∈ J then if lp 1 ∈ J then
      if lp 2 ∈ J then 4 else 2 else if lp 2 ∈ J then 3 else 1 else 0)) ↔ _
    split_ifs with h0 h1 h2 h2' <;> simp only [SetLike.mem_coe, mem_limI] <;>
      rcases hv0 with rfl | rfl | rfl
    all_goals first
      | exact iff_of_true trivial h0 | exact iff_of_true trivial h1
      | exact iff_of_true trivial h2 | exact iff_of_true (Or.inl rfl) h0
      | exact iff_of_true (Or.inr rfl) h1 | exact iff_of_true (Or.inr rfl) h2'
      | exact iff_of_true rfl h0 | exact iff_of_false (by decide) h1
      | exact iff_of_false (by decide) h2 | exact iff_of_false (by decide) h2'
      | exact iff_of_false not_false h0
      | exact iff_of_false not_false fun h ↦ h0 (J.lower h01 h)
      | exact iff_of_false not_false fun h ↦ h0 (J.lower h02 h)
  right_inv k := by classical fin_cases k <;> simp only [mem_limI, lp] <;> split_ifs <;> simp_all

/-- Liminal boundary counterexample (`Fin 6`): `LowerSet` has `5` ideals while only `3` MHs/MPISs
exist, `⊥` and `⊤` are not admissible, and `{0, 1, 5}` and `{0, 2, 4}` have no join. -/
theorem liminalPoset_counterexample :
    IsAmbientGraph liminalPosetGraph liminalPosetBrick ∧
      liminalPosetBrick.IsBalanced ∧
      NoIsolated liminalPosetGraph liminalPosetBrick ∧
      liminalPosetGraph.Connected ∧
      ¬ IsCompleteBipartiteBrick liminalPosetGraph liminalPosetBrick ∧
      IsLiminal liminalPosetGraph liminalPosetBrick ∧
      Nat.card (LowerSet (CBlockPoset liminalPosetDecomp)) = 5 ∧
      Nat.card {V₀ : Brick (Fin 6) // IsMaxHole liminalPosetGraph liminalPosetBrick V₀} = 3 ∧
      Nat.card {I : Finset (Fin 6) // IsMaxProperIndepSet liminalPosetGraph liminalPosetBrick I} =
        3 ∧
      (¬ IsAdmissibleIdeal liminalPosetDecomp ⊥ ∧ ¬ IsAdmissibleIdeal liminalPosetDecomp ⊤) ∧
      IsMaxProperIndepSet liminalPosetGraph liminalPosetBrick {0, 1, 5} ∧
      IsMaxProperIndepSet liminalPosetGraph liminalPosetBrick {0, 2, 4} ∧
      ¬ ∃ I : Finset (Fin 6), IsMaxProperIndepSet liminalPosetGraph liminalPosetBrick I ∧
        ({0, 1, 5} ∩ liminalPosetBrick.col ⊆ I ∩ liminalPosetBrick.col) ∧
        ({0, 2, 4} ∩ liminalPosetBrick.col ⊆ I ∩ liminalPosetBrick.col) := by
  have hamb : IsAmbientGraph liminalPosetGraph liminalPosetBrick :=
    ⟨⟨Finset.disjoint_coe.mpr liminalPosetBrick.disjoint,
        fun u v hadj ↦ by revert u v hadj; decide⟩,
      Set.eq_univ_iff_forall.mpr fun v ↦ by
        rw [Finset.mem_coe, Brick.mem_verts]; fin_cases v <;> decide⟩
  have hconn : liminalPosetGraph.Connected := ⟨fun u v ↦
    have h3 : ∀ w : Fin 6, liminalPosetGraph.Reachable w 3 := fun w ↦ by
      fin_cases w
      all_goals first
        | exact .refl _ | exact SimpleGraph.Adj.reachable (by decide)
        | exact (SimpleGraph.Adj.reachable (by decide) :
            liminalPosetGraph.Reachable _ 1).trans (SimpleGraph.Adj.reachable (by decide))
        | exact (SimpleGraph.Adj.reachable (by decide) :
            liminalPosetGraph.Reachable _ 2).trans (SimpleGraph.Adj.reachable (by decide))
    (h3 u).trans (h3 v).symm⟩
  have hnb : ∀ B ∈ liminalPosetDecomp.toList, NoIsolated liminalPosetGraph B := fun B hB ↦ by
    simp only [ExcessiveDecomp.toList_def, liminalPosetDecomp, Option.toList_none, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> rw [noIsolated_def] <;> decide
  have hadm : ∀ J : LowerSet (CBlockPoset liminalPosetDecomp),
      IsAdmissibleIdeal liminalPosetDecomp J ↔
        limLowerEquiv J ≠ 0 ∧ limLowerEquiv J ≠ 4 := fun J ↦ by
    have h0 : J = ⊥ ↔ limLowerEquiv J = 0 := ⟨fun h ↦ h ▸ by simp [limLowerEquiv],
      fun h ↦ limLowerEquiv.injective (h.trans (by simp [limLowerEquiv]))⟩
    have h4 : J = ⊤ ↔ limLowerEquiv J = 4 := ⟨fun h ↦ h ▸ by simp [limLowerEquiv],
      fun h ↦ limLowerEquiv.injective (h.trans (by simp [limLowerEquiv]))⟩
    rw [isAdmissibleIdeal_iff]; simp only [ne_eq, ← h0, ← h4]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hb ↦ by obtain ⟨_, hx⟩ := h1 rfl; rw [hb] at hx; exact hx,
        fun ht ↦ h2 rfl (by simp [ht])⟩,
      fun ⟨hb, ht⟩ ↦ ⟨fun _ ↦ Set.nonempty_iff_ne_empty.mpr fun h ↦ hb (SetLike.coe_injective h),
        fun _ h ↦ ht (SetLike.coe_injective h)⟩⟩
  let eAdm : {J : LowerSet (CBlockPoset liminalPosetDecomp) //
      IsAdmissibleIdeal liminalPosetDecomp J} ≃ Fin 3 :=
    (Equiv.subtypeEquiv limLowerEquiv (q := fun k : Fin 5 ↦ k ≠ 0 ∧ k ≠ 4) hadm).trans
      { toFun := fun k ↦ ⟨k.1.1 - 1, by
          have : k.1.1 ≠ 0 := fun h ↦ k.2.1 (Fin.ext h)
          have : k.1.1 ≠ 4 := fun h ↦ k.2.2 (Fin.ext h); omega⟩
        invFun := fun j ↦ ⟨⟨j.1 + 1, by omega⟩,
          fun h ↦ by replace h := congrArg Fin.val h; change j.1 + 1 = 0 at h; omega,
          fun h ↦ by replace h := congrArg Fin.val h; change j.1 + 1 = 4 at h; omega⟩
        left_inv := fun k ↦ Subtype.ext (Fin.ext (by
          have : k.1.1 ≠ 0 := fun h ↦ k.2.1 (Fin.ext h); dsimp; omega))
        right_inv := fun j ↦ Fin.ext (by dsimp) }
  have hle3 : liminalPosetBrick.col.card ≤ liminalPosetBrick.row.card := by decide
  have hne3 : ¬ IsExcessive liminalPosetGraph liminalPosetBrick := by
    rw [isExcessive_iff, liminal_char_eq]; decide
  have hV1 : IsMaxHole liminalPosetGraph liminalPosetBrick
      ⟨{5}, {0, 1}, by decide, by decide, by decide⟩ :=
    (isMaxHole_iff_vcount_eq_alphaP
      (by rw [isHole_iff, isProperBrick_iff, isDotFree_iff]; decide)).mpr
      (by rw [liminal_alphaP_eq]; decide)
  have hV2 : IsMaxHole liminalPosetGraph liminalPosetBrick
      ⟨{4}, {0, 2}, by decide, by decide, by decide⟩ :=
    (isMaxHole_iff_vcount_eq_alphaP
      (by rw [isHole_iff, isProperBrick_iff, isDotFree_iff]; decide)).mpr
      (by rw [liminal_alphaP_eq]; decide)
  have hv1 : (⟨{5}, {0, 1}, by decide, by decide, by decide⟩ : Brick (Fin 6)).verts =
      {0, 1, 5} := by
    ext v; rw [Brick.mem_verts]; fin_cases v <;> decide
  have hv2 : (⟨{4}, {0, 2}, by decide, by decide, by decide⟩ : Brick (Fin 6)).verts =
      {0, 2, 4} := by
    ext v; rw [Brick.mem_verts]; fin_cases v <;> decide
  refine ⟨hamb, by rw [Brick.isBalanced_iff]; decide, by rw [noIsolated_def]; decide, hconn,
    by rw [isCompleteBipartiteBrick_def]; decide, by rw [isLiminal_iff, liminal_char_eq],
    by rw [Nat.card_congr limLowerEquiv, Nat.card_fin],
    by rw [Nat.card_congr ((idealHoleEquiv liminalPosetDecomp hle3 hne3 hnb).symm.trans eAdm),
      Nat.card_fin],
    by rw [Nat.card_congr ((idealMPISEquiv liminalPosetDecomp hle3 hne3 hnb).symm.trans eAdm),
      Nat.card_fin],
    ⟨fun h ↦ by obtain ⟨_, hx⟩ := (isAdmissibleIdeal_iff.mp h).1 rfl; exact hx,
      fun h ↦ (isAdmissibleIdeal_iff.mp h).2 rfl rfl⟩,
    hv1 ▸ ((mpisEquivMaxHole _ _).symm ⟨_, hV1⟩).2,
    hv2 ▸ ((mpisEquivMaxHole _ _).symm ⟨_, hV2⟩).2,
    fun ⟨I, hI, hs1, hs2⟩ ↦ (isProperIndepSet_iff.mp hI.1).2.2.2.2.1 fun x hx ↦ ?_⟩
  have hx' : ∀ y ∈ liminalPosetBrick.col, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  rcases hx' x hx with rfl | rfl | rfl
  · exact (Finset.mem_inter.mp (hs1 (by decide))).1
  · exact (Finset.mem_inter.mp (hs1 (by decide))).1
  · exact (Finset.mem_inter.mp (hs2 (by decide))).1

/-- Bipartite graph on `Fin 6` (`col = {0, 1, 2}`, `row = {3, 4, 5}`, edges `0—3, 1—3, 2—4,
2—5, 2—3`) witnessing an edge between `E.col` and `D.row` while `E.row × D.col` is a hole. -/
def dRowEColGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5))) ∨
    ((v = 0 ∧ u = 3) ∨ (v = 1 ∧ u = 3) ∨ (v = 2 ∧ (u = 3 ∨ u = 4 ∨ u = 5)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel dRowEColGraph.Adj := fun u v ↦ inferInstanceAs (Decidable (
  ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5))) ∨
  ((v = 0 ∧ u = 3) ∨ (v = 1 ∧ u = 3) ∨ (v = 2 ∧ (u = 3 ∨ u = 4 ∨ u = 5)))))

/-- Ambient $3 \times 3$ brick on `Fin 6` for `dRowEColGraph`. -/
def dRowEColBrick : Brick (Fin 6) := ⟨{3, 4, 5}, {0, 1, 2}, by decide, by decide, by decide⟩

private def dBlockWitness : Brick (Fin 6) := ⟨{3}, {0, 1}, by decide, by decide, by decide⟩
private def eBlockWitness : Brick (Fin 6) := ⟨{4, 5}, {2}, by decide, by decide, by decide⟩

private lemma dRowECol_alphaP_eq : alphaP dRowEColGraph dRowEColBrick = 4 := by
  have hle := (by rw [Brick.vcount_def]; decide : dRowEColBrick.vcount = 6) ▸
    alphaP_le_vcount_sub_two dRowEColGraph dRowEColBrick
  have hh : IsHole dRowEColGraph dRowEColBrick
      ⟨{4, 5}, {0, 1}, by decide, by decide, by decide⟩ := by
    rw [isHole_iff, isProperBrick_iff, isDotFree_iff]; decide
  have hv : 4 ≤ alphaP dRowEColGraph dRowEColBrick :=
    (by rw [Brick.vcount_def]; decide :
      (⟨{4, 5}, {0, 1}, by decide, by decide, by decide⟩ : Brick (Fin 6)).vcount = 4) ▸
      hh.vcount_le_alphaP
  omega

/-- Excessive decomposition `(D = {3}×{0,1}, [], E = {4,5}×{2})` of `dRowEColBrick`. -/
def dRowEColDecomp : ExcessiveDecomp dRowEColGraph dRowEColBrick where
  dBlock := some dBlockWitness
  cBlocks := []
  eBlock := some eBlockWitness
  dBlock_isSome_iff := by
    simp only [Option.isSome_some, isDeficient_iff, characteristic_def, Brick.long_def,
      dRowECol_alphaP_eq]; decide
  dBlock_spec D hD := by
    obtain rfl := Option.some.inj hD
    exact ⟨by rw [Brick.isHorizontal_iff]; decide,
      (by rw [isCompleteBipartiteBrick_def]; decide : IsCompleteBipartiteBrick _ _).isExcessive,
      by simp only [deficit_eq_sub, Brick.long_def, dRowECol_alphaP_eq, dBlockWitness,
        Brick.imb_def]; decide,
      by simp only [deficit_eq_sub, Brick.long_def, dRowECol_alphaP_eq, dBlockWitness]; decide⟩
  cBlocks_spec _ h := by simp at h
  eBlock_isSome_iff := by
    simp only [Option.isSome_some, isDeficient_iff, characteristic_def, Brick.long_def,
      dRowECol_alphaP_eq, Brick.isBalanced_iff]; decide
  eBlock_spec E hE := by
    obtain rfl := Option.some.inj hE
    exact ⟨by rw [Brick.isVertical_iff]; decide,
      (by rw [isCompleteBipartiteBrick_def]; decide : IsCompleteBipartiteBrick _ _).isExcessive,
      by simp only [deficit_eq_sub, Brick.long_def, dRowECol_alphaP_eq, eBlockWitness,
        Brick.imb_def]; decide,
      by simp only [deficit_eq_sub, Brick.long_def, dRowECol_alphaP_eq, eBlockWitness]; decide⟩
  isBTF := (isBTF_iff_pairwise _ _ _).mpr ⟨⟨fun B hB ↦ by
      simp only [Option.toList_some, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl <;> rw [isSubBrick_iff] <;> decide,
    by decide, fun y ↦ by fin_cases y <;> decide, fun x ↦ by fin_cases x <;> decide⟩, by decide⟩

/-- Remark 8.12(b) counterexample (`Fin 6`): `E.row × D.col` is a hole while `2 ∈ E.verts` and
`3 ∈ D.verts` are adjacent in `dRowEColGraph`. -/
theorem dRowECol_counterexample :
    IsAmbientGraph dRowEColGraph dRowEColBrick ∧
      dRowEColGraph.Connected ∧
      NoIsolated dRowEColGraph dRowEColBrick ∧
      IsDeficient dRowEColGraph dRowEColBrick ∧
      alphaP dRowEColGraph dRowEColBrick = 4 ∧
      deficit dRowEColGraph dRowEColBrick = 1 ∧
      (∀ D E, dRowEColDecomp.dBlock = some D → dRowEColDecomp.eBlock = some E →
        (∃ (hR : E.row.Nonempty) (hC : D.col.Nonempty) (hd : Disjoint D.col E.row),
          IsHole dRowEColGraph dRowEColBrick ⟨E.row, D.col, hR, hC, hd⟩) ∧
        2 ∈ E.verts ∧ 3 ∈ D.verts ∧ dRowEColGraph.Adj 2 3) := by
  have hamb : IsAmbientGraph dRowEColGraph dRowEColBrick :=
    ⟨⟨Finset.disjoint_coe.mpr dRowEColBrick.disjoint, fun u v hadj ↦ by revert u v hadj; decide⟩,
      Set.eq_univ_iff_forall.mpr fun v ↦ by
        rw [Finset.mem_coe, Brick.mem_verts]; fin_cases v <;> decide⟩
  have hconn : dRowEColGraph.Connected := ⟨fun u v ↦
    have h3 : ∀ w : Fin 6, dRowEColGraph.Reachable w 3 := fun w ↦ by
      fin_cases w
      all_goals first
        | exact .refl _ | exact SimpleGraph.Adj.reachable (by decide)
        | exact (SimpleGraph.Adj.reachable (by decide) :
            dRowEColGraph.Reachable _ 2).trans (SimpleGraph.Adj.reachable (by decide))
    (h3 u).trans (h3 v).symm⟩
  refine ⟨hamb, hconn, by rw [noIsolated_def]; decide,
    by rw [isDeficient_iff, characteristic_def, Brick.long_def, dRowECol_alphaP_eq]; decide,
    dRowECol_alphaP_eq, by rw [deficit_eq_sub, Brick.long_def, dRowECol_alphaP_eq]; decide,
    fun D E hD hE ↦ ?_⟩
  obtain rfl : D = dBlockWitness := Option.some.inj hD.symm
  obtain rfl : E = eBlockWitness := Option.some.inj hE.symm
  exact ⟨⟨eBlockWitness.row_nonempty, dBlockWitness.col_nonempty, by decide,
    by rw [isHole_iff, isProperBrick_iff, isDotFree_iff]; decide⟩,
    by rw [Brick.mem_verts]; decide, by rw [Brick.mem_verts]; decide, by decide⟩

end Counterexamples

end Papers.arxiv_2608_20051
