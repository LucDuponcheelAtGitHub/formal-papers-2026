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

public import Papers.arxiv_2608_20051.BlockTriangularForm
public import Papers.arxiv_2608_20051.ExcessiveAtomic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Canonical Excessive Decomposition and Strip Uniqueness

This module formalizes the structured excessive decomposition $(D, C_1, \dots, C_k, E)$ produced
by the MPIS-driven BTF procedure in Lean with standard axioms, proving the exact structural size
and imbalance properties, prefix maximum holes $(B \setminus B_i) \times A_i$, core brick and
permutation characterization, strip uniqueness of $D$ and $E$, and multi-block matching
factorization.

## Main declarations

- `Papers.arxiv_2608_20051.ExcessiveDecomp`, `Papers.arxiv_2608_20051.excessiveDecompWith`,
  `Papers.arxiv_2608_20051.excessiveDecomp`: structured excessive decomposition
  $(D, C_1, \dots, C_k, E)$, size and imbalance invariants, and prefix maximum holes.
- `Papers.arxiv_2608_20051.ExcessiveDecomp.coreBrick`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.isBTF_perm_cBlocks_iff`: balanced core brick and
  topological ordering characterization of core permutations.
- `Papers.arxiv_2608_20051.ExcessiveDecomp.unique_dBlock_vstrip`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.unique_eBlock_hstrip`,
  `Papers.arxiv_2608_20051.maxMatchingSize_eq_sum_btfDecompWith`,
  `Papers.arxiv_2608_20051.isMaxGridMatching_iff_btfDecompWith`,
  `Papers.arxiv_2608_20051.isForbiddenDot_of_btfDecompWith_ne`: strip uniqueness of $D$ and $E$,
  additive matching number, and multi-block maximum-matching factorization with forbidden
  inter-block dots.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 3 (Definition 3.6, lines 325--327): excessive decomposition.
- Section 6 (Theorem 6.2, Definition 6.3, Corollaries 6.4--6.5, lines 1333--1438): structural
  properties, prefix holes, core, permutation corollary, and strip uniqueness of $D$ and $E$.
- Section 9 (Lemma 9.1, lines 1841--1853): multi-block matching factorization across BTF leaves.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20051

private lemma foldr_union_mem {V : Type*} [DecidableEq V] (f : Brick V → Finset V)
    (l : List (Brick V)) (v : V) : v ∈ l.foldr (fun B acc ↦ f B ∪ acc) ∅ ↔ ∃ B ∈ l, v ∈ f B := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

private lemma foldr_union_card {V : Type*} [DecidableEq V] (f : Brick V → Finset V)
    (l : List (Brick V)) (hpw : l.Pairwise (fun B₁ B₂ ↦ Disjoint (f B₁) (f B₂))) :
    (l.foldr (fun B acc ↦ f B ∪ acc) ∅).card = (l.map (fun B ↦ (f B).card)).sum := by
  induction l with
  | nil => simp
  | cons B tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hpw
    have hdisj : Disjoint (f B) (tl.foldr (fun B' acc ↦ f B' ∪ acc) ∅) :=
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        let ⟨B', hB', hv'⟩ := (foldr_union_mem f tl v).mp hv₂
        Finset.disjoint_left.mp (hd B' hB') hv₁ hv'
    simp only [List.foldr_cons, Finset.card_union_of_disjoint hdisj, List.map_cons, List.sum_cons]
    rw [ih htl]

section StructuralProperties

variable {V : Type*}

private lemma aux_shapes_of_non_deficient_balanced {G : SimpleGraph V} {T V₀ : Brick V}
    (hbal : T.IsBalanced) (hnd : ¬ IsDeficient G T) (hmh : IsMaxHole G T V₀)
    (hle : T.long ≤ V₀.vcount) :
    (vertAux T V₀ hmh.1.1).IsBalanced ∧ (horizAux T V₀ hmh.1.1).IsBalanced ∧
      ¬ IsDeficient G (vertAux T V₀ hmh.1.1) ∧ ¬ IsDeficient G (horizAux T V₀ hmh.1.1) := by
  classical
  have hdef0 : ¬ (T.long < V₀.vcount) := fun hlt ↦
    hnd ((isDeficient_iff_exists_isHole_long_lt_vcount G T).mpr ⟨V₀, hmh.1, hlt⟩)
  have heq : V₀.vcount = T.row.card := by
    rw [Brick.isBalanced_iff] at hbal; rw [T.long_of_le (by omega)] at hle hdef0; omega
  have hr_sub := Finset.card_le_card hmh.1.1.1.subset
  have hc_sub := Finset.card_le_card hmh.1.1.2.subset
  rw [Brick.isBalanced_iff] at hbal; rw [Brick.vcount_def] at heq
  refine ⟨?_, ?_, not_isDeficient_vertAux hmh, not_isDeficient_horizAux hmh⟩
  · rw [Brick.isBalanced_iff, vertAux_col, vertAux_row,
      Finset.card_sdiff_of_subset hmh.1.1.1.subset]; omega
  · rw [Brick.isBalanced_iff, horizAux_row, horizAux_col,
      Finset.card_sdiff_of_subset hmh.1.1.2.subset]; omega

/-- Helper 1 (liminal balanced): if `T` is balanced and non-deficient, every block produced by
`btfDecompWith G 𝒜 T` is balanced and excessive. -/
theorem forall_isBalanced_and_isExcessive_btfDecompWith {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T : Brick V} (hbal : T.IsBalanced) (hnd : ¬ IsDeficient G T) :
    ∀ B ∈ btfDecompWith G 𝒜 T, B.IsBalanced ∧ IsExcessive G B := by
  by_cases hexc : IsExcessive G T
  · rw [btfDecompWith_of_isExcessive 𝒜 hexc]
    intro B hB; exact (List.mem_singleton.mp hB) ▸ ⟨hbal, hexc⟩
  · obtain ⟨⟨V₀, hmh⟩, hchoose, hle⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    obtain ⟨hb1, hb2, hnd1, hnd2⟩ := aux_shapes_of_non_deficient_balanced hbal hnd hmh hle
    rw [btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose]
    intro B hB
    exact (List.mem_append.mp hB).elim
      (forall_isBalanced_and_isExcessive_btfDecompWith 𝒜 hb1 hnd1 B)
      (forall_isBalanced_and_isExcessive_btfDecompWith 𝒜 hb2 hnd2 B)
termination_by T.vcount
decreasing_by
  · exact vertAux_vcount_lt T V₀ hmh.1.1
  · exact horizAux_vcount_lt T V₀ hmh.1.1

private lemma aux_shapes_of_non_deficient_horizontal {G : SimpleGraph V} {T V₀ : Brick V}
    (hhor : T.IsHorizontal) (hnd : ¬ IsDeficient G T) (hmh : IsMaxHole G T V₀)
    (hle : T.long ≤ V₀.vcount) :
    (vertAux T V₀ hmh.1.1).IsHorizontal ∧ (vertAux T V₀ hmh.1.1).imb = T.imb ∧
      (horizAux T V₀ hmh.1.1).IsBalanced ∧
      ¬ IsDeficient G (vertAux T V₀ hmh.1.1) ∧ ¬ IsDeficient G (horizAux T V₀ hmh.1.1) := by
  classical
  have hdef0 : ¬ (T.long < V₀.vcount) := fun hlt ↦
    hnd ((isDeficient_iff_exists_isHole_long_lt_vcount G T).mpr ⟨V₀, hmh.1, hlt⟩)
  rw [Brick.isHorizontal_iff] at hhor
  have heq : V₀.vcount = T.col.card := by rw [T.long_of_ge hhor.le] at hle hdef0; omega
  have hr_sub := Finset.card_le_card hmh.1.1.1.subset
  have hc_sub := Finset.card_le_card hmh.1.1.2.subset
  have hvr : (vertAux T V₀ hmh.1.1).row.card = T.row.card - V₀.row.card := by
    rw [vertAux_row, Finset.card_sdiff_of_subset hmh.1.1.1.subset]
  have hhc : (horizAux T V₀ hmh.1.1).col.card = T.col.card - V₀.col.card := by
    rw [horizAux_col, Finset.card_sdiff_of_subset hmh.1.1.2.subset]
  rw [Brick.vcount_def] at heq
  refine ⟨?_, ?_, ?_, not_isDeficient_vertAux hmh, not_isDeficient_horizAux hmh⟩
  · rw [Brick.isHorizontal_iff, hvr, vertAux_col]; omega
  · rw [Brick.imb_def, Brick.imb_def, hvr, vertAux_col]; omega
  · rw [Brick.isBalanced_iff, hhc, horizAux_row]; omega

/-- Helper 2 (horizontal non-deficient `T`): `btfDecompWith G 𝒜 T` splits as `[D] ++ C_blocks`
where `D` is horizontal excessive with `D.imb = T.imb` and every `C ∈ C_blocks` is balanced
excessive. -/
theorem btfDecompWith_horizontal_non_deficient {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T : Brick V} (hhor : T.IsHorizontal) (hnd : ¬ IsDeficient G T) :
    ∃ (D : Brick V) (cs : List (Brick V)),
      btfDecompWith G 𝒜 T = D :: cs ∧
      D.IsHorizontal ∧ IsExcessive G D ∧ D.imb = T.imb ∧
      ∀ C ∈ cs, C.IsBalanced ∧ IsExcessive G C := by
  by_cases hexc : IsExcessive G T
  · exact ⟨T, [], btfDecompWith_of_isExcessive 𝒜 hexc, hhor, hexc, rfl, fun _ h ↦ by simp at h⟩
  · obtain ⟨⟨V₀, hmh⟩, hchoose, hle⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    obtain ⟨hh1, himb1, hb2, hnd1, hnd2⟩ := aux_shapes_of_non_deficient_horizontal hhor hnd hmh hle
    obtain ⟨D, cs₁, hdec1, hDh, hDe, hDi, hcs₁⟩ :=
      btfDecompWith_horizontal_non_deficient 𝒜 hh1 hnd1
    have hcs₂ := forall_isBalanced_and_isExcessive_btfDecompWith 𝒜 hb2 hnd2
    rw [btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose, hdec1]
    refine ⟨D, cs₁ ++ btfDecompWith G 𝒜 (horizAux T V₀ hmh.1.1), rfl,
      hDh, hDe, hDi.trans himb1, fun C hC ↦ ?_⟩
    exact (List.mem_append.mp hC).elim (hcs₁ C) (hcs₂ C)
termination_by T.vcount
decreasing_by
  exact vertAux_vcount_lt T V₀ hmh.1.1

/-- Symmetric Helper 3 (vertical non-deficient `T`): `btfDecompWith G 𝒜 T` splits as
`cs ++ [E]` where every `C ∈ cs` is balanced excessive and `E` is vertical excessive with
`E.imb = T.imb`. -/
theorem btfDecompWith_vertical_non_deficient {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T : Brick V} (hver : T.IsVertical) (hnd : ¬ IsDeficient G T) :
    ∃ (cs : List (Brick V)) (E : Brick V),
      btfDecompWith G 𝒜 T = cs ++ [E] ∧
      (∀ C ∈ cs, C.IsBalanced ∧ IsExcessive G C) ∧
      E.IsVertical ∧ IsExcessive G E ∧ E.imb = T.imb := by
  have hhorT : T.transpose.IsHorizontal := (Brick.isHorizontal_transpose_iff_isVertical T).mpr hver
  have hndT : ¬ IsDeficient G T.transpose := by rwa [isDeficient_transpose_iff]
  obtain ⟨D', cs', hdec, hDh, hDe, hDi, hcs⟩ :=
    btfDecompWith_horizontal_non_deficient 𝒜.transpose hhorT hndT
  have hrev : btfDecompWith G 𝒜 T = (cs'.map Brick.transpose).reverse ++ [D'.transpose] := by
    have htr := congrArg (fun l ↦ (l.map Brick.transpose).reverse)
      (btfDecompWith_transpose G 𝒜 T)
    have hdec' : (btfDecompWith G 𝒜.transpose T.transpose).map Brick.transpose =
        D'.transpose :: cs'.map Brick.transpose := by rw [hdec, List.map_cons]
    have htr2 := congrArg List.reverse hdec'
    have hid : ((btfDecompWith G 𝒜 T).reverse.map Brick.transpose |>.map Brick.transpose).reverse =
        btfDecompWith G 𝒜 T := by simp [List.map_map, Function.comp_def]
    rw [btfDecompWith_transpose G 𝒜 T, hid] at htr2
    simpa [List.reverse_cons] using htr2
  refine ⟨(cs'.map Brick.transpose).reverse, D'.transpose, hrev, fun C hC ↦ ?_,
    (Brick.isVertical_transpose_iff_isHorizontal D').mpr hDh,
    (isExcessive_transpose_iff G D').mpr hDe, by simpa using hDi⟩
  rw [List.mem_reverse, List.mem_map] at hC
  obtain ⟨C', hC', rfl⟩ := hC
  obtain ⟨hb, he⟩ := hcs C' hC'
  exact ⟨(Brick.isBalanced_transpose_iff C').mpr hb, (isExcessive_transpose_iff G C').mpr he⟩

/-- Structured excessive decomposition `(D, C₁..Cₖ, E)` of a vertically oriented brick `T₀`
produced by an oracle `𝒜`: `dBlock` is an optional horizontal excessive block of imbalance `δ`,
`cBlocks` is a list of balanced excessive blocks, and `eBlock` is an optional vertical excessive
block of imbalance `(b - a) + δ`, whose concatenation `toList` equals `btfDecompWith G 𝒜 T₀`. -/
structure ExcessiveDecomp (G : SimpleGraph V) (T₀ : Brick V) where
  /-- Optional horizontal excessive block `D` (present iff `T₀` is deficient). -/
  dBlock : Option (Brick V)
  /-- Ordered list of balanced excessive blocks `C₁, …, Cₖ`. -/
  cBlocks : List (Brick V)
  /-- Optional vertical excessive block `E` (present iff `T₀` is vertical or deficient). -/
  eBlock : Option (Brick V)
  /-- `dBlock.isSome ↔ 0 < deficit G T₀` (`IsDeficient G T₀`). -/
  dBlock_isSome_iff : dBlock.isSome ↔ IsDeficient G T₀
  /-- Size and excessiveness invariant of `D` when present. -/
  dBlock_spec : ∀ D, dBlock = some D →
    D.IsHorizontal ∧ IsExcessive G D ∧ D.imb = (deficit G T₀).toNat ∧
      D.row.card + (deficit G T₀).toNat = D.col.card
  /-- Every `C ∈ cBlocks` is balanced and excessive. -/
  cBlocks_spec : ∀ C ∈ cBlocks, C.IsBalanced ∧ IsExcessive G C
  /-- `eBlock.isSome ↔ ¬ T₀.IsBalanced ∨ IsDeficient G T₀`. -/
  eBlock_isSome_iff : eBlock.isSome ↔ ¬ T₀.IsBalanced ∨ IsDeficient G T₀
  /-- Size and excessiveness invariant of `E` when present. -/
  eBlock_spec : ∀ E, eBlock = some E →
    E.IsVertical ∧ IsExcessive G E ∧
      E.imb = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat ∧
      E.row.card = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat + E.col.card
  /-- The ordered block list `dBlock.toList ++ cBlocks ++ eBlock.toList` is a BTF of `T₀`. -/
  isBTF : IsBTF G T₀ (dBlock.toList ++ cBlocks ++ eBlock.toList)

/-- Flattening of an `ExcessiveDecomp` into its BTF block sequence. -/
@[expose] def ExcessiveDecomp.toList {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : List (Brick V) :=
  dec.dBlock.toList ++ dec.cBlocks ++ dec.eBlock.toList

theorem ExcessiveDecomp.toList_def {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) :
    dec.toList = dec.dBlock.toList ++ dec.cBlocks ++ dec.eBlock.toList := rfl

/-- Every block in `dec.toList` is excessive. -/
theorem ExcessiveDecomp.forall_isExcessive {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : ∀ B ∈ dec.toList, IsExcessive G B := by
  intro B hB
  simp only [ExcessiveDecomp.toList, List.mem_append, Option.mem_toList] at hB
  rcases hB with (hD | hC) | hE
  · exact (dec.dBlock_spec B hD).2.1
  · exact (dec.cBlocks_spec B hC).2
  · exact (dec.eBlock_spec B hE).2.1

/-- Constructs the `ExcessiveDecomp G T₀` realizing `btfDecompWith G 𝒜 T₀` for ANY vertically
oriented brick `T₀` (`T₀.col.card ≤ T₀.row.card`), covering both excessive and non-excessive
cases uniformly (Theorem 6.2, `GridModelFinal_rev.tex:1333-1341`). -/
noncomputable def excessiveDecompWith {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) :
    {dec : ExcessiveDecomp G T₀ // dec.toList = btfDecompWith G 𝒜 T₀} := by
  classical
  by_cases hexc : IsExcessive G T₀
  · have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
      rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
    have hdef0 : (deficit G T₀).toNat = 0 := by rw [deficit_def, isExcessive_iff] at *; omega
    by_cases hbal : T₀.IsBalanced
    · refine ⟨⟨none, [T₀], none, by simp [hnd], fun _ h ↦ by simp at h,
        fun C hC ↦ (List.mem_singleton.mp hC) ▸ ⟨hbal, hexc⟩,
        ⟨fun h ↦ by simp at h, fun h ↦ by
          exfalso; rcases h with hnb | hd
          · exact hnb hbal
          · exact hnd hd⟩,
        fun _ h ↦ by simp at h, isBTF_singleton G T₀⟩, ?_⟩
      simp [ExcessiveDecomp.toList, btfDecompWith_of_isExcessive 𝒜 hexc]
    · have hver : T₀.IsVertical := by
        rw [Brick.isBalanced_iff] at hbal; rw [Brick.isVertical_iff]; omega
      refine ⟨⟨none, [], some T₀, by simp [hnd], fun _ h ↦ by simp at h,
        fun _ h ↦ by simp at h, iff_of_true rfl (Or.inl hbal),
        fun E hE ↦ ?_, isBTF_singleton G T₀⟩, ?_⟩
      · obtain rfl : T₀ = E := Option.some.inj hE
        exact ⟨hver, hexc, by rw [T₀.imb_of_le hle, hdef0, add_zero],
          by rw [hdef0, add_zero]; omega⟩
      · simp [ExcessiveDecomp.toList, btfDecompWith_of_isExcessive 𝒜 hexc]
  · let V₀h := 𝒜.getOfNotExcessive hexc
    let V₀ := V₀h.1
    have hmh : IsMaxHole G T₀ V₀ := V₀h.2
    have hdec : btfDecompWith G 𝒜 T₀ =
        btfDecompWith G 𝒜 (vertAux T₀ V₀ hmh.1.1) ++
          btfDecompWith G 𝒜 (horizAux T₀ V₀ hmh.1.1) :=
      btfDecompWith_of_not_isExcessive 𝒜 hexc
    obtain ⟨himb1, himb2, _, _, hhor_iff, hbal1_iff, hver_iff, hbal2_iff⟩ :=
      hmh.aux_imb_and_long hle hexc
    have hnd1 := not_isDeficient_vertAux hmh
    have hnd2 := not_isDeficient_horizAux hmh
    have hdef_nn : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hexc
    by_cases hdef : 0 < deficit G T₀
    · have hhor1 : (vertAux T₀ V₀ hmh.1.1).IsHorizontal := hhor_iff.mpr hdef
      have hpos_def : 0 < (deficit G T₀).toNat := by omega
      have hver2 : (horizAux T₀ V₀ hmh.1.1).IsVertical := hver_iff.mpr (by omega)
      have hex1 := btfDecompWith_horizontal_non_deficient 𝒜 hhor1 hnd1
      have hex2 := btfDecompWith_vertical_non_deficient 𝒜 hver2 hnd2
      let D := Classical.choose hex1
      have hex1' := Classical.choose_spec hex1
      let cs1 := Classical.choose hex1'
      obtain ⟨hlist1, hDh, hDe, hDi, hcs1⟩ := Classical.choose_spec hex1'
      let cs2 := Classical.choose hex2
      have hex2' := Classical.choose_spec hex2
      let E := Classical.choose hex2'
      obtain ⟨hlist2, hcs2, hEv, hEe, hEi⟩ := Classical.choose_spec hex2'
      have hisDef : IsDeficient G T₀ := by rw [isDeficient_iff, deficit_def] at *; omega
      have hbtf₀ := isBTF_btfDecompWith G 𝒜 T₀
      have hlistEq : btfDecompWith G 𝒜 T₀ = [D] ++ (cs1 ++ cs2) ++ [E] := by
        rw [hdec, hlist1, hlist2]
        simp only [List.cons_append, List.nil_append, List.append_assoc]; rfl
      refine ⟨⟨some D, cs1 ++ cs2, some E, by simp [hisDef], fun D' hD' ↦ ?_,
        fun C hC ↦ (List.mem_append.mp hC).elim (hcs1 C) (hcs2 C),
        by simp [hisDef], fun E' hE' ↦ ?_, hlistEq ▸ hbtf₀⟩, ?_⟩
      · obtain rfl : D = D' := Option.some.inj hD'
        have hDl : D.row.card < D.col.card := hDh
        have hiD := hDi.trans himb1; rw [D.imb_of_ge hDl.le] at hiD
        exact ⟨hDh, hDe, hDi.trans himb1, by omega⟩
      · obtain rfl : E = E' := Option.some.inj hE'
        have hEl : E.col.card < E.row.card := hEv
        have hiE := hEi.trans himb2; rw [E.imb_of_le hEl.le] at hiE
        exact ⟨hEv, hEe, hEi.trans himb2, by omega⟩
      · simp [ExcessiveDecomp.toList, hlistEq]
    · have hdef0 : deficit G T₀ = 0 := by omega
      have hdefNat0 : (deficit G T₀).toNat = 0 := by rw [hdef0]; rfl
      have hnd0 : ¬ IsDeficient G T₀ := by rw [isDeficient_iff, deficit_def] at *; omega
      have hbal1 : (vertAux T₀ V₀ hmh.1.1).IsBalanced := hbal1_iff.mpr hdef0
      have hcs1 := forall_isBalanced_and_isExcessive_btfDecompWith 𝒜 hbal1 hnd1
      by_cases hbal0 : T₀.IsBalanced
      · have hbal2 : (horizAux T₀ V₀ hmh.1.1).IsBalanced := by
          apply hbal2_iff.mpr; rw [Brick.isBalanced_iff] at hbal0; rw [hdefNat0, hbal0]; simp
        have hcs2 := forall_isBalanced_and_isExcessive_btfDecompWith 𝒜 hbal2 hnd2
        have hbtf₀ := isBTF_btfDecompWith G 𝒜 T₀
        have hlistEq : btfDecompWith G 𝒜 T₀ = [] ++
            (btfDecompWith G 𝒜 (vertAux T₀ V₀ hmh.1.1) ++
              btfDecompWith G 𝒜 (horizAux T₀ V₀ hmh.1.1)) ++ [] := by rw [hdec]; simp
        refine ⟨⟨none, btfDecompWith G 𝒜 (vertAux T₀ V₀ hmh.1.1) ++
              btfDecompWith G 𝒜 (horizAux T₀ V₀ hmh.1.1), none,
            by simp [hnd0], fun _ h ↦ by simp at h,
            fun C hC ↦ (List.mem_append.mp hC).elim (hcs1 C) (hcs2 C),
            ⟨fun h ↦ by simp at h, fun h ↦ by
              exfalso; rcases h with hnb | hd
              · exact hnb hbal0
              · exact hnd0 hd⟩,
            fun _ h ↦ by simp at h, hlistEq ▸ hbtf₀⟩, ?_⟩
        simp [ExcessiveDecomp.toList, hlistEq]
      · have hver2 : (horizAux T₀ V₀ hmh.1.1).IsVertical := by
          apply hver_iff.mpr; rw [Brick.isBalanced_iff] at hbal0; omega
        have hex2 := btfDecompWith_vertical_non_deficient 𝒜 hver2 hnd2
        let cs2 := Classical.choose hex2
        have hex2' := Classical.choose_spec hex2
        let E := Classical.choose hex2'
        obtain ⟨hlist2, hcs2, hEv, hEe, hEi⟩ := Classical.choose_spec hex2'
        have hbtf₀ := isBTF_btfDecompWith G 𝒜 T₀
        have hlistEq : btfDecompWith G 𝒜 T₀ =
            [] ++ (btfDecompWith G 𝒜 (vertAux T₀ V₀ hmh.1.1) ++ cs2) ++ [E] := by
          rw [hdec, hlist2, List.nil_append, List.append_assoc]
        refine ⟨⟨none, btfDecompWith G 𝒜 (vertAux T₀ V₀ hmh.1.1) ++ cs2, some E,
            by simp [hnd0], fun _ h ↦ by simp at h,
            fun C hC ↦ (List.mem_append.mp hC).elim (hcs1 C) (hcs2 C),
            iff_of_true rfl (Or.inl hbal0),
            fun E' hE' ↦ ?_, hlistEq ▸ hbtf₀⟩, ?_⟩
        · obtain rfl : E = E' := Option.some.inj hE'
          have hEl : E.col.card < E.row.card := hEv
          have hiE := hEi.trans himb2; rw [E.imb_of_le hEl.le] at hiE
          exact ⟨hEv, hEe, hEi.trans himb2, by omega⟩
        · simp [ExcessiveDecomp.toList, hlistEq]

/-- Canonical excessive decomposition using `classicalMaxHoleAlg G`. -/
noncomputable def excessiveDecomp {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) :
    {dec : ExcessiveDecomp G T₀ // dec.toList = btfDecomp G T₀} :=
  excessiveDecompWith (classicalMaxHoleAlg G) hle

/-- The union of the first `i` blocks' column sets in `(D, C₁..Cₖ)`. -/
noncomputable def ExcessiveDecomp.prefixCols [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (i : ℕ) : Finset V :=
  (dec.dBlock.toList ++ dec.cBlocks.take i).foldr (fun B acc ↦ B.col ∪ acc) ∅

/-- The union of the first `i` blocks' row sets in `(D, C₁..Cₖ)`. -/
noncomputable def ExcessiveDecomp.prefixRows [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (i : ℕ) : Finset V :=
  (dec.dBlock.toList ++ dec.cBlocks.take i).foldr (fun B acc ↦ B.row ∪ acc) ∅

/-- Prefix Maximum Holes: `(T₀.row \ prefixRows i) × prefixCols i` is a maximum hole of `T₀` of
`vcount = T₀.row.card + (deficit G T₀).toNat` whenever both prefix and suffix are nonempty. -/
theorem ExcessiveDecomp.prefix_isMaxHole [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀)
    {i : ℕ} (_ : i ≤ dec.cBlocks.length)
    (hpre : dec.dBlock.isSome ∨ 0 < i)
    (hsuf : dec.eBlock.isSome ∨ i < dec.cBlocks.length) :
    ∃ (hR : (T₀.row \ dec.prefixRows i).Nonempty) (hC : (dec.prefixCols i).Nonempty)
      (hd : Disjoint (dec.prefixCols i) (T₀.row \ dec.prefixRows i)),
      IsMaxHole G T₀ ⟨T₀.row \ dec.prefixRows i, dec.prefixCols i, hR, hC, hd⟩ ∧
        (⟨T₀.row \ dec.prefixRows i, dec.prefixCols i, hR, hC, hd⟩ : Brick V).vcount =
          T₀.row.card + (deficit G T₀).toNat := by
  let l₁ := dec.dBlock.toList ++ dec.cBlocks.take i
  let l₂ := dec.cBlocks.drop i ++ dec.eBlock.toList
  have hsplit : dec.dBlock.toList ++ dec.cBlocks ++ dec.eBlock.toList = l₁ ++ l₂ := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (dec.cBlocks.take i),
      List.take_append_drop]
  have hbtf : IsBTF G T₀ (l₁ ++ l₂) := hsplit ▸ dec.isBTF
  have hl₁ : l₁ ≠ [] := by
    rcases hpre with hD | hi0
    · obtain ⟨D, hD'⟩ := Option.isSome_iff_exists.mp hD; simp [l₁, hD']
    · have hc_pos : 0 < (dec.cBlocks.take i).length := by simp; omega
      exact List.append_ne_nil_of_right_ne_nil _ (List.ne_nil_of_length_pos hc_pos)
  have hl₂ : l₂ ≠ [] := by
    rcases hsuf with hE | hik
    · obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hE; simp [l₂, hE']
    · have hd_pos : 0 < (dec.cBlocks.drop i).length := by simp; omega
      exact List.append_ne_nil_of_left_ne_nil (List.ne_nil_of_length_pos hd_pos) _
  obtain ⟨_, hR, hC, hhole⟩ := hbtf.split_hole hl₁ hl₂
  have hdisj : Disjoint (dec.prefixCols i) (T₀.row \ dec.prefixRows i) :=
    Finset.disjoint_left.mpr fun x hxC hxR ↦ by
      obtain ⟨B, hB, hxB⟩ := (foldr_union_mem Brick.col l₁ x).mp hxC
      exact T₀.notMem_row_of_mem_col ((hbtf.1.isSubBrick (List.mem_append_left _ hB)).2 hxB)
        (Finset.mem_sdiff.mp hxR).1
  let V_i : Brick V := ⟨T₀.row \ dec.prefixRows i, dec.prefixCols i, hR, hC, hdisj⟩
  have hV_i : IsHole G T₀ V_i := hhole hR hC hdisj
  have hR₁_sub : dec.prefixRows i ⊆ T₀.row := fun y hy ↦ by
    obtain ⟨B, hB, hyB⟩ := (foldr_union_mem Brick.row l₁ y).mp hy
    exact (hbtf.1.isSubBrick (List.mem_append_left _ hB)).1 hyB
  have hpw_row : l₁.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.row B₂.row) :=
    (List.pairwise_append.mp hbtf.1.2.1).1.imp fun hh ↦ hh.1
  have hpw_col : l₁.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.col B₂.col) :=
    (List.pairwise_append.mp hbtf.1.2.1).1.imp fun hh ↦ hh.2
  have hcardR : (dec.prefixRows i).card = (l₁.map (fun B ↦ B.row.card)).sum :=
    foldr_union_card Brick.row l₁ hpw_row
  have hcardC : (dec.prefixCols i).card = (l₁.map (fun B ↦ B.col.card)).sum :=
    foldr_union_card Brick.col l₁ hpw_col
  have hbal_eq : ((dec.cBlocks.take i).map (fun B ↦ B.col.card)).sum =
      ((dec.cBlocks.take i).map (fun B ↦ B.row.card)).sum := by
    congr 1; exact List.map_congr_left fun C hC ↦ (dec.cBlocks_spec C (List.mem_of_mem_take hC)).1
  have himb_diff : (dec.prefixCols i).card =
      (dec.prefixRows i).card + (deficit G T₀).toNat := by
    rw [hcardR, hcardC]; simp only [l₁, List.map_append, List.sum_append, hbal_eq]
    cases hD : dec.dBlock with
    | none =>
      have hnd : ¬ IsDeficient G T₀ := fun h ↦ by
        have := dec.dBlock_isSome_iff.mpr h; simp [hD] at this
      have hdef0 : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
      have hd0 : (deficit G T₀).toNat = 0 := by rw [isDeficient_iff, deficit_def] at *; omega
      simp [hd0]
    | some D =>
      have hDsp := dec.dBlock_spec D hD
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      omega
  have hvc : V_i.vcount = T₀.row.card + (deficit G T₀).toNat := by
    have hsub := Finset.card_le_card hR₁_sub
    change (T₀.row \ dec.prefixRows i).card + (dec.prefixCols i).card = _
    rw [Finset.card_sdiff_of_subset hR₁_sub]; omega
  have hdef_nn : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  have halpha : alphaP G T₀ = T₀.row.card + (deficit G T₀).toNat := by
    rw [deficit_eq_sub, T₀.long_of_le hle] at hdef_nn ⊢; omega
  exact ⟨hR, hC, hdisj, (isMaxHole_iff_vcount_eq_alphaP hV_i).mpr (hvc.trans halpha.symm), hvc⟩

/-- When `dec.cBlocks` is nonempty, `coreBrick` is the balanced sub-brick of `T₀` induced by
`⋃ C ∈ cBlocks, C.row` and `⋃ C ∈ cBlocks, C.col`. -/
noncomputable def ExcessiveDecomp.coreBrick {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hne : dec.cBlocks ≠ []) : Brick V where
  row := by classical exact dec.cBlocks.foldr (fun B acc ↦ B.row ∪ acc) ∅
  col := by classical exact dec.cBlocks.foldr (fun B acc ↦ B.col ∪ acc) ∅
  row_nonempty := by
    classical
    obtain ⟨y, hy⟩ := (dec.cBlocks.head hne).row_nonempty
    exact ⟨y, (foldr_union_mem Brick.row dec.cBlocks y).mpr ⟨_, List.head_mem hne, hy⟩⟩
  col_nonempty := by
    classical
    obtain ⟨x, hx⟩ := (dec.cBlocks.head hne).col_nonempty
    exact ⟨x, (foldr_union_mem Brick.col dec.cBlocks x).mpr ⟨_, List.head_mem hne, hx⟩⟩
  disjoint := by
    classical
    refine Finset.disjoint_left.mpr fun v hvC hvR ↦ ?_
    obtain ⟨B₁, hB₁, hv₁⟩ := (foldr_union_mem Brick.col dec.cBlocks v).mp hvC
    obtain ⟨B₂, hB₂, hv₂⟩ := (foldr_union_mem Brick.row dec.cBlocks v).mp hvR
    have hsub₁ := dec.isBTF.1.isSubBrick (List.mem_append_left _ (List.mem_append_right _ hB₁))
    have hsub₂ := dec.isBTF.1.isSubBrick (List.mem_append_left _ (List.mem_append_right _ hB₂))
    exact T₀.notMem_row_of_mem_col (hsub₁.2 hv₁) (hsub₂.1 hv₂)

/-- `dec.coreBrick hne` is a balanced sub-brick of `T₀`, and `dec.cBlocks` forms a BTF of
`dec.coreBrick hne`. -/
theorem ExcessiveDecomp.coreBrick_properties {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hne : dec.cBlocks ≠ []) :
    IsSubBrick (dec.coreBrick hne) T₀ ∧ (dec.coreBrick hne).IsBalanced ∧
      IsBTF G (dec.coreBrick hne) dec.cBlocks := by
  classical
  have hbtf := (isBTF_iff_pairwise G T₀ _).mp dec.isBTF
  obtain ⟨hpw_part₁₂, _, _⟩ := List.pairwise_append.mp hbtf.1.2.1
  obtain ⟨_, hpw_partC, _⟩ := List.pairwise_append.mp hpw_part₁₂
  obtain ⟨hpw_btf₁₂, _, _⟩ := List.pairwise_append.mp hbtf.2
  obtain ⟨_, hpw_btfC, _⟩ := List.pairwise_append.mp hpw_btf₁₂
  have hsub : IsSubBrick (dec.coreBrick hne) T₀ := by
    refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨C, hC, hyC⟩ := (foldr_union_mem Brick.row dec.cBlocks y).mp hy
      exact (hbtf.1.isSubBrick (List.mem_append_left _ (List.mem_append_right _ hC))).1 hyC
    · obtain ⟨C, hC, hxC⟩ := (foldr_union_mem Brick.col dec.cBlocks x).mp hx
      exact (hbtf.1.isSubBrick (List.mem_append_left _ (List.mem_append_right _ hC))).2 hxC
  have hpart : IsBrickSeqPartition (dec.coreBrick hne) dec.cBlocks :=
    ⟨fun C hC ↦ ⟨fun y hy ↦ (foldr_union_mem Brick.row dec.cBlocks y).mpr ⟨C, hC, hy⟩,
        fun x hx ↦ (foldr_union_mem Brick.col dec.cBlocks x).mpr ⟨C, hC, hx⟩⟩,
      hpw_partC, fun y ↦ foldr_union_mem Brick.row dec.cBlocks y,
      fun x ↦ foldr_union_mem Brick.col dec.cBlocks x⟩
  have hbal : (dec.coreBrick hne).IsBalanced := by
    rw [Brick.isBalanced_iff, ← hpart.sum_col_card, ← hpart.sum_row_card]
    congr 1; exact List.map_congr_left fun C hC ↦ (dec.cBlocks_spec C hC).1
  exact ⟨hsub, hbal, (isBTF_iff_pairwise G _ _).mpr ⟨hpart, hpw_btfC⟩⟩

/-- Permutation characterization of core topological orderings: a permutation `cs'` of `dec.cBlocks`
yields a BTF `dec.dBlock.toList ++ cs' ++ dec.eBlock.toList` of `T₀` iff `cs'` is topologically
ordered. -/
theorem ExcessiveDecomp.isBTF_perm_cBlocks_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) {cs' : List (Brick V)} (hp : dec.cBlocks.Perm cs') :
    IsBTF G T₀ (dec.dBlock.toList ++ cs' ++ dec.eBlock.toList) ↔
      cs'.Pairwise (fun C₁ C₂ ↦ ∀ x ∈ C₁.col, ∀ y ∈ C₂.row, ¬ G.Adj x y) := by
  have h₀ := (isBTF_iff_pairwise G T₀ _).mp dec.isBTF
  obtain ⟨hpw₁₂, hpwE, hcross₁₂E⟩ := List.pairwise_append.mp h₀.2
  obtain ⟨hpwD, _, hcrossDC⟩ := List.pairwise_append.mp hpw₁₂
  rw [isBTF_iff_pairwise]
  refine ⟨fun h ↦ (List.pairwise_append.mp (List.pairwise_append.mp h.2).1).2.1, fun hpw' ↦ ?_⟩
  have hpart' : IsBrickSeqPartition T₀ (dec.dBlock.toList ++ cs' ++ dec.eBlock.toList) :=
    h₀.1.perm ((List.Perm.append_left _ hp).append_right _)
  refine ⟨hpart', List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hpwD, hpw', ?_⟩, hpwE, ?_⟩⟩
  · exact fun D hD C hC ↦ hcrossDC D hD C (hp.mem_iff.mpr hC)
  · intro B hB E hE
    exact (List.mem_append.mp hB).elim
      (fun hD ↦ hcross₁₂E B (List.mem_append_left _ hD) E hE)
      fun hC ↦ hcross₁₂E B (List.mem_append_right _ (hp.mem_iff.mpr hC)) E hE

end StructuralProperties

section UniqueDEAndMatching

variable {V : Type*}

private lemma hole_vcount_le_row_of_col_subset_colHall {G : SimpleGraph V} {T₀ B V₀ : Brick V}
    (hsub : IsSubBrick B T₀) (hcolHall : SatisfiesColHall G B)
    (hV₀ : IsHole G T₀ V₀) (hVC : V₀.col ⊆ B.col) : V₀.vcount ≤ T₀.row.card := by
  classical
  have h1 := hcolHall V₀.col hVC
  have hN_sub : neighborsInRow G B V₀.col ⊆ T₀.row \ V₀.row := fun y hy ↦ by
    obtain ⟨hyBR, x, hxV, hadj⟩ := mem_neighborsInRow.mp hy
    exact Finset.mem_sdiff.mpr ⟨hsub.1 hyBR, fun hyV ↦ hV₀.2 x hxV y hyV hadj⟩
  have h2 := Finset.card_le_card hN_sub
  rw [Finset.card_sdiff_of_subset hV₀.1.1.subset] at h2
  have hle_row : V₀.row.card ≤ T₀.row.card := Finset.card_le_card hV₀.1.1.subset
  have h12 : V₀.col.card ≤ T₀.row.card - V₀.row.card := h1.trans h2
  rw [Brick.vcount_def]; omega

private lemma hole_vcount_le_col_of_row_subset_rowHall {G : SimpleGraph V} {T₀ B V₀ : Brick V}
    (hsub : IsSubBrick B T₀) (hrowHall : SatisfiesRowHall G B)
    (hV₀ : IsHole G T₀ V₀) (hVR : V₀.row ⊆ B.row) : V₀.vcount ≤ T₀.col.card := by
  simpa only [Brick.vcount_transpose, Brick.transpose_row] using
    hole_vcount_le_row_of_col_subset_colHall (isSubBrick_transpose_iff.mpr hsub)
      ((satisfiesColHall_transpose_iff G B).mpr hrowHall)
      ((isHole_transpose_iff G T₀ V₀).mpr hV₀) hVR

private lemma satisfiesColHall_of_isExcessive_noIsolated_le {G : SimpleGraph V} {B : Brick V}
    (hexc : IsExcessive G B) (hno : NoIsolated G B) (hle : B.col.card ≤ B.row.card) :
    SatisfiesColHall G B := by
  have hnd : ¬ IsDeficient G B := fun hd ↦ by
    rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
  exact ((satisfiesHall_iff_satisfiesHoleCondition hno).mpr
    ((satisfiesHoleCondition_iff_not_isDeficient G B).mpr hnd)).1 hle

private lemma satisfiesRowHall_of_isExcessive_noIsolated_ge {G : SimpleGraph V} {B : Brick V}
    (hexc : IsExcessive G B) (hno : NoIsolated G B) (hge : B.row.card ≤ B.col.card) :
    SatisfiesRowHall G B := by
  have hnd : ¬ IsDeficient G B := fun hd ↦ by
    rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
  exact ((satisfiesHall_iff_satisfiesHoleCondition hno).mpr
    ((satisfiesHoleCondition_iff_not_isDeficient G B).mpr hnd)).2 hge

/-- For any `C ∈ dec.cBlocks` or `E ∈ dec.eBlock` (when `NoIsolated G B`), `vstrip T₀ B`
contains no hole of `T₀` with `vcount > T₀.row.card`. -/
theorem ExcessiveDecomp.not_hole_gt_row_in_vstrip_of_not_dBlock {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) {B : Brick V} (hB : B ∈ dec.cBlocks ∨ dec.eBlock = some B)
    (hBno : NoIsolated G B) {V₀ : Brick V} (hV₀ : IsHole G T₀ V₀) (hVC : V₀.col ⊆ B.col) :
    V₀.vcount ≤ T₀.row.card := by
  have hBmem : B ∈ dec.toList := by
    simp only [ExcessiveDecomp.toList, List.mem_append, Option.mem_toList]
    exact hB.elim (Or.inl ∘ Or.inr) Or.inr
  have hcolHall : SatisfiesColHall G B :=
    hB.elim (fun hC ↦ let ⟨hbal, hexc⟩ := dec.cBlocks_spec B hC
      satisfiesColHall_of_isExcessive_noIsolated_le hexc hBno hbal.le)
      fun hE ↦ let ⟨hver, hexc, _, _⟩ := dec.eBlock_spec B hE
      satisfiesColHall_of_isExcessive_noIsolated_le hexc hBno hver.le
  exact hole_vcount_le_row_of_col_subset_colHall (dec.isBTF.1.isSubBrick hBmem) hcolHall hV₀ hVC

/-- General vertical-strip bound for any excessive sub-brick `B` with `B.col.card ≤ B.row.card`
and `NoIsolated G B`: no hole of `T₀` inside `vstrip T₀ B` has `vcount > T₀.row.card`. -/
theorem not_hole_gt_row_in_vstrip_of_isExcessive_le {G : SimpleGraph V} {T₀ B V₀ : Brick V}
    (hsub : IsSubBrick B T₀) (hle : B.col.card ≤ B.row.card) (hexc : IsExcessive G B)
    (hBno : NoIsolated G B) (hV₀ : IsHole G T₀ V₀) (hVC : V₀.col ⊆ B.col) :
    V₀.vcount ≤ T₀.row.card :=
  hole_vcount_le_row_of_col_subset_colHall hsub
    (satisfiesColHall_of_isExcessive_noIsolated_le hexc hBno hle) hV₀ hVC

/-- Uniqueness of `D` (Corollary 6.5, vertical-strip part): if `0 < δ` (`dBlock
= some D`), then `vstrip T₀ D` contains a maximum hole of `T₀` of `vcount = T₀.row.card + δ`,
and `D` is the **unique** block `B ∈ dec.toList` whose vertical strip contains a hole of `T₀` of
`vcount = T₀.row.card + δ`. -/
theorem ExcessiveDecomp.unique_dBlock_vstrip {G : SimpleGraph V} {T₀ D : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hD : dec.dBlock = some D)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    (∃ (V_D : Brick V), IsSubBrick V_D (vstrip T₀ D (dec.isBTF.1.isSubBrick
        (by simp [hD])).2) ∧
        IsMaxHole G T₀ V_D ∧ V_D.vcount = T₀.row.card + (deficit G T₀).toNat) ∧
      ∀ B ∈ dec.toList,
        (∃ (hsub : B.col ⊆ T₀.col) (V₀ : Brick V),
          IsSubBrick V₀ (vstrip T₀ B hsub) ∧ IsHole G T₀ V₀ ∧
          V₀.vcount = T₀.row.card + (deficit G T₀).toNat) → B = D := by
  classical
  have hisDef : IsDeficient G T₀ := dec.dBlock_isSome_iff.mp (by simp [hD])
  have hdef_pos : 0 < deficit G T₀ := by rw [isDeficient_iff, deficit_def] at *; omega
  have hne : ¬ IsExcessive G T₀ := by rw [isExcessive_iff, isDeficient_iff] at *; omega
  have he_or : dec.eBlock.isSome ∨ 0 < dec.cBlocks.length :=
    Or.inl (dec.eBlock_isSome_iff.mpr (Or.inr hisDef))
  obtain ⟨hR, hC, hd, hmh₀, hvc₀⟩ :=
    dec.prefix_isMaxHole hle hne (Nat.zero_le _) (Or.inl (by simp [hD])) he_or
  let V_D : Brick V := ⟨T₀.row \ dec.prefixRows 0, dec.prefixCols 0, hR, hC, hd⟩
  have hcol_D : dec.prefixCols 0 = D.col := by simp [ExcessiveDecomp.prefixCols, hD]
  have hDmem : D ∈ dec.toList := by simp [ExcessiveDecomp.toList, hD]
  have hsub_D : IsSubBrick V_D (vstrip T₀ D (dec.isBTF.1.isSubBrick hDmem).2) :=
    ⟨Finset.sdiff_subset, by simp [V_D, hcol_D]⟩
  refine ⟨⟨V_D, hsub_D, hmh₀, hvc₀⟩, fun B hB ⟨hsubB, V₀, hV₀sub, hV₀, hvc⟩ ↦ ?_⟩
  simp only [ExcessiveDecomp.toList, List.mem_append, Option.mem_toList, hD] at hB
  rcases hB with (hB_D | hB_C) | hB_E
  · exact (Option.some.inj hB_D).symm
  · have hBno := hno_blocks B (by simp [ExcessiveDecomp.toList, hB_C])
    have := dec.not_hole_gt_row_in_vstrip_of_not_dBlock (Or.inl hB_C) hBno hV₀
      (by simpa [vstrip_col] using hV₀sub.2)
    omega
  · have hBno := hno_blocks B (by simp [ExcessiveDecomp.toList, hB_E])
    have := dec.not_hole_gt_row_in_vstrip_of_not_dBlock (Or.inr hB_E) hBno hV₀
      (by simpa [vstrip_col] using hV₀sub.2)
    omega

/-- Horizontal-strip analogue of `unique_dBlock_vstrip` (Corollary 6.5): if
`(T₀.row.card - T₀.col.card) + (deficit G T₀).toNat > 0` (`eBlock = some E`) and
`¬ IsExcessive G T₀`, then `hstrip T₀ E` contains a maximum hole of `T₀` of
`vcount = T₀.row.card + (deficit G T₀).toNat`, and `E` is the **unique** block `B ∈ dec.toList`
whose horizontal strip contains a hole of `T₀` of that `vcount`. -/
theorem ExcessiveDecomp.unique_eBlock_hstrip {G : SimpleGraph V} {T₀ E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀)
    (hE : dec.eBlock = some E) (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    (∃ (V_E : Brick V), IsSubBrick V_E (hstrip T₀ E (dec.isBTF.1.isSubBrick
        (by simp [hE])).1) ∧
        IsMaxHole G T₀ V_E ∧ V_E.vcount = T₀.row.card + (deficit G T₀).toNat) ∧
      ∀ B ∈ dec.toList,
        (∃ (hsub : B.row ⊆ T₀.row) (V₀ : Brick V),
          IsSubBrick V₀ (hstrip T₀ B hsub) ∧ IsHole G T₀ V₀ ∧
          V₀.vcount = T₀.row.card + (deficit G T₀).toNat) → B = E := by
  classical
  have hisE : ¬ T₀.IsBalanced ∨ IsDeficient G T₀ := dec.eBlock_isSome_iff.mp (by simp [hE])
  have hdef_nn : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  have hpos_imb : 0 < (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat := by
    rcases hisE with hnb | hd
    · rw [Brick.isBalanced_iff] at hnb; omega
    · rw [isDeficient_iff] at hd; rw [deficit_def]; omega
  let k := dec.cBlocks.length
  have hpre : dec.dBlock.isSome ∨ 0 < k := by
    by_cases hk : 0 < k
    · exact Or.inr hk
    · have hk0 : k = 0 := by omega
      have hne_pre : dec.dBlock.isSome := by
        by_contra hD_none
        have hD_eq : dec.dBlock = none := Option.eq_none_iff_forall_ne_some.mpr
          fun D hD ↦ hD_none (by simp [hD])
        have hc_nil : dec.cBlocks = [] := List.eq_nil_of_length_eq_zero hk0
        have hsp : IsBrickSeqPartition T₀ [E] := by
          simpa [ExcessiveDecomp.toList, hD_eq, hc_nil, hE] using dec.isBTF.1
        have hEr : E.row = T₀.row := Finset.Subset.antisymm (hsp.isSubBrick List.mem_cons_self).1
          fun y hy ↦ by
            obtain ⟨B, hB, hyB⟩ := (hsp.2.2.1 y).mp hy
            rwa [List.mem_singleton.mp hB] at hyB
        have hEc : E.col = T₀.col := Finset.Subset.antisymm (hsp.isSubBrick List.mem_cons_self).2
          fun x hx ↦ by
            obtain ⟨B, hB, hxB⟩ := (hsp.2.2.2 x).mp hx
            rwa [List.mem_singleton.mp hB] at hxB
        exact hne (Brick.ext hEr hEc ▸ (dec.eBlock_spec E hE).2.1)
      exact Or.inl hne_pre
  obtain ⟨hR, hC, hd, hmhk, hvck⟩ :=
    dec.prefix_isMaxHole hle hne (le_refl k) hpre (Or.inl (by simp [hE]))
  let V_E : Brick V := ⟨T₀.row \ dec.prefixRows k, dec.prefixCols k, hR, hC, hd⟩
  have hrow_eq : T₀.row \ dec.prefixRows k = E.row := by
    have hsplit : dec.dBlock.toList ++ dec.cBlocks ++ dec.eBlock.toList =
        (dec.dBlock.toList ++ dec.cBlocks) ++ [E] := by simp [hE, List.append_assoc]
    have hbtf := hsplit ▸ dec.isBTF
    have hl₁ : dec.dBlock.toList ++ dec.cBlocks ≠ [] := by
      rcases hpre with hD | hk
      · obtain ⟨D, hD'⟩ := Option.isSome_iff_exists.mp hD; simp [hD']
      · exact List.append_ne_nil_of_right_ne_nil _ (List.ne_nil_of_length_pos hk)
    have hsh := (hbtf.split_hole hl₁ (List.cons_ne_nil E [])).1
    have hR₁_eq : (dec.dBlock.toList ++ dec.cBlocks).foldr (fun B acc ↦ B.row ∪ acc) ∅ =
        dec.prefixRows k := by
      simp [ExcessiveDecomp.prefixRows, k, List.take_length]
    simpa [hR₁_eq] using hsh
  have hEmem : E ∈ dec.toList := by simp [ExcessiveDecomp.toList, hE]
  have hsub_E : IsSubBrick V_E (hstrip T₀ E (dec.isBTF.1.isSubBrick hEmem).1) :=
    ⟨by simp [V_E, hrow_eq], fun x hx ↦ by
      have hsub : V_E.col ⊆ T₀.col := hmhk.1.1.2.subset
      simpa [hstrip_col] using hsub hx⟩
  refine ⟨⟨V_E, hsub_E, hmhk, hvck⟩, fun B hB ⟨hsubB, V₀, hV₀sub, hV₀, hvc⟩ ↦ ?_⟩
  simp only [ExcessiveDecomp.toList, List.mem_append, Option.mem_toList, hE] at hB
  rcases hB with (hB_D | hB_C) | hB_E
  · have hBmem : B ∈ dec.toList := by simp [ExcessiveDecomp.toList, hB_D]
    have hBno := hno_blocks B hBmem
    obtain ⟨hDh, hexc, _, _⟩ := dec.dBlock_spec B hB_D
    have hrowHall := satisfiesRowHall_of_isExcessive_noIsolated_ge hexc hBno hDh.le
    have := hole_vcount_le_col_of_row_subset_rowHall (dec.isBTF.1.isSubBrick hBmem)
      hrowHall hV₀ (by simpa [hstrip_row] using hV₀sub.1)
    omega
  · have hBmem : B ∈ dec.toList := by simp [ExcessiveDecomp.toList, hB_C]
    have hBno := hno_blocks B hBmem
    obtain ⟨hbal, hexc⟩ := dec.cBlocks_spec B hB_C
    have hrowHall := satisfiesRowHall_of_isExcessive_noIsolated_ge hexc hBno hbal.ge
    have := hole_vcount_le_col_of_row_subset_rowHall (dec.isBTF.1.isSubBrick hBmem)
      hrowHall hV₀ (by simpa [hstrip_row] using hV₀sub.1)
    omega
  · exact (Option.some.inj hB_E).symm

/-- Recursive matching-number factorization across `btfDecompWith G 𝒜 T₀`: for any brick `T₀`
with `NoIsolated G T₀`, `maxMatchingSize G T₀` equals the sum of `maxMatchingSize G B` (and of
`B.small`) over all blocks `B ∈ btfDecompWith G 𝒜 T₀`. -/
theorem maxMatchingSize_eq_sum_btfDecompWith {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T₀ : Brick V} (hno : NoIsolated G T₀) :
    maxMatchingSize G T₀ = ((btfDecompWith G 𝒜 T₀).map (maxMatchingSize G)).sum ∧
      maxMatchingSize G T₀ = ((btfDecompWith G 𝒜 T₀).map Brick.small).sum := by
  by_cases hexc : IsExcessive G T₀
  · rw [btfDecompWith_of_isExcessive 𝒜 hexc, List.map_singleton, List.map_singleton,
      List.sum_singleton, List.sum_singleton]
    have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
      rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
    have hm := (maxMatchingSize_eq_small_iff_satisfiesHoleCondition hno).mpr
      ((satisfiesHoleCondition_iff_not_isDeficient G T₀).mpr hnd)
    exact ⟨rfl, hm⟩
  · obtain ⟨⟨V₀, hmh⟩, hchoose, _⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    have ih₁ := maxMatchingSize_eq_sum_btfDecompWith 𝒜 (hmh.noIsolated_vertAux hno)
    have ih₂ := maxMatchingSize_eq_sum_btfDecompWith 𝒜 (hmh.noIsolated_horizAux hno)
    obtain ⟨_, _, hm1, hm2⟩ := hmh.aux_satisfiesHall_and_maxMatchingSize hno
    have hnu := maxMatchingSize_eq_small_sub_deficit hno hexc
    have hsum := hmh.vertAux_small_add_horizAux_small hexc
    rw [btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose, List.map_append,
      List.map_append, List.sum_append, List.sum_append]
    exact ⟨by omega, by omega⟩
termination_by T₀.vcount
decreasing_by
  · exact vertAux_vcount_lt T₀ V₀ hmh.1.1
  · exact horizAux_vcount_lt T₀ V₀ hmh.1.1

private lemma isGridMatching_of_filter_blocks [DecidableEq V] {G : SimpleGraph V}
    {T₀ : Brick V} {blocks : List (Brick V)} (hpart : IsBrickSeqPartition T₀ blocks)
    {M : Finset (V × V)} (hM : ∀ c ∈ M, ∃ B ∈ blocks, c.1 ∈ B.row ∧ c.2 ∈ B.col)
    (hblocks : ∀ B ∈ blocks,
      IsGridMatching G B (M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col)) :
    IsGridMatching G T₀ M := by
  refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
  · obtain ⟨B, hB, hr, hcB⟩ := hM c hc
    have hc_f : c ∈ M.filter (fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col) :=
      Finset.mem_filter.mpr ⟨hc, hr, hcB⟩
    have hsub := hpart.isSubBrick hB
    exact ⟨hsub.1 hr, hsub.2 hcB, ((hblocks B hB).1 c hc_f).2.2⟩
  · obtain ⟨B₁, hB₁, hr₁, hc₁B⟩ := hM c₁ hc₁
    obtain ⟨B₂, hB₂, hr₂, hc₂B⟩ := hM c₂ hc₂
    by_cases heq : B₁ = B₂
    · subst heq
      exact (hblocks B₁ hB₁).2 c₁ (Finset.mem_filter.mpr ⟨hc₁, hr₁, hc₁B⟩)
        c₂ (Finset.mem_filter.mpr ⟨hc₂, hr₂, hc₂B⟩) hne
    · have hdisj := hpart.disjoint_of_mem_ne hB₁ hB₂ heq
      exact ⟨fun heqr ↦ Finset.disjoint_left.mp hdisj.1 hr₁ (heqr ▸ hr₂),
        fun heqc ↦ Finset.disjoint_left.mp hdisj.2 hc₁B (heqc ▸ hc₂B)⟩

private lemma card_eq_sum_filter_blocks [DecidableEq V] {blocks : List (Brick V)}
    (hpw : blocks.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col))
    {M : Finset (V × V)} (hM : ∀ c ∈ M, ∃ B ∈ blocks, c.1 ∈ B.row ∧ c.2 ∈ B.col) :
    M.card = (blocks.map fun B ↦ (M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col).card).sum := by
  induction blocks generalizing M with
  | nil =>
    have hM0 : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
      let ⟨_, hB, _⟩ := hM c hc; List.not_mem_nil hB
    subst hM0; simp
  | cons B tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hpw
    let MB := M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col
    let Mtl := M.filter fun c ↦ ¬ (c.1 ∈ B.row ∧ c.2 ∈ B.col)
    have hsplit : M.card = MB.card + Mtl.card :=
      (Finset.card_filter_add_card_filter_not (fun (c : V × V) ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col)).symm
    have hMtl_cov : ∀ c ∈ Mtl, ∃ B' ∈ tl, c.1 ∈ B'.row ∧ c.2 ∈ B'.col := by
      intro c hc
      obtain ⟨hcm, hn⟩ := Finset.mem_filter.mp hc
      obtain ⟨B', hB', hr, hcB⟩ := hM c hcm
      rcases List.mem_cons.mp hB' with rfl | hBtl
      · exact (hn ⟨hr, hcB⟩).elim
      · exact ⟨B', hBtl, hr, hcB⟩
    have hfilt_eq : ∀ B' ∈ tl,
        M.filter (fun c ↦ c.1 ∈ B'.row ∧ c.2 ∈ B'.col) =
          Mtl.filter (fun c ↦ c.1 ∈ B'.row ∧ c.2 ∈ B'.col) := by
      intro B' hB'; ext c; simp only [Finset.mem_filter, Mtl]
      refine ⟨fun ⟨hc, hr, hcB⟩ ↦ ⟨⟨hc, fun ⟨hrB, _⟩ ↦
        Finset.disjoint_left.mp (hd B' hB').1 hrB hr⟩, hr, hcB⟩,
        fun ⟨⟨hc, _⟩, hr, hcB⟩ ↦ ⟨hc, hr, hcB⟩⟩
    rw [hsplit, List.map_cons, List.sum_cons, ih htl hMtl_cov]
    congr 1; congr 1
    exact List.map_congr_left fun B' hB' ↦ by rw [hfilt_eq B' hB']

/-- Multi-block maximum-matching characterization across `btfDecompWith G 𝒜 T₀`: for any brick
`T₀` with `NoIsolated G T₀`, a cell set `M` is a maximum grid matching of `T₀` iff `M` uses no
inter-block dots and restricts on each block `B ∈ btfDecompWith G 𝒜 T₀` to a maximum matching of
`B` (of size `B.small`). -/
theorem isMaxGridMatching_iff_btfDecompWith [DecidableEq V] {G : SimpleGraph V}
    (𝒜 : MaxHoleAlg G) {T₀ : Brick V} (hno : NoIsolated G T₀) (M : Finset (V × V)) :
    IsMaxGridMatching G T₀ M ↔
      (∀ c ∈ M, ∃ B ∈ btfDecompWith G 𝒜 T₀, c.1 ∈ B.row ∧ c.2 ∈ B.col) ∧
        ∀ B ∈ btfDecompWith G 𝒜 T₀,
          IsMaxGridMatching G B (M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col) := by
  by_cases hexc : IsExcessive G T₀
  · rw [btfDecompWith_of_isExcessive 𝒜 hexc]
    refine ⟨fun hM ↦ ⟨fun c hc ↦ ⟨T₀, List.mem_singleton_self _, (hM.1.1 c hc).1,
        (hM.1.1 c hc).2.1⟩, fun B hB ↦ ?_⟩, fun ⟨hcov, hall⟩ ↦ ?_⟩
    · obtain rfl : B = T₀ := List.mem_singleton.mp hB
      have hfilt : M.filter (fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col) = M :=
        Finset.filter_eq_self.mpr fun c hc ↦ ⟨(hM.1.1 c hc).1, (hM.1.1 c hc).2.1⟩
      rwa [hfilt]
    · have hM := hall T₀ (List.mem_singleton_self _)
      have hfilt : M.filter (fun c ↦ c.1 ∈ T₀.row ∧ c.2 ∈ T₀.col) = M :=
        Finset.filter_eq_self.mpr fun c hc ↦ by
          obtain ⟨B, hB, hr, hcB⟩ := hcov c hc
          rw [List.mem_singleton.mp hB] at hr hcB; exact ⟨hr, hcB⟩
      rwa [hfilt] at hM
  · obtain ⟨⟨V₀, hmh⟩, hchoose, _⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    have hdec := btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose
    have ih₁ := isMaxGridMatching_iff_btfDecompWith 𝒜 (hmh.noIsolated_vertAux hno)
    have ih₂ := isMaxGridMatching_iff_btfDecompWith 𝒜 (hmh.noIsolated_horizAux hno)
    have hpart := (isBTF_btfDecompWith G 𝒜 T₀).1
    constructor
    · intro hM
      obtain ⟨_, hM₁, hM₂, hMeq, _⟩ := hM.union_aux_parts hno hexc hmh
      let M₁ := M.filter fun c ↦ c.2 ∈ V₀.col
      let M₂ := M.filter fun c ↦ c.1 ∈ V₀.row
      obtain ⟨hcov₁, hall₁⟩ := (ih₁ M₁).mp hM₁
      obtain ⟨hcov₂, hall₂⟩ := (ih₂ M₂).mp hM₂
      have hcov : ∀ c ∈ M, ∃ B ∈ btfDecompWith G 𝒜 T₀, c.1 ∈ B.row ∧ c.2 ∈ B.col := by
        intro c hc
        rcases Finset.mem_union.mp (hMeq ▸ hc) with hc₁ | hc₂
        · obtain ⟨B, hB, hr, hcB⟩ := hcov₁ c hc₁
          exact ⟨B, hdec ▸ List.mem_append_left _ hB, hr, hcB⟩
        · obtain ⟨B, hB, hr, hcB⟩ := hcov₂ c hc₂
          exact ⟨B, hdec ▸ List.mem_append_right _ hB, hr, hcB⟩
      refine ⟨hcov, fun B hB ↦ ?_⟩
      rw [hdec] at hB
      rcases List.mem_append.mp hB with hB₁ | hB₂
      · have hBsub := (isBTF_btfDecompWith G 𝒜 (vertAux T₀ V₀ hmh.1.1)).1.isSubBrick hB₁
        have hfilt_eq : M.filter (fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col) =
            M₁.filter (fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col) := by
          ext c; simp only [Finset.mem_filter, M₁]
          exact ⟨fun ⟨hc, hr, hcB⟩ ↦ ⟨⟨hc, vertAux_col T₀ V₀ hmh.1.1 ▸ hBsub.2 hcB⟩, hr, hcB⟩,
            fun ⟨⟨hc, _⟩, hr, hcB⟩ ↦ ⟨hc, hr, hcB⟩⟩
        rw [hfilt_eq]; exact hall₁ B hB₁
      · have hBsub := (isBTF_btfDecompWith G 𝒜 (horizAux T₀ V₀ hmh.1.1)).1.isSubBrick hB₂
        have hfilt_eq : M.filter (fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col) =
            M₂.filter (fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col) := by
          ext c; simp only [Finset.mem_filter, M₂]
          exact ⟨fun ⟨hc, hr, hcB⟩ ↦ ⟨⟨hc, horizAux_row T₀ V₀ hmh.1.1 ▸ hBsub.1 hr⟩, hr, hcB⟩,
            fun ⟨⟨hc, _⟩, hr, hcB⟩ ↦ ⟨hc, hr, hcB⟩⟩
        rw [hfilt_eq]; exact hall₂ B hB₂
    · rintro ⟨hcov, hall⟩
      have hM_gm : IsGridMatching G T₀ M :=
        isGridMatching_of_filter_blocks hpart hcov fun B hB ↦ (hall B hB).1
      refine (isMaxGridMatching_iff_card_eq hM_gm).mpr ?_
      have hcs := card_eq_sum_filter_blocks hpart.2.1 hcov
      rw [hcs, (maxMatchingSize_eq_sum_btfDecompWith 𝒜 hno).1]
      congr 1; exact List.map_congr_left fun B hB ↦ (hall B hB).card_eq_maxMatchingSize
termination_by T₀.vcount
decreasing_by
  · exact vertAux_vcount_lt T₀ V₀ hmh.1.1
  · exact horizAux_vcount_lt T₀ V₀ hmh.1.1

/-- Every inter-block dot between distinct blocks of `btfDecompWith G 𝒜 T₀` (`NoIsolated G T₀`) is
a forbidden dot (belongs to no maximum grid matching of `T₀`). -/
theorem isForbiddenDot_of_btfDecompWith_ne {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T₀ : Brick V} (hno : NoIsolated G T₀) {B₁ B₂ : Brick V}
    (hB₁ : B₁ ∈ btfDecompWith G 𝒜 T₀) (hB₂ : B₂ ∈ btfDecompWith G 𝒜 T₀) (hne : B₁ ≠ B₂)
    {cell : V × V} (hr : cell.1 ∈ B₁.row) (hc : cell.2 ∈ B₂.col) (hd : HasDot G cell) :
    IsForbiddenDot G T₀ cell := by
  classical
  have hpart := (isBTF_btfDecompWith G 𝒜 T₀).1
  refine ⟨(hpart.isSubBrick hB₁).1 hr, (hpart.isSubBrick hB₂).2 hc, hd, fun M hM hcell ↦ ?_⟩
  obtain ⟨hcov, _⟩ := (isMaxGridMatching_iff_btfDecompWith 𝒜 hno M).mp hM
  obtain ⟨B, hB, hrB, hcB⟩ := hcov cell hcell
  have h1 : B₁ = B := hpart.eq_of_mem_row hB₁ hB hr hrB
  have h2 : B₂ = B := hpart.eq_of_mem_col hB₂ hB hc hcB
  exact hne (h1.trans h2.symm)

end UniqueDEAndMatching

end Papers.arxiv_2608_20051




