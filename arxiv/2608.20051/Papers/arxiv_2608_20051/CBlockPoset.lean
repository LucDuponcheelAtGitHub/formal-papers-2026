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

public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2608_20051.ExcessiveComponents
public import Papers.arxiv_2608_20051.ExcessiveDecomposition

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.TakeDrop

/-!
# The C-Block Poset and Hall Deficiency Occurrences

This module formalizes the $C$-block poset of an excessive decomposition, forward green edges,
BTF reordering and swapping theorems, and the occurrence lemma classifying all column subsets
attaining the maximum Hall deficiency $\delta$ in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2608_20051.ExcessiveDecomp.noIsolated`,
  `Papers.arxiv_2608_20051.forall_noIsolated_excessiveDecomp`: transfer of `NoIsolated` across
  the excessive decomposition.
- `Papers.arxiv_2608_20051.CBlockPoset`, `Papers.arxiv_2608_20051.GreenEdge`,
  `Papers.arxiv_2608_20051.cBlocksInIdeal`, `Papers.arxiv_2608_20051.cBlocksNotInIdeal`,
  `Papers.arxiv_2608_20051.btf_swap_adjacent_cBlocks_iff`,
  `Papers.arxiv_2608_20051.btf_swap_cBlocks_iff`: $C$-block poset ordered by green-edge
  reachability and BTF permutation characterizations.
- `Papers.arxiv_2608_20051.ExcessiveDecomp.hall_deficiency_occurrences`,
  `Papers.arxiv_2608_20051.idealColSet`,
  `Papers.arxiv_2608_20051.ExcessiveDecomp.eq_idealColSet_of_hall_deficiency`: classification
  of Hall deficiencies of size $\delta$ via lower sets of `CBlockPoset dec`.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`, Section 8
(Lemma 8.4, Definition 8.5, Remark 8.6, lines 1602--1638, and geometric reordering remark,
Remark 8.13, lines 1794--1798).

## Formalization Notes

- Section 8 (Lemma 8.4 Step 4 and Definition 8.5, `arXiv:2608.20051` lines 1625, 1629): the text
  writes that green edges between $C$-blocks in BTF run "from $\mathrm{col}(C_i)$ to
  $\mathrm{row}(C_j)$ for some $i < j$". Since `IsBTF` forbids dots in
  $C_j.\mathrm{row} \times C_i.\mathrm{col}$ for $i < j$, forward green edges with $i < j$ actually
  lie in $C_i.\mathrm{row} \times C_j.\mathrm{col}$.
- Section 8 (Remark 8.13, `arXiv:2608.20051` lines 1796--1797): swapping non-adjacent $C_i, C_j$
  directly can fail to remain a BTF, while some BTF permutation puts $C_q$ before $C_p$ iff
  $\neg (p \le q)$ (`btf_swap_cBlocks_iff`).
-/

public section

namespace Papers.arxiv_2608_20051

section NoIsolatedBridge

variable {V : Type*}

/-- Every brick whose excessive decomposition blocks satisfy `NoIsolated` is isolated-free. -/
theorem ExcessiveDecomp.noIsolated {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hno : ∀ B ∈ dec.toList, NoIsolated G B) :
    NoIsolated G T₀ :=
  have hp := dec.isBTF.1
  ⟨fun x hx ↦ let ⟨B, hB, hxB⟩ := (hp.2.2.2 x).mp hx
    let ⟨y, hyB, hadj⟩ := (hno B hB).1 x hxB; ⟨y, (hp.isSubBrick hB).1 hyB, hadj⟩,
   fun y hy ↦ let ⟨B, hB, hyB⟩ := (hp.2.2.1 y).mp hy
    let ⟨x, hxB, hadj⟩ := (hno B hB).2 y hyB; ⟨x, (hp.isSubBrick hB).2 hxB, hadj⟩⟩

/-- Every block of `excessiveDecompWith 𝒜 hle` inherits `NoIsolated` from `T₀`. -/
theorem forall_noIsolated_excessiveDecompWith {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T₀ : Brick V} (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    ∀ B ∈ (excessiveDecompWith 𝒜 hle).1.toList, NoIsolated G B := fun B hB ↦
  forall_noIsolated_btfDecompWith 𝒜 hno B ((excessiveDecompWith 𝒜 hle).2 ▸ hB)

/-- Every block of `excessiveDecomp hle` inherits `NoIsolated` from `T₀`. -/
theorem forall_noIsolated_excessiveDecomp {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    ∀ B ∈ (excessiveDecomp (G := G) hle).1.toList, NoIsolated G B := fun B hB ↦
  forall_noIsolated_btfDecomp hno B ((excessiveDecomp (G := G) hle).2 ▸ hB)

/-- Membership helper for `dec.dBlock` inside `dec.toList`. -/
theorem ExcessiveDecomp.dBlock_mem_toList {G : SimpleGraph V} {T₀ D : Brick V}
    {dec : ExcessiveDecomp G T₀} (hD : dec.dBlock = some D) : D ∈ dec.toList := by
  rw [ExcessiveDecomp.toList_def]; simp [hD]

/-- Membership helper for `dec.cBlocks[i.1]` inside `dec.toList`. -/
theorem ExcessiveDecomp.cBlock_mem_toList {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (i : Fin dec.cBlocks.length) :
    dec.cBlocks[i.1] ∈ dec.toList := by
  rw [dec.toList_def]; simp [List.getElem_mem i.2]

/-- Membership helper for `dec.eBlock` inside `dec.toList`. -/
theorem ExcessiveDecomp.eBlock_mem_toList {G : SimpleGraph V} {T₀ E : Brick V}
    {dec : ExcessiveDecomp G T₀} (hE : dec.eBlock = some E) : E ∈ dec.toList := by
  rw [ExcessiveDecomp.toList_def]; simp [hE]

/-- `dec.cBlocks` has no duplicate blocks. -/
theorem ExcessiveDecomp.cBlocks_nodup {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : dec.cBlocks.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp dec.isBTF.1.nodup).1).2.1

/-- Decomposition of membership in `dec.toList` into `dBlock`, `cBlocks`, and `eBlock`. -/
theorem ExcessiveDecomp.mem_toList_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (B : Brick V) :
    B ∈ dec.toList ↔ dec.dBlock = some B ∨
      (∃ i : Fin dec.cBlocks.length, B = dec.cBlocks[i.1]) ∨ dec.eBlock = some B := by
  simp only [ExcessiveDecomp.toList_def, List.mem_append, Option.mem_toList, or_assoc]
  refine or_congr_right (or_congr_left ?_)
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i.1, i.2, h.symm⟩⟩

/-- `D` and any `C`-block are distinct by orientation. -/
theorem ExcessiveDecomp.dBlock_ne_cBlock {G : SimpleGraph V} {T₀ D : Brick V}
    {dec : ExcessiveDecomp G T₀} (hD : dec.dBlock = some D) (i : Fin dec.cBlocks.length) :
    D ≠ dec.cBlocks[i.1] := fun hEq ↦ by
  have h1 := (dec.dBlock_spec D hD).1
  have h2 := (dec.cBlocks_spec _ (List.getElem_mem i.2)).1
  rw [hEq, Brick.isHorizontal_iff] at h1; rw [Brick.isBalanced_iff] at h2; omega

/-- `D` and `E` are distinct by orientation. -/
theorem ExcessiveDecomp.dBlock_ne_eBlock {G : SimpleGraph V} {T₀ D E : Brick V}
    {dec : ExcessiveDecomp G T₀} (hD : dec.dBlock = some D) (hE : dec.eBlock = some E) :
    D ≠ E := fun hEq ↦ by
  have h1 := (dec.dBlock_spec D hD).1; have h2 := (dec.eBlock_spec E hE).1
  rw [hEq, Brick.isHorizontal_iff] at h1; rw [Brick.isVertical_iff] at h2; omega

/-- Any `C`-block and `E` are distinct by orientation. -/
theorem ExcessiveDecomp.cBlock_ne_eBlock {G : SimpleGraph V} {T₀ E : Brick V}
    {dec : ExcessiveDecomp G T₀} (i : Fin dec.cBlocks.length) (hE : dec.eBlock = some E) :
    dec.cBlocks[i.1] ≠ E := fun hEq ↦ by
  have h1 := (dec.cBlocks_spec _ (List.getElem_mem i.2)).1
  have h2 := (dec.eBlock_spec E hE).1
  rw [hEq, Brick.isBalanced_iff] at h1; rw [Brick.isVertical_iff] at h2; omega

end NoIsolatedBridge

section CBlockPoset

variable {V : Type*}

/-- Wrapper index type for `dec.cBlocks` carrying the green-edge reachability partial order. -/
@[ext]
structure CBlockPoset {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) where
  /-- Index into `dec.cBlocks`. -/
  val : Fin dec.cBlocks.length

/-- Equivalence between `CBlockPoset dec` and `Fin dec.cBlocks.length`. -/
@[expose] def CBlockPoset.equivFin {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : CBlockPoset dec ≃ Fin dec.cBlocks.length where
  toFun p := p.val
  invFun i := ⟨i⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) :
    DecidableEq (CBlockPoset dec) := (CBlockPoset.equivFin dec).decidableEq

instance {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) :
    Fintype (CBlockPoset dec) :=
  Fintype.ofEquiv (Fin dec.cBlocks.length) (CBlockPoset.equivFin dec).symm

/-- The `C`-block indexed by `p : CBlockPoset dec`. -/
@[expose] def CBlockPoset.cBlock {G : SimpleGraph V} {T₀ : Brick V} {dec : ExcessiveDecomp G T₀}
    (p : CBlockPoset dec) : Brick V := dec.cBlocks[p.val.1]

theorem CBlockPoset.cBlock_def {G : SimpleGraph V} {T₀ : Brick V} {dec : ExcessiveDecomp G T₀}
    (p : CBlockPoset dec) : p.cBlock = dec.cBlocks[p.val.1] := rfl

@[simp] theorem CBlockPoset.cBlock_apply {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} (i : Fin dec.cBlocks.length) :
    (⟨i⟩ : CBlockPoset dec).cBlock = dec.cBlocks[i.1] := rfl

/-- Equality of underlying `C`-blocks implies equality in `CBlockPoset dec`. -/
theorem CBlockPoset.ext_of_cBlock_eq {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} {i j : CBlockPoset dec}
    (heq : dec.cBlocks[i.val.1] = dec.cBlocks[j.val.1]) : i = j :=
  CBlockPoset.ext (List.nodup_iff_injective_getElem.mp dec.cBlocks_nodup heq)

/-- Forward green-edge relation in `IsBTF`: `p.val < q.val` and `C_p.row` meets `C_q.col`. -/
def GreenEdge {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    (p q : CBlockPoset dec) : Prop :=
  p.val < q.val ∧ ∃ y ∈ (dec.cBlocks[p.val.1]).row, ∃ x ∈ (dec.cBlocks[q.val.1]).col, G.Adj x y

theorem greenEdge_def {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    (p q : CBlockPoset dec) :
    GreenEdge dec p q ↔ p.val < q.val ∧
      ∃ y ∈ (dec.cBlocks[p.val.1]).row, ∃ x ∈ (dec.cBlocks[q.val.1]).col, G.Adj x y := by rfl

@[grind =] theorem greenEdge_iff {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} {p q : CBlockPoset dec} :
    GreenEdge dec p q ↔ p.val < q.val ∧
      ∃ y ∈ (dec.cBlocks[p.val.1]).row, ∃ x ∈ (dec.cBlocks[q.val.1]).col, G.Adj x y := Iff.rfl

instance {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) :
    PartialOrder (CBlockPoset dec) where
  le p q := Relation.ReflTransGen (GreenEdge dec) p q
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := by
    have hle : ∀ {a b : CBlockPoset dec},
        Relation.ReflTransGen (GreenEdge dec) a b → a.val ≤ b.val := fun h ↦ by
      induction h with | refl => exact le_rfl | tail _ s ih => exact ih.trans (le_of_lt s.1)
    exact CBlockPoset.ext (le_antisymm (hle h₁) (hle h₂))

theorem CBlockPoset.le_def {G : SimpleGraph V} {T₀ : Brick V} {dec : ExcessiveDecomp G T₀}
    {p q : CBlockPoset dec} : p ≤ q ↔ Relation.ReflTransGen (GreenEdge dec) p q := Iff.rfl

theorem CBlockPoset.le_of_greenEdge {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} {p q : CBlockPoset dec} (h : GreenEdge dec p q) : p ≤ q :=
  Relation.ReflTransGen.single h

/-- Reachability along forward green edges respects topological index order. -/
theorem CBlockPoset.le_implies_val_le {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} {p q : CBlockPoset dec} (h : p ≤ q) : p.val ≤ q.val := by
  induction h with | refl => exact le_rfl | tail _ hs ih => exact ih.trans (le_of_lt hs.1)

theorem CBlockPoset.lt_implies_val_lt {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} {p q : CBlockPoset dec} (h : p < q) : p.val < q.val :=
  lt_of_le_of_ne (CBlockPoset.le_implies_val_le h.le) fun heq ↦ h.ne (CBlockPoset.ext heq)

theorem CBlockPoset.le_iff_greenEdge_of_succ {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} {i : ℕ} (hi : i + 1 < dec.cBlocks.length) :
    (⟨⟨i, Nat.lt_of_succ_lt hi⟩⟩ : CBlockPoset dec) ≤ ⟨⟨i + 1, hi⟩⟩ ↔
      GreenEdge dec ⟨⟨i, Nat.lt_of_succ_lt hi⟩⟩ ⟨⟨i + 1, hi⟩⟩ := by
  refine ⟨fun h ↦ ?_, CBlockPoset.le_of_greenEdge⟩
  rcases Relation.ReflTransGen.cases_tail (CBlockPoset.le_def.mp h) with heq | ⟨r, hpr, hrq⟩
  · simp [CBlockPoset.ext_iff, Fin.ext_iff] at heq
  · have hri : r = ⟨⟨i, Nat.lt_of_succ_lt hi⟩⟩ := CBlockPoset.ext (Fin.ext
      (Nat.le_antisymm (Nat.lt_succ_iff.mp hrq.1) (CBlockPoset.le_implies_val_le hpr)))
    exact hri ▸ hrq

private lemma list_finRange_map_getElem {α : Type*} (l : List α) :
    (List.finRange l.length).map (fun i ↦ l[i.1]) = l := by
  apply List.ext_getElem <;> simp

private noncomputable def cBlocksFilter {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (P : CBlockPoset dec → Prop) : List (Brick V) := by
  classical
  exact ((List.finRange dec.cBlocks.length).filter fun i ↦ P ⟨i⟩).map fun i ↦ dec.cBlocks[i.1]

/-- Ordered sublist of `dec.cBlocks` consisting of blocks in an ideal `J`. -/
noncomputable def cBlocksInIdeal {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    (J : LowerSet (CBlockPoset dec)) : List (Brick V) := cBlocksFilter dec (· ∈ J)

/-- Ordered sublist of `dec.cBlocks` consisting of blocks outside an ideal `J`. -/
noncomputable def cBlocksNotInIdeal {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    (J : LowerSet (CBlockPoset dec)) : List (Brick V) := cBlocksFilter dec (· ∉ J)

private lemma cBlocksFilter_sublist {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (P : CBlockPoset dec → Prop) :
    (cBlocksFilter dec P).Sublist dec.cBlocks := by
  classical rw [cBlocksFilter]
  conv_rhs => rw [← list_finRange_map_getElem dec.cBlocks]
  exact List.filter_sublist.map _

theorem cBlocksInIdeal_sublist {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (J : LowerSet (CBlockPoset dec)) :
    (cBlocksInIdeal dec J).Sublist dec.cBlocks := cBlocksFilter_sublist dec (· ∈ J)

theorem cBlocksNotInIdeal_sublist {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (J : LowerSet (CBlockPoset dec)) :
    (cBlocksNotInIdeal dec J).Sublist dec.cBlocks := cBlocksFilter_sublist dec (· ∉ J)

private lemma mem_cBlocksFilter_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (P : CBlockPoset dec → Prop) (i : CBlockPoset dec) :
    dec.cBlocks[i.val.1] ∈ cBlocksFilter dec P ↔ P i := by
  classical
  simp only [cBlocksFilter, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ (CBlockPoset.ext_of_cBlock_eq (i := ⟨j⟩) (j := i) heq) ▸ hj,
    fun hi ↦ ⟨i.val, hi, rfl⟩⟩

theorem mem_cBlocksInIdeal_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (J : LowerSet (CBlockPoset dec)) (i : CBlockPoset dec) :
    dec.cBlocks[i.val.1] ∈ cBlocksInIdeal dec J ↔ i ∈ J := mem_cBlocksFilter_iff dec (· ∈ J) i

theorem mem_cBlocksNotInIdeal_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (J : LowerSet (CBlockPoset dec)) (i : CBlockPoset dec) :
    dec.cBlocks[i.val.1] ∈ cBlocksNotInIdeal dec J ↔ i ∉ J := mem_cBlocksFilter_iff dec (· ∉ J) i

theorem mem_cBlocksInIdeal_exists {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (J : LowerSet (CBlockPoset dec)) {B : Brick V} :
    B ∈ cBlocksInIdeal dec J ↔ ∃ i : CBlockPoset dec, i ∈ J ∧ dec.cBlocks[i.val.1] = B := by
  classical
  simp only [cBlocksInIdeal, cBlocksFilter, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, hB⟩ ↦ ⟨⟨i⟩, hi, hB⟩, fun ⟨i, hi, hB⟩ ↦ ⟨i.val, hi, hB⟩⟩

theorem mem_cBlocksNotInIdeal_exists {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (J : LowerSet (CBlockPoset dec)) {B : Brick V} :
    B ∈ cBlocksNotInIdeal dec J ↔ ∃ i : CBlockPoset dec, i ∉ J ∧ dec.cBlocks[i.val.1] = B := by
  classical
  simp only [cBlocksNotInIdeal, cBlocksFilter, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, hB⟩ ↦ ⟨⟨i⟩, hi, hB⟩, fun ⟨i, hi, hB⟩ ↦ ⟨i.val, hi, hB⟩⟩

private lemma list_perm_filter_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter (!p ·))
  | [] => .nil
  | x :: xs => by
    cases h : p x <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.cons_append]
    · exact ((list_perm_filter_not p xs).cons x).trans List.perm_middle.symm
    · exact (list_perm_filter_not p xs).cons x

/-- Splitting `dec.cBlocks` into `cBlocksInIdeal dec J ++ cBlocksNotInIdeal dec J` preserves BTF. -/
theorem cBlocksInIdeal_perm_and_isBTF {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (J : LowerSet (CBlockPoset dec)) :
    dec.cBlocks.Perm (cBlocksInIdeal dec J ++ cBlocksNotInIdeal dec J) ∧
      IsBTF G T₀ (dec.dBlock.toList ++ (cBlocksInIdeal dec J ++ cBlocksNotInIdeal dec J) ++
        dec.eBlock.toList) := by
  classical
  have hperm : dec.cBlocks.Perm (cBlocksInIdeal dec J ++ cBlocksNotInIdeal dec J) := by
    have hpf := list_perm_filter_not (fun i ↦ decide ((⟨i⟩ : CBlockPoset dec) ∈ J))
      (List.finRange dec.cBlocks.length)
    simpa [list_finRange_map_getElem, List.map_append, cBlocksInIdeal, cBlocksNotInIdeal,
      cBlocksFilter, Bool.not_eq_true', decide_eq_false_iff_not] using
      hpf.map fun i ↦ dec.cBlocks[i.1]
  refine ⟨hperm, (dec.isBTF_perm_cBlocks_iff hperm).mpr ?_⟩
  have hpw0 := (List.pairwise_append.mp (List.pairwise_append.mp
    ((isBTF_iff_pairwise G T₀ _).mp dec.isBTF).2).1).2.1
  refine List.pairwise_append.mpr ⟨hpw0.sublist (cBlocksFilter_sublist dec _),
    hpw0.sublist (cBlocksFilter_sublist dec _), fun B₁ hB₁ B₂ hB₂ x hx y hy hadj ↦ ?_⟩
  simp only [cBlocksInIdeal, cBlocksNotInIdeal, cBlocksFilter, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq] at hB₁ hB₂
  obtain ⟨i, hiJ, rfl⟩ := hB₁; obtain ⟨j, hjJ, rfl⟩ := hB₂
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact List.pairwise_iff_getElem.mp hpw0 i.1 j.1 i.2 j.2 hlt x hx y hy hadj
  · exact hjJ ((CBlockPoset.ext (Fin.ext heq)) ▸ hiJ)
  · exact hjJ (J.lower (CBlockPoset.le_of_greenEdge ⟨hgt, y, hy, x, hx, hadj⟩) hiJ)

/-- Adjacent `C`-block swap preserves BTF iff there is no green edge from `C_i` to `C_{i+1}`. -/
theorem btf_swap_adjacent_cBlocks_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) {i : ℕ} (hi : i + 1 < dec.cBlocks.length) :
    let cs' := dec.cBlocks.take i ++ [dec.cBlocks[i + 1], dec.cBlocks[i]] ++
      dec.cBlocks.drop (i + 2)
    IsBTF G T₀ (dec.dBlock.toList ++ cs' ++ dec.eBlock.toList) ↔
      ¬ ((⟨⟨i, Nat.lt_of_succ_lt hi⟩⟩ : CBlockPoset dec) ≤ ⟨⟨i + 1, hi⟩⟩) := by
  dsimp only
  let cs' := dec.cBlocks.take i ++ [dec.cBlocks[i + 1], dec.cBlocks[i]] ++
    dec.cBlocks.drop (i + 2)
  have hsplit : dec.cBlocks = dec.cBlocks.take i ++
      (dec.cBlocks[i] :: dec.cBlocks[i + 1] :: dec.cBlocks.drop (i + 2)) := by
    have h1 := List.take_append_drop i dec.cBlocks
    rw [← List.getElem_cons_drop (Nat.lt_of_succ_lt hi), ← List.getElem_cons_drop hi] at h1
    exact h1.symm
  have hperm : dec.cBlocks.Perm cs' := by
    rw [hsplit]; simp only [cs', List.append_assoc, List.cons_append, List.nil_append]
    exact (List.Perm.swap _ _ _).append_left _
  rw [dec.isBTF_perm_cBlocks_iff hperm, CBlockPoset.le_iff_greenEdge_of_succ hi]
  have hpw_split := hsplit ▸ (List.pairwise_append.mp (List.pairwise_append.mp
    ((isBTF_iff_pairwise G T₀ _).mp dec.isBTF).2).1).2.1
  obtain ⟨hpw_take, hpw_tail, hcross_take⟩ := List.pairwise_append.mp hpw_split
  obtain ⟨hi_tail, hpw_tail2⟩ := List.pairwise_cons.mp hpw_tail
  obtain ⟨hi1_drop, hpw_drop⟩ := List.pairwise_cons.mp hpw_tail2
  simp only [cs', List.append_assoc, List.cons_append, List.nil_append, List.pairwise_append,
    List.pairwise_cons]
  refine ⟨fun ⟨_, ⟨h12, _, _⟩, _⟩ ⟨_, y, hy, x, hx, hadj⟩ ↦
      h12 _ List.mem_cons_self x hx y hy hadj, fun hnge ↦ ⟨hpw_take,
    ⟨fun B hB ↦ (List.mem_cons.mp hB).elim (· ▸ fun x hx y hy hadj ↦
        hnge ⟨Nat.lt_succ_self i, y, hy, x, hx, hadj⟩) (hi1_drop B),
      fun B hB ↦ hi_tail B (List.mem_cons_of_mem _ hB), hpw_drop⟩,
    fun B₁ hB₁ B₂ hB₂ ↦ (List.mem_cons.mp hB₂).elim
      (· ▸ hcross_take B₁ hB₁ _ (List.mem_cons_of_mem _ List.mem_cons_self))
      fun hB₂' ↦ (List.mem_cons.mp hB₂').elim (· ▸ hcross_take B₁ hB₁ _ List.mem_cons_self)
        fun hB₂'' ↦ hcross_take B₁ hB₁ B₂
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB₂''))⟩⟩

/-- General BTF reordering characterization (`lines 1796--1797`): for `p ≠ q`, some valid BTF
permutation places `q.cBlock` before `p.cBlock` iff `¬ p ≤ q`. -/
theorem btf_swap_cBlocks_iff {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    {p q : CBlockPoset dec} (_ : p ≠ q) :
    (∃ cs' : List (Brick V), dec.cBlocks.Perm cs' ∧
        IsBTF G T₀ (dec.dBlock.toList ++ cs' ++ dec.eBlock.toList) ∧
        ∃ a b : Fin cs'.length, a < b ∧ cs'[a.1] = q.cBlock ∧ cs'[b.1] = p.cBlock) ↔
      ¬ p ≤ q := by
  constructor
  · rintro ⟨cs', hp, hbtf, a, b, hlt, ha, hb⟩ hle
    have hpw := (dec.isBTF_perm_cBlocks_iff hp).mp hbtf
    have hmono : ∀ ⦃u v : CBlockPoset dec⦄, u ≤ v →
        ∀ i j : Fin cs'.length, cs'[i.1] = u.cBlock → cs'[j.1] = v.cBlock → i ≤ j := by
      intro u v huv; induction huv with
      | refl => exact fun i j hi hj ↦ le_of_eq ((List.nodup_iff_injective_getElem.mp
          (hp.nodup_iff.mp dec.cBlocks_nodup)) (hi.trans hj.symm))
      | @tail w z _ hstep ih =>
        intro i k hi hk
        obtain ⟨j, hj, hcw⟩ := List.getElem_of_mem (hp.mem_iff.mp (List.getElem_mem w.val.2))
        refine (ih i ⟨j, hj⟩ hi hcw).trans ?_
        by_contra! hkj; obtain ⟨_, y, hy, x, hx, hadj⟩ := hstep
        exact (List.pairwise_iff_getElem.mp hpw k.1 j k.2 hj hkj)
          x (hk ▸ hx) y (hcw ▸ hy) hadj
    exact absurd (hmono hle b a hb ha) (not_le_of_gt hlt)
  · intro hnle
    let J : LowerSet (CBlockPoset dec) := ⟨{r | r ≤ q}, fun _ _ h₁ h₂ ↦ h₁.trans h₂⟩
    obtain ⟨hperm, hbtf⟩ := cBlocksInIdeal_perm_and_isBTF dec J
    have hqJ : q ∈ J := show q ≤ q from le_rfl
    obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem ((mem_cBlocksInIdeal_iff dec J q).mpr hqJ)
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem ((mem_cBlocksNotInIdeal_iff dec J p).mpr hnle)
    let cs' := cBlocksInIdeal dec J ++ cBlocksNotInIdeal dec J
    refine ⟨cs', hperm, hbtf, ⟨i, Nat.lt_of_lt_of_le hi (by simp [cs'])⟩,
      ⟨(cBlocksInIdeal dec J).length + j, by simp [cs', hj]⟩,
      Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),
      by simp [cs', hi, hqi, CBlockPoset.cBlock_def],
      by simp [cs', hpj, CBlockPoset.cBlock_def]⟩

end CBlockPoset

section HallDeficiencyOccurrences

variable {V : Type*}

private lemma card_inter_eq_sum_blocks [DecidableEq V] {blocks : List (Brick V)}
    (f : Brick V → Finset V) (hdisj : blocks.Pairwise fun B₁ B₂ ↦ Disjoint (f B₁) (f B₂))
    {S : Finset V} (hcov : ∀ v, v ∈ S → ∃ B ∈ blocks, v ∈ f B) :
    S.card = (blocks.map fun B ↦ (S ∩ f B).card).sum := by
  induction blocks generalizing S with
  | nil =>
    obtain rfl : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      let ⟨_, hm, _⟩ := hcov v hv; List.not_mem_nil hm
    simp
  | cons B tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hdisj
    have hcov_tl : ∀ v, v ∈ S \ f B → ∃ B' ∈ tl, v ∈ f B' := fun v hv ↦ by
      obtain ⟨hvS, hvnB⟩ := Finset.mem_sdiff.mp hv; obtain ⟨B', hB', hvB'⟩ := hcov v hvS
      exact (List.mem_cons.mp hB').elim (fun h ↦ (hvnB (h ▸ hvB')).elim) (⟨B', ·, hvB'⟩)
    have htl_eq : ∀ B' ∈ tl, ((S \ f B) ∩ f B').card = (S ∩ f B').card := fun B' hB' ↦ by
      congr 1; ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨h, hb⟩ ↦ ⟨h.1, hb⟩,
        fun ⟨hs, hb⟩ ↦ ⟨⟨hs, Finset.disjoint_right.mp (hd B' hB') hb⟩, hb⟩⟩
    rw [← Finset.card_inter_add_card_sdiff S (f B), List.map_cons, List.sum_cons,
      ih htl hcov_tl, List.map_congr_left htl_eq]

private lemma sum_map_sub_int {α : Type*} (f g : α → ℕ) : ∀ l : List α,
    ((l.map f).sum : ℤ) - ((l.map g).sum : ℤ) = (l.map fun a ↦ (f a : ℤ) - (g a : ℤ)).sum
  | [] => by simp
  | a :: l => by
    have := sum_map_sub_int f g l; simp only [List.map_cons, List.sum_cons, Nat.cast_add]; omega

private lemma sum_map_nonpos_int {α : Type*} (f : α → ℤ) :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ 0) → (l.map f).sum ≤ 0
  | [], _ => by simp
  | a :: l, hle => by
    have := hle a List.mem_cons_self
    have := sum_map_nonpos_int f fun b hb ↦ hle b (List.mem_cons_of_mem a hb)
    simp [List.map_cons, List.sum_cons]; omega

private lemma forall_eq_zero_of_sum_le_zero {α : Type*} (f : α → ℤ) :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ 0) → (l.map f).sum = 0 → ∀ a ∈ l, f a = 0
  | [], _, _, _, h => (List.not_mem_nil h).elim
  | a :: l, hle, hsum, x, hx => by
    have ha := hle a List.mem_cons_self
    have hl : ∀ b ∈ l, f b ≤ 0 := fun b hb ↦ hle b (List.mem_cons_of_mem a hb)
    have := sum_map_nonpos_int f hl; simp [List.map_cons, List.sum_cons] at hsum
    exact (List.mem_cons.mp hx).elim (· ▸ by omega)
      (forall_eq_zero_of_sum_le_zero f hl (by omega) x)

private lemma neighbors_inter_eq_row_of_full [DecidableEq V] {G : SimpleGraph V} {T₀ B : Brick V}
    (hsub : IsSubBrick B T₀) (hno : NoIsolated G B) {X : Finset V} (hfull : X ∩ B.col = B.col) :
    neighborsInRow G T₀ X ∩ B.row = B.row :=
  Finset.eq_of_subset_of_card_le Finset.inter_subset_right <| by
    calc B.row.card = (neighborsInRow G B (X ∩ B.col)).card := by rw [hfull, hno.neighborsInRow_col]
      _ ≤ (neighborsInRow G T₀ X ∩ B.row).card := Finset.card_le_card fun y hy ↦ by
        obtain ⟨hyB, x, hx, hadj⟩ := mem_neighborsInRow.mp hy
        exact Finset.mem_inter.mpr
          ⟨mem_neighborsInRow.mpr ⟨hsub.1 hyB, x, (Finset.mem_inter.mp hx).1, hadj⟩, hyB⟩

/-- Column-excess bound on proper nonempty column subsets from an upper bound on hole `vcount`. -/
theorem sub_neighborsInRow_le_of_hole_bound {G : SimpleGraph V}
    {B : Brick V} (hno : NoIsolated G B) {k : ℕ} (hk : ∀ V₀, IsHole G B V₀ → V₀.vcount ≤ k)
    (hCk : B.col.card ≤ k + 1) {X : Finset V} (hne : X.Nonempty) (hss : X ⊂ B.col) :
    (X.card : ℤ) - ((neighborsInRow G B X).card : ℤ) ≤ (k : ℤ) - (B.row.card : ℤ) := by
  classical
  by_cases hNR : neighborsInRow G B X = B.row
  · have := Finset.card_lt_card hss; rw [hNR]; omega
  · have hNne := hno.neighborsInRow_nonempty hss.subset hne
    let Y' := B.row \ neighborsInRow G B X
    have hY'ss : Y' ⊂ B.row := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
      (let ⟨y, hy⟩ := hNne
      ⟨y, neighborsInRow_subset G B _ hy, Finset.notMem_sdiff_of_mem_right hy⟩)
    let V₀ : Brick V := ⟨Y', X, Finset.sdiff_nonempty.mpr
      (Finset.ssubset_iff_subset_ne.mpr ⟨neighborsInRow_subset G B _, hNR⟩).not_subset,
      hne, B.disjoint.mono hss.subset Finset.sdiff_subset⟩
    have hv := hk V₀ ⟨⟨hY'ss, hss⟩, fun x hx y hy hadj ↦ (Finset.mem_sdiff.mp hy).2
      (mem_neighborsInRow.mpr ⟨(Finset.mem_sdiff.mp hy).1, x, hx, hadj⟩)⟩
    rw [Brick.vcount_def] at hv; change Y'.card + X.card ≤ k at hv
    rw [Finset.card_sdiff_of_subset (neighborsInRow_subset G B X)] at hv
    have := Finset.card_le_card (neighborsInRow_subset G B X); omega

private lemma excessive_block_diff_le [DecidableEq V] {G : SimpleGraph V} {T₀ B : Brick V}
    (hsub : IsSubBrick B T₀) (hexc : IsExcessive G B) (hno : NoIsolated G B) (X : Finset V) :
    ((X ∩ B.col).card : ℤ) - ((neighborsInRow G T₀ X ∩ B.row).card : ℤ) ≤
        (((max B.row.card B.col.card : ℕ) : ℤ) - (B.row.card : ℤ)) ∧
      (((X ∩ B.col).card : ℤ) - ((neighborsInRow G T₀ X ∩ B.row).card : ℤ) =
          (((max B.row.card B.col.card : ℕ) : ℤ) - (B.row.card : ℤ)) →
        (X ∩ B.col = ∅ ∧ B.col.card ≤ B.row.card ∧ neighborsInRow G T₀ X ∩ B.row = ∅) ∨
          (B.col ⊆ X ∧ max B.row.card B.col.card = B.col.card)) := by
  have hNsub : (neighborsInRow G B (X ∩ B.col)).card ≤ (neighborsInRow G T₀ X ∩ B.row).card :=
    Finset.card_le_card fun _ hy ↦ let ⟨hyB, x, hx, hadj⟩ := mem_neighborsInRow.mp hy
      Finset.mem_inter.mpr
        ⟨mem_neighborsInRow.mpr ⟨hsub.1 hyB, x, (Finset.mem_inter.mp hx).1, hadj⟩, hyB⟩
  by_cases hemp : X ∩ B.col = ∅
  · have h0 : (X ∩ B.col).card = 0 := by rw [hemp, Finset.card_empty]
    refine ⟨by omega, fun _ ↦ Or.inl ⟨hemp, by omega, Finset.card_eq_zero.mp (by omega)⟩⟩
  · by_cases hfull : X ∩ B.col = B.col
    · rw [hfull, neighbors_inter_eq_row_of_full hsub hno hfull]
      exact ⟨by omega, fun _ ↦ Or.inr ⟨hfull ▸ Finset.inter_subset_left, by omega⟩⟩
    · have hk : ∀ V₀, IsHole G B V₀ → V₀.vcount ≤ max B.row.card B.col.card - 1 := fun V₀ hV₀ ↦ by
        have := (isExcessive_iff_forall_isHole_vcount_lt_long G B).mp hexc V₀ hV₀
        rw [Brick.long_def] at this; omega
      have := B.col_card_pos
      have hbd := sub_neighborsInRow_le_of_hole_bound hno hk (by omega)
        (Finset.nonempty_iff_ne_empty.mpr hemp)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hfull⟩)
      omega

/-- Lemma 8.4 (`GridModelFinal_rev.tex:1602-1609`): if `X ⊆ T₀.col` attains deficiency
`deficit G T₀` in a non-excessive vertically oriented brick whose blocks are isolated-free, then
`X` avoids `E.col`, splits trivially on each `C_i.col`, contains `D.col`, and the selected
`C`-block indices form a lower set in `CBlockPoset dec`. -/
theorem ExcessiveDecomp.hall_deficiency_occurrences [DecidableEq V] {G : SimpleGraph V}
    {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) (_ : T₀.col.card ≤ T₀.row.card)
    (hne : ¬ IsExcessive G T₀) (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) {X : Finset V}
    (hX : X ⊆ T₀.col) (hdef : (X.card : ℤ) - ((neighborsInRow G T₀ X).card : ℤ) = deficit G T₀) :
    (∀ E, dec.eBlock = some E → Disjoint X E.col) ∧
      (∀ i : Fin dec.cBlocks.length, X ∩ (dec.cBlocks[i.1]).col = ∅ ∨ (dec.cBlocks[i.1]).col ⊆ X) ∧
      (∀ D, dec.dBlock = some D → D.col ⊆ X) ∧
      IsLowerSet {p : CBlockPoset dec | (dec.cBlocks[p.val.1]).col ⊆ X} := by
  have hpart := ExcessiveDecomp.toList_def dec ▸ dec.isBTF.1
  have hdef_nn : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  let f : Brick V → ℤ :=
    fun B ↦ ((X ∩ B.col).card : ℤ) - ((neighborsInRow G T₀ X ∩ B.row).card : ℤ)
  have hsum_all : (dec.toList.map f).sum = deficit G T₀ := by
    rw [← hdef, card_inter_eq_sum_blocks Brick.col (hpart.2.1.imp fun h ↦ h.2)
        (fun v hv ↦ (hpart.2.2.2 v).mp (hX hv)),
      card_inter_eq_sum_blocks Brick.row (hpart.2.1.imp fun h ↦ h.1)
        (fun v hv ↦ (hpart.2.2.1 v).mp (neighborsInRow_subset G T₀ X hv))]
    exact (sum_map_sub_int (fun B ↦ (X ∩ B.col).card)
      (fun B ↦ (neighborsInRow G T₀ X ∩ B.row).card) dec.toList).symm
  rw [ExcessiveDecomp.toList_def, List.map_append, List.map_append,
    List.sum_append, List.sum_append] at hsum_all
  have hbd := fun {B} (hm : B ∈ dec.toList) (hexc : IsExcessive G B) ↦
    excessive_block_diff_le (hpart.isSubBrick hm) hexc (hno_blocks B hm) X
  have hC_le : ∀ C ∈ dec.cBlocks, f C ≤ 0 := fun C hC ↦ by
    have hbal := (dec.cBlocks_spec C hC).1; rw [Brick.isBalanced_iff] at hbal
    have h1 := (hbd (by rw [ExcessiveDecomp.toList_def]; simp [hC]) (dec.cBlocks_spec C hC).2).1
    rw [max_eq_left hbal.le, sub_self] at h1; exact h1
  have hE_le : ∀ E ∈ dec.eBlock.toList, f E ≤ 0 := fun E hE ↦ by
    rw [Option.mem_toList] at hE
    have hver := (dec.eBlock_spec E hE).1; rw [Brick.isVertical_iff] at hver
    have h1 := (hbd (dec.eBlock_mem_toList hE) (dec.eBlock_spec E hE).2.1).1
    rw [max_eq_left hver.le, sub_self] at h1; exact h1
  have hdef_nat : ((deficit G T₀).toNat : ℤ) = deficit G T₀ := Int.toNat_of_nonneg hdef_nn
  have hD_le : (dec.dBlock.toList.map f).sum ≤ deficit G T₀ := by
    cases hD : dec.dBlock with
    | none => simp [hdef_nn]
    | some D =>
      have hDsp := dec.dBlock_spec D hD; have hhor := hDsp.1; rw [Brick.isHorizontal_iff] at hhor
      have h1 := (hbd (dec.dBlock_mem_toList hD) hDsp.2.1).1; rw [max_eq_right hhor.le] at h1
      have := hDsp.2.2.2; simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]; dsimp [f] at h1 ⊢; omega
  have := sum_map_nonpos_int f hC_le; have := sum_map_nonpos_int f hE_le
  have hC_zero := forall_eq_zero_of_sum_le_zero f hC_le (by omega)
  have hE_zero := forall_eq_zero_of_sum_le_zero f hE_le (by omega)
  have hC_res : ∀ i : Fin dec.cBlocks.length,
      (X ∩ (dec.cBlocks[i.1]).col = ∅ ∨ (dec.cBlocks[i.1]).col ⊆ X) ∧
        (X ∩ (dec.cBlocks[i.1]).col = ∅ →
          neighborsInRow G T₀ X ∩ (dec.cBlocks[i.1]).row = ∅) := fun i ↦ by
    have hbal := (dec.cBlocks_spec _ (List.getElem_mem i.2)).1; rw [Brick.isBalanced_iff] at hbal
    have h2 := (hbd (dec.cBlock_mem_toList i)
      (dec.cBlocks_spec _ (List.getElem_mem i.2)).2).2
    rw [max_eq_left hbal.le, sub_self] at h2
    rcases h2 (hC_zero _ (List.getElem_mem i.2)) with ⟨he, _, hn⟩ | ⟨hs, _⟩
    · exact ⟨Or.inl he, fun _ ↦ hn⟩
    · exact ⟨Or.inr hs, fun h ↦
        ((dec.cBlocks[i.1]).col_nonempty.ne_empty (Finset.inter_eq_right.mpr hs ▸ h)).elim⟩
  refine ⟨fun E hE ↦ ?_, fun i ↦ (hC_res i).1, fun D hD ↦ ?_, fun p q hpq hqX ↦ ?_⟩
  · have hver := (dec.eBlock_spec E hE).1; rw [Brick.isVertical_iff] at hver
    have h2 := (hbd (dec.eBlock_mem_toList hE) (dec.eBlock_spec E hE).2.1).2
    rw [max_eq_left hver.le, sub_self] at h2
    rcases h2 (hE_zero E (Option.mem_toList.mpr hE)) with ⟨he, _, _⟩ | ⟨_, hm⟩
    · exact Finset.disjoint_iff_inter_eq_empty.mpr he
    · omega
  · have hDsp := dec.dBlock_spec D hD; have hhor := hDsp.1; rw [Brick.isHorizontal_iff] at hhor
    simp only [hD, Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hsum_all
    have h12 := hbd (dec.dBlock_mem_toList hD) hDsp.2.1; rw [max_eq_right hhor.le] at h12
    have h12_1 := h12.1; change f D ≤ (D.col.card : ℤ) - (D.row.card : ℤ) at h12_1
    have := hDsp.2.2.2
    have hfD : f D = (D.col.card : ℤ) - (D.row.card : ℤ) := by omega
    dsimp [f] at hfD
    rcases h12.2 hfD with ⟨_, hle, _⟩ | ⟨hs, _⟩ <;> [omega; exact hs]
  · induction hpq using Relation.ReflTransGen.head_induction_on with
    | refl => exact hqX
    | @head a b hab _ ih =>
      obtain ⟨_, y, hy, x, hx, hadj⟩ := hab
      have hNne : (neighborsInRow G T₀ X ∩ (dec.cBlocks[a.val.1]).row).Nonempty :=
        ⟨y, Finset.mem_inter.mpr ⟨mem_neighborsInRow.mpr
          ⟨(hpart.isSubBrick (dec.cBlock_mem_toList a.val)).1 hy, x, ih hx, hadj⟩, hy⟩⟩
      exact (hC_res a.val).1.elim (fun hemp ↦ (hNne.ne_empty ((hC_res a.val).2 hemp)).elim) id

/-- The column set $X_J = \mathrm{col}(D) \cup \bigcup_{i \in J} \mathrm{col}(C_i)$ for ideal `J`.
-/
noncomputable def idealColSet {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    (J : LowerSet (CBlockPoset dec)) : Finset V := by
  classical
  exact T₀.col.filter fun x ↦
    (∃ D, dec.dBlock = some D ∧ x ∈ D.col) ∨
      ∃ i : CBlockPoset dec, i ∈ J ∧ x ∈ (dec.cBlocks[i.val.1]).col

theorem idealColSet_def {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (J : LowerSet (CBlockPoset dec))
    [hp : DecidablePred fun x ↦ (∃ D, dec.dBlock = some D ∧ x ∈ D.col) ∨
      ∃ i : CBlockPoset dec, i ∈ J ∧ x ∈ (dec.cBlocks[i.val.1]).col] :
    idealColSet dec J = @Finset.filter V (fun x ↦
      (∃ D, dec.dBlock = some D ∧ x ∈ D.col) ∨
        ∃ i : CBlockPoset dec, i ∈ J ∧ x ∈ (dec.cBlocks[i.val.1]).col) hp T₀.col := by
  classical have _ := dec; ext x; simp only [idealColSet, Finset.mem_filter]

@[simp, grind =] theorem mem_idealColSet {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} {J : LowerSet (CBlockPoset dec)} {x : V} :
    x ∈ idealColSet dec J ↔
      (∃ D, dec.dBlock = some D ∧ x ∈ D.col) ∨
        ∃ i : CBlockPoset dec, i ∈ J ∧ x ∈ (dec.cBlocks[i.val.1]).col := by
  classical rw [idealColSet, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨D, hD, hxD⟩ | ⟨i, _, hxi⟩
  · exact (dec.isBTF.1.isSubBrick (dec.dBlock_mem_toList hD)).2 hxD
  · exact (dec.isBTF.1.isSubBrick (dec.cBlock_mem_toList i.val)).2 hxi

/-- Column-set membership inside a `C`-block detects ideal membership in `J`. -/
theorem mem_idealColSet_of_cBlock_col {G : SimpleGraph V} {T₀ : Brick V}
    {dec : ExcessiveDecomp G T₀} {J : LowerSet (CBlockPoset dec)} {i : CBlockPoset dec} {x : V}
    (hx : x ∈ (dec.cBlocks[i.val.1]).col) : x ∈ idealColSet dec J ↔ i ∈ J := by
  rw [mem_idealColSet]
  refine ⟨fun h ↦ h.elim (fun ⟨D, hD, hxD⟩ ↦ ((dec.dBlock_ne_cBlock hD i.val)
      (dec.isBTF.1.eq_of_mem_col (dec.dBlock_mem_toList hD)
        (dec.cBlock_mem_toList i.val) hxD hx)).elim)
      fun ⟨j, hj, hxj⟩ ↦ (CBlockPoset.ext_of_cBlock_eq (dec.isBTF.1.eq_of_mem_col
        (dec.cBlock_mem_toList j.val) (dec.cBlock_mem_toList i.val) hxj hx)) ▸ hj,
    fun hi ↦ Or.inr ⟨i, hi, hx⟩⟩

theorem idealColSet_subset {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    (J : LowerSet (CBlockPoset dec)) : idealColSet dec J ⊆ T₀.col := by
  classical have _ := dec; rw [idealColSet]; exact Finset.filter_subset _ _

theorem idealColSet_mono {G : SimpleGraph V} {T₀ : Brick V} {dec : ExcessiveDecomp G T₀}
    {J₁ J₂ : LowerSet (CBlockPoset dec)} (h : J₁ ≤ J₂) :
    idealColSet dec J₁ ⊆ idealColSet dec J₂ := fun _ hx ↦
  (mem_idealColSet.mp hx).elim (mem_idealColSet.mpr ∘ Or.inl)
    fun ⟨i, hi, hxi⟩ ↦ mem_idealColSet.mpr (Or.inr ⟨i, h hi, hxi⟩)

theorem idealColSet_le_iff {G : SimpleGraph V} {T₀ : Brick V} {dec : ExcessiveDecomp G T₀}
    {J₁ J₂ : LowerSet (CBlockPoset dec)} :
    idealColSet dec J₁ ⊆ idealColSet dec J₂ ↔ J₁ ≤ J₂ :=
  ⟨fun hsub i hi ↦ let ⟨x, hx⟩ := (dec.cBlocks[i.val.1]).col_nonempty
    (mem_idealColSet_of_cBlock_col hx).mp (hsub ((mem_idealColSet_of_cBlock_col hx).mpr hi)),
   idealColSet_mono⟩

theorem idealColSet_inj {G : SimpleGraph V} {T₀ : Brick V} {dec : ExcessiveDecomp G T₀} :
    Function.Injective (idealColSet dec) := fun _ _ heq ↦
  le_antisymm (idealColSet_le_iff.mp heq.le) (idealColSet_le_iff.mp heq.symm.le)

/-- Any `X ⊆ T₀.col` attaining deficiency `deficit G T₀` equals `idealColSet dec J` for a unique
lower set `J : LowerSet (CBlockPoset dec)`. -/
theorem ExcessiveDecomp.eq_idealColSet_of_hall_deficiency {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) {X : Finset V} (hX : X ⊆ T₀.col)
    (hdef : (X.card : ℤ) - ((neighborsInRow G T₀ X).card : ℤ) = deficit G T₀) :
    ∃! J : LowerSet (CBlockPoset dec), X = idealColSet dec J := by
  classical
  obtain ⟨hE, hC, hD, hlow⟩ := dec.hall_deficiency_occurrences hle hne hno_blocks hX hdef
  let J : LowerSet (CBlockPoset dec) := ⟨{p : CBlockPoset dec | (dec.cBlocks[p.val.1]).col ⊆ X},
    hlow⟩
  have hXeq : X = idealColSet dec J := by
    ext x; rw [mem_idealColSet]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun ⟨D, hD', hxD⟩ ↦ hD D hD' hxD)
      fun ⟨_, hiJ, hxi⟩ ↦ hiJ hxi⟩
    obtain ⟨B, hB, hxB⟩ := (dec.isBTF.1.2.2.2 x).mp (hX hx)
    rcases (dec.mem_toList_iff B).mp hB with hB_D | ⟨i, rfl⟩ | hB_E
    · exact Or.inl ⟨B, hB_D, hxB⟩
    · exact (hC i).elim (fun hemp ↦ (Finset.notMem_empty x
        (hemp ▸ Finset.mem_inter.mpr ⟨hx, hxB⟩)).elim) fun hsub ↦ Or.inr ⟨⟨i⟩, hsub, hxB⟩
    · exact (Finset.disjoint_left.mp (hE B hB_E) hx hxB).elim
  exact ⟨J, hXeq, fun J' hJ' ↦ idealColSet_inj (hJ'.symm.trans hXeq)⟩

end HallDeficiencyOccurrences

end Papers.arxiv_2608_20051
