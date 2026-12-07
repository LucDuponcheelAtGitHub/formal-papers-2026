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

public import Papers.arxiv_2608_20051.HallAndKonig

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Block Triangular Form and the MPIS-Driven BTF Recursion

This module formalizes the block triangular form (BTF) of a grid brick and the MPIS-driven
`BTF_decomp` recursion in Lean with standard axioms. Starting from any maximum-hole selection
algorithm $\mathcal{A}$ (`MaxHoleAlg`, with a canonical classical default `classicalMaxHoleAlg`),
recursive splitting along vertical and horizontal auxiliary bricks terminates in at most
$\mathrm{vcount}(T_0)$ steps and produces an ordered BTF partition into excessive sub-bricks.

## Main declarations

- `Papers.arxiv_2608_20051.IsBrickSeqPartition`, `Papers.arxiv_2608_20051.IsBTF`: ordered
  sub-brick partitions of a brick `T₀`, block triangular form, in-place block refinement
  (`IsBTF.replace`), split holes (`IsBTF.split_hole`), reverse-transpose duality
  (`IsBTF.reverse_map_transpose`), and simultaneous visibility/origin-alignment isotopes.
- `Papers.arxiv_2608_20051.MaxHoleAlg`, `Papers.arxiv_2608_20051.classicalMaxHoleAlg`,
  `Papers.arxiv_2608_20051.btfDecompWith`, `Papers.arxiv_2608_20051.btfDecomp`,
  `Papers.arxiv_2608_20051.btfDecompSteps`: maximum-hole selection algorithms, well-founded BTF
  recursion on `Brick.vcount`, step-count bound `btfDecompSteps ≤ T.vcount`, reverse-transpose
  equivariance, and preservation of `IsBTF`, `IsExcessive`, and `NoIsolated`.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 3 (Definition 3.5, lines 321--323): block triangular form.
- Section 6.1 (Algorithm 1, Proposition 6.1, lines 1284--1332): MPIS-driven `BTF_decomp`
  algorithm, finiteness/termination proposition, inductive BTF verification, and visibility
  isotopes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20051

section BlockTriangularForm

variable {V : Type*}

/-- `IsBrickSeqPartition T₀ blocks` states that `blocks` is an ordered partition of the row and
column sets of `T₀` into pairwise row- and column-disjoint sub-bricks of `T₀`. -/
@[expose] def IsBrickSeqPartition (T₀ : Brick V) (blocks : List (Brick V)) : Prop :=
  (∀ B ∈ blocks, IsSubBrick B T₀) ∧
    blocks.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col) ∧
    (∀ y, y ∈ T₀.row ↔ ∃ B ∈ blocks, y ∈ B.row) ∧
    (∀ x, x ∈ T₀.col ↔ ∃ B ∈ blocks, x ∈ B.col)

theorem isBrickSeqPartition_def (T₀ : Brick V) (blocks : List (Brick V)) :
    IsBrickSeqPartition T₀ blocks ↔
      (∀ B ∈ blocks, IsSubBrick B T₀) ∧
        blocks.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col) ∧
        (∀ y, y ∈ T₀.row ↔ ∃ B ∈ blocks, y ∈ B.row) ∧
        (∀ x, x ∈ T₀.col ↔ ∃ B ∈ blocks, x ∈ B.col) := Iff.rfl

@[grind =] theorem isBrickSeqPartition_iff {T₀ : Brick V} {blocks : List (Brick V)} :
    IsBrickSeqPartition T₀ blocks ↔
      (∀ B ∈ blocks, IsSubBrick B T₀) ∧
        blocks.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col) ∧
        (∀ y, y ∈ T₀.row ↔ ∃ B ∈ blocks, y ∈ B.row) ∧
        (∀ x, x ∈ T₀.col ↔ ∃ B ∈ blocks, x ∈ B.col) := Iff.rfl

/-- Every member of a brick sequence partition of `T₀` is a sub-brick of `T₀`. -/
theorem IsBrickSeqPartition.isSubBrick {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) {B : Brick V} (hB : B ∈ blocks) :
    IsSubBrick B T₀ := h.1 B hB

/-- Every brick sequence partition of `T₀` is nonempty (`blocks ≠ []`). -/
theorem IsBrickSeqPartition.ne_nil {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) : blocks ≠ [] := by
  rintro rfl
  obtain ⟨y, hy⟩ := T₀.row_nonempty
  obtain ⟨_, hmem, _⟩ := (h.2.2.1 y).mp hy
  exact List.not_mem_nil hmem

theorem IsBrickSeqPartition.length_pos {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) : 0 < blocks.length :=
  List.length_pos_of_ne_nil h.ne_nil

/-- Every brick sequence partition has no duplicate blocks. -/
theorem IsBrickSeqPartition.nodup {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) : blocks.Nodup :=
  h.2.1.imp fun {B₁ _} ⟨hdisj, _⟩ heq ↦ by
    subst heq
    obtain ⟨y, hy⟩ := B₁.row_nonempty
    exact Finset.disjoint_left.mp hdisj hy hy

/-- Distinct indices in a brick sequence partition have disjoint row and column sets. -/
theorem IsBrickSeqPartition.disjoint_of_ne {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) {i j : Fin blocks.length} (hne : i ≠ j) :
    Disjoint (blocks[i]).row (blocks[j]).row ∧ Disjoint (blocks[i]).col (blocks[j]).col := by
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact List.pairwise_iff_getElem.mp h.2.1 i.1 j.1 i.2 j.2 hlt
  · exact (hne (Fin.ext heq)).elim
  · obtain ⟨hr, hc⟩ := List.pairwise_iff_getElem.mp h.2.1 j.1 i.1 j.2 i.2 hgt
    exact ⟨hr.symm, hc.symm⟩

/-- Distinct blocks in a brick sequence partition have disjoint row and column sets. -/
theorem IsBrickSeqPartition.disjoint_of_mem_ne {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) {B₁ B₂ : Brick V}
    (h₁ : B₁ ∈ blocks) (h₂ : B₂ ∈ blocks) (hne : B₁ ≠ B₂) :
    Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  exact h.disjoint_of_ne (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) fun heq ↦ hne (by cases heq; rfl)

theorem IsBrickSeqPartition.eq_of_mem_row {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) {B₁ B₂ : Brick V} {y : V}
    (h₁ : B₁ ∈ blocks) (h₂ : B₂ ∈ blocks) (hy₁ : y ∈ B₁.row) (hy₂ : y ∈ B₂.row) :
    B₁ = B₂ :=
  by_contra fun hne ↦ Finset.disjoint_left.mp (h.disjoint_of_mem_ne h₁ h₂ hne).1 hy₁ hy₂

theorem IsBrickSeqPartition.eq_of_mem_col {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) {B₁ B₂ : Brick V} {x : V}
    (h₁ : B₁ ∈ blocks) (h₂ : B₂ ∈ blocks) (hx₁ : x ∈ B₁.col) (hx₂ : x ∈ B₂.col) :
    B₁ = B₂ :=
  by_contra fun hne ↦ Finset.disjoint_left.mp (h.disjoint_of_mem_ne h₁ h₂ hne).2 hx₁ hx₂

/-- Vertex-set partition characterization: blocks in `IsBrickSeqPartition T₀ blocks` have pairwise
disjoint `verts` covering `T₀.verts`. -/
theorem IsBrickSeqPartition.verts_partition {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) :
    blocks.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.verts B₂.verts) ∧
      ∀ v, v ∈ T₀.verts ↔ ∃ B ∈ blocks, v ∈ B.verts := by
  refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hlt ↦ Finset.disjoint_left.mpr
    fun v hv₁ hv₂ ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨hr, hc⟩ := List.pairwise_iff_getElem.mp h.2.1 i j hi hj hlt
    have hsub₁ := h.1 blocks[i] (List.getElem_mem hi)
    have hsub₂ := h.1 blocks[j] (List.getElem_mem hj)
    rcases Brick.mem_verts.mp hv₁ with hc₁ | hr₁ <;> rcases Brick.mem_verts.mp hv₂ with hc₂ | hr₂
    · exact Finset.disjoint_left.mp hc hc₁ hc₂
    · exact T₀.notMem_row_of_mem_col (hsub₁.2 hc₁) (hsub₂.1 hr₂)
    · exact T₀.notMem_row_of_mem_col (hsub₂.2 hc₂) (hsub₁.1 hr₁)
    · exact Finset.disjoint_left.mp hr hr₁ hr₂
  · simp only [Brick.mem_verts, h.2.2.2, h.2.2.1]
    exact ⟨fun hv ↦ hv.elim (fun ⟨B, hB, hx⟩ ↦ ⟨B, hB, Or.inl hx⟩)
        (fun ⟨B, hB, hy⟩ ↦ ⟨B, hB, Or.inr hy⟩),
      fun ⟨B, hB, hv⟩ ↦ hv.elim (fun hx ↦ Or.inl ⟨B, hB, hx⟩) (fun hy ↦ Or.inr ⟨B, hB, hy⟩)⟩

private lemma foldr_union_mem [DecidableEq V] (f : Brick V → Finset V) (l : List (Brick V))
    (v : V) : v ∈ l.foldr (fun B acc ↦ f B ∪ acc) ∅ ↔ ∃ B ∈ l, v ∈ f B := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

private lemma foldr_union_card [DecidableEq V] (f : Brick V → Finset V) (l : List (Brick V))
    (hpw : l.Pairwise (fun B₁ B₂ ↦ Disjoint (f B₁) (f B₂))) :
    (l.foldr (fun B acc ↦ f B ∪ acc) ∅).card = (l.map (fun B ↦ (f B).card)).sum := by
  induction l with
  | nil => simp
  | cons B tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hpw
    have hdisj : Disjoint (f B) (tl.foldr (fun B' acc ↦ f B' ∪ acc) ∅) :=
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        let ⟨B', hB', hv'⟩ := (foldr_union_mem f tl v).mp hv₂
        Finset.disjoint_left.mp (hd B' hB') hv₁ hv'
    simp only [List.foldr_cons, Finset.card_union_of_disjoint hdisj, List.map_cons, List.sum_cons,
      ih htl]

/-- Additivity of row cardinalities across a brick sequence partition. -/
theorem IsBrickSeqPartition.sum_row_card {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) :
    (blocks.map (fun B ↦ B.row.card)).sum = T₀.row.card := by
  classical
  rw [← foldr_union_card Brick.row blocks (h.2.1.imp fun hh ↦ hh.1)]
  congr 1; ext y; rw [foldr_union_mem, h.2.2.1]

/-- Additivity of column cardinalities across a brick sequence partition. -/
theorem IsBrickSeqPartition.sum_col_card {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) :
    (blocks.map (fun B ↦ B.col.card)).sum = T₀.col.card := by
  classical
  rw [← foldr_union_card Brick.col blocks (h.2.1.imp fun hh ↦ hh.2)]
  congr 1; ext x; rw [foldr_union_mem, h.2.2.2]

private lemma sum_map_add {α : Type*} (f g : α → ℕ) (l : List α) :
    (l.map (fun x ↦ f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Additivity of `vcount` across a brick sequence partition. -/
theorem IsBrickSeqPartition.sum_vcount {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) :
    (blocks.map Brick.vcount).sum = T₀.vcount := by
  change (blocks.map (fun B ↦ B.row.card + B.col.card)).sum = T₀.row.card + T₀.col.card
  rw [sum_map_add, h.sum_row_card, h.sum_col_card]

/-- `IsBrickSeqPartition` is preserved by list permutations. -/
theorem IsBrickSeqPartition.perm {T₀ : Brick V} {blocks₁ blocks₂ : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks₁) (hp : blocks₁.Perm blocks₂) :
    IsBrickSeqPartition T₀ blocks₂ :=
  ⟨fun B hB ↦ h.1 B (hp.mem_iff.mpr hB),
   h.2.1.perm hp (fun hh ↦ ⟨hh.1.symm, hh.2.symm⟩),
   fun y ↦ (h.2.2.1 y).trans (exists_congr fun _ ↦ and_congr_left fun _ ↦ hp.mem_iff),
   fun x ↦ (h.2.2.2 x).trans (exists_congr fun _ ↦ and_congr_left fun _ ↦ hp.mem_iff)⟩

/-- Singleton brick sequence partition `[T₀]` of `T₀`. -/
theorem isBrickSeqPartition_singleton (T₀ : Brick V) : IsBrickSeqPartition T₀ [T₀] := by
  simp [IsBrickSeqPartition]

/-- Two-block partition `[vertAux T₀ V₀ hp, horizAux T₀ V₀ hp]` induced by a proper sub-brick. -/
theorem isBrickSeqPartition_pair_aux {T₀ V₀ : Brick V} (hp : IsProperBrick V₀ T₀) :
    IsBrickSeqPartition T₀ [vertAux T₀ V₀ hp, horizAux T₀ V₀ hp] := by
  classical
  refine ⟨?_, List.pairwise_pair.mpr ⟨?_, ?_⟩, fun y ↦ ?_, fun x ↦ ?_⟩
  · rintro B hB
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact isSubBrick_vertAux T₀ V₀ hp
    · rw [List.mem_singleton.mp hB']; exact isSubBrick_horizAux T₀ V₀ hp
  · simp only [vertAux_row, horizAux_row]; exact Finset.sdiff_disjoint
  · simp only [vertAux_col, horizAux_col]; exact Finset.disjoint_sdiff
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      vertAux_row, horizAux_row, Finset.mem_sdiff]
    exact ⟨fun hy ↦ if hyV : y ∈ V₀.row then Or.inr hyV else Or.inl ⟨hy, hyV⟩,
      fun h ↦ h.elim And.left fun hyV ↦ hp.1.subset hyV⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      vertAux_col, horizAux_col, Finset.mem_sdiff]
    exact ⟨fun hx ↦ if hxV : x ∈ V₀.col then Or.inl hxV else Or.inr ⟨hx, hxV⟩,
      fun h ↦ h.elim (fun hxV ↦ hp.2.subset hxV) And.left⟩

/-- Replacing a block `T` in a brick sequence partition `l₁ ++ T :: l₂` by a partition `sub` of `T`
yields a brick sequence partition `l₁ ++ sub ++ l₂` of `T₀`. -/
theorem IsBrickSeqPartition.replace {T₀ T : Brick V} {l₁ l₂ sub : List (Brick V)}
    (h₀ : IsBrickSeqPartition T₀ (l₁ ++ T :: l₂)) (hsub : IsBrickSeqPartition T sub) :
    IsBrickSeqPartition T₀ (l₁ ++ sub ++ l₂) := by
  have hTmem : T ∈ l₁ ++ T :: l₂ := List.mem_append_right l₁ List.mem_cons_self
  have hTsub : IsSubBrick T T₀ := h₀.1 T hTmem
  obtain ⟨hpw₁, hpw₂₃, hcross₁⟩ := List.pairwise_append.mp h₀.2.1
  obtain ⟨hTl₂, hpw₂⟩ := List.pairwise_cons.mp hpw₂₃
  refine ⟨fun B hB ↦ ?_, ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · rcases List.mem_append.mp hB with hB₁s | hB₂
    · exact (List.mem_append.mp hB₁s).elim (fun h₁ ↦ h₀.1 B (List.mem_append_left _ h₁))
        fun hs ↦ (hsub.1 B hs).trans hTsub
    · exact h₀.1 B (List.mem_append_right _ (List.mem_cons_of_mem T hB₂))
  · rw [List.append_assoc]
    refine List.pairwise_append.mpr ⟨hpw₁, List.pairwise_append.mpr ⟨hsub.2.1, hpw₂, ?_⟩, ?_⟩
    · exact fun B₁ h₁ B₂ h₂ ↦ ⟨(hTl₂ B₂ h₂).1.mono_left (hsub.1 B₁ h₁).1,
        (hTl₂ B₂ h₂).2.mono_left (hsub.1 B₁ h₁).2⟩
    · intro B₁ h₁ B₂ h₂
      refine (List.mem_append.mp h₂).elim (fun hs ↦ ?_)
        fun h₂' ↦ hcross₁ B₁ h₁ B₂ (List.mem_cons_of_mem T h₂')
      obtain ⟨hr, hc⟩ := hcross₁ B₁ h₁ T List.mem_cons_self
      exact ⟨hr.mono_right (hsub.1 B₂ hs).1, hc.mono_right (hsub.1 B₂ hs).2⟩
  · rw [h₀.2.2.1 y]
    refine ⟨fun ⟨B, hB, hy⟩ ↦ ?_, fun ⟨B, hB, hy⟩ ↦ ?_⟩
    · rcases List.mem_append.mp hB with h₁ | h₂'
      · exact ⟨B, List.mem_append_left _ (List.mem_append_left _ h₁), hy⟩
      · rcases List.mem_cons.mp h₂' with rfl | h₂
        · obtain ⟨B', hB', hy'⟩ := (hsub.2.2.1 y).mp hy
          exact ⟨B', List.mem_append_left _ (List.mem_append_right _ hB'), hy'⟩
        · exact ⟨B, List.mem_append_right _ h₂, hy⟩
    · rcases List.mem_append.mp hB with h₁s | h₂
      · exact (List.mem_append.mp h₁s).elim (fun h₁ ↦ ⟨B, List.mem_append_left _ h₁, hy⟩)
          fun hs ↦ ⟨T, hTmem, (hsub.1 B hs).1 hy⟩
      · exact ⟨B, List.mem_append_right _ (List.mem_cons_of_mem T h₂), hy⟩
  · rw [h₀.2.2.2 x]
    refine ⟨fun ⟨B, hB, hx⟩ ↦ ?_, fun ⟨B, hB, hx⟩ ↦ ?_⟩
    · rcases List.mem_append.mp hB with h₁ | h₂'
      · exact ⟨B, List.mem_append_left _ (List.mem_append_left _ h₁), hx⟩
      · rcases List.mem_cons.mp h₂' with rfl | h₂
        · obtain ⟨B', hB', hx'⟩ := (hsub.2.2.2 x).mp hx
          exact ⟨B', List.mem_append_left _ (List.mem_append_right _ hB'), hx'⟩
        · exact ⟨B, List.mem_append_right _ h₂, hx⟩
    · rcases List.mem_append.mp hB with h₁s | h₂
      · exact (List.mem_append.mp h₁s).elim (fun h₁ ↦ ⟨B, List.mem_append_left _ h₁, hx⟩)
          fun hs ↦ ⟨T, hTmem, (hsub.1 B hs).2 hx⟩
      · exact ⟨B, List.mem_append_right _ (List.mem_cons_of_mem T h₂), hx⟩

/-- Concatenating partitions of a two-block partition `[T₁, T₂]` of `T₀`. -/
theorem IsBrickSeqPartition.append_of_pair {T₀ T₁ T₂ : Brick V} {blocks₁ blocks₂ : List (Brick V)}
    (hp : IsBrickSeqPartition T₀ [T₁, T₂]) (h₁ : IsBrickSeqPartition T₁ blocks₁)
    (h₂ : IsBrickSeqPartition T₂ blocks₂) :
    IsBrickSeqPartition T₀ (blocks₁ ++ blocks₂) := by
  have hstep₁ : IsBrickSeqPartition T₀ (blocks₁ ++ [T₂]) := by
    simpa using hp.replace (l₁ := []) (l₂ := [T₂]) h₁
  simpa using hstep₁.replace (l₁ := blocks₁) (l₂ := []) h₂

/-- Reversing `blocks` and transposing every block yields a partition of `T₀.transpose`. -/
theorem IsBrickSeqPartition.reverse_map_transpose {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) :
    IsBrickSeqPartition T₀.transpose (blocks.reverse.map Brick.transpose) := by
  refine ⟨?_, ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · intro B hB; obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hB
    exact isSubBrick_transpose_iff.mpr (h.1 B' (List.mem_reverse.mp hB'))
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact h.2.1.imp fun ⟨hr, hc⟩ ↦ ⟨hc.symm, hr.symm⟩
  · simp only [Brick.transpose_row, h.2.2.2 y, List.mem_map, List.mem_reverse]
    exact ⟨fun ⟨B, hB, hy⟩ ↦ ⟨B.transpose, ⟨B, hB, rfl⟩, hy⟩,
      fun ⟨_, ⟨B, hB, rfl⟩, hy⟩ ↦ ⟨B, hB, hy⟩⟩
  · simp only [Brick.transpose_col, h.2.2.1 x, List.mem_map, List.mem_reverse]
    exact ⟨fun ⟨B, hB, hx⟩ ↦ ⟨B.transpose, ⟨B, hB, rfl⟩, hx⟩,
      fun ⟨_, ⟨B, hB, rfl⟩, hx⟩ ↦ ⟨B, hB, hx⟩⟩

/-- `IsBTF G T₀ blocks` states that `blocks` is a *block triangular form* (BTF) of `T₀` with
respect to `G`: an ordered brick partition of `T₀` with no dots in `(blocks[j]).row ×
(blocks[i]).col` whenever `i < j` (equivalently, in each block's vertical strip there are no dots
above the block, so all inter-block edges run forward from `(blocks[i]).row` to
`(blocks[j]).col`). -/
@[expose] def IsBTF (G : SimpleGraph V) (T₀ : Brick V) (blocks : List (Brick V)) : Prop :=
  IsBrickSeqPartition T₀ blocks ∧
    ∀ ⦃i j : Fin blocks.length⦄, i < j →
      ∀ x ∈ (blocks[i]).col, ∀ y ∈ (blocks[j]).row, ¬ G.Adj x y

theorem isBTF_def (G : SimpleGraph V) (T₀ : Brick V) (blocks : List (Brick V)) :
    IsBTF G T₀ blocks ↔
      IsBrickSeqPartition T₀ blocks ∧
        ∀ ⦃i j : Fin blocks.length⦄, i < j →
          ∀ x ∈ (blocks[i]).col, ∀ y ∈ (blocks[j]).row, ¬ G.Adj x y := Iff.rfl

@[grind =] theorem isBTF_iff {G : SimpleGraph V} {T₀ : Brick V} {blocks : List (Brick V)} :
    IsBTF G T₀ blocks ↔
      IsBrickSeqPartition T₀ blocks ∧
        ∀ ⦃i j : Fin blocks.length⦄, i < j →
          ∀ x ∈ (blocks[i]).col, ∀ y ∈ (blocks[j]).row, ¬ G.Adj x y := Iff.rfl

/-- `List.Pairwise` characterization of `IsBTF`. -/
theorem isBTF_iff_pairwise (G : SimpleGraph V) (T₀ : Brick V) (blocks : List (Brick V)) :
    IsBTF G T₀ blocks ↔
      IsBrickSeqPartition T₀ blocks ∧
        blocks.Pairwise (fun B₁ B₂ ↦ ∀ x ∈ B₁.col, ∀ y ∈ B₂.row, ¬ G.Adj x y) := by
  refine and_congr_right fun _ ↦ ?_
  rw [List.pairwise_iff_getElem]
  exact ⟨fun h i j hi hj hlt ↦ h (show (⟨i, hi⟩ : Fin blocks.length) < ⟨j, hj⟩ from hlt),
    fun h i j hlt ↦ h i.1 j.1 i.2 j.2 hlt⟩

/-- `IsBTF` depends only on `brickGraph G T₀`. -/
theorem isBTF_brickGraph_iff (G : SimpleGraph V) (T₀ : Brick V) (blocks : List (Brick V)) :
    IsBTF (brickGraph G T₀) T₀ blocks ↔ IsBTF G T₀ blocks := by
  refine and_congr_right fun hpart ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦
    forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ not_congr ?_
  have hx₀ := (hpart.isSubBrick (List.getElem_mem i.2)).2 hx
  have hy₀ := (hpart.isSubBrick (List.getElem_mem j.2)).1 hy
  rw [brickGraph_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl ⟨hx₀, hy₀⟩⟩⟩

/-- Forward-edge characterization of `IsBTF`: under `IsBipartiteBrick G T₀`, any edge of `G`
between `(blocks[i]).verts` and `(blocks[j]).verts` with `i < j` joins `(blocks[i]).row` to
`(blocks[j]).col`. -/
theorem IsBTF.mem_row_and_mem_col_of_adj {G : SimpleGraph V} {T₀ : Brick V}
    {blocks : List (Brick V)} (hbtf : IsBTF G T₀ blocks) (hbip : IsBipartiteBrick G T₀)
    {i j : Fin blocks.length} (hlt : i < j) {u v : V}
    (hu : u ∈ (blocks[i]).verts) (hv : v ∈ (blocks[j]).verts) (hadj : G.Adj u v) :
    u ∈ (blocks[i]).row ∧ v ∈ (blocks[j]).col := by
  have hsub₁ := hbtf.1.isSubBrick (List.getElem_mem i.2)
  have hsub₂ := hbtf.1.isSubBrick (List.getElem_mem j.2)
  rcases hbip (hsub₁.verts_subset hu) (hsub₂.verts_subset hv) hadj with ⟨huC₀, hvR₀⟩ | ⟨huR₀, hvC₀⟩
  · have huC : u ∈ (blocks[i]).col := (Brick.mem_verts.mp hu).elim id
      fun huR ↦ (T₀.notMem_row_of_mem_col huC₀ (hsub₁.1 huR)).elim
    have hvR : v ∈ (blocks[j]).row := (Brick.mem_verts.mp hv).elim
      (fun hvC ↦ (T₀.notMem_row_of_mem_col (hsub₂.2 hvC) hvR₀).elim) id
    exact (hbtf.2 hlt u huC v hvR hadj).elim
  · exact ⟨(Brick.mem_verts.mp hu).elim
        (fun huC ↦ (T₀.notMem_row_of_mem_col (hsub₁.2 huC) huR₀).elim) id,
      (Brick.mem_verts.mp hv).elim id
        fun hvR ↦ (T₀.notMem_row_of_mem_col hvC₀ (hsub₂.1 hvR)).elim⟩

/-- Every single brick `[T₀]` forms a trivial BTF of `T₀`. -/
theorem isBTF_singleton (G : SimpleGraph V) (T₀ : Brick V) : IsBTF G T₀ [T₀] :=
  (isBTF_iff_pairwise G T₀ [T₀]).mpr ⟨isBrickSeqPartition_singleton T₀, List.pairwise_singleton _ _⟩

/-- For any hole `V₀` in `T₀`, `[vertAux T₀ V₀ hV₀.1, horizAux T₀ V₀ hV₀.1]` is a BTF of `T₀`. -/
theorem isBTF_pair_aux {G : SimpleGraph V} {T₀ V₀ : Brick V} (hV₀ : IsHole G T₀ V₀) :
    IsBTF G T₀ [vertAux T₀ V₀ hV₀.1, horizAux T₀ V₀ hV₀.1] :=
  (isBTF_iff_pairwise G T₀ _).mpr ⟨isBrickSeqPartition_pair_aux hV₀.1,
    List.pairwise_pair.mpr fun x hx y hy ↦ hV₀.2 x hx y hy⟩

/-- In-place BTF refinement: replacing a block `T` in a BTF `l₁ ++ T :: l₂` of `T₀` by a BTF `sub`
of `T` preserves `IsBTF G T₀`. -/
theorem IsBTF.replace {G : SimpleGraph V} {T₀ T : Brick V} {l₁ l₂ sub : List (Brick V)}
    (h₀ : IsBTF G T₀ (l₁ ++ T :: l₂)) (hsub : IsBTF G T sub) :
    IsBTF G T₀ (l₁ ++ sub ++ l₂) := by
  rw [isBTF_iff_pairwise] at h₀ hsub ⊢
  obtain ⟨hpw₁, hpw₂₃, hcross₁⟩ := List.pairwise_append.mp h₀.2
  obtain ⟨hTl₂, hpw₂⟩ := List.pairwise_cons.mp hpw₂₃
  refine ⟨h₀.1.replace hsub.1, ?_⟩
  rw [List.append_assoc]
  refine List.pairwise_append.mpr ⟨hpw₁, List.pairwise_append.mpr ⟨hsub.2, hpw₂, ?_⟩, ?_⟩
  · exact fun B₁ h₁ B₂ h₂ x hx y hy ↦ hTl₂ B₂ h₂ x ((hsub.1.1 B₁ h₁).2 hx) y hy
  · intro B₁ h₁ B₂ h₂ x hx y hy
    exact (List.mem_append.mp h₂).elim
      (fun hs ↦ hcross₁ B₁ h₁ T List.mem_cons_self x hx y ((hsub.1.1 B₂ hs).1 hy))
      fun h₂' ↦ hcross₁ B₁ h₁ B₂ (List.mem_cons_of_mem T h₂') x hx y hy

/-- Concatenating BTF decompositions of a two-block BTF `[T₁, T₂]` of `T₀`. -/
theorem IsBTF.append_of_pair {G : SimpleGraph V} {T₀ T₁ T₂ : Brick V}
    {blocks₁ blocks₂ : List (Brick V)}
    (hp : IsBTF G T₀ [T₁, T₂]) (h₁ : IsBTF G T₁ blocks₁) (h₂ : IsBTF G T₂ blocks₂) :
    IsBTF G T₀ (blocks₁ ++ blocks₂) := by
  have hstep₁ : IsBTF G T₀ (blocks₁ ++ [T₂]) := by
    simpa using hp.replace (l₁ := []) (l₂ := [T₂]) h₁
  simpa using hstep₁.replace (l₁ := blocks₁) (l₂ := []) h₂

/-- Concatenating BTF decompositions of `vertAux` and `horizAux` of any hole `V₀` in `T₀` yields a
BTF decomposition of `T₀`. -/
theorem IsBTF.append_aux {G : SimpleGraph V} {T₀ V₀ : Brick V} (hV₀ : IsHole G T₀ V₀)
    {blocks₁ blocks₂ : List (Brick V)}
    (h₁ : IsBTF G (vertAux T₀ V₀ hV₀.1) blocks₁)
    (h₂ : IsBTF G (horizAux T₀ V₀ hV₀.1) blocks₂) :
    IsBTF G T₀ (blocks₁ ++ blocks₂) :=
  (isBTF_pair_aux hV₀).append_of_pair h₁ h₂

/-- Reverse-transpose duality for `IsBTF`: reversing `blocks` and transposing every block yields a
BTF of `T₀.transpose`. -/
theorem IsBTF.reverse_map_transpose {G : SimpleGraph V} {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBTF G T₀ blocks) :
    IsBTF G T₀.transpose (blocks.reverse.map Brick.transpose) := by
  rw [isBTF_iff_pairwise] at h ⊢
  refine ⟨h.1.reverse_map_transpose, ?_⟩
  rw [List.pairwise_map, List.pairwise_reverse]
  exact h.2.imp fun hno x hx y hy hadj ↦ hno y hy x hx hadj.symm

theorem isBTF_reverse_map_transpose_iff (G : SimpleGraph V) (T₀ : Brick V)
    (blocks : List (Brick V)) :
    IsBTF G T₀.transpose (blocks.reverse.map Brick.transpose) ↔ IsBTF G T₀ blocks := by
  refine ⟨fun h ↦ ?_, IsBTF.reverse_map_transpose⟩
  simpa [List.map_reverse, List.map_map, Function.comp_def] using h.reverse_map_transpose

/-- Every split `l₁ ++ l₂` of a BTF `IsBTF G T₀ (l₁ ++ l₂)` into nonempty prefix `l₁` and nonempty
suffix `l₂` induces a hole `(T₀.row \ R₁) × C₁` (`= R₂ × C₁`) in `T₀`. -/
theorem IsBTF.split_hole [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    {l₁ l₂ : List (Brick V)} (hbtf : IsBTF G T₀ (l₁ ++ l₂))
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    let R₁ := l₁.foldr (fun B acc ↦ B.row ∪ acc) ∅
    let C₁ := l₁.foldr (fun B acc ↦ B.col ∪ acc) ∅
    let R₂ := l₂.foldr (fun B acc ↦ B.row ∪ acc) ∅
    T₀.row \ R₁ = R₂ ∧
      (T₀.row \ R₁).Nonempty ∧ C₁.Nonempty ∧
      ∀ hR : (T₀.row \ R₁).Nonempty, ∀ hC : C₁.Nonempty,
        ∀ hd : Disjoint C₁ (T₀.row \ R₁),
        IsHole G T₀ ⟨T₀.row \ R₁, C₁, hR, hC, hd⟩ := by
  dsimp only
  let R₁ := l₁.foldr (fun B acc ↦ B.row ∪ acc) ∅
  let C₁ := l₁.foldr (fun B acc ↦ B.col ∪ acc) ∅
  let R₂ := l₂.foldr (fun B acc ↦ B.row ∪ acc) ∅
  obtain ⟨hpart, hpw⟩ := (isBTF_iff_pairwise G T₀ (l₁ ++ l₂)).mp hbtf
  obtain ⟨_, _, hcross⟩ := List.pairwise_append.mp hpw
  have hC₁_sub : C₁ ⊆ T₀.col := fun x hx ↦
    let ⟨B, hB, hxB⟩ := (foldr_union_mem Brick.col l₁ x).mp hx
    (hpart.isSubBrick (List.mem_append_left _ hB)).2 hxB
  have hsdiff : T₀.row \ R₁ = R₂ := by
    ext y
    rw [Finset.mem_sdiff, foldr_union_mem, foldr_union_mem, hpart.2.2.1 y]
    simp only [List.mem_append]
    refine ⟨fun ⟨⟨B, hB, hyB⟩, hn₁⟩ ↦
        hB.elim (fun h₁ ↦ (hn₁ ⟨B, h₁, hyB⟩).elim) fun h₂ ↦ ⟨B, h₂, hyB⟩,
      fun ⟨B, h₂, hyB⟩ ↦ ⟨⟨B, Or.inr h₂, hyB⟩, fun ⟨B', h₁, hyB'⟩ ↦ ?_⟩⟩
    obtain ⟨_, _, hpw_cross⟩ := List.pairwise_append.mp hpart.2.1
    exact Finset.disjoint_left.mp (hpw_cross B' h₁ B h₂).1 hyB' hyB
  let B₁₀ := l₁.head hl₁; have hB₁₀ : B₁₀ ∈ l₁ := List.head_mem hl₁
  let B₂₀ := l₂.head hl₂; have hB₂₀ : B₂₀ ∈ l₂ := List.head_mem hl₂
  obtain ⟨y₁, hy₁⟩ := B₁₀.row_nonempty; obtain ⟨x₁, hx₁⟩ := B₁₀.col_nonempty
  obtain ⟨y₂, hy₂⟩ := B₂₀.row_nonempty; obtain ⟨x₂, hx₂⟩ := B₂₀.col_nonempty
  have hR₂_ne : R₂.Nonempty := ⟨y₂, (foldr_union_mem Brick.row l₂ y₂).mpr ⟨B₂₀, hB₂₀, hy₂⟩⟩
  have hC₁_ne : C₁.Nonempty := ⟨x₁, (foldr_union_mem Brick.col l₁ x₁).mpr ⟨B₁₀, hB₁₀, hx₁⟩⟩
  refine ⟨hsdiff, hsdiff.symm ▸ hR₂_ne, hC₁_ne, fun hR hC hd ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
      ⟨y₁, (hpart.isSubBrick (List.mem_append_left _ hB₁₀)).1 hy₁,
        Finset.notMem_sdiff_of_mem_right ((foldr_union_mem Brick.row l₁ y₁).mpr ⟨B₁₀, hB₁₀, hy₁⟩)⟩
  · refine (Finset.ssubset_iff_of_subset hC₁_sub).mpr
      ⟨x₂, (hpart.isSubBrick (List.mem_append_right _ hB₂₀)).2 hx₂, fun hxC₁ ↦ ?_⟩
    obtain ⟨B', hB', hxB'⟩ := (foldr_union_mem Brick.col l₁ x₂).mp hxC₁
    obtain ⟨_, _, hpw_cross⟩ := List.pairwise_append.mp hpart.2.1
    exact Finset.disjoint_left.mp (hpw_cross B' hB' B₂₀ hB₂₀).2 hxB' hx₂
  · intro x hx y hy hadj
    change y ∈ T₀.row \ R₁ at hy; rw [hsdiff] at hy
    obtain ⟨B₁, hB₁, hxB₁⟩ := (foldr_union_mem Brick.col l₁ x).mp hx
    obtain ⟨B₂, hB₂, hyB₂⟩ := (foldr_union_mem Brick.row l₂ y).mp hy
    exact hcross B₁ hB₁ B₂ hB₂ x hxB₁ y hyB₂ hadj

private lemma exists_ordered_partition_equiv {α : Type*} {A : Finset α} (parts : List (Finset α))
    (hsub : ∀ S ∈ parts, S ⊆ A) (hpw : parts.Pairwise Disjoint)
    (hcov : ∀ a, a ∈ A ↔ ∃ S ∈ parts, a ∈ S) :
    ∃ e : Fin A.card ≃ A, ∀ k : Fin parts.length,
      let offset := ((parts.take k.1).map Finset.card).sum
      offset + (parts[k]).card ≤ A.card ∧
        ∀ i : Fin A.card, (e i).1 ∈ parts[k] ↔ offset ≤ i.1 ∧ i.1 < offset + (parts[k]).card := by
  classical
  induction parts generalizing A with
  | nil =>
    have hemp : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      let ⟨_, hmem, _⟩ := (hcov a).mp ha; List.not_mem_nil hmem
    subst hemp
    exact ⟨(finCongr (Fintype.card_coe (∅ : Finset α)).symm).trans (Fintype.equivFin _).symm,
      fun k ↦ Fin.elim0 k⟩
  | cons S tl ih =>
    obtain ⟨hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have hSA : S ⊆ A := hsub S List.mem_cons_self
    let A' : Finset α := A \ S
    have hsub' : ∀ T ∈ tl, T ⊆ A' := fun T hT a ha ↦
      Finset.mem_sdiff.mpr ⟨hsub T (List.mem_cons_of_mem S hT) ha,
        Finset.disjoint_right.mp (hd T hT) ha⟩
    have hcov' : ∀ a, a ∈ A' ↔ ∃ T ∈ tl, a ∈ T := fun a ↦ by
      simp only [A', Finset.mem_sdiff, hcov a, List.mem_cons, exists_eq_or_imp]
      exact ⟨fun ⟨h, hnS⟩ ↦ h.elim (fun hS ↦ (hnS hS).elim) id,
        fun ⟨T, hT, haT⟩ ↦ ⟨Or.inr ⟨T, hT, haT⟩, Finset.disjoint_right.mp (hd T hT) haT⟩⟩
    obtain ⟨e', he'⟩ := ih hsub' hpw_tl hcov'
    have hcard : S.card + A'.card = A.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSA]
    let eS : Fin S.card ≃ S := (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm
    let eSum : Fin S.card ⊕ Fin A'.card ≃ A :=
      { toFun := Sum.elim (fun i ↦ ⟨(eS i).1, hSA (eS i).2⟩)
          (fun j ↦ ⟨(e' j).1, (Finset.mem_sdiff.mp (e' j).2).1⟩)
        invFun := fun a ↦ if haS : a.1 ∈ S then Sum.inl (eS.symm ⟨a.1, haS⟩)
          else Sum.inr (e'.symm ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haS⟩⟩)
        left_inv := by
          rintro (i | j)
          · simp [(eS i).2]
          · have hnj : (e' j).1 ∉ S := (Finset.mem_sdiff.mp (e' j).2).2
            simp [hnj]
        right_inv := fun a ↦ by by_cases haS : a.1 ∈ S <;> simp [haS] }
    let e : Fin A.card ≃ A := ((finCongr hcard.symm).trans finSumFinEquiv.symm).trans eSum
    refine ⟨e, fun k ↦ ?_⟩
    rcases k with ⟨_ | k', hk⟩
    · refine ⟨by simp; omega, fun i ↦ ?_⟩
      let i' : Fin (S.card + A'.card) := finCongr hcard.symm i
      change (eSum (finSumFinEquiv.symm i')).1 ∈ S ↔ 0 ≤ i.1 ∧ i.1 < 0 + S.card
      rcases hsum : finSumFinEquiv.symm i' with x | y
      · have hval : x.1 = i.1 := by
          simpa [finSumFinEquiv_apply_left, i'] using
            congrArg Fin.val (show finSumFinEquiv (Sum.inl x) = i' by simp [← hsum])
        simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inl, (eS x).2, true_iff]; omega
      · have hval : S.card + y.1 = i.1 := by
          simpa [finSumFinEquiv_apply_right, i'] using
            congrArg Fin.val (show finSumFinEquiv (Sum.inr y) = i' by simp [← hsum])
        simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr, (Finset.mem_sdiff.mp (e' y).2).2,
          false_iff]; omega
    · have hk' : k' < tl.length := by simp at hk; omega
      obtain ⟨hbound', hiff'⟩ := he' ⟨k', hk'⟩
      refine ⟨by simp at hbound' ⊢; omega, fun i ↦ ?_⟩
      let i' : Fin (S.card + A'.card) := finCongr hcard.symm i
      let off' := ((tl.take k').map Finset.card).sum
      change (eSum (finSumFinEquiv.symm i')).1 ∈ tl[k'] ↔
        S.card + off' ≤ i.1 ∧ i.1 < S.card + off' + (tl[k']).card
      rcases hsum : finSumFinEquiv.symm i' with x | y
      · have hval : x.1 = i.1 := by
          simpa [finSumFinEquiv_apply_left, i'] using
            congrArg Fin.val (show finSumFinEquiv (Sum.inl x) = i' by simp [← hsum])
        have hnot : (eS x).1 ∉ tl[k'] :=
          Finset.disjoint_left.mp (hd tl[k'] (List.getElem_mem hk')) (eS x).2
        simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inl, hnot, false_iff]; omega
      · have hval : S.card + y.1 = i.1 := by
          simpa [finSumFinEquiv_apply_right, i'] using
            congrArg Fin.val (show finSumFinEquiv (Sum.inr y) = i' by simp [← hsum])
        have hy_iff := hiff' y
        simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr]
        change (e' y).1 ∈ tl[k'] ↔ off' ≤ y.1 ∧ y.1 < off' + (tl[k']).card at hy_iff
        rw [hy_iff]; omega

/-- Every brick sequence partition `blocks` of `T₀` admits a single `OrderedGrid T₀` (an isotope
of every ordering of `T₀`, with columns ordered along `blocks` and rows ordered along
`blocks.reverse`) in which every block `B ∈ blocks` is visible. -/
theorem IsBrickSeqPartition.exists_orderedGrid_visible {T₀ : Brick V} {blocks : List (Brick V)}
    (h : IsBrickSeqPartition T₀ blocks) :
    ∃ g : OrderedGrid T₀,
      (∀ B ∈ blocks, IsVisible g B) ∧ ∀ g₀ : OrderedGrid T₀, IsIsotope g₀ g := by
  have hrev_sub : ∀ S ∈ (blocks.reverse.map Brick.row), S ⊆ T₀.row := fun S hS ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hS; exact (h.isSubBrick (List.mem_reverse.mp hB)).1
  have hrev_pw : (blocks.reverse.map Brick.row).Pairwise Disjoint := by
    rw [List.pairwise_map, List.pairwise_reverse]; exact h.2.1.imp fun hh ↦ hh.1.symm
  have hrev_cov : ∀ y, y ∈ T₀.row ↔ ∃ S ∈ (blocks.reverse.map Brick.row), y ∈ S := fun y ↦ by
    simp only [h.2.2.1 y, List.mem_map, List.mem_reverse]
    exact ⟨fun ⟨B, hB, hy⟩ ↦ ⟨B.row, ⟨B, hB, rfl⟩, hy⟩, fun ⟨_, ⟨B, hB, rfl⟩, hy⟩ ↦ ⟨B, hB, hy⟩⟩
  have hcol_sub : ∀ S ∈ (blocks.map Brick.col), S ⊆ T₀.col := fun S hS ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hS; exact (h.isSubBrick hB).2
  have hcol_pw : (blocks.map Brick.col).Pairwise Disjoint := by
    rw [List.pairwise_map]; exact h.2.1.imp fun hh ↦ hh.2
  have hcol_cov : ∀ x, x ∈ T₀.col ↔ ∃ S ∈ (blocks.map Brick.col), x ∈ S := fun x ↦ by
    simp only [h.2.2.2 x, List.mem_map]
    exact ⟨fun ⟨B, hB, hx⟩ ↦ ⟨B.col, ⟨B, hB, rfl⟩, hx⟩, fun ⟨_, ⟨B, hB, rfl⟩, hx⟩ ↦ ⟨B, hB, hx⟩⟩
  obtain ⟨eR, heR⟩ := exists_ordered_partition_equiv _ hrev_sub hrev_pw hrev_cov
  obtain ⟨eC, heC⟩ := exists_ordered_partition_equiv _ hcol_sub hcol_pw hcol_cov
  refine ⟨⟨eR, eC⟩, fun B hB ↦ ?_, fun g₀ ↦ isIsotope_of_orderedGrid g₀ ⟨eR, eC⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
  let kr : Fin (blocks.reverse.map Brick.row).length := ⟨blocks.length - 1 - k, by simp; omega⟩
  let kc : Fin (blocks.map Brick.col).length := ⟨k, by simp [hk]⟩
  obtain ⟨hbR, hiR⟩ := heR kr; obtain ⟨hbC, hjC⟩ := heC kc
  have hidx : blocks.length - 1 - (blocks.length - 1 - k) = k := by omega
  have hgetR : (blocks.reverse.map Brick.row)[kr] = (blocks[k]).row := by
    simp [kr, List.getElem_reverse, hidx]
  have hgetC : (blocks.map Brick.col)[kc] = (blocks[k]).col := by simp [kc]
  exact ⟨⟨_, hgetR ▸ hbR, fun i ↦ hgetR ▸ hiR i⟩, ⟨_, hgetC ▸ hbC, fun j ↦ hgetC ▸ hjC j⟩⟩

end BlockTriangularForm

section BTFDecomp

variable {V : Type*}

/-- A *maximum-hole oracle* $\mathcal{A}$ for a graph `G` selects a maximum hole of `T` whenever
`T` contains at least one hole, and returns `none` otherwise. -/
structure MaxHoleAlg (G : SimpleGraph V) where
  /-- Selects `some ⟨V₀, hmh⟩` when `T` has a hole, and `none` when `T` is hole-free. -/
  choose : ∀ T : Brick V, Option {V₀ : Brick V // IsMaxHole G T V₀}
  /-- `choose T` is `some` if and only if `T` contains at least one hole. -/
  choose_some_iff : ∀ T : Brick V, (choose T).isSome ↔ ∃ V₀ : Brick V, IsHole G T V₀

/-- Canonical classical maximum-hole oracle, choosing a maximum hole via `exists_isMaxHole` whenever
a hole exists. -/
@[expose] noncomputable def classicalMaxHoleAlg (G : SimpleGraph V) : MaxHoleAlg G where
  choose T := by
    classical
    exact if h : ∃ V₀ : Brick V, IsHole G T V₀ then
      some ⟨(exists_isMaxHole h).choose, (exists_isMaxHole h).choose_spec⟩
    else none
  choose_some_iff T := by
    classical
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false Bool.false_ne_true h

/-- Corresponding MPIS output of a `MaxHoleAlg`, obtained via `mpisEquivMaxHole`. -/
noncomputable def MaxHoleAlg.chooseMPIS {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    (T : Brick V) : Option {F : Finset V // IsMaxProperIndepSet G T F} :=
  (𝒜.choose T).map (mpisEquivMaxHole G T).symm

/-- Transpose of a `MaxHoleAlg`, querying `𝒜` on `T.transpose` and transposing the resulting
maximum hole. -/
def MaxHoleAlg.transpose {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) : MaxHoleAlg G where
  choose T := (𝒜.choose T.transpose).map fun ⟨V₀, hmh⟩ ↦
    ⟨V₀.transpose, (isMaxHole_transpose_iff G T V₀.transpose).mp
      (by simpa only [Brick.transpose_transpose] using hmh)⟩
  choose_some_iff T := by
    rw [Option.isSome_map, 𝒜.choose_some_iff]
    exact ⟨fun ⟨V₀, hV₀⟩ ↦ ⟨V₀.transpose, (isHole_transpose_iff G T V₀.transpose).mp
        (by simpa only [Brick.transpose_transpose] using hV₀)⟩,
      fun ⟨V₀, hV₀⟩ ↦ ⟨V₀.transpose, (isHole_transpose_iff G T V₀).mpr hV₀⟩⟩

/-- When `𝒜.choose T = none`, `T` contains no holes and is therefore excessive. -/
theorem MaxHoleAlg.isExcessive_of_choose_eq_none {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T : Brick V} (hnone : 𝒜.choose T = none) : IsExcessive G T := by
  have hno : ¬ ∃ V₀, IsHole G T V₀ := fun hex ↦ by
    have hs := (𝒜.choose_some_iff T).mpr hex; rw [hnone] at hs; simp at hs
  have h0 := (alphaP_eq_zero_iff G T).mpr hno
  have hpos := T.long_pos
  rw [isExcessive_iff, characteristic_def, h0]; omega

/-- Stopping-condition characterization: `T` is excessive iff `𝒜.choose T = none` or the returned
maximum hole has `vcount < T.long`. -/
theorem MaxHoleAlg.isExcessive_iff_choose {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    (T : Brick V) :
    IsExcessive G T ↔
      match 𝒜.choose T with
      | none => True
      | some V₀ => V₀.1.vcount < T.long := by
  cases h : 𝒜.choose T with
  | none => exact ⟨fun _ ↦ trivial, fun _ ↦ 𝒜.isExcessive_of_choose_eq_none h⟩
  | some V₀ =>
    have hv := V₀.2.vcount_eq_alphaP
    rw [isExcessive_iff, characteristic_def, ← hv]; omega

/-- Every non-excessive brick `T` yields `𝒜.choose T = some ⟨V₀, hmh⟩` with `T.long ≤ V₀.vcount`.
-/
theorem MaxHoleAlg.exists_choose_of_not_isExcessive {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T : Brick V} (hne : ¬ IsExcessive G T) :
    ∃ V₀ : {V₀ : Brick V // IsMaxHole G T V₀},
      𝒜.choose T = some V₀ ∧ T.long ≤ V₀.1.vcount := by
  obtain ⟨W, hW⟩ := exists_isMaxHole_of_not_isExcessive hne
  obtain ⟨V₀, hchoose⟩ := Option.isSome_iff_exists.mp ((𝒜.choose_some_iff T).mpr ⟨W, hW.1⟩)
  have hstop := mt (𝒜.isExcessive_iff_choose T).mpr hne
  rw [hchoose] at hstop; exact ⟨V₀, hchoose, by omega⟩

/-- Strict `vcount` decrease on the vertical auxiliary brick of any proper sub-brick. -/
theorem vertAux_vcount_lt (T₀ V₀ : Brick V) (hp : IsProperBrick V₀ T₀) :
    (vertAux T₀ V₀ hp).vcount < T₀.vcount := by
  have := V₀.row_card_pos; have := Finset.card_lt_card hp.1; have := Finset.card_lt_card hp.2
  rw [vertAux_vcount, Brick.vcount_def]; omega

/-- Strict `vcount` decrease on the horizontal auxiliary brick of any proper sub-brick. -/
theorem horizAux_vcount_lt (T₀ V₀ : Brick V) (hp : IsProperBrick V₀ T₀) :
    (horizAux T₀ V₀ hp).vcount < T₀.vcount := by
  have := V₀.col_card_pos; have := Finset.card_lt_card hp.1; have := Finset.card_lt_card hp.2
  rw [horizAux_vcount, Brick.vcount_def]; omega

/-- Exact `vcount` conservation across `vertAux` and `horizAux`. -/
theorem vertAux_vcount_add_horizAux_vcount (T₀ V₀ : Brick V) (hp : IsProperBrick V₀ T₀) :
    (vertAux T₀ V₀ hp).vcount + (horizAux T₀ V₀ hp).vcount = T₀.vcount := by
  have := Finset.card_lt_card hp.1; have := Finset.card_lt_card hp.2
  rw [vertAux_vcount, horizAux_vcount, Brick.vcount_def]; omega

/-- MPIS-driven `BTF_decomp` recursion with respect to a maximum-hole oracle `𝒜`: returns `[T]` if
`T` is excessive (`vcount(V₀) < long(T)` or hole-free), and otherwise recursively concatenates the
decompositions of `vertAux T V₀` and `horizAux T V₀`. -/
@[expose] noncomputable def btfDecompWith (G : SimpleGraph V) (𝒜 : MaxHoleAlg G) (T : Brick V) :
    List (Brick V) :=
  match 𝒜.choose T with
  | none => [T]
  | some ⟨V₀, hmh⟩ =>
    if V₀.vcount < T.long then [T]
    else btfDecompWith G 𝒜 (vertAux T V₀ hmh.1.1) ++ btfDecompWith G 𝒜 (horizAux T V₀ hmh.1.1)
termination_by T.vcount
decreasing_by
  · exact vertAux_vcount_lt T V₀ hmh.1.1
  · exact horizAux_vcount_lt T V₀ hmh.1.1

/-- Canonical MPIS-driven `BTF_decomp` using `classicalMaxHoleAlg G`. -/
@[expose] noncomputable def btfDecomp (G : SimpleGraph V) (T : Brick V) : List (Brick V) :=
  btfDecompWith G (classicalMaxHoleAlg G) T

theorem btfDecomp_def (G : SimpleGraph V) (T : Brick V) :
    btfDecomp G T = btfDecompWith G (classicalMaxHoleAlg G) T := rfl

/-- Total number of recursive calls (oracle invocations) performed by `btfDecompWith G 𝒜 T`. -/
noncomputable def btfDecompSteps (G : SimpleGraph V) (𝒜 : MaxHoleAlg G) (T : Brick V) : ℕ :=
  match 𝒜.choose T with
  | none => 1
  | some ⟨V₀, hmh⟩ =>
    if V₀.vcount < T.long then 1
    else
      1 + btfDecompSteps G 𝒜 (vertAux T V₀ hmh.1.1) + btfDecompSteps G 𝒜 (horizAux T V₀ hmh.1.1)
termination_by T.vcount
decreasing_by
  · exact vertAux_vcount_lt T V₀ hmh.1.1
  · exact horizAux_vcount_lt T V₀ hmh.1.1

/-- Unfolding of `btfDecompWith` on an excessive brick: stops immediately and returns `[T]`. -/
theorem btfDecompWith_of_isExcessive {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) {T : Brick V}
    (hexc : IsExcessive G T) : btfDecompWith G 𝒜 T = [T] := by
  have hstop := (𝒜.isExcessive_iff_choose T).mp hexc
  rw [btfDecompWith]
  cases h : 𝒜.choose T with
  | none => rfl
  | some V₀ => rw [h] at hstop; exact ite_eq_left_iff.mpr fun hn ↦ (hn hstop).elim

theorem btfDecomp_of_isExcessive {G : SimpleGraph V} {T : Brick V} (hexc : IsExcessive G T) :
    btfDecomp G T = [T] := btfDecompWith_of_isExcessive (classicalMaxHoleAlg G) hexc

/-- Unfolding of `btfDecompWith` on a non-excessive brick when `𝒜.choose T = some ⟨V₀, hmh⟩`. -/
theorem btfDecompWith_eq_append_of_choose_eq_some {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T V₀ : Brick V} {hmh : IsMaxHole G T V₀} (hne : ¬ IsExcessive G T)
    (hchoose : 𝒜.choose T = some ⟨V₀, hmh⟩) :
    btfDecompWith G 𝒜 T =
      btfDecompWith G 𝒜 (vertAux T V₀ hmh.1.1) ++ btfDecompWith G 𝒜 (horizAux T V₀ hmh.1.1) := by
  have hstop := mt (𝒜.isExcessive_iff_choose T).mpr hne
  rw [hchoose] at hstop; rw [btfDecompWith, hchoose]
  exact ite_eq_right_iff.mpr fun hlt ↦ (hstop hlt).elim

/-- Extracts the maximum hole returned by `𝒜` on a non-excessive brick `T`. -/
@[expose] def MaxHoleAlg.getOfNotExcessive {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) {T : Brick V}
    (hne : ¬ IsExcessive G T) : {V₀ : Brick V // IsMaxHole G T V₀} :=
  (𝒜.choose T).get ((𝒜.choose_some_iff T).mpr
    (let ⟨V₀, hmh⟩ := exists_isMaxHole_of_not_isExcessive hne; ⟨V₀, hmh.1⟩))

@[simp] theorem MaxHoleAlg.choose_eq_some_getOfNotExcessive {G : SimpleGraph V}
    (𝒜 : MaxHoleAlg G) {T : Brick V} (hne : ¬ IsExcessive G T) :
    𝒜.choose T = some (𝒜.getOfNotExcessive hne) := (Option.some_get _).symm

/-- Unfolding of `btfDecompWith` on a non-excessive brick in terms of `𝒜.getOfNotExcessive`. -/
theorem btfDecompWith_of_not_isExcessive {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) {T : Brick V}
    (hne : ¬ IsExcessive G T) :
    let V₀ := 𝒜.getOfNotExcessive hne
    btfDecompWith G 𝒜 T =
      btfDecompWith G 𝒜 (vertAux T V₀.1 V₀.2.1.1) ++
        btfDecompWith G 𝒜 (horizAux T V₀.1 V₀.2.1.1) :=
  btfDecompWith_eq_append_of_choose_eq_some 𝒜 hne (𝒜.choose_eq_some_getOfNotExcessive hne)

/-- Unfolding of `btfDecompSteps` on an excessive brick. -/
theorem btfDecompSteps_of_isExcessive {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) {T : Brick V}
    (hexc : IsExcessive G T) : btfDecompSteps G 𝒜 T = 1 := by
  have hstop := (𝒜.isExcessive_iff_choose T).mp hexc
  rw [btfDecompSteps]
  cases h : 𝒜.choose T with
  | none => rfl
  | some V₀ => rw [h] at hstop; exact ite_eq_left_iff.mpr fun hn ↦ (hn hstop).elim

/-- Unfolding of `btfDecompSteps` on a non-excessive brick when `𝒜.choose T = some ⟨V₀, hmh⟩`. -/
theorem btfDecompSteps_eq_of_choose_eq_some {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T V₀ : Brick V} {hmh : IsMaxHole G T V₀} (hne : ¬ IsExcessive G T)
    (hchoose : 𝒜.choose T = some ⟨V₀, hmh⟩) :
    btfDecompSteps G 𝒜 T =
      1 + btfDecompSteps G 𝒜 (vertAux T V₀ hmh.1.1) +
        btfDecompSteps G 𝒜 (horizAux T V₀ hmh.1.1) := by
  have hstop := mt (𝒜.isExcessive_iff_choose T).mpr hne
  rw [hchoose] at hstop; rw [btfDecompSteps, hchoose]
  exact ite_eq_right_iff.mpr fun hlt ↦ (hstop hlt).elim

/-- `btfDecompWith G 𝒜 T` is always nonempty (`≠ []`). -/
theorem btfDecompWith_ne_nil (G : SimpleGraph V) (𝒜 : MaxHoleAlg G) (T : Brick V) :
    btfDecompWith G 𝒜 T ≠ [] := by
  by_cases hexc : IsExcessive G T
  · rw [btfDecompWith_of_isExcessive 𝒜 hexc]; simp
  · obtain ⟨⟨V₀, hmh⟩, hchoose, _⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    rw [btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose]
    exact List.append_ne_nil_of_left_ne_nil (btfDecompWith_ne_nil G 𝒜 (vertAux T V₀ hmh.1.1)) _
termination_by T.vcount
decreasing_by exact vertAux_vcount_lt T V₀ hmh.1.1

/-- `btfDecompWith G 𝒜 T` has positive length (contains at least one block). -/
theorem btfDecompWith_nonempty (G : SimpleGraph V) (𝒜 : MaxHoleAlg G) (T : Brick V) :
    0 < (btfDecompWith G 𝒜 T).length :=
  List.length_pos_of_ne_nil (btfDecompWith_ne_nil G 𝒜 T)

/-- Exact binary-tree relation `btfDecompSteps = 2 * length - 1` and strict step bound
`btfDecompSteps G 𝒜 T ≤ T.vcount - 1`. -/
theorem btfDecompSteps_eq_and_le_vcount_sub_one (G : SimpleGraph V) (𝒜 : MaxHoleAlg G)
    (T : Brick V) :
    btfDecompSteps G 𝒜 T = 2 * (btfDecompWith G 𝒜 T).length - 1 ∧
      btfDecompSteps G 𝒜 T ≤ T.vcount - 1 := by
  by_cases hexc : IsExcessive G T
  · rw [btfDecompSteps_of_isExcessive 𝒜 hexc, btfDecompWith_of_isExcessive 𝒜 hexc]
    have h2 := T.two_le_vcount; rw [List.length_singleton]; omega
  · obtain ⟨⟨V₀, hmh⟩, hchoose, _⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    rw [btfDecompSteps_eq_of_choose_eq_some 𝒜 hexc hchoose,
      btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose, List.length_append]
    have ih₁ := btfDecompSteps_eq_and_le_vcount_sub_one G 𝒜 (vertAux T V₀ hmh.1.1)
    have ih₂ := btfDecompSteps_eq_and_le_vcount_sub_one G 𝒜 (horizAux T V₀ hmh.1.1)
    have hl₁ := btfDecompWith_nonempty G 𝒜 (vertAux T V₀ hmh.1.1)
    have hl₂ := btfDecompWith_nonempty G 𝒜 (horizAux T V₀ hmh.1.1)
    have hv₁ := (vertAux T V₀ hmh.1.1).two_le_vcount
    have hv₂ := (horizAux T V₀ hmh.1.1).two_le_vcount
    have hsum := vertAux_vcount_add_horizAux_vcount T V₀ hmh.1.1
    omega
termination_by T.vcount
decreasing_by
  · exact vertAux_vcount_lt T V₀ hmh.1.1
  · exact horizAux_vcount_lt T V₀ hmh.1.1

/-- Termination step-count bound: `btfDecompSteps G 𝒜 T ≤ T.vcount` for every initial brick `T`. -/
theorem btfDecompSteps_le_vcount (G : SimpleGraph V) (𝒜 : MaxHoleAlg G) (T : Brick V) :
    btfDecompSteps G 𝒜 T ≤ T.vcount :=
  (btfDecompSteps_eq_and_le_vcount_sub_one G 𝒜 T).2.trans (Nat.sub_le _ _)

/-- For every oracle `𝒜` and brick `T`, `btfDecompWith G 𝒜 T` is a BTF of `T`. -/
theorem isBTF_btfDecompWith (G : SimpleGraph V) (𝒜 : MaxHoleAlg G) (T : Brick V) :
    IsBTF G T (btfDecompWith G 𝒜 T) := by
  by_cases hexc : IsExcessive G T
  · rw [btfDecompWith_of_isExcessive 𝒜 hexc]; exact isBTF_singleton G T
  · obtain ⟨⟨V₀, hmh⟩, hchoose, _⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    rw [btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose]
    exact IsBTF.append_aux hmh.1
      (isBTF_btfDecompWith G 𝒜 (vertAux T V₀ hmh.1.1))
      (isBTF_btfDecompWith G 𝒜 (horizAux T V₀ hmh.1.1))
termination_by T.vcount
decreasing_by
  · exact vertAux_vcount_lt T V₀ hmh.1.1
  · exact horizAux_vcount_lt T V₀ hmh.1.1

/-- `btfDecomp G T` is a BTF of `T`. -/
theorem isBTF_btfDecomp (G : SimpleGraph V) (T : Brick V) : IsBTF G T (btfDecomp G T) :=
  isBTF_btfDecompWith G (classicalMaxHoleAlg G) T

/-- Every block produced by `btfDecompWith G 𝒜 T` is excessive. -/
theorem forall_isExcessive_btfDecompWith (G : SimpleGraph V) (𝒜 : MaxHoleAlg G) (T : Brick V) :
    ∀ B ∈ btfDecompWith G 𝒜 T, IsExcessive G B := by
  by_cases hexc : IsExcessive G T
  · rw [btfDecompWith_of_isExcessive 𝒜 hexc]
    intro B hB; exact (List.mem_singleton.mp hB) ▸ hexc
  · obtain ⟨⟨V₀, hmh⟩, hchoose, _⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    rw [btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose]
    intro B hB
    exact (List.mem_append.mp hB).elim
      (forall_isExcessive_btfDecompWith G 𝒜 (vertAux T V₀ hmh.1.1) B)
      (forall_isExcessive_btfDecompWith G 𝒜 (horizAux T V₀ hmh.1.1) B)
termination_by T.vcount
decreasing_by
  · exact vertAux_vcount_lt T V₀ hmh.1.1
  · exact horizAux_vcount_lt T V₀ hmh.1.1

/-- Every block produced by `btfDecomp G T` is excessive. -/
theorem forall_isExcessive_btfDecomp (G : SimpleGraph V) (T : Brick V) :
    ∀ B ∈ btfDecomp G T, IsExcessive G B :=
  forall_isExcessive_btfDecompWith G (classicalMaxHoleAlg G) T

/-- Under `NoIsolated G T`, every block produced by `btfDecompWith G 𝒜 T` satisfies `NoIsolated`. -/
theorem forall_noIsolated_btfDecompWith {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) {T : Brick V}
    (hno : NoIsolated G T) : ∀ B ∈ btfDecompWith G 𝒜 T, NoIsolated G B := by
  by_cases hexc : IsExcessive G T
  · rw [btfDecompWith_of_isExcessive 𝒜 hexc]
    intro B hB; exact (List.mem_singleton.mp hB) ▸ hno
  · obtain ⟨⟨V₀, hmh⟩, hchoose, _⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    rw [btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose]
    intro B hB
    exact (List.mem_append.mp hB).elim
      (forall_noIsolated_btfDecompWith 𝒜 (hmh.noIsolated_vertAux hno) B)
      (forall_noIsolated_btfDecompWith 𝒜 (hmh.noIsolated_horizAux hno) B)
termination_by T.vcount
decreasing_by
  · exact vertAux_vcount_lt T V₀ hmh.1.1
  · exact horizAux_vcount_lt T V₀ hmh.1.1

/-- Under `NoIsolated G T`, every block produced by `btfDecomp G T` satisfies `NoIsolated`. -/
theorem forall_noIsolated_btfDecomp {G : SimpleGraph V} {T : Brick V} (hno : NoIsolated G T) :
    ∀ B ∈ btfDecomp G T, NoIsolated G B :=
  forall_noIsolated_btfDecompWith (classicalMaxHoleAlg G) hno

/-- Exact reverse-transpose equivariance of `btfDecompWith`: running the transposed oracle
`𝒜.transpose` on `T.transpose` reverses `btfDecompWith G 𝒜 T` and transposes every block. -/
theorem btfDecompWith_transpose (G : SimpleGraph V) (𝒜 : MaxHoleAlg G) (T : Brick V) :
    btfDecompWith G 𝒜.transpose T.transpose =
      (btfDecompWith G 𝒜 T).reverse.map Brick.transpose := by
  by_cases hexc : IsExcessive G T
  · have hexcT : IsExcessive G T.transpose := (isExcessive_transpose_iff G T).mpr hexc
    rw [btfDecompWith_of_isExcessive 𝒜.transpose hexcT, btfDecompWith_of_isExcessive 𝒜 hexc]; rfl
  · have hexcT : ¬ IsExcessive G T.transpose := by rwa [isExcessive_transpose_iff]
    obtain ⟨⟨V₀, hmh⟩, hchoose, _⟩ := 𝒜.exists_choose_of_not_isExcessive hexc
    have hmhT : IsMaxHole G T.transpose V₀.transpose := (isMaxHole_transpose_iff G T V₀).mpr hmh
    have hchooseT : 𝒜.transpose.choose T.transpose = some ⟨V₀.transpose, hmhT⟩ := by
      simp [MaxHoleAlg.transpose, Brick.transpose_transpose, hchoose]
    rw [btfDecompWith_eq_append_of_choose_eq_some 𝒜.transpose hexcT hchooseT,
      btfDecompWith_eq_append_of_choose_eq_some 𝒜 hexc hchoose,
      vertAux_transpose_eq_transpose_horizAux T V₀ hmh.1.1 hmhT.1.1,
      horizAux_transpose_eq_transpose_vertAux T V₀ hmh.1.1 hmhT.1.1,
      btfDecompWith_transpose G 𝒜 (horizAux T V₀ hmh.1.1),
      btfDecompWith_transpose G 𝒜 (vertAux T V₀ hmh.1.1),
      List.reverse_append, List.map_append]
termination_by T.vcount
decreasing_by
  · exact horizAux_vcount_lt T V₀ hmh.1.1
  · exact vertAux_vcount_lt T V₀ hmh.1.1

end BTFDecomp

end Papers.arxiv_2608_20051
