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

public import Papers.arxiv_2608_20051.CanonicityAndMatching

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Dulmage--Mendelsohn Equivalence, D/E Structural Symmetry, and DM-Irreducibility

This module formalizes bidirectional equivalence between the Dulmage--Mendelsohn decomposition and
the MPIS-driven excessive decomposition, structural symmetry of the
`D`- and `E`-blocks, and the DM-irreducible--atomic equivalence in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2608_20051.dmAltCol`, `Papers.arxiv_2608_20051.dmDCol`,
  `Papers.arxiv_2608_20051.dmDRow`, `Papers.arxiv_2608_20051.dmAltRow`,
  `Papers.arxiv_2608_20051.dmERow`, `Papers.arxiv_2608_20051.dmECol`,
  `Papers.arxiv_2608_20051.dmDBrick`, `Papers.arxiv_2608_20051.dmEBrick`,
  `Papers.arxiv_2608_20051.dmCoreCols`, `Papers.arxiv_2608_20051.dmCoreRows`,
  `Papers.arxiv_2608_20051.dm_eq_excessiveDecomp`,
  `Papers.arxiv_2608_20051.excessiveDecomp_dBlock_eq_of_vstrip`,
  `Papers.arxiv_2608_20051.excessiveDecomp_eBlock_eq_of_hstrip`,
  `Papers.arxiv_2608_20051.dm_to_excessiveDecomp`: bidirectional Dulmage--Mendelsohn vs.
  excessive-decomposition equivalence.
- `Papers.arxiv_2608_20051.dBlock_eBlock_structural_symmetry`,
  `Papers.arxiv_2608_20051.IsDMIrreducible`,
  `Papers.arxiv_2608_20051.isDMIrreducible_iff_isAtomic`,
  `Papers.arxiv_2608_20051.isDMIrreducible_iff_connected_and_isExcessive`,
  `Papers.arxiv_2608_20051.isDMIrreducible_iff_excessiveDecompWith`: $D/E$ structural symmetry
  and DM-irreducibility.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 3 (Definition 3.8, lines 335--337): DM-irreducibility.
- Section 8 (Theorem 8.1, Corollary 8.2, Theorem 8.3, lines 1520--1600): $D/E$ symmetry,
  matching uniqueness, and DM--excessive equivalence.
- Section 8 (Corollary 8.16, lines 1826--1835): DM-irreducible--atomic equivalence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20051

section DMExcessiveEquivalence

variable {V : Type*}

/-- Single column-side `M₀`-alternating step `u → y → v`. -/
def dmAltCol (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) (u v : V) : Prop :=
  ∃ y ∈ T₀.row, G.Adj u y ∧ (y, v) ∈ M₀

theorem dmAltCol_def (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) (u v : V) :
    dmAltCol G T₀ M₀ u v ↔ ∃ y ∈ T₀.row, G.Adj u y ∧ (y, v) ∈ M₀ := Iff.rfl
@[grind =] theorem dmAltCol_iff {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {u v : V} :
    dmAltCol G T₀ M₀ u v ↔ ∃ y ∈ T₀.row, G.Adj u y ∧ (y, v) ∈ M₀ := Iff.rfl

/-- Dulmage--Mendelsohn column part `dmDCol G T₀ M₀`: columns reachable from unmatched columns. -/
noncomputable def dmDCol (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) : Finset V := by
  classical exact T₀.col.filter fun x ↦
    ∃ u ∈ T₀.col, (∀ y, (y, u) ∉ M₀) ∧ Relation.ReflTransGen (dmAltCol G T₀ M₀) u x

theorem dmDCol_def (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V))
    [hp : DecidablePred fun x ↦
      ∃ u ∈ T₀.col, (∀ y, (y, u) ∉ M₀) ∧ Relation.ReflTransGen (dmAltCol G T₀ M₀) u x] :
    dmDCol G T₀ M₀ = @Finset.filter V _ hp T₀.col := by
  classical ext x; simp only [dmDCol, Finset.mem_filter]
@[simp, grind =] theorem mem_dmDCol {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {x : V} : x ∈ dmDCol G T₀ M₀ ↔ x ∈ T₀.col ∧
      ∃ u ∈ T₀.col, (∀ y, (y, u) ∉ M₀) ∧ Relation.ReflTransGen (dmAltCol G T₀ M₀) u x := by
  classical simp only [dmDCol, Finset.mem_filter]
theorem dmDCol_subset (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmDCol G T₀ M₀ ⊆ T₀.col := by classical exact Finset.filter_subset _ _

/-- Dulmage--Mendelsohn row part `dmDRow G T₀ M₀ := neighborsInRow G T₀ (dmDCol G T₀ M₀)`. -/
noncomputable def dmDRow (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) : Finset V :=
  neighborsInRow G T₀ (dmDCol G T₀ M₀)

theorem dmDRow_def (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmDRow G T₀ M₀ = neighborsInRow G T₀ (dmDCol G T₀ M₀) := by rfl
@[simp, grind =] theorem mem_dmDRow {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {y : V} :
    y ∈ dmDRow G T₀ M₀ ↔ y ∈ T₀.row ∧ ∃ x ∈ dmDCol G T₀ M₀, G.Adj x y := mem_neighborsInRow
theorem dmDRow_subset (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmDRow G T₀ M₀ ⊆ T₀.row := neighborsInRow_subset G T₀ _

/-- Single row-side `M₀`-alternating step `u → x → v`. -/
def dmAltRow (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) (u v : V) : Prop :=
  ∃ x ∈ T₀.col, G.Adj x u ∧ (v, x) ∈ M₀

theorem dmAltRow_def (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) (u v : V) :
    dmAltRow G T₀ M₀ u v ↔ ∃ x ∈ T₀.col, G.Adj x u ∧ (v, x) ∈ M₀ := Iff.rfl
@[grind =] theorem dmAltRow_iff {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {u v : V} :
    dmAltRow G T₀ M₀ u v ↔ ∃ x ∈ T₀.col, G.Adj x u ∧ (v, x) ∈ M₀ := Iff.rfl

/-- Dulmage--Mendelsohn tail row part `dmERow G T₀ M₀`: rows reachable from unmatched rows. -/
noncomputable def dmERow (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) : Finset V := by
  classical exact T₀.row.filter fun y ↦
    ∃ v ∈ T₀.row, (∀ x, (v, x) ∉ M₀) ∧ Relation.ReflTransGen (dmAltRow G T₀ M₀) v y

theorem dmERow_def (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V))
    [hp : DecidablePred fun y ↦
      ∃ v ∈ T₀.row, (∀ x, (v, x) ∉ M₀) ∧ Relation.ReflTransGen (dmAltRow G T₀ M₀) v y] :
    dmERow G T₀ M₀ = @Finset.filter V _ hp T₀.row := by
  classical ext y; simp only [dmERow, Finset.mem_filter]
@[simp, grind =] theorem mem_dmERow {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {y : V} : y ∈ dmERow G T₀ M₀ ↔ y ∈ T₀.row ∧
      ∃ v ∈ T₀.row, (∀ x, (v, x) ∉ M₀) ∧ Relation.ReflTransGen (dmAltRow G T₀ M₀) v y := by
  classical simp only [dmERow, Finset.mem_filter]
theorem dmERow_subset (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmERow G T₀ M₀ ⊆ T₀.row := by classical exact Finset.filter_subset _ _

/-- Dulmage--Mendelsohn tail column part `dmECol G T₀ M₀ := neighborsInCol G T₀ (dmERow G T₀ M₀)`.
-/
noncomputable def dmECol (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) : Finset V :=
  neighborsInCol G T₀ (dmERow G T₀ M₀)

theorem dmECol_def (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmECol G T₀ M₀ = neighborsInCol G T₀ (dmERow G T₀ M₀) := by rfl
@[simp, grind =] theorem mem_dmECol {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {x : V} :
    x ∈ dmECol G T₀ M₀ ↔ x ∈ T₀.col ∧ ∃ y ∈ dmERow G T₀ M₀, G.Adj y x := mem_neighborsInCol
theorem dmECol_subset (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmECol G T₀ M₀ ⊆ T₀.col := neighborsInCol_subset G T₀ _

/-- Optional Dulmage--Mendelsohn `D`-brick `dmDRow × dmDCol` when both parts are nonempty. -/
noncomputable def dmDBrick (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    Option (Brick V) :=
  @dite _ ((dmDRow G T₀ M₀).Nonempty ∧ (dmDCol G T₀ M₀).Nonempty) (Classical.propDecidable _)
    (fun h ↦ some ⟨dmDRow G T₀ M₀, dmDCol G T₀ M₀, h.1, h.2,
      T₀.disjoint.mono (dmDCol_subset G T₀ M₀) (dmDRow_subset G T₀ M₀)⟩) (fun _ ↦ none)

theorem dmDBrick_def (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmDBrick G T₀ M₀ = @dite _ ((dmDRow G T₀ M₀).Nonempty ∧ (dmDCol G T₀ M₀).Nonempty)
      (Classical.propDecidable _) (fun h ↦ some ⟨dmDRow G T₀ M₀, dmDCol G T₀ M₀, h.1, h.2,
        T₀.disjoint.mono (dmDCol_subset G T₀ M₀) (dmDRow_subset G T₀ M₀)⟩)
      (fun _ ↦ none) := by rfl
@[simp, grind =] theorem dmDBrick_eq_some_iff {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {D : Brick V} :
    dmDBrick G T₀ M₀ = some D ↔ D.row = dmDRow G T₀ M₀ ∧ D.col = dmDCol G T₀ M₀ := by
  dsimp only [dmDBrick]; split_ifs with h
  · exact ⟨fun hE ↦ by cases Option.some.inj hE; exact ⟨rfl, rfl⟩,
      fun ⟨hr, hc⟩ ↦ congrArg some (Brick.ext hr.symm hc.symm)⟩
  · exact ⟨fun h' ↦ by simp at h',
      fun ⟨hr, hc⟩ ↦ (h ⟨hr ▸ D.row_nonempty, hc ▸ D.col_nonempty⟩).elim⟩
@[simp, grind =] theorem dmDBrick_eq_none_iff {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} :
    dmDBrick G T₀ M₀ = none ↔ ¬ ((dmDRow G T₀ M₀).Nonempty ∧ (dmDCol G T₀ M₀).Nonempty) := by
  dsimp only [dmDBrick]; split_ifs <;> simp_all

/-- Optional Dulmage--Mendelsohn `E`-brick `dmERow × dmECol` when both parts are nonempty. -/
noncomputable def dmEBrick (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    Option (Brick V) :=
  @dite _ ((dmERow G T₀ M₀).Nonempty ∧ (dmECol G T₀ M₀).Nonempty) (Classical.propDecidable _)
    (fun h ↦ some ⟨dmERow G T₀ M₀, dmECol G T₀ M₀, h.1, h.2,
      T₀.disjoint.mono (dmECol_subset G T₀ M₀) (dmERow_subset G T₀ M₀)⟩) (fun _ ↦ none)

theorem dmEBrick_def (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmEBrick G T₀ M₀ = @dite _ ((dmERow G T₀ M₀).Nonempty ∧ (dmECol G T₀ M₀).Nonempty)
      (Classical.propDecidable _) (fun h ↦ some ⟨dmERow G T₀ M₀, dmECol G T₀ M₀, h.1, h.2,
        T₀.disjoint.mono (dmECol_subset G T₀ M₀) (dmERow_subset G T₀ M₀)⟩)
      (fun _ ↦ none) := by rfl
@[simp, grind =] theorem dmEBrick_eq_some_iff {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {E : Brick V} :
    dmEBrick G T₀ M₀ = some E ↔ E.row = dmERow G T₀ M₀ ∧ E.col = dmECol G T₀ M₀ := by
  dsimp only [dmEBrick]; split_ifs with h
  · exact ⟨fun hE ↦ by cases Option.some.inj hE; exact ⟨rfl, rfl⟩,
      fun ⟨hr, hc⟩ ↦ congrArg some (Brick.ext hr.symm hc.symm)⟩
  · exact ⟨fun h' ↦ by simp at h',
      fun ⟨hr, hc⟩ ↦ (h ⟨hr ▸ E.row_nonempty, hc ▸ E.col_nonempty⟩).elim⟩
@[simp, grind =] theorem dmEBrick_eq_none_iff {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} :
    dmEBrick G T₀ M₀ = none ↔ ¬ ((dmERow G T₀ M₀).Nonempty ∧ (dmECol G T₀ M₀).Nonempty) := by
  dsimp only [dmEBrick]; split_ifs <;> simp_all

/-- Dulmage--Mendelsohn core columns `T₀.col \ (dmDCol G T₀ M₀ ∪ dmECol G T₀ M₀)`. -/
noncomputable def dmCoreCols (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    Finset V := by classical exact T₀.col \ (dmDCol G T₀ M₀ ∪ dmECol G T₀ M₀)

theorem dmCoreCols_def [DecidableEq V] (G : SimpleGraph V) (T₀ : Brick V)
    (M₀ : Finset (V × V)) : dmCoreCols G T₀ M₀ = T₀.col \ (dmDCol G T₀ M₀ ∪ dmECol G T₀ M₀) := by
  classical ext x; simp [dmCoreCols]
@[simp, grind =] theorem mem_dmCoreCols {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {x : V} :
    x ∈ dmCoreCols G T₀ M₀ ↔ x ∈ T₀.col ∧ x ∉ dmDCol G T₀ M₀ ∧ x ∉ dmECol G T₀ M₀ := by
  classical simp [dmCoreCols, not_or]
theorem dmCoreCols_subset (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmCoreCols G T₀ M₀ ⊆ T₀.col := by classical exact Finset.sdiff_subset

/-- Dulmage--Mendelsohn core rows `T₀.row \ (dmDRow G T₀ M₀ ∪ dmERow G T₀ M₀)`. -/
noncomputable def dmCoreRows (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    Finset V := by classical exact T₀.row \ (dmDRow G T₀ M₀ ∪ dmERow G T₀ M₀)

theorem dmCoreRows_def [DecidableEq V] (G : SimpleGraph V) (T₀ : Brick V)
    (M₀ : Finset (V × V)) : dmCoreRows G T₀ M₀ = T₀.row \ (dmDRow G T₀ M₀ ∪ dmERow G T₀ M₀) := by
  classical ext y; simp [dmCoreRows]
@[simp, grind =] theorem mem_dmCoreRows {G : SimpleGraph V} {T₀ : Brick V}
    {M₀ : Finset (V × V)} {y : V} :
    y ∈ dmCoreRows G T₀ M₀ ↔ y ∈ T₀.row ∧ y ∉ dmDRow G T₀ M₀ ∧ y ∉ dmERow G T₀ M₀ := by
  classical simp [dmCoreRows, not_or]
theorem dmCoreRows_subset (G : SimpleGraph V) (T₀ : Brick V) (M₀ : Finset (V × V)) :
    dmCoreRows G T₀ M₀ ⊆ T₀.row := by classical exact Finset.sdiff_subset

private lemma dmAltRow_eq_dmAltCol_transpose (G : SimpleGraph V) (T₀ : Brick V)
    (M₀ : Finset (V × V)) :
    dmAltRow G T₀ M₀ = dmAltCol G T₀.transpose (gridMatchingTranspose M₀) := by
  ext u v; simp only [dmAltRow_iff, dmAltCol_iff, Brick.transpose_row, mem_gridMatchingTranspose,
    Prod.swap_prod_mk]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ G.adj_comm x u

private lemma dmERow_eq_dmDCol_transpose (G : SimpleGraph V) (T₀ : Brick V)
    (M₀ : Finset (V × V)) :
    dmERow G T₀ M₀ = dmDCol G T₀.transpose (gridMatchingTranspose M₀) := by
  classical ext y; simp only [mem_dmERow, mem_dmDCol, Brick.transpose_col,
    mem_gridMatchingTranspose, Prod.swap_prod_mk, dmAltRow_eq_dmAltCol_transpose]

private lemma dmECol_eq_dmDRow_transpose (G : SimpleGraph V) (T₀ : Brick V)
    (M₀ : Finset (V × V)) :
    dmECol G T₀ M₀ = dmDRow G T₀.transpose (gridMatchingTranspose M₀) := by
  rw [dmECol_def, ← neighborsInRow_transpose, dmDRow_def, dmERow_eq_dmDCol_transpose]

private lemma matchCol_spec_of_card_row {G : SimpleGraph V} {B : Brick V} {M : Finset (V × V)}
    (hM : IsGridMatching G B M) (hc : M.card = B.row.card) :
    ∀ y ∈ B.row, (y, matchCol M y) ∈ M ∧ matchCol M y ∈ B.col := fun y hy ↦ by
  classical
  have himg := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun _ h ↦ (hM.1 _ h).1)
    (by rw [Finset.card_image_of_injOn hM.injOn_fst, hc])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
  have hm : (p.1, matchCol M p.1) ∈ M := by rwa [matchCol_eq_of_mem hM hp]
  exact ⟨hm, (hM.1 _ hm).2.1⟩

private lemma transpose_matching_blocks [DecidableEq V] {G : SimpleGraph V}
    {blocks : List (Brick V)} {M₀ : Finset (V × V)}
    (hblocks : ∀ B ∈ blocks, IsMaxGridMatching G B (M₀ ∩ (B.row ×ˢ B.col)))
    (hcov : ∀ cell ∈ M₀, ∃ B ∈ blocks, cell.1 ∈ B.row ∧ cell.2 ∈ B.col) :
    (∀ B' ∈ blocks.reverse.map Brick.transpose,
        IsMaxGridMatching G B' (gridMatchingTranspose M₀ ∩ (B'.row ×ˢ B'.col))) ∧
      ∀ cell ∈ gridMatchingTranspose M₀,
        ∃ B' ∈ blocks.reverse.map Brick.transpose, cell.1 ∈ B'.row ∧ cell.2 ∈ B'.col := by
  refine ⟨fun B' hB' ↦ ?_, fun cell hc ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    have hBm := hblocks B (List.mem_reverse.mp hB)
    have hMeq : gridMatchingTranspose M₀ ∩ (B.transpose.row ×ˢ B.transpose.col) =
        gridMatchingTranspose (M₀ ∩ (B.row ×ˢ B.col)) := by
      ext ⟨y, x⟩; simp only [Finset.mem_inter, Finset.mem_product, mem_gridMatchingTranspose,
        Brick.transpose_row, Brick.transpose_col, Prod.swap_prod_mk]; tauto
    rw [hMeq]; refine ⟨(isGridMatching_transpose_iff G B _).mpr hBm.1, fun M₂ hM₂ ↦ ?_⟩
    simpa only [card_gridMatchingTranspose] using hBm.2 (gridMatchingTranspose M₂)
      ((isGridMatching_transpose_iff G B _).mp (by simpa using hM₂))
  · obtain ⟨B, hB, hr, hcB⟩ := hcov cell.swap (mem_gridMatchingTranspose.mp hc)
    exact ⟨B.transpose, List.mem_map_of_mem (List.mem_reverse.mpr hB), hcB, hr⟩

private lemma exists_matched_of_not_isDeficient_col_le [DecidableEq V] {G : SimpleGraph V}
    {B : Brick V} (hno : NoIsolated G B) (hnd : ¬ IsDeficient G B) (hle : B.col.card ≤ B.row.card)
    {M₀ : Finset (V × V)} (hBM : IsMaxGridMatching G B (M₀ ∩ (B.row ×ˢ B.col)))
    {u : V} (hu : u ∈ B.col) : ∃ y, (y, u) ∈ M₀ := by
  have hnu := (maxMatchingSize_eq_small_iff_satisfiesHoleCondition hno).mpr
    ((satisfiesHoleCondition_iff_not_isDeficient G B).mpr hnd)
  have hc : (M₀ ∩ (B.row ×ˢ B.col)).card = B.col.card := by
    rw [hBM.card_eq_maxMatchingSize, hnu, B.small_of_le hle]
  exact ⟨matchRow (M₀ ∩ (B.row ×ˢ B.col)) u,
    (Finset.mem_inter.mp (matchRow_spec hBM.1 hc u hu)).1⟩

private lemma dm_dCol_eq_empty_of_forall_col_le [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    {blocks : List (Brick V)} (hbtf : IsBTF G T₀ blocks)
    (hno_b : ∀ B ∈ blocks, NoIsolated G B) (hnd_b : ∀ B ∈ blocks, ¬ IsDeficient G B)
    (hle_b : ∀ B ∈ blocks, B.col.card ≤ B.row.card) {M₀ : Finset (V × V)}
    (hblocks : ∀ B ∈ blocks, IsMaxGridMatching G B (M₀ ∩ (B.row ×ˢ B.col))) :
    dmDCol G T₀ M₀ = ∅ ∧ dmDRow G T₀ M₀ = ∅ := by
  have hcol : dmDCol G T₀ M₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨_, u, huT, hun, _⟩ := mem_dmDCol.mp hx
    obtain ⟨B, hB, huB⟩ := (hbtf.1.2.2.2 u).mp huT
    obtain ⟨y, hyu⟩ := exists_matched_of_not_isDeficient_col_le (hno_b B hB) (hnd_b B hB)
      (hle_b B hB) (hblocks B hB) huB
    exact hun y hyu
  exact ⟨hcol, by rw [dmDRow_def, hcol, neighborsInRow_empty]⟩

private lemma dm_dCol_eq_head_of_btf [DecidableEq V] {G : SimpleGraph V} {T₀ D : Brick V}
    {rest : List (Brick V)} (hbtf : IsBTF G T₀ (D :: rest))
    (hno_b : ∀ B ∈ D :: rest, NoIsolated G B) (hDhor : D.IsHorizontal) (hDexc : IsExcessive G D)
    (hnd_rest : ∀ B ∈ rest, ¬ IsDeficient G B) (hle_rest : ∀ B ∈ rest, B.col.card ≤ B.row.card)
    {M₀ : Finset (V × V)}
    (hblocks : ∀ B ∈ D :: rest, IsMaxGridMatching G B (M₀ ∩ (B.row ×ˢ B.col)))
    (hcov : ∀ cell ∈ M₀, ∃ B ∈ D :: rest, cell.1 ∈ B.row ∧ cell.2 ∈ B.col) :
    dmDCol G T₀ M₀ = D.col ∧ dmDRow G T₀ M₀ = D.row := by
  have hDmem : D ∈ D :: rest := List.mem_cons_self
  have hMD := hblocks D hDmem
  have hMDc : (M₀ ∩ (D.row ×ˢ D.col)).card = D.row.card := by
    have hnd : ¬ IsDeficient G D := fun hd ↦ by
      rw [isExcessive_iff] at hDexc; rw [isDeficient_iff] at hd; omega
    have hnu := (maxMatchingSize_eq_small_iff_satisfiesHoleCondition (hno_b D hDmem)).mpr
      ((satisfiesHoleCondition_iff_not_isDeficient G D).mpr hnd)
    rw [hMD.card_eq_maxMatchingSize, hnu, D.small_of_ge hDhor.le]
  have hpw_btf := (List.pairwise_cons.mp ((isBTF_iff_pairwise G T₀ _).mp hbtf).2).1
  have hrow_in_D : ∀ {x y : V}, x ∈ D.col → y ∈ T₀.row → G.Adj x y → y ∈ D.row :=
    fun hxD hyT hadj ↦ let ⟨B, hB, hyB⟩ := (hbtf.1.2.2.1 _).mp hyT
      (List.mem_cons.mp hB).elim (· ▸ hyB) fun h ↦ (hpw_btf B h _ hxD _ hyB hadj).elim
  have hun_in_D : ∀ {u : V}, u ∈ T₀.col → (∀ y, (y, u) ∉ M₀) → u ∈ D.col := fun huT hun ↦
    let ⟨B, hB, huB⟩ := (hbtf.1.2.2.2 _).mp huT
    (List.mem_cons.mp hB).elim (· ▸ huB) fun hB' ↦
      let ⟨y, hyu⟩ := exists_matched_of_not_isDeficient_col_le (hno_b B hB) (hnd_rest B hB')
        (hle_rest B hB') (hblocks B hB) huB
      (hun y hyu).elim
  have hcol_sub : dmDCol G T₀ M₀ ⊆ D.col := fun x hx ↦ by
    obtain ⟨_, u, huT, hun, hr⟩ := mem_dmDCol.mp hx
    have hstep : ∀ {a b : V}, Relation.ReflTransGen (dmAltCol G T₀ M₀) a b →
        a ∈ D.col → b ∈ D.col := fun hab ha ↦ by
      induction hab with
      | refl => exact ha
      | @tail _ q _ hpq ih =>
        obtain ⟨y, hyT, hadj, hym⟩ := hpq; obtain ⟨B, hB, hyB, hqB⟩ := hcov (y, q) hym
        exact hbtf.1.eq_of_mem_row hDmem hB (hrow_in_D ih hyT hadj) hyB ▸ hqB
    exact hstep hr (hun_in_D huT hun)
  have hrow_sub : dmDRow G T₀ M₀ ⊆ D.row := fun y hy ↦
    let ⟨hyT, _, hx, hadj⟩ := mem_dmDRow.mp hy; hrow_in_D (hcol_sub hx) hyT hadj
  let MD := M₀ ∩ (D.row ×ˢ D.col); let X₀ := D.col \ MD.image Prod.snd
  have hX₀_sub : X₀ ⊆ dmDCol G T₀ M₀ := fun u hu ↦ by
    obtain ⟨huD, hni⟩ := Finset.mem_sdiff.mp hu
    refine mem_dmDCol.mpr ⟨(hbtf.1.isSubBrick hDmem).2 huD, u,
      (hbtf.1.isSubBrick hDmem).2 huD, fun y hyu ↦ ?_, .refl⟩
    obtain ⟨B, hB, hyB, huB⟩ := hcov (y, u) hyu; obtain rfl := hbtf.1.eq_of_mem_col hB hDmem huB huD
    exact hni (Finset.mem_image.mpr
      ⟨(y, u), Finset.mem_inter.mpr ⟨hyu, Finset.mem_product.mpr ⟨hyB, huD⟩⟩, rfl⟩)
  have hX₀_card : X₀.card = D.col.card - D.row.card := by
    rw [Finset.card_sdiff_of_subset (Finset.image_subset_iff.mpr fun _ hc ↦ (hMD.1.1 _ hc).2.1),
      Finset.card_image_of_injOn hMD.1.injOn_snd, hMDc]
  have hDcol_ne : (dmDCol G T₀ M₀).Nonempty :=
    (Finset.card_pos.mp (by rw [hX₀_card, Brick.isHorizontal_iff] at *; omega)).mono hX₀_sub
  have hmsp := matchCol_spec_of_card_row hMD.1 hMDc
  have hcard_le : X₀.card + (dmDRow G T₀ M₀).card ≤ (dmDCol G T₀ M₀).card := by
    rw [← Finset.card_image_of_injOn (f := matchCol MD) (s := dmDRow G T₀ M₀)
        fun y₁ hy₁ y₂ hy₂ hEq ↦ congrArg Prod.fst (hMD.1.injOn_snd
          (hmsp y₁ (hrow_sub hy₁)).1 (hmsp y₂ (hrow_sub hy₂)).1 hEq),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hvX hvm ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hvm
        exact (Finset.mem_sdiff.mp hvX).2
          (Finset.mem_image.mpr ⟨(y, matchCol MD y), (hmsp y (hrow_sub hy)).1, rfl⟩))]
    refine Finset.card_le_card (Finset.union_subset hX₀_sub fun v hv ↦ ?_)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hyT, _, hx, hadj⟩ := mem_dmDRow.mp hy; obtain ⟨hm, hc⟩ := hmsp y (hrow_sub hy)
    obtain ⟨_, u, huT, hun, hr⟩ := mem_dmDCol.mp hx
    exact mem_dmDCol.mpr ⟨(hbtf.1.isSubBrick hDmem).2 hc, u, huT, hun,
      hr.tail ⟨y, hyT, hadj, (Finset.mem_inter.mp hm).1⟩⟩
  have hcol_eq : dmDCol G T₀ M₀ = D.col := by
    by_contra hne
    have hssC : dmDCol G T₀ M₀ ⊂ D.col := Finset.ssubset_iff_subset_ne.mpr ⟨hcol_sub, hne⟩
    have hltC := Finset.card_lt_card hssC; obtain ⟨x₀, hx₀⟩ := id hDcol_ne
    obtain ⟨y₀, hy₀D, hadj₀⟩ := (hno_b D hDmem).1 x₀ (hcol_sub hx₀)
    have hRne : (D.row \ dmDRow G T₀ M₀).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦ by
      have := Finset.card_le_card hsub; omega
    let V₀ : Brick V := ⟨D.row \ dmDRow G T₀ M₀, dmDCol G T₀ M₀, hRne, hDcol_ne,
      D.disjoint.mono hcol_sub Finset.sdiff_subset⟩
    have hvlt := (isExcessive_iff_forall_isHole_vcount_lt_long G D).mp hDexc V₀
      ⟨⟨(Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨y₀, hy₀D,
          Finset.notMem_sdiff_of_mem_right
            (mem_dmDRow.mpr ⟨(hbtf.1.isSubBrick hDmem).1 hy₀D, x₀, hx₀, hadj₀⟩)⟩, hssC⟩,
        fun x hx y hy hadj ↦ (Finset.mem_sdiff.mp hy).2 (mem_dmDRow.mpr
          ⟨(hbtf.1.isSubBrick hDmem).1 (Finset.mem_sdiff.mp hy).1, x, hx, hadj⟩)⟩
    rw [Brick.vcount_def, D.long_of_ge hDhor.le] at hvlt
    change (D.row \ dmDRow G T₀ M₀).card + (dmDCol G T₀ M₀).card < D.col.card at hvlt
    rw [Finset.card_sdiff_of_subset hrow_sub] at hvlt; omega
  refine ⟨hcol_eq, Finset.Subset.antisymm hrow_sub fun y hyD ↦ ?_⟩
  obtain ⟨x, hxD, hadj⟩ := (hno_b D hDmem).2 y hyD
  exact mem_dmDRow.mpr ⟨(hbtf.1.isSubBrick hDmem).1 hyD, x, hcol_eq ▸ hxD, hadj⟩

/-- Theorem 8.3 (MPIS $\Rightarrow$ DM, `GridModelFinal_rev.tex:1550-1557`): for any
`ExcessiveDecomp G T₀` (`hle`, `hno_blocks`) and any maximum grid matching `M₀` of `T₀`, the
Dulmage--Mendelsohn construction from `(T₀, M₀)` coincides with `dec.dBlock`, `dec.eBlock`, and
(via embedded SCCs) `dec.cBlocks`. -/
theorem dm_eq_excessiveDecomp [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) {M₀ : Finset (V × V)}
    (hM₀ : IsMaxGridMatching G T₀ M₀) :
    ((∀ D, dec.dBlock = some D → dmDCol G T₀ M₀ = D.col ∧ dmDRow G T₀ M₀ = D.row) ∧
        (dec.dBlock = none → dmDCol G T₀ M₀ = ∅ ∧ dmDRow G T₀ M₀ = ∅)) ∧
      ((∀ E, dec.eBlock = some E → dmERow G T₀ M₀ = E.row ∧ dmECol G T₀ M₀ = E.col) ∧
        (dec.eBlock = none → dmERow G T₀ M₀ = ∅ ∧ dmECol G T₀ M₀ = ∅)) ∧
      dmDBrick G T₀ M₀ = dec.dBlock ∧ dmEBrick G T₀ M₀ = dec.eBlock ∧
      (dmCoreCols G T₀ M₀ = ∅ ↔ dec.cBlocks = []) ∧
      ∀ hneC : dec.cBlocks ≠ [],
        (dec.coreBrick hneC).col = dmCoreCols G T₀ M₀ ∧
        (dec.coreBrick hneC).row = dmCoreRows G T₀ M₀ ∧
        ∃ (hMC : IsGridMatching G (dec.coreBrick hneC)
            (M₀ ∩ ((dec.coreBrick hneC).row ×ˢ (dec.coreBrick hneC).col)))
          (hc : (M₀ ∩ ((dec.coreBrick hneC).row ×ˢ (dec.coreBrick hneC).col)).card =
            (dec.coreBrick hneC).col.card),
          ∀ B : Brick V, B ∈ dec.cBlocks ↔
            ∃ C : @Quiver.StronglyConnectedComponent (dec.coreBrick hneC).col
                ⟨(embeddedDigraph G (dec.coreBrick hneC)
                  (M₀ ∩ ((dec.coreBrick hneC).row ×ˢ (dec.coreBrick hneC).col))).AdjHom⟩,
              sccBrick (dec.coreBrick_properties hneC).2.1 hMC hc C = B := by
  obtain ⟨hblocks, hcov⟩ := (dec.isMaxGridMatching_iff hle hno_blocks M₀).mp hM₀
  have hbtf : IsBTF G T₀ dec.toList := ExcessiveDecomp.toList_def dec ▸ dec.isBTF
  have hnd : ∀ B ∈ dec.toList, ¬ IsDeficient G B := fun B hB hd ↦ by
    have := isExcessive_iff.mp (dec.forall_isExcessive B hB); rw [isDeficient_iff] at hd; omega
  have hce_le : ∀ B ∈ dec.cBlocks ++ dec.eBlock.toList, B.col.card ≤ B.row.card := fun B hB ↦
    (List.mem_append.mp hB).elim (fun h ↦ (dec.cBlocks_spec B h).1.le)
      fun h ↦ (dec.eBlock_spec B (Option.mem_toList.mp h)).1.le
  have hdc_ge : ∀ B ∈ dec.dBlock.toList ++ dec.cBlocks, B.row.card ≤ B.col.card := fun B hB ↦
    (List.mem_append.mp hB).elim (fun h ↦ (dec.dBlock_spec B (Option.mem_toList.mp h)).1.le)
      fun h ↦ (dec.cBlocks_spec B h).1.ge
  have hD_some : ∀ D, dec.dBlock = some D → dmDCol G T₀ M₀ = D.col ∧ dmDRow G T₀ M₀ = D.row :=
    fun D hD ↦ by
      have hto : dec.toList = D :: (dec.cBlocks ++ dec.eBlock.toList) := by
        simp [ExcessiveDecomp.toList_def, hD]
      have hDsp := dec.dBlock_spec D hD
      exact dm_dCol_eq_head_of_btf (hto ▸ hbtf) (hto ▸ hno_blocks) hDsp.1 hDsp.2.1
        (fun B hB ↦ hnd B (hto ▸ List.mem_cons_of_mem _ hB)) hce_le (hto ▸ hblocks) (hto ▸ hcov)
  have hD_none : dec.dBlock = none → dmDCol G T₀ M₀ = ∅ ∧ dmDRow G T₀ M₀ = ∅ := fun hD ↦
    dm_dCol_eq_empty_of_forall_col_le hbtf hno_blocks hnd (fun B hB ↦ by
      rcases (dec.mem_toList_iff B).mp hB with hD' | ⟨i, rfl⟩ | hE'
      · simp [hD] at hD'
      · exact (dec.cBlocks_spec _ (List.getElem_mem i.2)).1.le
      · exact (dec.eBlock_spec B hE').1.le) hblocks
  obtain ⟨hblocksT, hcovT⟩ := transpose_matching_blocks hblocks hcov
  have hbtfT := hbtf.reverse_map_transpose
  have hnoT : ∀ B' ∈ dec.toList.reverse.map Brick.transpose, NoIsolated G B' := fun _ hB' ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    exact (noIsolated_transpose_iff G B).mpr (hno_blocks B (List.mem_reverse.mp hB))
  have hndT : ∀ B' ∈ dec.toList.reverse.map Brick.transpose, ¬ IsDeficient G B' := fun _ hB' ↦ by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    simpa only [isDeficient_transpose_iff] using hnd B (List.mem_reverse.mp hB)
  have hE_some : ∀ E, dec.eBlock = some E → dmERow G T₀ M₀ = E.row ∧ dmECol G T₀ M₀ = E.col :=
    fun E hE ↦ by
      have hto : dec.toList.reverse.map Brick.transpose =
          E.transpose :: ((dec.dBlock.toList ++ dec.cBlocks).reverse.map Brick.transpose) := by
        simp [ExcessiveDecomp.toList_def, hE]
      have hEsp := dec.eBlock_spec E hE
      rw [dmERow_eq_dmDCol_transpose, dmECol_eq_dmDRow_transpose]
      exact dm_dCol_eq_head_of_btf (hto ▸ hbtfT) (hto ▸ hnoT)
        ((Brick.isHorizontal_transpose_iff_isVertical E).mpr hEsp.1)
        ((isExcessive_transpose_iff G E).mpr hEsp.2.1)
        (fun B' hB' ↦ hndT B' (hto ▸ List.mem_cons_of_mem _ hB'))
        (fun _ hB' ↦ by
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'; exact hdc_ge B (List.mem_reverse.mp hB))
        (hto ▸ hblocksT) (hto ▸ hcovT)
  have hE_none : dec.eBlock = none → dmERow G T₀ M₀ = ∅ ∧ dmECol G T₀ M₀ = ∅ := fun hE ↦ by
    rw [dmERow_eq_dmDCol_transpose, dmECol_eq_dmDRow_transpose]
    refine dm_dCol_eq_empty_of_forall_col_le hbtfT hnoT hndT (fun _ hB' ↦ ?_) hblocksT
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    rcases (dec.mem_toList_iff B).mp (List.mem_reverse.mp hB) with hD' | ⟨i, rfl⟩ | hE'
    · exact (dec.dBlock_spec B hD').1.le
    · exact (dec.cBlocks_spec _ (List.getElem_mem i.2)).1.ge
    · simp [hE] at hE'
  have hDB : dmDBrick G T₀ M₀ = dec.dBlock := by
    cases hD : dec.dBlock <;> simp [hD_none, hD_some, hD]
  have hEB : dmEBrick G T₀ M₀ = dec.eBlock := by
    cases hE : dec.eBlock <;> simp [hE_none, hE_some, hE]
  have hDcol_iff x : x ∈ dmDCol G T₀ M₀ ↔ ∃ D, dec.dBlock = some D ∧ x ∈ D.col := by
    cases hD : dec.dBlock <;> simp [hD_none, hD_some, hD]
  have hDrow_iff y : y ∈ dmDRow G T₀ M₀ ↔ ∃ D, dec.dBlock = some D ∧ y ∈ D.row := by
    cases hD : dec.dBlock <;> simp [hD_none, hD_some, hD]
  have hEcol_iff x : x ∈ dmECol G T₀ M₀ ↔ ∃ E, dec.eBlock = some E ∧ x ∈ E.col := by
    cases hE : dec.eBlock <;> simp [hE_none, hE_some, hE]
  have hErow_iff y : y ∈ dmERow G T₀ M₀ ↔ ∃ E, dec.eBlock = some E ∧ y ∈ E.row := by
    cases hE : dec.eBlock <;> simp [hE_none, hE_some, hE]
  have hcore_empty : dmCoreCols G T₀ M₀ = ∅ ↔ dec.cBlocks = [] := by
    refine ⟨fun hemp ↦ by_contra fun hneC ↦ ?_, fun hnil ↦ Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    · obtain ⟨x, hx⟩ := (dec.coreBrick hneC).col_nonempty
      obtain ⟨hxT, hnD, hnE⟩ := ((dec.core_row_col_eq_sdiff hneC).2 x).mp hx
      exact Finset.notMem_empty x (hemp ▸ mem_dmCoreCols.mpr ⟨hxT,
        fun hxD ↦ let ⟨D, hD, h⟩ := (hDcol_iff x).mp hxD; hnD D hD h,
        fun hxE ↦ let ⟨E, hE, h⟩ := (hEcol_iff x).mp hxE; hnE E hE h⟩)
    · intro x hx; obtain ⟨hxT, hnD, hnE⟩ := mem_dmCoreCols.mp hx
      obtain ⟨B, hB, hxB⟩ := (dec.isBTF.1.2.2.2 x).mp hxT
      rcases (dec.mem_toList_iff B).mp hB with hD | ⟨i, _⟩ | hE
      · exact hnD ((hDcol_iff x).mpr ⟨B, hD, hxB⟩)
      · exact absurd i.2 (by simp [hnil])
      · exact hnE ((hEcol_iff x).mpr ⟨B, hE, hxB⟩)
  refine ⟨⟨hD_some, hD_none⟩, ⟨hE_some, hE_none⟩, hDB, hEB, hcore_empty, fun hneC ↦ ?_⟩
  have hrc := dec.core_row_col_eq_sdiff hneC
  obtain ⟨hMC, hc, _, hscc⟩ := dec.core_scc_of_maxGridMatching hle hneC hno_blocks hM₀
  exact ⟨by ext x; rw [hrc.2 x, mem_dmCoreCols, hDcol_iff, hEcol_iff]; simp,
    by ext y; rw [hrc.1 y, mem_dmCoreRows, hDrow_iff, hErow_iff]; simp, hMC, hc, hscc⟩

/-- Nonemptiness of `dmDCol` (and `dmDBrick.isSome`) characterizes `IsDeficient G T₀`. -/
theorem dmDCol_nonempty_iff_isDeficient {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) {M₀ : Finset (V × V)}
    (hM₀ : IsMaxGridMatching G T₀ M₀) :
    ((dmDCol G T₀ M₀).Nonempty ↔ IsDeficient G T₀) ∧
      ((dmDBrick G T₀ M₀).isSome ↔ IsDeficient G T₀) := by
  classical
  let dec := (excessiveDecomp (G := G) hle).1
  have hdm := dm_eq_excessiveDecomp dec hle (forall_noIsolated_excessiveDecomp hle hno) hM₀
  rw [← dec.dBlock_isSome_iff, ← hdm.2.2.1]
  cases hD : dec.dBlock with
  | none => simp [(hdm.1.2 hD).1, hdm.2.2.1, hD]
  | some D => simp [(hdm.1.1 D hD).1, D.col_nonempty, hdm.2.2.1, hD]

/-- Nonemptiness of `dmERow` (and `dmEBrick.isSome`) characterizes `¬ T₀.IsBalanced ∨ IsDeficient
G T₀`. -/
theorem dmERow_nonempty_iff {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) {M₀ : Finset (V × V)}
    (hM₀ : IsMaxGridMatching G T₀ M₀) :
    ((dmERow G T₀ M₀).Nonempty ↔ ¬ T₀.IsBalanced ∨ IsDeficient G T₀) ∧
      ((dmEBrick G T₀ M₀).isSome ↔ ¬ T₀.IsBalanced ∨ IsDeficient G T₀) := by
  classical
  let dec := (excessiveDecomp (G := G) hle).1
  have hdm := dm_eq_excessiveDecomp dec hle (forall_noIsolated_excessiveDecomp hle hno) hM₀
  rw [← dec.eBlock_isSome_iff, ← hdm.2.2.2.1]
  cases hE : dec.eBlock with
  | none => simp [(hdm.2.1.2 hE).1, hdm.2.2.2.1, hE]
  | some E => simp [(hdm.2.1.1 E hE).1, E.row_nonempty, hdm.2.2.2.1, hE]

private lemma alphaP_eq_row_add_deficit {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀) :
    alphaP G T₀ = T₀.row.card + (deficit G T₀).toNat := by
  have hdef_nn := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  rw [deficit_eq_sub, T₀.long_of_le hle] at hdef_nn ⊢; omega

private lemma strip_sub_eq_of_excessive_diff {G : SimpleGraph V} {T₀ D' : Brick V} {X : Finset V}
    (hXne : X.Nonempty) (hXsub : X ⊆ D'.col) (hsub : IsSubBrick D' T₀) (hD'hor : D'.IsHorizontal)
    (hD'exc : IsExcessive G D') (hD'no : NoIsolated G D')
    (hdiff : (X.card : ℤ) - (neighborsInRow G T₀ X).card = (D'.col.card : ℤ) - D'.row.card) :
    X = D'.col := by
  by_contra hne
  have hk : ∀ Z, IsHole G D' Z → Z.vcount ≤ D'.col.card - 1 := fun Z hZ ↦ by
    have := (isExcessive_iff_forall_isHole_vcount_lt_long G D').mp hD'exc Z hZ
    rw [D'.long_of_ge hD'hor.le] at this; omega
  have hD'pos := D'.col_card_pos
  have hbd := sub_neighborsInRow_le_of_hole_bound hD'no hk (by omega) hXne
    (Finset.ssubset_iff_subset_ne.mpr ⟨hXsub, hne⟩)
  have hNsub : neighborsInRow G D' X ⊆ neighborsInRow G T₀ X := fun y hy ↦
    let ⟨hyD', x, hx, hadj⟩ := mem_neighborsInRow.mp hy
    mem_neighborsInRow.mpr ⟨hsub.1 hyD', x, hx, hadj⟩
  have := Finset.card_le_card hNsub; omega

/-- Vertical-strip characterization of `D` (`DM => MPIS`): any horizontal excessive
isolated-free sub-brick `D'` of `T₀` with `D'.imb = (deficit G T₀).toNat` whose vertical strip
contains a hole of `vcount = T₀.row.card + (deficit G T₀).toNat` equals `dec.dBlock`. -/
theorem excessiveDecomp_dBlock_eq_of_vstrip {G : SimpleGraph V} {T₀ D' : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) (hsub : IsSubBrick D' T₀)
    (hD'hor : D'.IsHorizontal) (hD'exc : IsExcessive G D') (hD'no : NoIsolated G D')
    (hD'imb : D'.imb = (deficit G T₀).toNat)
    (hV₀ : ∃ V₀ : Brick V, IsHole G T₀ V₀ ∧ V₀.col ⊆ D'.col ∧
      V₀.vcount = T₀.row.card + (deficit G T₀).toNat) :
    dec.dBlock = some D' := by
  classical
  obtain ⟨V₀, hV₀_hole, hV₀_col, hV₀_vc⟩ := hV₀
  have hno := dec.noIsolated hno_blocks
  have hD'imb_eq := D'.imb_of_ge hD'hor.le
  have himb_pos : 0 < D'.imb := by rw [hD'imb_eq, Brick.isHorizontal_iff] at *; omega
  have hisDef : IsDeficient G T₀ := by rw [isDeficient_iff]; rw [deficit_def] at hD'imb; omega
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp (dec.dBlock_isSome_iff.mpr hisDef)
  have hmh : IsMaxHole G T₀ V₀ := (isMaxHole_iff_vcount_eq_alphaP hV₀_hole).mpr
    (hV₀_vc.trans (alphaP_eq_row_add_deficit hle hne).symm)
  have hcol_def := hmh.col_sub_neighborsInRow_eq_deficit hno hle
  have hV₀_eq_D' : V₀.col = D'.col :=
    strip_sub_eq_of_excessive_diff V₀.col_nonempty hV₀_col hsub hD'hor hD'exc hD'no (by omega)
  rw [hV₀_eq_D'] at hcol_def
  have hNT_eq : neighborsInRow G T₀ D'.col = D'.row :=
    (Finset.eq_of_subset_of_card_le (fun y hy ↦ let ⟨x, hx, hadj⟩ := hD'no.2 y hy
      mem_neighborsInRow.mpr ⟨hsub.1 hy, x, hx, hadj⟩) (by omega)).symm
  obtain ⟨J, hJ, -⟩ := dec.eq_idealColSet_of_hall_deficiency hle hne hno_blocks hsub.2 hcol_def
  have hpw_btf : ∀ B ∈ dec.cBlocks ++ dec.eBlock.toList,
      ∀ x ∈ D.col, ∀ y ∈ B.row, ¬ G.Adj x y := by
    have hpw := ((isBTF_iff_pairwise G T₀ _).mp dec.isBTF).2
    rw [hD, Option.toList_some, List.cons_append, List.cons_append, List.nil_append,
      List.pairwise_cons] at hpw
    exact hpw.1
  have hDmem := dec.dBlock_mem_toList hD; have hDsp := dec.dBlock_spec D hD
  have hDcol_sub : D.col ⊆ D'.col := fun x hx ↦
    hJ.symm ▸ mem_idealColSet.mpr (Or.inl ⟨D, hD, hx⟩)
  have hDrow_sub : D.row ⊆ D'.row := fun y hy ↦
    let ⟨x, hx, hadj⟩ := (hno_blocks D hDmem).2 y hy
    hNT_eq ▸ mem_neighborsInRow.mpr ⟨(dec.isBTF.1.isSubBrick hDmem).1 hy, x, hDcol_sub hx, hadj⟩
  have hJ_bot : J = ⊥ := le_bot_iff.mp fun p hp ↦ by
    have hCp_col : (dec.cBlocks[p.val.1]).col ⊆ D'.col := fun x hx ↦
      hJ.symm ▸ mem_idealColSet.mpr (Or.inr ⟨p, hp, hx⟩)
    obtain ⟨x₁, hx₁⟩ := (dec.cBlocks[p.val.1]).col_nonempty
    obtain ⟨y₁, hy₁⟩ := (dec.cBlocks[p.val.1]).row_nonempty
    have hdisj := dec.isBTF.1.disjoint_of_mem_ne hDmem (dec.cBlock_mem_toList p.val)
      (dec.dBlock_ne_cBlock hD p.val)
    obtain ⟨x', hx', hadj'⟩ := (hno_blocks _ (dec.cBlock_mem_toList p.val)).2 y₁ hy₁
    have hy₁_D' : y₁ ∈ D'.row := hNT_eq ▸ mem_neighborsInRow.mpr
      ⟨(dec.isBTF.1.isSubBrick (dec.cBlock_mem_toList p.val)).1 hy₁, x', hCp_col hx', hadj'⟩
    have hRne : (D'.row \ D.row).Nonempty :=
      ⟨y₁, Finset.mem_sdiff.mpr ⟨hy₁_D', fun h ↦ Finset.disjoint_left.mp hdisj.1 h hy₁⟩⟩
    obtain ⟨y₀, hy₀D⟩ := D.row_nonempty
    let W : Brick V := ⟨D'.row \ D.row, D.col, hRne, D.col_nonempty,
      D'.disjoint.mono hDcol_sub Finset.sdiff_subset⟩
    have hvlt := (isExcessive_iff_forall_isHole_vcount_lt_long G D').mp hD'exc W
      ⟨⟨(Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨y₀, hDrow_sub hy₀D, Finset.notMem_sdiff_of_mem_right hy₀D⟩,
        (Finset.ssubset_iff_of_subset hDcol_sub).mpr
          ⟨x₁, hCp_col hx₁, fun h ↦ Finset.disjoint_left.mp hdisj.2 h hx₁⟩⟩,
        fun x hx y hy hadj ↦ by
          obtain ⟨hyD', hnyD⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨B, hB, hyB⟩ := (dec.isBTF.1.2.2.1 y).mp (hsub.1 hyD')
          rcases (dec.mem_toList_iff B).mp hB with hBD | ⟨i, rfl⟩ | hBE
          · exact hnyD (Option.some.inj (hD.symm.trans hBD) ▸ hyB)
          · exact hpw_btf _ (List.mem_append_left _ (List.getElem_mem i.2)) x hx y hyB hadj
          · exact hpw_btf B
              (List.mem_append_right _ (Option.mem_toList.mpr hBE)) x hx y hyB hadj⟩
    rw [Brick.vcount_def, D'.long_of_ge hD'hor.le] at hvlt
    change (D'.row \ D.row).card + D.col.card < D'.col.card at hvlt
    rw [Finset.card_sdiff_of_subset hDrow_sub] at hvlt
    have := Finset.card_le_card hDrow_sub; have := hDsp.2.2.2; omega
  have hcol_eq : D'.col = D.col := by rw [hJ, hJ_bot]; ext x; simp [mem_idealColSet, hD]
  have hrow_eq : D'.row = D.row := by
    rw [← hNT_eq, hcol_eq, show D.col = idealColSet dec ⊥ by ext x; simp [mem_idealColSet, hD]]
    ext y; rw [mem_neighborsInRow_idealColSet dec hno_blocks ⊥ y]; simp [hD]
  rw [hD, Brick.ext hrow_eq.symm hcol_eq.symm]

/-- Horizontal-strip characterization of `E` (`DM => MPIS`): any vertical excessive
isolated-free sub-brick `E'` of `T₀` with `E'.imb = (T₀.row.card - T₀.col.card) + (deficit G
T₀).toNat` whose horizontal strip contains a hole of `vcount = T₀.row.card + (deficit G
T₀).toNat` equals `dec.eBlock`. -/
theorem excessiveDecomp_eBlock_eq_of_hstrip {G : SimpleGraph V} {T₀ E' : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) (hsub : IsSubBrick E' T₀)
    (hE'ver : E'.IsVertical) (hE'exc : IsExcessive G E') (hE'no : NoIsolated G E')
    (hE'imb : E'.imb = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat)
    (hV₀ : ∃ V₀ : Brick V, IsHole G T₀ V₀ ∧ V₀.row ⊆ E'.row ∧
      V₀.vcount = T₀.row.card + (deficit G T₀).toNat) :
    dec.eBlock = some E' := by
  classical
  obtain ⟨V₀, hV₀_hole, hV₀_row, hV₀_vc⟩ := hV₀
  have hno := dec.noIsolated hno_blocks
  have hdef_nn : 0 ≤ deficit G T₀ := (not_isExcessive_iff_nonneg_deficit G T₀).mp hne
  have hE'imb_eq := E'.imb_of_le hE'ver.le
  have himb_pos : 0 < E'.imb := by rw [hE'imb_eq, Brick.isVertical_iff] at *; omega
  have hisE : ¬ T₀.IsBalanced ∨ IsDeficient G T₀ := by
    by_cases hbal : T₀.IsBalanced
    · rw [Brick.isBalanced_iff] at hbal; right
      rw [isDeficient_iff]; rw [deficit_def] at hE'imb; omega
    · exact Or.inl hbal
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (dec.eBlock_isSome_iff.mpr hisE)
  have hmh : IsMaxHole G T₀ V₀ := (isMaxHole_iff_vcount_eq_alphaP hV₀_hole).mpr
    (hV₀_vc.trans (alphaP_eq_row_add_deficit hle hne).symm)
  have hrow_def := hmh.row_sub_neighborsInCol_eq_deficit hno hle
  have hV₀_eq_E' : V₀.row = E'.row :=
    strip_sub_eq_of_excessive_diff (T₀ := T₀.transpose) (D' := E'.transpose)
      V₀.row_nonempty hV₀_row ⟨hsub.2, hsub.1⟩
      ((Brick.isHorizontal_transpose_iff_isVertical E').mpr hE'ver)
      ((isExcessive_transpose_iff G E').mpr hE'exc) ((noIsolated_transpose_iff G E').mpr hE'no)
      (by simp only [Brick.transpose_col, Brick.transpose_row, neighborsInRow_transpose]; omega)
  rw [hV₀_eq_E'] at hrow_def
  have hNT_eq : neighborsInCol G T₀ E'.row = E'.col :=
    (Finset.eq_of_subset_of_card_le (fun x hx ↦ let ⟨y, hy, hadj⟩ := hE'no.1 x hx
      mem_neighborsInCol.mpr ⟨hsub.2 hx, y, hy, hadj.symm⟩) (by omega)).symm
  obtain ⟨⟨J, hJ⟩, hVeq⟩ := (idealHoleEquiv dec hle hne hno_blocks).surjective ⟨V₀, hmh⟩
  have hV_eq : V₀ = idealHole dec hno_blocks J hJ := by
    simpa [idealHoleEquiv_apply] using congrArg Subtype.val hVeq.symm
  have hE'row_iff : ∀ y, y ∈ E'.row ↔
      (∃ i : CBlockPoset dec, i ∉ J ∧ y ∈ (dec.cBlocks[i.val.1]).row) ∨ y ∈ E.row := fun y ↦ by
    have hm : y ∈ V₀.row ↔ y ∈ T₀.row ∧ y ∉ neighborsInRow G T₀ (idealColSet dec J) := by
      rw [congrArg Brick.row hV_eq, idealHole_row, Finset.mem_sdiff]
    rw [hV₀_eq_E'] at hm; rw [hm, mem_sdiff_neighborsInRow_idealColSet dec hno_blocks J y]
    exact or_congr_right ⟨fun ⟨E₁, hE₁, h⟩ ↦ Option.some.inj (hE.symm.trans hE₁) ▸ h,
      fun h ↦ ⟨E, hE, h⟩⟩
  have hpw_btf : ∀ B ∈ dec.dBlock.toList ++ dec.cBlocks,
      ∀ x ∈ B.col, ∀ y ∈ E.row, ¬ G.Adj x y := by
    have hpw := ((isBTF_iff_pairwise G T₀ _).mp dec.isBTF).2
    rw [hE, Option.toList_some, List.pairwise_append] at hpw
    exact fun B hB x hx y hy ↦ hpw.2.2 B hB E List.mem_cons_self x hx y hy
  have hEmem := dec.eBlock_mem_toList hE; have hEsp := dec.eBlock_spec E hE
  have hErow_sub : E.row ⊆ E'.row := fun y hy ↦ (hE'row_iff y).mpr (Or.inr hy)
  have hEcol_sub : E.col ⊆ E'.col := fun x hx ↦
    let ⟨y, hy, hadj⟩ := (hno_blocks E hEmem).1 x hx
    hNT_eq ▸ mem_neighborsInCol.mpr
      ⟨(dec.isBTF.1.isSubBrick hEmem).2 hx, y, hErow_sub hy, hadj.symm⟩
  have hJ_univ : ∀ p : CBlockPoset dec, p ∈ J := fun p ↦ by_contra fun hp ↦ by
    have hCp_row : (dec.cBlocks[p.val.1]).row ⊆ E'.row := fun y hy ↦
      (hE'row_iff y).mpr (Or.inl ⟨p, hp, hy⟩)
    obtain ⟨y₁, hy₁⟩ := (dec.cBlocks[p.val.1]).row_nonempty
    obtain ⟨x₁, hx₁⟩ := (dec.cBlocks[p.val.1]).col_nonempty
    have hdisj := dec.isBTF.1.disjoint_of_mem_ne (dec.cBlock_mem_toList p.val) hEmem
      (dec.cBlock_ne_eBlock p.val hE)
    obtain ⟨y', hy', hadj'⟩ := (hno_blocks _ (dec.cBlock_mem_toList p.val)).1 x₁ hx₁
    have hx₁_E' : x₁ ∈ E'.col := hNT_eq ▸ mem_neighborsInCol.mpr
      ⟨(dec.isBTF.1.isSubBrick (dec.cBlock_mem_toList p.val)).2 hx₁, y', hCp_row hy', hadj'.symm⟩
    have hCne : (E'.col \ E.col).Nonempty :=
      ⟨x₁, Finset.mem_sdiff.mpr ⟨hx₁_E', fun h ↦ Finset.disjoint_left.mp hdisj.2 hx₁ h⟩⟩
    obtain ⟨x₀, hx₀E⟩ := E.col_nonempty
    let W : Brick V := ⟨E.row, E'.col \ E.col, E.row_nonempty, hCne,
      E'.disjoint.mono Finset.sdiff_subset hErow_sub⟩
    have hvlt := (isExcessive_iff_forall_isHole_vcount_lt_long G E').mp hE'exc W
      ⟨⟨(Finset.ssubset_iff_of_subset hErow_sub).mpr
          ⟨y₁, hCp_row hy₁, fun h ↦ Finset.disjoint_left.mp hdisj.1 hy₁ h⟩,
        (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨x₀, hEcol_sub hx₀E, Finset.notMem_sdiff_of_mem_right hx₀E⟩⟩,
        fun x hx y hy hadj ↦ by
          obtain ⟨hxE', hnxE⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨B, hB, hxB⟩ := (dec.isBTF.1.2.2.2 x).mp (hsub.2 hxE')
          rcases (dec.mem_toList_iff B).mp hB with hBD | ⟨i, rfl⟩ | hBE
          · exact hpw_btf B (List.mem_append_left _ (Option.mem_toList.mpr hBD)) x hxB y hy hadj
          · exact hpw_btf _ (List.mem_append_right _ (List.getElem_mem i.2)) x hxB y hy hadj
          · exact hnxE (Option.some.inj (hE.symm.trans hBE) ▸ hxB)⟩
    rw [Brick.vcount_def, E'.long_of_le hE'ver.le] at hvlt
    change E.row.card + (E'.col \ E.col).card < E'.row.card at hvlt
    rw [Finset.card_sdiff_of_subset hEcol_sub] at hvlt
    have := Finset.card_le_card hEcol_sub; have := hEsp.2.2.2; omega
  have hrow_eq : E'.row = E.row := by
    ext y; rw [hE'row_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨p, hp, _⟩ ↦ (hp (hJ_univ p)).elim) id, Or.inr⟩
  have hcol_eq : E'.col = E.col := by
    rw [← hNT_eq, hrow_eq]
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
      let ⟨y, hyE, hadj⟩ := (hno_blocks E hEmem).1 x hx
      mem_neighborsInCol.mpr ⟨(dec.isBTF.1.isSubBrick hEmem).2 hx, y, hyE, hadj.symm⟩
    obtain ⟨hxT, y, hyE, hadj⟩ := mem_neighborsInCol.mp hx
    obtain ⟨B, hB, hxB⟩ := (dec.isBTF.1.2.2.2 x).mp hxT
    rcases (dec.mem_toList_iff B).mp hB with hBD | ⟨i, rfl⟩ | hBE
    · exact (hpw_btf B (List.mem_append_left _ (Option.mem_toList.mpr hBD))
        x hxB y hyE hadj.symm).elim
    · exact (hpw_btf _ (List.mem_append_right _ (List.getElem_mem i.2))
        x hxB y hyE hadj.symm).elim
    · exact Option.some.inj (hE.symm.trans hBE) ▸ hxB
  rw [hE, Brick.ext hrow_eq.symm hcol_eq.symm]

/-- Theorem 8.3 (DM $\Rightarrow$ MPIS, `GridModelFinal_rev.tex:1550-1557`): for any maximum
matching `M₀` and any oracle `𝒜`, the DM-blocks `(dmDBrick, dmEBrick, dmCoreCols/dmCoreRows)`
match `dec := (excessiveDecompWith 𝒜 hle).1`, and under `¬ IsExcessive G T₀` any `D'`/`E'`
matching the DM strip-hole invariants equals `dec.dBlock`/`dec.eBlock`. -/
theorem dm_to_excessiveDecomp [DecidableEq V] {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T₀ : Brick V} (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀)
    {M₀ : Finset (V × V)} (hM₀ : IsMaxGridMatching G T₀ M₀) :
    let dec := (excessiveDecompWith 𝒜 hle).1
    dmDBrick G T₀ M₀ = dec.dBlock ∧ dmEBrick G T₀ M₀ = dec.eBlock ∧
      (dmCoreCols G T₀ M₀ = ∅ ↔ dec.cBlocks = []) ∧
      (∀ hneC : dec.cBlocks ≠ [],
        (dec.coreBrick hneC).col = dmCoreCols G T₀ M₀ ∧
        (dec.coreBrick hneC).row = dmCoreRows G T₀ M₀ ∧
        ∃ (hMC : IsGridMatching G (dec.coreBrick hneC)
            (M₀ ∩ ((dec.coreBrick hneC).row ×ˢ (dec.coreBrick hneC).col)))
          (hc : (M₀ ∩ ((dec.coreBrick hneC).row ×ˢ (dec.coreBrick hneC).col)).card =
            (dec.coreBrick hneC).col.card),
          ∀ B : Brick V, B ∈ dec.cBlocks ↔
            ∃ C : @Quiver.StronglyConnectedComponent (dec.coreBrick hneC).col
                ⟨(embeddedDigraph G (dec.coreBrick hneC)
                  (M₀ ∩ ((dec.coreBrick hneC).row ×ˢ (dec.coreBrick hneC).col))).AdjHom⟩,
              sccBrick (dec.coreBrick_properties hneC).2.1 hMC hc C = B) ∧
      (¬ IsExcessive G T₀ →
        (∀ D' : Brick V, IsSubBrick D' T₀ → D'.IsHorizontal → IsExcessive G D' →
          NoIsolated G D' → D'.imb = (deficit G T₀).toNat →
          (∃ V₀ : Brick V, IsHole G T₀ V₀ ∧ V₀.col ⊆ D'.col ∧
            V₀.vcount = T₀.row.card + (deficit G T₀).toNat) →
          dec.dBlock = some D') ∧
        ∀ E' : Brick V, IsSubBrick E' T₀ → E'.IsVertical → IsExcessive G E' →
          NoIsolated G E' → E'.imb = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat →
          (∃ V₀ : Brick V, IsHole G T₀ V₀ ∧ V₀.row ⊆ E'.row ∧
            V₀.vcount = T₀.row.card + (deficit G T₀).toNat) →
          dec.eBlock = some E') := by
  let dec := (excessiveDecompWith 𝒜 hle).1
  have hno_b := forall_noIsolated_excessiveDecompWith 𝒜 hle hno
  have hdm := dm_eq_excessiveDecomp dec hle hno_b hM₀
  exact ⟨hdm.2.2.1, hdm.2.2.2.1, hdm.2.2.2.2.1, hdm.2.2.2.2.2, fun hne ↦
    ⟨fun _ h₁ h₂ h₃ h₄ h₅ h₆ ↦
        excessiveDecomp_dBlock_eq_of_vstrip dec hle hne hno_b h₁ h₂ h₃ h₄ h₅ h₆,
     fun _ h₁ h₂ h₃ h₄ h₅ h₆ ↦
        excessiveDecomp_eBlock_eq_of_hstrip dec hle hne hno_b h₁ h₂ h₃ h₄ h₅ h₆⟩⟩

end DMExcessiveEquivalence

section SymmetryAndDMIrreducibility

variable {V : Type*}

private lemma component_all_of_partition {G : SimpleGraph V} {T₀ : Brick V} {W : List (Brick V)}
    (hpart : IsComponentBrickPartition G T₀ W) (hexc : IsExcessive G T₀) :
    (T₀.IsHorizontal → ∀ B ∈ W, IsAtomic G B ∧ B.IsHorizontal ∧ ¬ B.IsBalanced) ∧
      (T₀.IsVertical → ∀ B ∈ W, IsAtomic G B ∧ B.IsVertical ∧ ¬ B.IsBalanced) := by
  by_cases hconn : (T₀.induceGraph (brickGraph G T₀)).Connected
  · obtain ⟨B₀, rfl⟩ := List.length_eq_one_iff.mp (hpart.connected_iff_length_eq_one.mp hconn)
    have hp := (isComponentBrickPartition_def G T₀ [B₀]).mp hpart
    have hEq : B₀ = T₀ := IsSubBrick.antisymm (hpart.subBrick List.mem_cons_self)
      ⟨fun y hy ↦ let ⟨_, hB', hyV⟩ := hp.2.1 y (T₀.row_subset_verts hy)
        (Brick.mem_verts.mp (List.mem_singleton.mp hB' ▸ hyV)).elim
          (fun h ↦ (T₀.notMem_col_of_mem_row hy ((hpart.subBrick List.mem_cons_self).2 h)).elim) id,
       fun x hx ↦ let ⟨_, hB', hxV⟩ := hp.2.1 x (T₀.col_subset_verts hx)
        (Brick.mem_verts.mp (List.mem_singleton.mp hB' ▸ hxV)).elim id
          fun h ↦ (T₀.notMem_row_of_mem_col hx ((hpart.subBrick List.mem_cons_self).1 h)).elim⟩
    subst hEq
    exact ⟨fun hh B hB ↦ (List.mem_singleton.mp hB) ▸ ⟨⟨hconn, hexc⟩, hh, fun hb ↦ by
        rw [Brick.isHorizontal_iff] at hh; rw [Brick.isBalanced_iff] at hb; omega⟩,
      fun hv B hB ↦ (List.mem_singleton.mp hB) ▸ ⟨⟨hconn, hexc⟩, hv, fun hb ↦ by
        rw [Brick.isVertical_iff] at hv; rw [Brick.isBalanced_iff] at hb; omega⟩⟩
  · obtain ⟨_, _, hatom, hv, hh⟩ := hpart.unbalanced_and_atomic_of_disconnected hexc hconn
    exact ⟨fun hhor B hB ↦ ⟨(hatom B hB).1, hh hhor B hB, (hatom B hB).2.1⟩,
      fun hver B hB ↦ ⟨(hatom B hB).1, hv hver B hB, (hatom B hB).2.1⟩⟩

/-- Structural symmetry of `D` and `E` (Theorem 8.1 / Corollary 4.3, lines 1520--1530):
`D.transpose` and `E` are both vertical excessive bricks of imbalances `(deficit G T₀).toNat`
and `(T₀.row.card - T₀.col.card) + (deficit G T₀).toNat`, admitting component brick partitions
`W_D` and `W_E` into horizontal (resp. vertical) unbalanced atomic blocks whose imbalances sum to
the respective block imbalances, with `W_D.map Brick.transpose` partitioning `D.transpose`. -/
theorem dBlock_eBlock_structural_symmetry {G : SimpleGraph V} {T₀ D E : Brick V}
    (dec : ExcessiveDecomp G T₀) (hD : dec.dBlock = some D) (hE : dec.eBlock = some E)
    (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    D.transpose.IsVertical ∧ IsExcessive G D.transpose ∧
      D.transpose.imb = (deficit G T₀).toNat ∧
      E.IsVertical ∧ IsExcessive G E ∧
      E.imb = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat ∧
      ∃ W_D W_E : List (Brick V),
        IsComponentBrickPartition G D W_D ∧
        IsComponentBrickPartition G E W_E ∧
        IsComponentBrickPartition G D.transpose (W_D.map Brick.transpose) ∧
        (∀ B ∈ W_D, IsAtomic G B ∧ B.IsHorizontal ∧ ¬ B.IsBalanced) ∧
        (∀ B ∈ W_E, IsAtomic G B ∧ B.IsVertical ∧ ¬ B.IsBalanced) ∧
        (W_D.map Brick.imb).sum = (deficit G T₀).toNat ∧
        (W_E.map Brick.imb).sum = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat := by
  obtain ⟨hDhor, hDexc, hDimb, _⟩ := dec.dBlock_spec D hD
  obtain ⟨hEver, hEexc, hEimb, _⟩ := dec.eBlock_spec E hE
  obtain ⟨W_D, hWD⟩ := exists_isComponentBrickPartition (hno_blocks D (dec.dBlock_mem_toList hD))
  obtain ⟨W_E, hWE⟩ := exists_isComponentBrickPartition (hno_blocks E (dec.eBlock_mem_toList hE))
  refine ⟨(Brick.isVertical_transpose_iff_isHorizontal D).mpr hDhor,
    (isExcessive_transpose_iff G D).mpr hDexc, by simpa using hDimb,
    hEver, hEexc, hEimb, W_D, W_E, hWD, hWE, isComponentBrickPartition_transpose hWD,
    (component_all_of_partition hWD hDexc).1 hDhor,
    (component_all_of_partition hWE hEexc).2 hEver,
    (hWD.sum_imb_eq_imb_of_isExcessive hDexc).trans hDimb,
    (hWE.sum_imb_eq_imb_of_isExcessive hEexc).trans hEimb⟩

/-- Definition 3.8 (`GridModelFinal_rev.tex:335-337`): a brick `T₀` is *DM-irreducible* if it is
grid connected (`IsGridConnected G T₀`) and every MPIS-driven excessive decomposition returns
`[T₀]`. -/
def IsDMIrreducible (G : SimpleGraph V) (T₀ : Brick V) : Prop :=
  IsGridConnected G T₀ ∧ ∀ 𝒜 : MaxHoleAlg G, btfDecompWith G 𝒜 T₀ = [T₀]

theorem isDMIrreducible_def (G : SimpleGraph V) (T₀ : Brick V) :
    IsDMIrreducible G T₀ ↔
      IsGridConnected G T₀ ∧ ∀ 𝒜 : MaxHoleAlg G, btfDecompWith G 𝒜 T₀ = [T₀] := Iff.rfl

@[grind =] theorem isDMIrreducible_iff {G : SimpleGraph V} {T₀ : Brick V} :
    IsDMIrreducible G T₀ ↔
      IsGridConnected G T₀ ∧ ∀ 𝒜 : MaxHoleAlg G, btfDecompWith G 𝒜 T₀ = [T₀] := Iff.rfl

/-- Unconditional characterization of `IsDMIrreducible` as `IsGridConnected ∧ IsExcessive`. -/
theorem isDMIrreducible_iff_isGridConnected_and_isExcessive {G : SimpleGraph V} {T₀ : Brick V} :
    IsDMIrreducible G T₀ ↔ IsGridConnected G T₀ ∧ IsExcessive G T₀ := by
  refine ⟨fun ⟨hg, hdec⟩ ↦ ⟨hg, by_contra fun hne ↦ ?_⟩,
    fun ⟨hg, hexc⟩ ↦ ⟨hg, fun 𝒜 ↦ btfDecompWith_of_isExcessive 𝒜 hexc⟩⟩
  let 𝒜 := classicalMaxHoleAlg G
  have hlen := congrArg List.length ((hdec 𝒜).symm.trans (btfDecompWith_of_not_isExcessive 𝒜 hne))
  rw [List.length_singleton, List.length_append] at hlen
  have := btfDecompWith_nonempty G 𝒜
    (vertAux T₀ (𝒜.getOfNotExcessive hne).1 (𝒜.getOfNotExcessive hne).2.1.1)
  have := btfDecompWith_nonempty G 𝒜
    (horizAux T₀ (𝒜.getOfNotExcessive hne).1 (𝒜.getOfNotExcessive hne).2.1.1)
  omega

/-- Every atomic brick is DM-irreducible (unconditionally). -/
theorem IsAtomic.isDMIrreducible {G : SimpleGraph V} {T₀ : Brick V} (h : IsAtomic G T₀) :
    IsDMIrreducible G T₀ :=
  isDMIrreducible_iff_isGridConnected_and_isExcessive.mpr
    ⟨(isGridConnected_iff_connected h.noIsolated).mpr h.1, h.2⟩

/-- Under `NoIsolated G T₀`, DM-irreducibility is equivalent to graph connectivity plus
excessiveness. -/
theorem isDMIrreducible_iff_connected_and_isExcessive {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) :
    IsDMIrreducible G T₀ ↔ (T₀.induceGraph (brickGraph G T₀)).Connected ∧ IsExcessive G T₀ := by
  rw [isDMIrreducible_iff_isGridConnected_and_isExcessive, isGridConnected_iff_connected hno]

/-- Corollary 8.16 (`GridModelFinal_rev.tex:1826-1828`): under `NoIsolated G T₀`, DM-irreducibility
is equivalent to atomicity (`IsAtomic G T₀`). -/
theorem isDMIrreducible_iff_isAtomic {G : SimpleGraph V} {T₀ : Brick V} (hno : NoIsolated G T₀) :
    IsDMIrreducible G T₀ ↔ IsAtomic G T₀ := by
  rw [isDMIrreducible_iff_connected_and_isExcessive hno, isAtomic_iff]

/-- Definition 3.8 / Corollary 8.16 in `ExcessiveDecomp` form: under `hle` and `NoIsolated G T₀`,
`T₀` is DM-irreducible iff it is connected and for every `𝒜`, `(excessiveDecompWith 𝒜 hle).1` has
`dBlock = none` and either a single balanced `C`-block `[T₀]` (`eBlock = none`) or a single
vertical `E`-block `some T₀` (`cBlocks = []`). -/
theorem isDMIrreducible_iff_excessiveDecompWith {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    IsDMIrreducible G T₀ ↔
      (T₀.induceGraph (brickGraph G T₀)).Connected ∧
        ∀ 𝒜 : MaxHoleAlg G,
          let dec := (excessiveDecompWith 𝒜 hle).1
          dec.dBlock = none ∧
            ((T₀.IsBalanced ∧ dec.cBlocks = [T₀] ∧ dec.eBlock = none) ∨
              (T₀.IsVertical ∧ dec.cBlocks = [] ∧ dec.eBlock = some T₀)) := by
  rw [isDMIrreducible_iff_connected_and_isExcessive hno]
  refine and_congr_right fun _ ↦ ⟨fun hexc 𝒜 ↦ ?_, fun hall ↦ ?_⟩
  · have h := (excessiveDecompWith 𝒜 hle).1.eq_singleton_of_isExcessive hle hexc
    exact ⟨h.1, h.2.2⟩
  · obtain ⟨_, hcase⟩ := hall (classicalMaxHoleAlg G)
    rcases hcase with ⟨_, hcb, _⟩ | ⟨_, _, hE⟩
    · exact ((excessiveDecompWith (classicalMaxHoleAlg G) hle).1.cBlocks_spec T₀
        (by rw [hcb]; simp)).2
    · exact ((excessiveDecompWith (classicalMaxHoleAlg G) hle).1.eBlock_spec T₀ hE).2.1

end SymmetryAndDMIrreducibility

end Papers.arxiv_2608_20051
