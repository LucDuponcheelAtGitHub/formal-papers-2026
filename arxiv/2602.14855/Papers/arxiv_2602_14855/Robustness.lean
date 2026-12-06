module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan DeWolfe, Paweł Prałat, François
   Théberge, "A Pragmatic Method for Comparing Clusterings with Overlaps and Outliers",
   arXiv:2602.14855 (v2), https://arxiv.org/abs/2602.14855v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_14855.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robustness of $F^*_w$ and $F^*_{wo}$ Under Single-Object Edits

Formalization of the robustness analysis of $F^*_w$ and $F^*_{wo}$ under single-object cluster
edits from `arXiv:2602.14855v2` (*A Pragmatic Method for Comparing Clusterings with Overlaps and
Outliers*): single-object edit operations (`addToCluster`, `removeFromCluster`,
`addSingletonCluster`, `removeSingletonCluster`), pairwise and best-match perturbation bounds,
asymmetric cluster-weighted $\mathcal{O}(1/A)$ and $\gamma$/$\Gamma$-controlled bounds, the
sharp `K = 4` robustness theorem for $F^*_{wo}$ under explicit non-collision and post-removal
matching conditions, uniform `Asymptotics.IsBigO ⊤` formulations, the $\mathcal{O}(1/|X|)$ remark
under bounded affected-cluster count and bounded object-cluster membership, and a `Fin 4` witness.

## Main declarations

- `Papers.arxiv_2602_14855.addToCluster`, `Papers.arxiv_2602_14855.removeFromCluster`,
  `Papers.arxiv_2602_14855.addSingletonCluster`,
  `Papers.arxiv_2602_14855.removeSingletonCluster`: single-object edit operations.
- `Papers.arxiv_2602_14855.abs_fStar_sub_fStar_insert_le_left`,
  `Papers.arxiv_2602_14855.abs_fStar_sub_fStar_insert_le_right`,
  `Papers.arxiv_2602_14855.abs_clusterMatchScore_sub_clusterMatchScore_insert_le`: pairwise and
  best-match perturbation bounds.
- `Papers.arxiv_2602_14855.exists_const_asymWeightedFStar_move_le`,
  `Papers.arxiv_2602_14855.abs_asymWeightedFStar_right_sub_addToCluster_le`,
  `Papers.arxiv_2602_14855.abs_asymWeightedFStar_right_sub_addSingletonCluster_le`,
  `Papers.arxiv_2602_14855.abs_asymWeightedFStar_right_sub_addToCluster_le_of_membership_le`,
  `Papers.arxiv_2602_14855.abs_asymWeightedFStar_right_sub_removeFromCluster_le_of_membership_le`
  : asymmetric cluster-weighted stability bounds.
- `Papers.arxiv_2602_14855.robustBound`,
  `Papers.arxiv_2602_14855.abs_asymFStarWO_sub_addToCluster_le`,
  `Papers.arxiv_2602_14855.exists_const_fStarWO_robust`: sharp robustness theorem for $F^*_{wo}$.
- `Papers.arxiv_2602_14855.IsValidSingleObjectEdit`,
  `Papers.arxiv_2602_14855.ValidSingleObjectEdit`,
  `Papers.arxiv_2602_14855.isBigO_asymWeightedFStar_singleObjectEdit`,
  `Papers.arxiv_2602_14855.isBigO_asymWeightedFStar_singleObjectEdit_nat`,
  `Papers.arxiv_2602_14855.isBigO_fStarWO_singleObjectEdit`,
  `Papers.arxiv_2602_14855.abs_fStarWO_sub_le_inv_card_of_count_le`,
  `Papers.arxiv_2602_14855.isBigO_fStarWO_inv_card_of_count_le`,
  `Papers.arxiv_2602_14855.abs_fStarWO_sub_le_inv_card_of_maxMembership_le`,
  `Papers.arxiv_2602_14855.isBigO_fStarWO_inv_card_of_maxMembership_le`,
  `Papers.arxiv_2602_14855.witness_fStarWO_robust_edits`: uniform `Asymptotics.IsBigO ⊤`
  statements of Lemma 4 and Theorem 3, bounded-count and bounded-membership $\mathcal{O}(1/|X|)$
  corollaries, and a `Fin 4` witness.

## Source correspondence

- Section 4 (*Properties*, `main.tex` lines 208–239) and Appendix A (*Proof of Theorem 3*,
  `app:proof`, `main.tex` lines 361–532): `lem:one` (`abs_fStar_sub_fStar_insert_le_left`,
  `abs_fStar_sub_fStar_insert_le_right`), repaired `lem:two`
  (`exists_const_asymWeightedFStar_move_le`, `isBigO_asymWeightedFStar_singleObjectEdit`,
  `isBigO_asymWeightedFStar_singleObjectEdit_nat`, restricted to nonempty `C₁`), `lem:three`
  (`gammaAdd`, `abs_asymWeightedFStar_right_sub_addToCluster_le`), repaired `thm:robust`
  (`exists_const_fStarWO_robust`, `isBigO_fStarWO_singleObjectEdit`, allowing `C₁ = ∅` for
  `addSingletonCluster`), and the $\mathcal{O}(1/|X|)$ remark at `main.tex` line 226
  (`robustBound_le_of_count_le`, `abs_fStarWO_sub_le_inv_card_of_count_le`,
  `isBigO_fStarWO_inv_card_of_count_le`, `abs_fStarWO_sub_le_inv_card_of_maxMembership_le`,
  `isBigO_fStarWO_inv_card_of_maxMembership_le`).

## Formalization notes

Theorem 3 (`thm:robust`) and Lemma 4 (`lem:two`) require explicit non-collision hypotheses
(`insert x c ∉ C₁` / `c.erase x ∉ C₁`) and the post-removal matching count `gammaRemove` for
removal edits; see `Papers/arxiv_2602_14855/README.md` (`## Formalization Notes`) and
`Counterexamples.lean` for compiling counterexamples to the unguarded statements.
-/

public section

namespace Papers.arxiv_2602_14855

/-! ### Single-Object Cluster Editing Operations -/

section ClusterEdits

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Replace cluster `c` in `C` with `insert x c`. If `c ∉ C`, inserts `insert x c` into `C`. -/
@[expose, nolint defsWithUnderscore]
def addToCluster (C : Clustering α) (c : Finset α) (x : α) : Clustering α where
  clusters := insert (insert x c) (C.clusters.erase c)
  nonempty_mem d hd := (Finset.mem_insert.mp hd).elim
    (fun h ↦ h ▸ Finset.insert_nonempty x c)
    (fun hd' ↦ C.nonempty_mem d (Finset.mem_of_mem_erase hd'))

/-- Underlying finset of clusters of `addToCluster`. -/
lemma clusters_addToCluster (C : Clustering α) (c : Finset α) (x : α) :
    (addToCluster C c x).clusters = insert (insert x c) (C.clusters.erase c) := rfl

/-- Membership characterization for `addToCluster`. -/
@[simp, grind =]
lemma mem_addToCluster_iff {C : Clustering α} {c d : Finset α} {x : α} :
    d ∈ addToCluster C c x ↔ d = insert x c ∨ (d ≠ c ∧ d ∈ C) := by
  simp [Clustering.mem_iff, clusters_addToCluster, Finset.mem_insert, Finset.mem_erase]

/-- Adding `x` to `c ∈ C` preserves the cluster count when `insert x c ∉ C`. -/
lemma card_clusters_addToCluster {C : Clustering α} {c : Finset α} {x : α}
    (hc : c ∈ C) (hins : insert x c ∉ C) :
    (addToCluster C c x).clusters.card = C.clusters.card := by
  rw [clusters_addToCluster,
    Finset.card_insert_of_notMem (fun h ↦ hins (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hc]
  have hpos : 0 < C.clusters.card := Finset.card_pos.mpr ⟨c, hc⟩; omega

/-- Adding `x ∉ c` to `c ∈ C` increases `totalSize` by `1` when `insert x c ∉ C`. -/
lemma totalSize_addToCluster {C : Clustering α} {c : Finset α} {x : α}
    (hc : c ∈ C) (hx : x ∉ c) (hins : insert x c ∉ C) :
    (addToCluster C c x).totalSize = C.totalSize + 1 := by
  rw [Clustering.totalSize_def, clusters_addToCluster,
    Finset.sum_insert (fun h ↦ hins (Finset.mem_of_mem_erase h)), Finset.card_insert_of_notMem hx]
  have hsum := Finset.add_sum_erase C.clusters Finset.card hc; rw [Clustering.totalSize_def]; omega

/-- Covered objects after `addToCluster` when `c ∈ C`. -/
lemma covered_addToCluster {C : Clustering α} {c : Finset α} {x : α} (hc : c ∈ C) :
    (addToCluster C c x).covered = insert x C.covered := by
  ext y; simp only [Clustering.mem_covered_iff, mem_addToCluster_iff, Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, rfl | ⟨_, hd⟩, hy⟩
    · exact (Finset.mem_insert.mp hy).elim Or.inl (fun hyc ↦ Or.inr ⟨c, hc, hyc⟩)
    · exact Or.inr ⟨d, hd, hy⟩
  · rintro (rfl | ⟨d, hd, hy⟩)
    · exact ⟨insert y c, Or.inl rfl, Finset.mem_insert_self y c⟩
    · exact if hdc : d = c then ⟨insert x c, Or.inl rfl, Finset.mem_insert_of_mem (hdc ▸ hy)⟩
        else ⟨d, Or.inr ⟨hdc, hd⟩, hy⟩

/-- Outliers after `addToCluster` when `c ∈ C`. -/
lemma outliers_addToCluster [Fintype α] {C : Clustering α} {c : Finset α} {x : α} (hc : c ∈ C) :
    (addToCluster C c x).outliers = C.outliers.erase x := by
  ext y; simp only [Clustering.outliers_def, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_erase]; rw [covered_addToCluster hc, Finset.mem_insert]; tauto

/-- Replace cluster `c` in `C` with `c.erase x`, provided `c.erase x` is nonempty. -/
@[expose, nolint defsWithUnderscore]
def removeFromCluster (C : Clustering α) (c : Finset α) (x : α)
    (hce : (c.erase x).Nonempty) : Clustering α where
  clusters := insert (c.erase x) (C.clusters.erase c)
  nonempty_mem d hd := (Finset.mem_insert.mp hd).elim (fun h ↦ h ▸ hce)
    (fun hd' ↦ C.nonempty_mem d (Finset.mem_of_mem_erase hd'))

/-- Underlying finset of clusters of `removeFromCluster`. -/
lemma clusters_removeFromCluster (C : Clustering α) (c : Finset α) (x : α)
    (hce : (c.erase x).Nonempty) :
    (removeFromCluster C c x hce).clusters = insert (c.erase x) (C.clusters.erase c) := rfl

/-- Membership characterization for `removeFromCluster`. -/
@[simp, grind =]
lemma mem_removeFromCluster_iff {C : Clustering α} {c d : Finset α} {x : α}
    (hce : (c.erase x).Nonempty) :
    d ∈ removeFromCluster C c x hce ↔ d = c.erase x ∨ (d ≠ c ∧ d ∈ C) := by
  simp [Clustering.mem_iff, clusters_removeFromCluster, Finset.mem_insert, Finset.mem_erase]

/-- Re-inserting `x` into `c.erase x` inverts `removeFromCluster` when `c ∈ C`, `x ∈ c`, and
`c.erase x ∉ C`. -/
lemma addToCluster_removeFromCluster {C : Clustering α} {c : Finset α} {x : α}
    (hc : c ∈ C) (hx : x ∈ c) (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C) :
    addToCluster (removeFromCluster C c x hce) (c.erase x) x = C := by
  ext d; simp only [← Clustering.mem_iff, mem_addToCluster_iff, mem_removeFromCluster_iff hce,
    Finset.insert_erase hx]
  refine ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hc) (fun ⟨hne, h'⟩ ↦ h'.elim (absurd · hne) And.right),
    fun hd ↦ if hdc : d = c then Or.inl hdc else Or.inr ⟨fun h ↦ hrem (h ▸ hd), Or.inr ⟨hdc, hd⟩⟩⟩

private lemma removeFromCluster_add_facts {C : Clustering α} {c : Finset α} {x : α}
    (hc : c ∈ C) (hx : x ∈ c) (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C) :
    addToCluster (removeFromCluster C c x hce) (c.erase x) x = C ∧
      c.erase x ∈ removeFromCluster C c x hce ∧ x ∉ c.erase x ∧
      insert x (c.erase x) ∉ removeFromCluster C c x hce := by
  refine ⟨addToCluster_removeFromCluster hc hx hce hrem,
    (mem_removeFromCluster_iff hce).mpr (Or.inl rfl), Finset.notMem_erase x c, ?_⟩
  rw [Finset.insert_erase hx, mem_removeFromCluster_iff hce]
  exact fun h ↦ h.elim (fun h1 ↦ Finset.notMem_erase x c (h1 ▸ hx)) (fun ⟨hne, _⟩ ↦ hne rfl)

/-- Removing `x` from `c ∈ C` preserves cluster count when `c.erase x ∉ C`. -/
lemma card_clusters_removeFromCluster {C : Clustering α} {c : Finset α} {x : α}
    (hc : c ∈ C) (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C) :
    (removeFromCluster C c x hce).clusters.card = C.clusters.card := by
  rw [clusters_removeFromCluster,
    Finset.card_insert_of_notMem (fun h ↦ hrem (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hc]
  have hpos : 0 < C.clusters.card := Finset.card_pos.mpr ⟨c, hc⟩; omega

/-- Removing `x ∈ c` from `c ∈ C` decreases `totalSize` by `1` when `c.erase x ∉ C`. -/
lemma totalSize_removeFromCluster {C : Clustering α} {c : Finset α} {x : α}
    (hc : c ∈ C) (hx : x ∈ c) (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C) :
    (removeFromCluster C c x hce).totalSize + 1 = C.totalSize := by
  obtain ⟨heq, hc', hx', hins'⟩ := removeFromCluster_add_facts hc hx hce hrem
  have hts := totalSize_addToCluster hc' hx' hins'; rw [heq] at hts; exact hts.symm

/-- `removeFromCluster` commutes with injective embeddings. -/
lemma removeFromCluster_map (f : α ↪ β) (C : Clustering α) (c : Finset α) (x : α)
    (hce : (c.erase x).Nonempty)
    (hce' : ((c.map f).erase (f x)).Nonempty := by simpa [Finset.map_erase] using hce.map f) :
    (removeFromCluster C c x hce).map f = removeFromCluster (C.map f) (c.map f) (f x) hce' := by
  ext d; simp only [Clustering.clusters_map, clusters_removeFromCluster, Finset.mem_map,
    Finset.mem_insert, Finset.mem_erase, Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl | ⟨hac, haC⟩, rfl⟩
    · exact Or.inl (Finset.map_erase f c x)
    · exact Or.inr ⟨fun h ↦ hac (Finset.map_injective f h), a, haC, rfl⟩
  · rintro (rfl | ⟨hdc, a, haC, rfl⟩)
    · exact ⟨c.erase x, Or.inl rfl, Finset.map_erase f c x⟩
    · exact ⟨a, Or.inr ⟨fun h ↦ hdc (congrArg (Finset.map f) h), haC⟩, rfl⟩

/-- Insert the singleton cluster `{x}` into `C`. -/
@[expose, nolint defsWithUnderscore]
def addSingletonCluster (C : Clustering α) (x : α) : Clustering α where
  clusters := insert {x} C.clusters
  nonempty_mem d hd := (Finset.mem_insert.mp hd).elim
    (fun h ↦ h ▸ Finset.singleton_nonempty x) (fun hd' ↦ C.nonempty_mem d hd')

/-- Underlying finset of clusters of `addSingletonCluster`. -/
lemma clusters_addSingletonCluster (C : Clustering α) (x : α) :
    (addSingletonCluster C x).clusters = insert {x} C.clusters := rfl

/-- Membership characterization for `addSingletonCluster`. -/
@[simp, grind =]
lemma mem_addSingletonCluster_iff {C : Clustering α} {d : Finset α} {x : α} :
    d ∈ addSingletonCluster C x ↔ d = {x} ∨ d ∈ C := by
  simp [Clustering.mem_iff, clusters_addSingletonCluster]

/-- Inserting `{x}` when `{x} ∉ C` increases `clusters.card` by `1`. -/
lemma card_clusters_addSingletonCluster {C : Clustering α} {x : α} (hxs : {x} ∉ C) :
    (addSingletonCluster C x).clusters.card = C.clusters.card + 1 := by
  rw [clusters_addSingletonCluster, Finset.card_insert_of_notMem hxs]

/-- Inserting `{x}` when `{x} ∉ C` increases `totalSize` by `1`. -/
lemma totalSize_addSingletonCluster {C : Clustering α} {x : α} (hxs : {x} ∉ C) :
    (addSingletonCluster C x).totalSize = C.totalSize + 1 := by
  rw [Clustering.totalSize_def, clusters_addSingletonCluster, Finset.sum_insert hxs,
    Finset.card_singleton, ← Clustering.totalSize_def]; omega

/-- Covered objects after `addSingletonCluster`. -/
lemma covered_addSingletonCluster (C : Clustering α) (x : α) :
    (addSingletonCluster C x).covered = insert x C.covered := by
  ext y; simp only [Clustering.mem_covered_iff, mem_addSingletonCluster_iff, Finset.mem_insert]
  refine ⟨fun ⟨d, hd, hy⟩ ↦ hd.elim (fun h ↦ Or.inl (Finset.mem_singleton.mp (h ▸ hy)))
      (fun hd' ↦ Or.inr ⟨d, hd', hy⟩),
    fun h ↦ h.elim (fun hy ↦ ⟨{y}, Or.inl (hy ▸ rfl), Finset.mem_singleton_self y⟩)
      (fun ⟨d, hd, hy⟩ ↦ ⟨d, Or.inr hd, hy⟩)⟩

/-- Outliers after `addSingletonCluster`. -/
lemma outliers_addSingletonCluster [Fintype α] (C : Clustering α) (x : α) :
    (addSingletonCluster C x).outliers = C.outliers.erase x := by
  ext y; simp only [Clustering.outliers_def, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_erase]; rw [covered_addSingletonCluster C x, Finset.mem_insert]; tauto

/-- Delete the singleton cluster `{x}` from `C`. -/
@[expose, nolint defsWithUnderscore]
def removeSingletonCluster (C : Clustering α) (x : α) : Clustering α where
  clusters := C.clusters.erase {x}
  nonempty_mem d hd := C.nonempty_mem d (Finset.mem_of_mem_erase hd)

/-- Underlying finset of clusters of `removeSingletonCluster`. -/
lemma clusters_removeSingletonCluster (C : Clustering α) (x : α) :
    (removeSingletonCluster C x).clusters = C.clusters.erase {x} := rfl

/-- Membership characterization for `removeSingletonCluster`. -/
@[simp, grind =]
lemma mem_removeSingletonCluster_iff {C : Clustering α} {d : Finset α} {x : α} :
    d ∈ removeSingletonCluster C x ↔ d ≠ {x} ∧ d ∈ C := by
  simp [Clustering.mem_iff, clusters_removeSingletonCluster]

/-- Re-inserting `{x}` inverts `removeSingletonCluster` when `{x} ∈ C`. -/
lemma addSingletonCluster_removeSingletonCluster {C : Clustering α} {x : α} (hx : {x} ∈ C) :
    addSingletonCluster (removeSingletonCluster C x) x = C := by
  ext d
  simp only [← Clustering.mem_iff, mem_addSingletonCluster_iff, mem_removeSingletonCluster_iff]
  exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hx) And.right,
    fun hd ↦ if hdx : d = {x} then Or.inl hdx else Or.inr ⟨hdx, hd⟩⟩

/-- Deleting `{x}` when `{x} ∈ C` decreases `totalSize` by `1`. -/
lemma totalSize_removeSingletonCluster {C : Clustering α} {x : α} (hx : {x} ∈ C) :
    (removeSingletonCluster C x).totalSize + 1 = C.totalSize := by
  have hts := totalSize_addSingletonCluster (C := removeSingletonCluster C x) (x := x)
    (show {x} ∉ removeSingletonCluster C x by simp)
  rw [addSingletonCluster_removeSingletonCluster hx] at hts; exact hts.symm

end ClusterEdits

/-! ### Pairwise and Best-Match Perturbation Bounds -/

section PairwisePerturbation

variable {α : Type*} [DecidableEq α]

private lemma abs_fStar_sub_fStar_insert_le_union {A B : Finset α} {x : α}
    (hxA : x ∉ A) (hAB : (A ∪ B).Nonempty) :
    |fStar A B - fStar (insert x A) B| ≤ 1 / ((A ∪ B).card : ℝ) := by
  rw [fStar_def, fStar_def]
  have hu_pos : (0 : ℝ) < ((A ∪ B).card : ℝ) := Nat.cast_pos.mpr hAB.card_pos
  by_cases hxB : x ∈ B
  · rw [Finset.insert_inter_of_mem hxB, show insert x A ∪ B = A ∪ B by
        rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right A hxB)],
      Finset.card_insert_of_notMem (fun h ↦ hxA (Finset.mem_inter.mp h).1)]
    push_cast
    rw [show ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) -
        (((A ∩ B).card : ℝ) + 1) / ((A ∪ B).card : ℝ) = -(1 / ((A ∪ B).card : ℝ)) by ring,
      abs_neg, abs_of_pos (div_pos one_pos hu_pos)]
  · rw [Finset.insert_inter_of_notMem hxB, Finset.insert_union x A B,
      Finset.card_insert_of_notMem (by simp [hxA, hxB])]
    push_cast; set a : ℝ := ((A ∩ B).card : ℝ); set u : ℝ := ((A ∪ B).card : ℝ)
    have hau : a ≤ u := Nat.cast_le.mpr
      (Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left))
    rw [show a / u - a / (u + 1) = a / (u * (u + 1)) by field_simp; ring,
      abs_of_nonneg (by positivity)]
    calc a / (u * (u + 1)) ≤ u / (u * (u + 1)) := div_le_div_of_nonneg_right hau (by positivity)
      _ = 1 / (u + 1) := by field_simp
      _ ≤ 1 / u := one_div_le_one_div_of_le hu_pos (by linarith)

/-- Inserting an element `x ∉ C₁` into a nonempty set `C₁` changes $F^*(C_1, C_j)$ by at most
`1 / |C₁|`. -/
theorem abs_fStar_sub_fStar_insert_le_left {C₁ Cj : Finset α} {x : α}
    (hx : x ∉ C₁) (hC₁ : C₁.Nonempty) :
    |fStar C₁ Cj - fStar (insert x C₁) Cj| ≤ 1 / (C₁.card : ℝ) :=
  le_trans (abs_fStar_sub_fStar_insert_le_union hx (hC₁.mono Finset.subset_union_left))
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hC₁.card_pos)
      (by exact_mod_cast Finset.card_le_card Finset.subset_union_left))

/-- Inserting an element `x ∉ C₁` into `C₁` changes $F^*(C_1, C_j)$ by at most `1 / |C_j|`
whenever `C_j` is nonempty. -/
theorem abs_fStar_sub_fStar_insert_le_right {C₁ Cj : Finset α} {x : α}
    (hx : x ∉ C₁) (hCj : Cj.Nonempty) :
    |fStar C₁ Cj - fStar (insert x C₁) Cj| ≤ 1 / (Cj.card : ℝ) :=
  le_trans (abs_fStar_sub_fStar_insert_le_union hx (hCj.mono Finset.subset_union_right))
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hCj.card_pos)
      (by exact_mod_cast Finset.card_le_card Finset.subset_union_right))

private lemma card_mul_abs_fStar_sub_fStar_insert_le {A B : Finset α} {x : α}
    (hxA : x ∉ A) (hxB : x ∉ B) (hA : A.Nonempty) :
    (B.card : ℝ) * |fStar A B - fStar (insert x A) B| ≤
      ((A ∩ B).card : ℝ) / (A.card : ℝ) := by
  have ha_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hu_ne : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hu_pos : (0 : ℝ) < ((A ∪ B).card : ℝ) := Nat.cast_pos.mpr hu_ne.card_pos
  rw [fStar_def, fStar_def, Finset.insert_inter_of_notMem hxB, Finset.insert_union x A B,
    Finset.card_insert_of_notMem (by simp [hxA, hxB])]
  push_cast
  set k : ℝ := ((A ∩ B).card : ℝ)
  set u : ℝ := ((A ∪ B).card : ℝ)
  have hau : (A.card : ℝ) ≤ u := Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
  have hbu : (B.card : ℝ) ≤ u := Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)
  rw [show k / u - k / (u + 1) = k / (u * (u + 1)) by field_simp; ring,
    abs_of_nonneg (by positivity)]
  calc (B.card : ℝ) * (k / (u * (u + 1)))
      = k * ((B.card : ℝ) / (u * (u + 1))) := by ring
    _ ≤ k * (u / (u * (u + 1))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbu (by positivity)) (by positivity)
    _ = k * (1 / (u + 1)) := by congr 1; field_simp
    _ ≤ k * (1 / (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ha_pos (by linarith)) (by positivity)
    _ = k / (A.card : ℝ) := by ring

/-- Replacing `∅` by `{x}` changes $F^*(\cdot, C_j)$ by at most `1 / |C_j|` for nonempty `C_j`. -/
lemma abs_fStar_empty_sub_fStar_singleton_le {Cj : Finset α} (x : α) (hCj : Cj.Nonempty) :
    |fStar ∅ Cj - fStar {x} Cj| ≤ 1 / (Cj.card : ℝ) := by
  simpa using abs_fStar_sub_fStar_insert_le_right (C₁ := ∅) (Cj := Cj) (Finset.notMem_empty x) hCj

private lemma abs_clusterMatchScore_sub_le_of_forall {c c' : Finset α} {C₂ : Clustering α}
    {r : ℝ} (hr : 0 ≤ r) (hbound : ∀ d ∈ C₂, |fStar c d - fStar c' d| ≤ r) :
    |clusterMatchScore c C₂ - clusterMatchScore c' C₂| ≤ r := by
  by_cases hC₂ : C₂.clusters.Nonempty
  · obtain ⟨d₁, hd₁, _⟩ := exists_mem_eq_clusterMatchScore c hC₂
    obtain ⟨d₂, hd₂, _⟩ := exists_mem_eq_clusterMatchScore c' hC₂
    have h1 := fStar_le_clusterMatchScore (c := c') hd₁
    have h2 := fStar_le_clusterMatchScore (c := c) hd₂
    exact abs_sub_le_iff.mpr ⟨by linarith [(abs_sub_le_iff.mp (hbound d₁ hd₁)).1],
      by linarith [(abs_sub_le_iff.mp (hbound d₂ hd₂)).2]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hC₂
    have hCe : C₂ = ∅ := Clustering.ext hC₂; subst hCe; simpa using hr

/-- Inserting `x ∉ c` into a nonempty cluster `c` changes `clusterMatchScore c C₂` by at most
`1 / |c|`. -/
theorem abs_clusterMatchScore_sub_clusterMatchScore_insert_le {c : Finset α} (C₂ : Clustering α)
    {x : α} (hx : x ∉ c) (hc : c.Nonempty) :
    |clusterMatchScore c C₂ - clusterMatchScore (insert x c) C₂| ≤ 1 / (c.card : ℝ) :=
  abs_clusterMatchScore_sub_le_of_forall (by positivity) fun _ _ ↦
    abs_fStar_sub_fStar_insert_le_left hx hc

end PairwisePerturbation

/-! ### Stability of $\hat{F}^*_w$ Under Left- and Right-Argument Edits -/

section AsymWeightedBounds

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma abs_sub_le_of_nonneg_le {u v M : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M)
    (hv0 : 0 ≤ v) (hvM : v ≤ M) : |u - v| ≤ M :=
  abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma sum_card_mul_cms_nonneg_le {S : Finset (Finset α)} (C₁ C₂ : Clustering α)
    (hsub : S ⊆ C₁.clusters) :
    0 ≤ ∑ d ∈ S, (d.card : ℝ) * clusterMatchScore d C₂ ∧
      ∑ d ∈ S, (d.card : ℝ) * clusterMatchScore d C₂ ≤ (C₁.totalSize : ℝ) := by
  refine ⟨Finset.sum_nonneg fun d _ ↦ mul_nonneg (by positivity) (clusterMatchScore_nonneg d C₂),
    le_trans (Finset.sum_le_sum fun d _ ↦
      mul_le_mul_of_nonneg_left (clusterMatchScore_le_one d C₂) (by positivity)) ?_⟩
  simp only [mul_one, Clustering.totalSize_def]
  exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _

/-- Adding `x ∉ c` to `c ∈ C₁` without cluster collision changes $\hat{F}^*_w(C_1, C_2)$ by at
most `3 / C₁.totalSize`. -/
theorem abs_asymWeightedFStar_sub_addToCluster_le (C₁ C₂ : Clustering α) {c : Finset α}
    {x : α} (hc : c ∈ C₁) (hx : x ∉ c) (hins : insert x c ∉ C₁) :
    |asymWeightedFStar C₁ C₂ - asymWeightedFStar (addToCluster C₁ c x) C₂| ≤
      3 / (C₁.totalSize : ℝ) := by
  have hts_pos : (0 : ℝ) < (C₁.totalSize : ℝ) := Nat.cast_pos.mpr (C₁.totalSize_pos_iff.mpr ⟨c, hc⟩)
  have hc_ne : c.Nonempty := C₁.nonempty_mem c hc
  have hcc_pos : (0 : ℝ) < (c.card : ℝ) := Nat.cast_pos.mpr hc_ne.card_pos
  have hc_le_tot : (c.card : ℝ) ≤ (C₁.totalSize : ℝ) := by exact_mod_cast C₁.card_le_totalSize hc
  set A : ℝ := (C₁.totalSize : ℝ); set c' : Finset α := insert x c
  set S : Finset (Finset α) := C₁.clusters.erase c
  have hts' : ((addToCluster C₁ c x).totalSize : ℝ) = A + 1 := by
    dsimp [A]; rw [totalSize_addToCluster hc hx hins]; push_cast; rfl
  have hc' : (c'.card : ℝ) = (c.card : ℝ) + 1 := by exact_mod_cast Finset.card_insert_of_notMem hx
  set R : ℝ := ∑ d ∈ S, (d.card : ℝ) * clusterMatchScore d C₂
  obtain ⟨hR_nonneg, hR_le_A⟩ :=
    sum_card_mul_cms_nonneg_le C₁ C₂ (Finset.erase_subset c C₁.clusters)
  have hsum1 : asymWeightedFStar C₁ C₂ = ((c.card : ℝ) / A) * clusterMatchScore c C₂ + R / A := by
    rw [asymWeightedFStar_def, ← Finset.add_sum_erase C₁.clusters _ hc, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum2 : asymWeightedFStar (addToCluster C₁ c x) C₂ =
      ((c'.card : ℝ) / (A + 1)) * clusterMatchScore c' C₂ + R / (A + 1) := by
    rw [asymWeightedFStar_def, hts', clusters_addToCluster,
      Finset.sum_insert (fun h ↦ hins (Finset.mem_of_mem_erase h)), Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff : asymWeightedFStar C₁ C₂ - asymWeightedFStar (addToCluster C₁ c x) C₂ =
      (A * (c.card : ℝ) * (clusterMatchScore c C₂ - clusterMatchScore c' C₂) +
        ((c.card : ℝ) * clusterMatchScore c C₂ - A * clusterMatchScore c' C₂)) / (A * (A + 1)) +
        R / (A * (A + 1)) := by rw [hsum1, hsum2, hc']; field_simp; ring
  have hm1 : A * (c.card : ℝ) * |clusterMatchScore c C₂ - clusterMatchScore c' C₂| ≤ A :=
    le_trans (mul_le_mul_of_nonneg_left
      (abs_clusterMatchScore_sub_clusterMatchScore_insert_le C₂ hx hc_ne) (by positivity))
      (by field_simp; rfl)
  have hm2 : |(c.card : ℝ) * clusterMatchScore c C₂ - A * clusterMatchScore c' C₂| ≤ A :=
    abs_sub_le_of_nonneg_le (mul_nonneg (by positivity) (clusterMatchScore_nonneg c C₂))
      (le_trans (mul_le_mul hc_le_tot (clusterMatchScore_le_one c C₂)
        (clusterMatchScore_nonneg c C₂) (by positivity)) (by ring_nf; rfl))
      (mul_nonneg (by positivity) (clusterMatchScore_nonneg c' C₂))
      (mul_le_of_le_one_right (by positivity) (clusterMatchScore_le_one c' C₂))
  have hnum1 : |A * (c.card : ℝ) * (clusterMatchScore c C₂ - clusterMatchScore c' C₂) +
      ((c.card : ℝ) * clusterMatchScore c C₂ - A * clusterMatchScore c' C₂)| ≤ 2 * A := by
    have htri := abs_add_le (A * (c.card : ℝ) * (clusterMatchScore c C₂ - clusterMatchScore c' C₂))
      ((c.card : ℝ) * clusterMatchScore c C₂ - A * clusterMatchScore c' C₂)
    rw [abs_mul, abs_mul, abs_of_nonneg hts_pos.le, abs_of_nonneg hcc_pos.le] at htri; linarith
  have hden_pos : 0 < A * (A + 1) := by positivity
  calc _ ≤ |A * (c.card : ℝ) * (clusterMatchScore c C₂ - clusterMatchScore c' C₂) +
          ((c.card : ℝ) * clusterMatchScore c C₂ - A * clusterMatchScore c' C₂)| /
          (A * (A + 1)) + R / (A * (A + 1)) := by
        rw [hdiff]; refine le_trans (abs_add_le _ _) ?_
        rw [abs_div, abs_div, abs_of_pos hden_pos, abs_of_nonneg hR_nonneg]
    _ ≤ (2 * A) / (A * (A + 1)) + A / (A * (A + 1)) :=
        add_le_add (div_le_div_of_nonneg_right hnum1 hden_pos.le)
          (div_le_div_of_nonneg_right hR_le_A hden_pos.le)
    _ = 3 / (A + 1) := by field_simp; ring
    _ ≤ 3 / A := div_le_div_of_nonneg_left (by positivity) hts_pos (by linarith)

/-- Removing `x ∈ c` from `c ∈ C₁` without cluster collision (with `c.erase x` nonempty) changes
$\hat{F}^*_w(C_1, C_2)$ by at most `6 / C₁.totalSize`. -/
theorem abs_asymWeightedFStar_sub_removeFromCluster_le (C₁ C₂ : Clustering α) {c : Finset α}
    {x : α} (hc : c ∈ C₁) (hx : x ∈ c) (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C₁) :
    |asymWeightedFStar C₁ C₂ - asymWeightedFStar (removeFromCluster C₁ c x hce) C₂| ≤
      6 / (C₁.totalSize : ℝ) := by
  set C' := removeFromCluster C₁ c x hce
  obtain ⟨heq, hc', hx', hins'⟩ := removeFromCluster_add_facts hc hx hce hrem
  have hbound := abs_asymWeightedFStar_sub_addToCluster_le C' C₂ hc' hx' hins'
  rw [heq, abs_sub_comm] at hbound
  have hts := totalSize_removeFromCluster hc hx hce hrem
  change C'.totalSize + 1 = C₁.totalSize at hts
  have hc'pos : 0 < C'.totalSize := C'.totalSize_pos_iff.mpr ⟨c.erase x, hc'⟩
  have hts_pos : (0 : ℝ) < (C₁.totalSize : ℝ) := Nat.cast_pos.mpr (by omega)
  calc _ ≤ 3 / (C'.totalSize : ℝ) := hbound
    _ = 6 / (2 * (C'.totalSize : ℝ)) := by ring
    _ ≤ 6 / (C₁.totalSize : ℝ) := div_le_div_of_nonneg_left (by positivity) hts_pos
        (by exact_mod_cast (by omega : C₁.totalSize ≤ 2 * C'.totalSize))

/-- Adding a new singleton cluster `{x} ∉ C₁` to a nonempty clustering `C₁` changes
$\hat{F}^*_w(C_1, C_2)$ by at most `2 / C₁.totalSize`. -/
theorem abs_asymWeightedFStar_sub_addSingletonCluster_le (C₁ C₂ : Clustering α) {x : α}
    (hC₁ : C₁.clusters.Nonempty) (hxs : {x} ∉ C₁) :
    |asymWeightedFStar C₁ C₂ - asymWeightedFStar (addSingletonCluster C₁ x) C₂| ≤
      2 / (C₁.totalSize : ℝ) := by
  have hts_pos : (0 : ℝ) < (C₁.totalSize : ℝ) := Nat.cast_pos.mpr (C₁.totalSize_pos_iff.mpr hC₁)
  set A : ℝ := (C₁.totalSize : ℝ)
  set R : ℝ := ∑ c ∈ C₁.clusters, (c.card : ℝ) * clusterMatchScore c C₂
  obtain ⟨hR_nonneg, hR_le_A⟩ := sum_card_mul_cms_nonneg_le C₁ C₂ (Finset.Subset.refl C₁.clusters)
  have hS1 : asymWeightedFStar C₁ C₂ = R / A := by
    rw [asymWeightedFStar_def, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS2 : asymWeightedFStar (addSingletonCluster C₁ x) C₂ =
      (1 / (A + 1)) * clusterMatchScore {x} C₂ + R / (A + 1) := by
    rw [asymWeightedFStar_def, show ((addSingletonCluster C₁ x).totalSize : ℝ) = A + 1 by
        dsimp [A]; rw [totalSize_addSingletonCluster hxs]; push_cast; rfl,
      clusters_addSingletonCluster, Finset.sum_insert hxs, Finset.card_singleton, Nat.cast_one,
      Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc _ = |R / (A * (A + 1)) - (1 / (A + 1)) * clusterMatchScore {x} C₂| := by
        rw [hS1, hS2, show R / A - ((1 / (A + 1)) * clusterMatchScore {x} C₂ + R / (A + 1)) =
          R / (A * (A + 1)) - (1 / (A + 1)) * clusterMatchScore {x} C₂ by field_simp; ring]
    _ ≤ R / (A * (A + 1)) + (1 / (A + 1)) * clusterMatchScore {x} C₂ := by
        refine le_trans (abs_sub _ _) ?_
        rw [abs_of_nonneg (div_nonneg hR_nonneg (by positivity)),
          abs_of_nonneg (mul_nonneg (by positivity) (clusterMatchScore_nonneg {x} C₂))]
    _ ≤ A / (A * (A + 1)) + (1 / (A + 1)) * 1 := by gcongr; exact clusterMatchScore_le_one {x} C₂
    _ = 2 / (A + 1) := by field_simp; ring
    _ ≤ 2 / A := div_le_div_of_nonneg_left (by positivity) hts_pos (by linarith)

/-- Deleting a singleton cluster `{x} ∈ C₁` changes $\hat{F}^*_w(C_1, C_2)$ by at most
`4 / C₁.totalSize`. -/
theorem abs_asymWeightedFStar_sub_removeSingletonCluster_le (C₁ C₂ : Clustering α) {x : α}
    (hx : {x} ∈ C₁) :
    |asymWeightedFStar C₁ C₂ - asymWeightedFStar (removeSingletonCluster C₁ x) C₂| ≤
      4 / (C₁.totalSize : ℝ) := by
  set C' := removeSingletonCluster C₁ x
  have hts := totalSize_removeSingletonCluster hx; change C'.totalSize + 1 = C₁.totalSize at hts
  by_cases hC' : C'.clusters.Nonempty
  · have hbound := abs_asymWeightedFStar_sub_addSingletonCluster_le C' C₂ hC'
      (show {x} ∉ C' by simp [C'])
    rw [addSingletonCluster_removeSingletonCluster hx, abs_sub_comm] at hbound
    have hc'pos : 0 < C'.totalSize := C'.totalSize_pos_iff.mpr hC'
    have hts_pos : (0 : ℝ) < (C₁.totalSize : ℝ) := Nat.cast_pos.mpr (by omega)
    calc _ ≤ 2 / (C'.totalSize : ℝ) := hbound
      _ = 4 / (2 * (C'.totalSize : ℝ)) := by ring
      _ ≤ 4 / (C₁.totalSize : ℝ) := div_le_div_of_nonneg_left (by positivity) hts_pos
          (by exact_mod_cast (by omega : C₁.totalSize ≤ 2 * C'.totalSize))
  · rw [Finset.not_nonempty_iff_eq_empty] at hC'
    have hC'e : C' = ∅ := Clustering.ext hC'
    rw [hC'e, Clustering.totalSize_empty, zero_add] at hts
    rw [hC'e, asymWeightedFStar_empty_left, sub_zero, ← hts,
      abs_of_nonneg (asymWeightedFStar_nonneg C₁ C₂)]
    exact le_trans (asymWeightedFStar_le_one C₁ C₂) (by norm_num)

/-- Uniform $\mathcal{O}(1 / A)$ stability bound for $\hat{F}^*_w(\mathcal{C}^{(1)},
\mathcal{C}^{(2)})$ under all four non-colliding single-object edits on $\mathcal{C}^{(1)}$. -/
theorem exists_const_asymWeightedFStar_move_le :
    ∃ K : ℝ, 0 < K ∧
      ∀ {α : Type*} [DecidableEq α] (C₁ C₂ : Clustering α) (x : α),
        (∀ c ∈ C₁, x ∉ c → insert x c ∉ C₁ →
          |asymWeightedFStar C₁ C₂ - asymWeightedFStar (addToCluster C₁ c x) C₂| ≤
            K / (C₁.totalSize : ℝ)) ∧
        (∀ c ∈ C₁, x ∈ c → ∀ hce : (c.erase x).Nonempty, c.erase x ∉ C₁ →
          |asymWeightedFStar C₁ C₂ - asymWeightedFStar (removeFromCluster C₁ c x hce) C₂| ≤
            K / (C₁.totalSize : ℝ)) ∧
        (C₁.clusters.Nonempty → {x} ∉ C₁ →
          |asymWeightedFStar C₁ C₂ - asymWeightedFStar (addSingletonCluster C₁ x) C₂| ≤
            K / (C₁.totalSize : ℝ)) ∧
        ({x} ∈ C₁ →
          |asymWeightedFStar C₁ C₂ - asymWeightedFStar (removeSingletonCluster C₁ x) C₂| ≤
            K / (C₁.totalSize : ℝ)) :=
  ⟨6, by norm_num, fun C₁ C₂ _ ↦
    ⟨fun _ hc hx hins ↦ le_trans (abs_asymWeightedFStar_sub_addToCluster_le C₁ C₂ hc hx hins)
       (div_le_div_of_nonneg_right (by norm_num) (by positivity)),
     fun _ hc hx hce hrem ↦ abs_asymWeightedFStar_sub_removeFromCluster_le C₁ C₂ hc hx hce hrem,
     fun hC₁ hxs ↦ le_trans (abs_asymWeightedFStar_sub_addSingletonCluster_le C₁ C₂ hC₁ hxs)
       (div_le_div_of_nonneg_right (by norm_num) (by positivity)),
     fun hxs ↦ le_trans (abs_asymWeightedFStar_sub_removeSingletonCluster_le C₁ C₂ hxs)
       (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩⟩

/-- Number of clusters `d ∈ C₂` that either match with `c` in `C₁` or contain `x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gammaAdd (C₁ C₂ : Clustering α) (c : Finset α) (x : α) : ℕ :=
  (C₂.clusters.filter (fun d ↦ fStar d c = clusterMatchScore d C₁ ∨ x ∈ d)).card

/-- Unfolding lemma for `gammaAdd`. -/
lemma gammaAdd_def (C₁ C₂ : Clustering α) (c : Finset α) (x : α) :
    gammaAdd C₁ C₂ c x =
      (C₂.clusters.filter (fun d ↦ fStar d c = clusterMatchScore d C₁ ∨ x ∈ d)).card := rfl

/-- `gammaAdd` is invariant under injective embeddings. -/
lemma gammaAdd_map (f : α ↪ β) (C₁ C₂ : Clustering α) (c : Finset α) (x : α) :
    gammaAdd (C₁.map f) (C₂.map f) (c.map f) (f x) = gammaAdd C₁ C₂ c x := by
  classical
  simp only [gammaAdd_def, Clustering.clusters_map, Finset.filter_map, Finset.card_map]
  congr 1; exact Finset.filter_congr fun d _ ↦ by simp [Finset.mem_map']

/-- Number of clusters `d ∈ C₂` affected when removing `x` from `c ∈ C₁`, defined as `gammaAdd`
on the post-removal clustering `removeFromCluster C₁ c x hce` with `c.erase x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gammaRemove (C₁ C₂ : Clustering α) (c : Finset α) (x : α)
    (hce : (c.erase x).Nonempty) : ℕ :=
  gammaAdd (removeFromCluster C₁ c x hce) C₂ (c.erase x) x

/-- Unfolding lemma for `gammaRemove`. -/
lemma gammaRemove_def (C₁ C₂ : Clustering α) (c : Finset α) (x : α) (hce : (c.erase x).Nonempty) :
    gammaRemove C₁ C₂ c x hce = gammaAdd (removeFromCluster C₁ c x hce) C₂ (c.erase x) x := rfl

/-- Number of clusters in `C₂` containing `x`. -/
@[expose, nolint defsWithUnderscore]
def gammaSingleton (C₂ : Clustering α) (x : α) : ℕ := (C₂.clusters.filter (fun d ↦ x ∈ d)).card

/-- Unfolding lemma for `gammaSingleton`. -/
lemma gammaSingleton_def (C₂ : Clustering α) (x : α) :
    gammaSingleton C₂ x = (C₂.clusters.filter (fun d ↦ x ∈ d)).card := rfl

private lemma fStar_insert_le_of_notMem {d c : Finset α} {x : α} (hx : x ∉ d) :
    fStar d (insert x c) ≤ fStar d c := by
  rw [fStar_def, fStar_def, Finset.inter_comm, Finset.insert_inter_of_notMem hx, Finset.inter_comm]
  by_cases hdu : (d ∪ c).Nonempty
  · exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hdu.card_pos)
      (by exact_mod_cast Finset.card_le_card (Finset.union_subset Finset.subset_union_left
        ((Finset.subset_insert x c).trans Finset.subset_union_right)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hdu
    simp [Finset.subset_empty.mp (Finset.subset_union_left.trans (le_of_eq hdu))]

private lemma abs_asymWeightedFStar_right_sub_le_of_pred (C₁ C' C₂ : Clustering α)
    (P : Finset α → Prop) [DecidablePred P]
    (hterm : ∀ d ∈ C₂.clusters, ((d.card : ℝ) / (C₂.totalSize : ℝ)) *
      |clusterMatchScore d C₁ - clusterMatchScore d C'| ≤
        if P d then 1 / (C₂.totalSize : ℝ) else 0) :
    |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ C'| ≤
      ((C₂.clusters.filter P).card : ℝ) / (C₂.totalSize : ℝ) := by
  calc _ = |∑ d ∈ C₂.clusters, ((d.card : ℝ) / (C₂.totalSize : ℝ)) *
          (clusterMatchScore d C₁ - clusterMatchScore d C')| := by
          rw [asymWeightedFStar_def, asymWeightedFStar_def, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ d ∈ C₂.clusters, |((d.card : ℝ) / (C₂.totalSize : ℝ)) *
          (clusterMatchScore d C₁ - clusterMatchScore d C')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ C₂.clusters, ((d.card : ℝ) / (C₂.totalSize : ℝ)) *
          |clusterMatchScore d C₁ - clusterMatchScore d C'| :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ∑ d ∈ C₂.clusters, if P d then 1 / (C₂.totalSize : ℝ) else 0 := Finset.sum_le_sum hterm
    _ = ((C₂.clusters.filter P).card : ℝ) / (C₂.totalSize : ℝ) := by
          rw [← Finset.sum_filter]; simp [Finset.sum_const, div_eq_mul_inv]

private lemma abs_clusterMatchScore_sub_addToCluster_le_inv_card {C₁ : Clustering α}
    {c u : Finset α} {x : α} (hc : c ∈ C₁) (hx : x ∉ c) (hu : u.Nonempty) :
    |clusterMatchScore u C₁ - clusterMatchScore u (addToCluster C₁ c x)| ≤ 1 / (u.card : ℝ) := by
  set C' := addToCluster C₁ c x; set c' := insert x c
  have hC₁ : C₁.clusters.Nonempty := ⟨c, hc⟩
  have hC' : C'.clusters.Nonempty := ⟨c', mem_addToCluster_iff.mpr (Or.inl rfl)⟩
  have hupos : (0 : ℝ) < (u.card : ℝ) := Nat.cast_pos.mpr hu.card_pos
  have hpair : |fStar u c - fStar u c'| ≤ 1 / (u.card : ℝ) := by
    rw [fStar_comm u c, fStar_comm u c']; exact abs_fStar_sub_fStar_insert_le_right hx hu
  have h1 : clusterMatchScore u C₁ ≤ clusterMatchScore u C' + 1 / (u.card : ℝ) := by
    obtain ⟨e, he, heq⟩ := exists_mem_eq_clusterMatchScore u hC₁; rw [heq]
    by_cases hec : e = c
    · subst hec; have hle := fStar_le_clusterMatchScore (c := u) (c' := c') (C := C')
        (mem_addToCluster_iff.mpr (Or.inl rfl)); linarith [(abs_sub_le_iff.mp hpair).1]
    · have hle := fStar_le_clusterMatchScore (c := u) (c' := e) (C := C')
        (mem_addToCluster_iff.mpr (Or.inr ⟨hec, he⟩))
      linarith [div_nonneg zero_le_one hupos.le]
  have h2 : clusterMatchScore u C' ≤ clusterMatchScore u C₁ + 1 / (u.card : ℝ) := by
    obtain ⟨e', he', heq⟩ := exists_mem_eq_clusterMatchScore u hC'; rw [heq]
    rcases mem_addToCluster_iff.mp he' with rfl | ⟨_, he1⟩
    · have hle := fStar_le_clusterMatchScore (c := u) hc; linarith [(abs_sub_le_iff.mp hpair).2]
    · have hle := fStar_le_clusterMatchScore (c := u) he1
      linarith [div_nonneg zero_le_one hupos.le]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Adding `x ∉ c` to `c ∈ C₁` changes $\hat{F}^*_w(C_2, C_1)$ by at most
`gammaAdd C₁ C₂ c x / C₂.totalSize`. -/
theorem abs_asymWeightedFStar_right_sub_addToCluster_le (C₁ C₂ : Clustering α) {c : Finset α}
    {x : α} (hc : c ∈ C₁) (hx : x ∉ c) :
    |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ (addToCluster C₁ c x)| ≤
      (gammaAdd C₁ C₂ c x : ℝ) / (C₂.totalSize : ℝ) := by
  classical
  by_cases hC₂ : C₂.clusters.Nonempty
  · have hts2 : (0 : ℝ) < (C₂.totalSize : ℝ) := Nat.cast_pos.mpr (C₂.totalSize_pos_iff.mpr hC₂)
    set C' := addToCluster C₁ c x
    have hC₁ : C₁.clusters.Nonempty := ⟨c, hc⟩
    rw [gammaAdd_def]
    refine abs_asymWeightedFStar_right_sub_le_of_pred C₁ C' C₂ _ fun d hd ↦ ?_
    have hdne : d.Nonempty := C₂.nonempty_mem d hd
    split_ifs with hcond
    · calc _ ≤ ((d.card : ℝ) / (C₂.totalSize : ℝ)) * (1 / (d.card : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (abs_clusterMatchScore_sub_addToCluster_le_inv_card hc hx hdne) (by positivity)
        _ = 1 / (C₂.totalSize : ℝ) := by field_simp
    · push Not at hcond; rcases hcond with ⟨hne, hxd⟩
      obtain ⟨e, he, heq⟩ := exists_mem_eq_clusterMatchScore d hC₁
      have hle1 : clusterMatchScore d C₁ ≤ clusterMatchScore d C' := by
        rw [heq]; exact fStar_le_clusterMatchScore (c' := e) (C := C')
          (mem_addToCluster_iff.mpr (Or.inr ⟨fun h ↦ hne (h ▸ heq.symm), he⟩))
      have hle2 : clusterMatchScore d C' ≤ clusterMatchScore d C₁ :=
        (clusterMatchScore_le_iff (clusterMatchScore_nonneg d C₁)).mpr fun e' he' ↦
          (mem_addToCluster_iff.mp he').elim
            (fun h ↦ h ▸ le_trans (fStar_insert_le_of_notMem hxd)
              (lt_of_le_of_ne (fStar_le_clusterMatchScore hc) hne).le)
            (fun ⟨_, he1⟩ ↦ fStar_le_clusterMatchScore he1)
      simp [le_antisymm hle1 hle2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hC₂
    have hC₂e : C₂ = ∅ := Clustering.ext hC₂; subst hC₂e; simp

/-- Adding a singleton cluster `{x}` changes $\hat{F}^*_w(C_2, C_1)$ by at most
`gammaSingleton C₂ x / C₂.totalSize`. -/
theorem abs_asymWeightedFStar_right_sub_addSingletonCluster_le (C₁ C₂ : Clustering α) (x : α) :
    |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ (addSingletonCluster C₁ x)| ≤
      (gammaSingleton C₂ x : ℝ) / (C₂.totalSize : ℝ) := by
  by_cases hC₂ : C₂.clusters.Nonempty
  · have hts2 : (0 : ℝ) < (C₂.totalSize : ℝ) := Nat.cast_pos.mpr (C₂.totalSize_pos_iff.mpr hC₂)
    set C' := addSingletonCluster C₁ x
    have hC' : C'.clusters.Nonempty := ⟨{x}, mem_addSingletonCluster_iff.mpr (Or.inl rfl)⟩
    rw [gammaSingleton_def]
    refine abs_asymWeightedFStar_right_sub_le_of_pred C₁ C' C₂ _ fun d hd ↦ ?_
    have hdne : d.Nonempty := C₂.nonempty_mem d hd
    have hdpos : (0 : ℝ) < (d.card : ℝ) := Nat.cast_pos.mpr hdne.card_pos
    have hle_cms : clusterMatchScore d C₁ ≤ clusterMatchScore d C' :=
      (clusterMatchScore_le_iff (clusterMatchScore_nonneg d C')).mpr fun _ he ↦
        fStar_le_clusterMatchScore (mem_addSingletonCluster_iff.mpr (Or.inr he))
    split_ifs with hxd
    · have hfxs : fStar d {x} = 1 / (d.card : ℝ) := by
        have hsub : ({x} : Finset α) ⊆ d := Finset.singleton_subset_iff.mpr hxd
        simp [fStar_def, Finset.inter_eq_right.mpr hsub, Finset.union_eq_left.mpr hsub]
      have hup : clusterMatchScore d C' ≤ clusterMatchScore d C₁ + 1 / (d.card : ℝ) := by
        obtain ⟨e, he, heq⟩ := exists_mem_eq_clusterMatchScore d hC'; rw [heq]
        rcases mem_addSingletonCluster_iff.mp he with rfl | he1
        · rw [hfxs]; linarith [clusterMatchScore_nonneg d C₁]
        · exact le_trans (fStar_le_clusterMatchScore he1)
            (by linarith [div_nonneg zero_le_one hdpos.le])
      have hle : |clusterMatchScore d C₁ - clusterMatchScore d C'| ≤ 1 / (d.card : ℝ) :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      calc _ ≤ ((d.card : ℝ) / (C₂.totalSize : ℝ)) * (1 / (d.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / (C₂.totalSize : ℝ) := by field_simp
    · have hf0 : fStar d {x} = 0 :=
        (fStar_eq_zero_iff d {x}).mpr (Finset.disjoint_singleton_right.mpr hxd)
      have hup : clusterMatchScore d C' ≤ clusterMatchScore d C₁ :=
        (clusterMatchScore_le_iff (clusterMatchScore_nonneg d C₁)).mpr fun e he ↦
          (mem_addSingletonCluster_iff.mp he).elim
            (fun h ↦ h ▸ hf0 ▸ clusterMatchScore_nonneg d C₁)
            (fun he1 ↦ fStar_le_clusterMatchScore he1)
      simp [le_antisymm hle_cms hup]
  · rw [Finset.not_nonempty_iff_eq_empty] at hC₂
    have hC₂e : C₂ = ∅ := Clustering.ext hC₂; subst hC₂e; simp

/-- Removing `x ∈ c` from `c ∈ C₁` changes $\hat{F}^*_w(C_2, C_1)$ by at most
`gammaRemove C₁ C₂ c x hce / C₂.totalSize`. -/
theorem abs_asymWeightedFStar_right_sub_removeFromCluster_le (C₁ C₂ : Clustering α) {c : Finset α}
    {x : α} (hc : c ∈ C₁) (hx : x ∈ c) (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C₁) :
    |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ (removeFromCluster C₁ c x hce)| ≤
      (gammaRemove C₁ C₂ c x hce : ℝ) / (C₂.totalSize : ℝ) := by
  set C' := removeFromCluster C₁ c x hce
  obtain ⟨heq, hc', hx', _⟩ := removeFromCluster_add_facts hc hx hce hrem
  have hbound := abs_asymWeightedFStar_right_sub_addToCluster_le C' C₂ hc' hx'
  rwa [heq, abs_sub_comm] at hbound

private lemma sum_card_inter_eq_sum_card_filter (S : Finset (Finset α)) (c : Finset α) :
    ∑ u ∈ S, (c ∩ u).card = ∑ y ∈ c, (S.filter (fun u ↦ y ∈ u)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
      rw [Finset.sum_insert hu, ih]
      simp only [Finset.filter_insert]
      have hcard : ∀ y : α,
          (if y ∈ u then insert u (S.filter fun v ↦ y ∈ v)
            else S.filter fun v ↦ y ∈ v).card =
          (if y ∈ u then 1 else 0) + (S.filter fun v ↦ y ∈ v).card := by
        intro y; split_ifs with hy
        · rw [Finset.card_insert_of_notMem (fun h ↦ hu (Finset.mem_filter.mp h).1)]; omega
        · simp
      simp_rw [hcard, Finset.sum_add_distrib]
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]

private lemma sum_card_inter_le_card_mul (C₂ : Clustering α) (c : Finset α) {d : ℕ}
    (hmax : ∀ y : α, (C₂.clusters.filter (fun u ↦ y ∈ u)).card ≤ d) :
    ∑ u ∈ C₂.clusters, (c ∩ u).card ≤ d * c.card := by
  rw [sum_card_inter_eq_sum_card_filter]
  calc ∑ y ∈ c, (C₂.clusters.filter (fun u ↦ y ∈ u)).card
      ≤ ∑ _y ∈ c, d := Finset.sum_le_sum fun y _ ↦ hmax y
    _ = d * c.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Adding `x ∉ c` to `c ∈ C₁` changes $\hat{F}^*_w(C_2, C_1)$ by at most `2 * d / C₂.totalSize`
whenever every object belongs to at most `d` clusters of `C₂`. -/
theorem abs_asymWeightedFStar_right_sub_addToCluster_le_of_membership_le (C₁ C₂ : Clustering α)
    {c : Finset α} {x : α} {d : ℕ} (hc : c ∈ C₁) (hx : x ∉ c)
    (hmax : ∀ y : α, (C₂.clusters.filter (fun u ↦ y ∈ u)).card ≤ d) :
    |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ (addToCluster C₁ c x)| ≤
      (2 * (d : ℝ)) / (C₂.totalSize : ℝ) := by
  by_cases hC₂ : C₂.clusters.Nonempty
  · have hts2 : (0 : ℝ) < (C₂.totalSize : ℝ) := Nat.cast_pos.mpr (C₂.totalSize_pos_iff.mpr hC₂)
    have hcne : c.Nonempty := C₁.nonempty_mem c hc
    have hcc_pos : (0 : ℝ) < (c.card : ℝ) := Nat.cast_pos.mpr hcne.card_pos
    set C' := addToCluster C₁ c x
    have hC₁ : C₁.clusters.Nonempty := ⟨c, hc⟩
    have hterm : ∀ u ∈ C₂.clusters,
        (u.card : ℝ) * |clusterMatchScore u C₁ - clusterMatchScore u C'| ≤
          (if x ∈ u then (1 : ℝ) else 0) + ((c ∩ u).card : ℝ) / (c.card : ℝ) := by
      intro u hu
      have hune : u.Nonempty := C₂.nonempty_mem u hu
      have hupos : (0 : ℝ) < (u.card : ℝ) := Nat.cast_pos.mpr hune.card_pos
      split_ifs with hxu
      · have h1 : (u.card : ℝ) * |clusterMatchScore u C₁ - clusterMatchScore u C'| ≤ 1 := by
          calc _ ≤ (u.card : ℝ) * (1 / (u.card : ℝ)) := mul_le_mul_of_nonneg_left
                (abs_clusterMatchScore_sub_addToCluster_le_inv_card hc hx hune) hupos.le
            _ = 1 := by field_simp
        exact le_add_of_le_of_nonneg h1 (by positivity)
      · rw [zero_add]
        have hle_cms : clusterMatchScore u C' ≤ clusterMatchScore u C₁ :=
          (clusterMatchScore_le_iff (clusterMatchScore_nonneg u C₁)).mpr fun e' he' ↦
            (mem_addToCluster_iff.mp he').elim
              (fun h ↦ h ▸ le_trans (fStar_insert_le_of_notMem hxu)
                (fStar_le_clusterMatchScore hc))
              (fun ⟨_, he1⟩ ↦ fStar_le_clusterMatchScore he1)
        obtain ⟨e, he, heq⟩ := exists_mem_eq_clusterMatchScore u hC₁
        by_cases hec : e = c
        · rw [hec] at heq
          have hpair : |clusterMatchScore u C₁ - clusterMatchScore u C'| ≤
              |fStar c u - fStar (insert x c) u| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle_cms), heq, fStar_comm u c]
            have hle' : fStar (insert x c) u ≤ clusterMatchScore u C' := by
              rw [fStar_comm (insert x c) u]
              exact fStar_le_clusterMatchScore (mem_addToCluster_iff.mpr (Or.inl rfl))
            exact le_trans (by linarith) (le_abs_self _)
          exact le_trans (mul_le_mul_of_nonneg_left hpair hupos.le)
            (card_mul_abs_fStar_sub_fStar_insert_le hx hxu hcne)
        · have hge_cms : clusterMatchScore u C₁ ≤ clusterMatchScore u C' := by
            rw [heq]; exact fStar_le_clusterMatchScore (mem_addToCluster_iff.mpr (Or.inr ⟨hec, he⟩))
          rw [le_antisymm hge_cms hle_cms, sub_self, abs_zero, mul_zero]; positivity
    have hsum_num : ∑ u ∈ C₂.clusters,
        ((if x ∈ u then (1 : ℝ) else 0) + ((c ∩ u).card : ℝ) / (c.card : ℝ)) ≤ 2 * (d : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      have hs1 : ∑ u ∈ C₂.clusters, (if x ∈ u then (1 : ℝ) else 0) ≤ (d : ℝ) := by
        rw [Finset.sum_boole]; exact_mod_cast hmax x
      have hs2 : (∑ u ∈ C₂.clusters, ((c ∩ u).card : ℝ)) / (c.card : ℝ) ≤ (d : ℝ) := by
        rw [div_le_iff₀ hcc_pos]; exact_mod_cast sum_card_inter_le_card_mul C₂ c hmax
      linarith
    calc |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ C'|
        = |∑ u ∈ C₂.clusters, ((u.card : ℝ) / (C₂.totalSize : ℝ)) *
            (clusterMatchScore u C₁ - clusterMatchScore u C')| := by
          rw [asymWeightedFStar_def, asymWeightedFStar_def, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ u ∈ C₂.clusters, |((u.card : ℝ) / (C₂.totalSize : ℝ)) *
            (clusterMatchScore u C₁ - clusterMatchScore u C')| := Finset.abs_sum_le_sum_abs _ _
      _ = (∑ u ∈ C₂.clusters, (u.card : ℝ) *
            |clusterMatchScore u C₁ - clusterMatchScore u C'|) / (C₂.totalSize : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) hts2.le
      _ ≤ (2 * (d : ℝ)) / (C₂.totalSize : ℝ) := div_le_div_of_nonneg_right hsum_num hts2.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hC₂
    have hC₂e : C₂ = ∅ := Clustering.ext hC₂; subst hC₂e; simp

/-- Removing `x ∈ c` from `c ∈ C₁` without cluster collision (leaving `c.erase x` nonempty)
changes $\hat{F}^*_w(C_2, C_1)$ by at most `2 * d / C₂.totalSize` whenever every object belongs to
at most `d` clusters of `C₂`. -/
theorem abs_asymWeightedFStar_right_sub_removeFromCluster_le_of_membership_le
    (C₁ C₂ : Clustering α) {c : Finset α} {x : α} {d : ℕ}
    (hc : c ∈ C₁) (hx : x ∈ c) (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C₁)
    (hmax : ∀ y : α, (C₂.clusters.filter (fun u ↦ y ∈ u)).card ≤ d) :
    |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ (removeFromCluster C₁ c x hce)| ≤
      (2 * (d : ℝ)) / (C₂.totalSize : ℝ) := by
  set C' := removeFromCluster C₁ c x hce
  obtain ⟨heq, hc', hx', _⟩ := removeFromCluster_add_facts hc hx hce hrem
  have hb := abs_asymWeightedFStar_right_sub_addToCluster_le_of_membership_le C' C₂ hc' hx' hmax
  rwa [heq, abs_sub_comm] at hb

end AsymWeightedBounds

/-! ### Robustness of $F^*_{wo}$ -/

section RobustnessFStarWO

variable {α : Type*}

/-- The scaling expression $\frac{1}{n} \max\left(1, \frac{|X \setminus O^{(2)}| \cdot
\mathrm{count}}{B}\right)$ appearing in the robustness bound for $F^*_{wo}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def robustBound (n nonOutliers₂ B count : ℕ) : ℝ :=
  (1 / (n : ℝ)) * max 1 (((nonOutliers₂ : ℝ) * (count : ℝ)) / (B : ℝ))

/-- Unfolding lemma for `robustBound`. -/
lemma robustBound_def (n nonOutliers₂ B count : ℕ) :
    robustBound n nonOutliers₂ B count =
      (1 / (n : ℝ)) * max 1 (((nonOutliers₂ : ℝ) * (count : ℝ)) / (B : ℝ)) := rfl

/-- `1 / n` is bounded above by `robustBound n nonOutliers₂ B count`. -/
lemma inv_le_robustBound (n nonOutliers₂ B count : ℕ) :
    1 / (n : ℝ) ≤ robustBound n nonOutliers₂ B count := by
  rw [robustBound_def]; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)

/-- `(1 / n) * ((nonOutliers₂ * count) / B)` is bounded above by `robustBound`. -/
lemma mul_div_le_robustBound (n nonOutliers₂ B count : ℕ) :
    (1 / (n : ℝ)) * (((nonOutliers₂ : ℝ) * (count : ℝ)) / (B : ℝ)) ≤
      robustBound n nonOutliers₂ B count := by
  rw [robustBound_def]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

private lemma mul_inv_cancel_div {a b : ℝ} (hb : b ≠ 0) : (b / a) * (1 / b) = 1 / a := by
  rw [div_eq_mul_inv, one_div, mul_assoc, mul_comm a⁻¹ b⁻¹, ← mul_assoc,
    mul_inv_cancel₀ hb, one_mul, one_div]

private lemma abs_asymFStarWO_sub_le_of_outliers_erase [Fintype α] [DecidableEq α]
    {C₁ Ctilde C₂ : Clustering α} {x : α} {cw : ℝ} (hcw : 0 ≤ cw)
    (hout : Ctilde.outliers = C₁.outliers.erase x)
    (hw : C₁.clusters.Nonempty →
      |asymWeightedFStar C₁ C₂ - asymWeightedFStar Ctilde C₂| ≤ cw / (C₁.totalSize : ℝ)) :
    |asymFStarWO C₁ C₂ - asymFStarWO Ctilde C₂| ≤ (3 + cw) / (Fintype.card α : ℝ) := by
  have : Nonempty α := ⟨x⟩
  have hn : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcov_bound : ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) *
      |asymWeightedFStar C₁ C₂ - asymWeightedFStar Ctilde C₂| ≤ cw / (Fintype.card α : ℝ) := by
    by_cases hC₁ : C₁.clusters.Nonempty
    · have hm_le : ((Finset.univ \ C₁.outliers).card : ℝ) ≤ (C₁.totalSize : ℝ) := by
        rw [C₁.univ_sdiff_outliers]; exact_mod_cast C₁.card_covered_le_totalSize
      have hts_pos : (0 : ℝ) < (C₁.totalSize : ℝ) := Nat.cast_pos.mpr (C₁.totalSize_pos_iff.mpr hC₁)
      calc _ ≤ ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) *
              (cw / (C₁.totalSize : ℝ)) :=
            mul_le_mul_of_nonneg_left (hw hC₁) (div_nonneg (Nat.cast_nonneg _) hn.le)
        _ ≤ (C₁.totalSize : ℝ) / (Fintype.card α : ℝ) * (cw / (C₁.totalSize : ℝ)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_le hn.le)
              (div_nonneg hcw hts_pos.le)
        _ = cw / (Fintype.card α : ℝ) := by
            rw [div_mul_div_comm, mul_comm (C₁.totalSize : ℝ) cw, mul_div_mul_right _ _ hts_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at hC₁
      have hm0 : (Finset.univ \ C₁.outliers).card = 0 := by
        simp [Clustering.ext (hC₁.trans Clustering.clusters_empty.symm)]
      rw [hm0, Nat.cast_zero, zero_div, zero_mul]; exact div_nonneg hcw hn.le
  by_cases hxO : x ∈ C₁.outliers
  · have hO₁ : C₁.outliers = insert x Ctilde.outliers := by rw [hout, Finset.insert_erase hxO]
    have hxOt : x ∉ Ctilde.outliers := hout ▸ Finset.notMem_erase x C₁.outliers
    have hcardO : C₁.outliers.card = Ctilde.outliers.card + 1 := by
      rw [hO₁, Finset.card_insert_of_notMem hxOt]
    have hsum1 := C₁.card_outliers_add_card_covered
    have hsumt := Ctilde.card_outliers_add_card_covered
    rw [← C₁.univ_sdiff_outliers] at hsum1; rw [← Ctilde.univ_sdiff_outliers] at hsumt
    set t1 : ℝ := (1 / (Fintype.card α : ℝ)) * fStar C₁.outliers C₂.outliers
    set t2 : ℝ := ((Ctilde.outliers.card : ℝ) / (Fintype.card α : ℝ)) *
      (fStar C₁.outliers C₂.outliers - fStar Ctilde.outliers C₂.outliers)
    set t3 : ℝ := -(1 / (Fintype.card α : ℝ)) * asymWeightedFStar Ctilde C₂
    set t4 : ℝ := ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) *
      (asymWeightedFStar C₁ C₂ - asymWeightedFStar Ctilde C₂)
    have ht1 : |t1| ≤ 1 / (Fintype.card α : ℝ) := by
      dsimp [t1]; rw [abs_of_nonneg (mul_nonneg (by positivity) (fStar_nonneg _ _))]
      exact mul_le_of_le_one_right (by positivity) (fStar_le_one _ _)
    have ht2 : |t2| ≤ 1 / (Fintype.card α : ℝ) := by
      dsimp [t2]; rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le)]
      by_cases hOt : Ctilde.outliers.Nonempty
      · have hf : |fStar C₁.outliers C₂.outliers - fStar Ctilde.outliers C₂.outliers| ≤
            1 / (Ctilde.outliers.card : ℝ) := by
          rw [hO₁, abs_sub_comm]; exact abs_fStar_sub_fStar_insert_le_left hxOt hOt
        calc _ ≤ ((Ctilde.outliers.card : ℝ) / (Fintype.card α : ℝ)) *
                (1 / (Ctilde.outliers.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hf (div_nonneg (Nat.cast_nonneg _) hn.le)
          _ = 1 / (Fintype.card α : ℝ) := mul_inv_cancel_div (Nat.cast_pos.mpr hOt.card_pos).ne'
      · rw [Finset.not_nonempty_iff_eq_empty] at hOt
        rw [hOt, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
        exact div_nonneg zero_le_one hn.le
    have ht3 : |t3| ≤ 1 / (Fintype.card α : ℝ) := by
      dsimp [t3]; rw [neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg (by positivity) (asymWeightedFStar_nonneg _ _))]
      exact mul_le_of_le_one_right (by positivity) (asymWeightedFStar_le_one _ _)
    have ht4 : |t4| ≤ cw / (Fintype.card α : ℝ) := by
      dsimp [t4]; rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le)]
      exact hcov_bound
    rw [show asymFStarWO C₁ C₂ - asymFStarWO Ctilde C₂ = t1 + t2 + t3 + t4 by
      rw [asymFStarWO_def, asymFStarWO_def,
        show (C₁.outliers.card : ℝ) = (Ctilde.outliers.card : ℝ) + 1 by exact_mod_cast hcardO,
        show ((Finset.univ \ Ctilde.outliers).card : ℝ) =
          ((Finset.univ \ C₁.outliers).card : ℝ) + 1 by exact_mod_cast (by omega :
            (Finset.univ \ Ctilde.outliers).card = (Finset.univ \ C₁.outliers).card + 1)]; ring]
    have hsum : (3 + cw) / (Fintype.card α : ℝ) = 1 / (Fintype.card α : ℝ) +
        1 / (Fintype.card α : ℝ) + 1 / (Fintype.card α : ℝ) + cw / (Fintype.card α : ℝ) := by ring
    linarith [abs_add_le (t1 + t2 + t3) t4, abs_add_le (t1 + t2) t3, abs_add_le t1 t2]
  · rw [show asymFStarWO C₁ C₂ - asymFStarWO Ctilde C₂ =
        ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) *
          (asymWeightedFStar C₁ C₂ - asymWeightedFStar Ctilde C₂) by
        rw [asymFStarWO_def, asymFStarWO_def, hout, Finset.erase_eq_of_notMem hxO]; ring,
      abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le)]
    exact le_trans hcov_bound (div_le_div_of_nonneg_right (by linarith) hn.le)

private lemma abs_asymFStarWO_right_sub_le_of_outliers_erase [Fintype α] [DecidableEq α]
    {C₁ Ctilde C₂ : Clustering α} {x : α} {cw : ℝ}
    (hout : Ctilde.outliers = C₁.outliers.erase x)
    (hw : |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ Ctilde| ≤ cw / (C₂.totalSize : ℝ)) :
    |asymFStarWO C₂ C₁ - asymFStarWO C₂ Ctilde| ≤
      1 / (Fintype.card α : ℝ) + (1 / (Fintype.card α : ℝ)) *
        ((((Finset.univ \ C₂.outliers).card : ℝ) * cw) / (C₂.totalSize : ℝ)) := by
  have : Nonempty α := ⟨x⟩
  have hn : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hout_term : ((C₂.outliers.card : ℝ) / (Fintype.card α : ℝ)) *
      |fStar C₂.outliers C₁.outliers - fStar C₂.outliers Ctilde.outliers| ≤
      1 / (Fintype.card α : ℝ) := by
    by_cases hO₂ : C₂.outliers.Nonempty
    · by_cases hxO : x ∈ C₁.outliers
      · have hO₁ : C₁.outliers = insert x Ctilde.outliers := by rw [hout, Finset.insert_erase hxO]
        have hf : |fStar C₂.outliers C₁.outliers - fStar C₂.outliers Ctilde.outliers| ≤
            1 / (C₂.outliers.card : ℝ) := by
          rw [fStar_comm C₂.outliers C₁.outliers, fStar_comm C₂.outliers Ctilde.outliers,
            hO₁, abs_sub_comm]
          exact abs_fStar_sub_fStar_insert_le_right (hout ▸ Finset.notMem_erase x C₁.outliers) hO₂
        calc _ ≤ ((C₂.outliers.card : ℝ) / (Fintype.card α : ℝ)) * (1 / (C₂.outliers.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hf (div_nonneg (Nat.cast_nonneg _) hn.le)
          _ = 1 / (Fintype.card α : ℝ) := mul_inv_cancel_div (Nat.cast_pos.mpr hO₂.card_pos).ne'
      · rw [hout, Finset.erase_eq_of_notMem hxO, sub_self, abs_zero, mul_zero]
        exact div_nonneg zero_le_one hn.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hO₂
      rw [hO₂, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
      exact div_nonneg zero_le_one hn.le
  have hcl_term : ((Finset.univ \ C₂.outliers).card : ℝ) / (Fintype.card α : ℝ) *
      |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ Ctilde| ≤ (1 / (Fintype.card α : ℝ)) *
        ((((Finset.univ \ C₂.outliers).card : ℝ) * cw) / (C₂.totalSize : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left hw (div_nonneg (Nat.cast_nonneg _) hn.le)) (by ring_nf; rfl)
  rw [show asymFStarWO C₂ C₁ - asymFStarWO C₂ Ctilde =
    ((C₂.outliers.card : ℝ) / (Fintype.card α : ℝ)) * (fStar C₂.outliers C₁.outliers -
      fStar C₂.outliers Ctilde.outliers) + ((Finset.univ \ C₂.outliers).card : ℝ) /
      (Fintype.card α : ℝ) * (asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ Ctilde) by
    rw [asymFStarWO_def, asymFStarWO_def]; ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le),
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le)]
  exact add_le_add hout_term hcl_term

private lemma abs_fStarWO_sub_le_half_add [Fintype α] [DecidableEq α]
    (C₁ Ctilde C₂ : Clustering α) :
    |fStarWO C₁ C₂ - fStarWO Ctilde C₂| ≤
      (1 / 2 : ℝ) * |asymFStarWO C₁ C₂ - asymFStarWO Ctilde C₂| +
        (1 / 2 : ℝ) * |asymFStarWO C₂ C₁ - asymFStarWO C₂ Ctilde| := by
  rw [show fStarWO C₁ C₂ - fStarWO Ctilde C₂ =
    (1 / 2 : ℝ) * (asymFStarWO C₁ C₂ - asymFStarWO Ctilde C₂) +
      (1 / 2 : ℝ) * (asymFStarWO C₂ C₁ -
        asymFStarWO C₂ Ctilde) by rw [fStarWO_def, fStarWO_def]; ring]
  refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]

private lemma abs_fStarWO_sub_le_of_outliers_erase [Fintype α] [DecidableEq α]
    {C₁ Ctilde C₂ : Clustering α} {x : α} {count : ℕ}
    (hout : Ctilde.outliers = C₁.outliers.erase x)
    (hw1 : C₁.clusters.Nonempty →
      |asymWeightedFStar C₁ C₂ - asymWeightedFStar Ctilde C₂| ≤ 3 / (C₁.totalSize : ℝ))
    (hw2 : |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ Ctilde| ≤
      (count : ℝ) / (C₂.totalSize : ℝ)) :
    |fStarWO C₁ C₂ - fStarWO Ctilde C₂| ≤
      4 * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card C₂.totalSize count := by
  have hb1 := abs_asymFStarWO_sub_le_of_outliers_erase (by norm_num) hout hw1
  have hb2 := abs_asymFStarWO_right_sub_le_of_outliers_erase hout hw2
  have hinv := inv_le_robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card
    C₂.totalSize count
  have hmul := mul_div_le_robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card
    C₂.totalSize count
  have h6 : (3 + 3 : ℝ) / (Fintype.card α : ℝ) = 6 * (1 / (Fintype.card α : ℝ)) := by ring
  linarith [abs_fStarWO_sub_le_half_add C₁ Ctilde C₂]

private lemma abs_fStarWO_sub_le_of_outliers_erase_of_membership_le [Fintype α] [DecidableEq α]
    {C₁ Ctilde C₂ : Clustering α} {x : α} {d : ℕ}
    (hout : Ctilde.outliers = C₁.outliers.erase x)
    (hw1 : C₁.clusters.Nonempty →
      |asymWeightedFStar C₁ C₂ - asymWeightedFStar Ctilde C₂| ≤ 3 / (C₁.totalSize : ℝ))
    (hw2 : |asymWeightedFStar C₂ C₁ - asymWeightedFStar C₂ Ctilde| ≤
      (2 * (d : ℝ)) / (C₂.totalSize : ℝ)) :
    |fStarWO C₁ C₂ - fStarWO Ctilde C₂| ≤ (4 + (d : ℝ)) / (Fintype.card α : ℝ) := by
  have : Nonempty α := ⟨x⟩
  have hn : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb1 := abs_asymFStarWO_sub_le_of_outliers_erase (by norm_num) hout hw1
  have hb2 := abs_asymFStarWO_right_sub_le_of_outliers_erase hout hw2
  have hcov : ((Finset.univ \ C₂.outliers).card : ℝ) ≤ (C₂.totalSize : ℝ) := by
    rw [C₂.univ_sdiff_outliers]; exact_mod_cast C₂.card_covered_le_totalSize
  have hfrac : (((Finset.univ \ C₂.outliers).card : ℝ) * (2 * (d : ℝ))) /
      (C₂.totalSize : ℝ) ≤ 2 * (d : ℝ) := by
    by_cases hB : C₂.totalSize = 0
    · simp [hB]
    · have hBpos : (0 : ℝ) < (C₂.totalSize : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
      exact (div_le_iff₀ hBpos).mpr
        (by rw [mul_comm (2 * (d : ℝ))]; exact mul_le_mul_of_nonneg_right hcov (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hfrac (div_nonneg zero_le_one hn.le)
  have hsum : (1 / 2 : ℝ) * ((3 + 3) / (Fintype.card α : ℝ)) +
      (1 / 2 : ℝ) * (1 / (Fintype.card α : ℝ) + (1 / (Fintype.card α : ℝ)) * (2 * (d : ℝ))) ≤
      (4 + (d : ℝ)) / (Fintype.card α : ℝ) := by
    rw [show (1 / 2 : ℝ) * ((3 + 3) / (Fintype.card α : ℝ)) +
        (1 / 2 : ℝ) * (1 / (Fintype.card α : ℝ) + (1 / (Fintype.card α : ℝ)) * (2 * (d : ℝ))) =
        (7 / 2 + (d : ℝ)) / (Fintype.card α : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  linarith [abs_fStarWO_sub_le_half_add C₁ Ctilde C₂]

private lemma abs_fStarWO_sub_addSingletonCluster_le_of_membership_le [Fintype α] [DecidableEq α]
    (C₁ C₂ : Clustering α) {x : α} {d : ℕ} (hxs : {x} ∉ C₁)
    (hmax : ∀ y : α, (C₂.clusters.filter (fun u ↦ y ∈ u)).card ≤ d) :
    |fStarWO C₁ C₂ - fStarWO (addSingletonCluster C₁ x) C₂| ≤
      (4 + (d : ℝ)) / (Fintype.card α : ℝ) :=
  abs_fStarWO_sub_le_of_outliers_erase_of_membership_le (outliers_addSingletonCluster C₁ x)
    (fun hC₁ ↦ le_trans (abs_asymWeightedFStar_sub_addSingletonCluster_le C₁ C₂ hC₁ hxs)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (le_trans (abs_asymWeightedFStar_right_sub_addSingletonCluster_le C₁ C₂ x)
      (div_le_div_of_nonneg_right (by
        have hxle : gammaSingleton C₂ x ≤ d := by simpa [gammaSingleton_def] using hmax x
        exact_mod_cast (by omega : gammaSingleton C₂ x ≤ 2 * d)) (Nat.cast_nonneg _)))

/-- Adding `x ∉ c` to `c ∈ C₁` without cluster collision changes $\hat{F}^*_{wo}(C_1, C_2)$ by
at most `6 / |X|`. -/
theorem abs_asymFStarWO_sub_addToCluster_le [Fintype α] [DecidableEq α]
    (C₁ C₂ : Clustering α) {c : Finset α} {x : α}
    (hc : c ∈ C₁) (hx : x ∉ c) (hins : insert x c ∉ C₁) :
    |asymFStarWO C₁ C₂ - asymFStarWO (addToCluster C₁ c x) C₂| ≤ 6 / (Fintype.card α : ℝ) := by
  simpa only [show (3 + 3 : ℝ) = 6 by norm_num] using
    abs_asymFStarWO_sub_le_of_outliers_erase (by norm_num) (outliers_addToCluster hc)
      (fun _ ↦ abs_asymWeightedFStar_sub_addToCluster_le C₁ C₂ hc hx hins)

/-- Adding `x ∉ c` to `c ∈ C₁` without cluster collision changes $F^*_{wo}(C_1, C_2)$ by at
most `4 * robustBound |X| |X \ O₂| B (gammaAdd C₁ C₂ c x)`. -/
theorem abs_fStarWO_sub_addToCluster_le [Fintype α] [DecidableEq α]
    (C₁ C₂ : Clustering α) {c : Finset α} {x : α}
    (hc : c ∈ C₁) (hx : x ∉ c) (hins : insert x c ∉ C₁) :
    |fStarWO C₁ C₂ - fStarWO (addToCluster C₁ c x) C₂| ≤
      4 * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card C₂.totalSize
        (gammaAdd C₁ C₂ c x) :=
  abs_fStarWO_sub_le_of_outliers_erase (outliers_addToCluster hc)
    (fun _ ↦ abs_asymWeightedFStar_sub_addToCluster_le C₁ C₂ hc hx hins)
    (abs_asymWeightedFStar_right_sub_addToCluster_le C₁ C₂ hc hx)

/-- Removing `x ∈ c` from `c ∈ C₁` without cluster collision (leaving `c.erase x` nonempty)
changes $F^*_{wo}(C_1, C_2)$ by at most
`4 * robustBound |X| |X \ O₂| B (gammaRemove C₁ C₂ c x hce)`. -/
theorem abs_fStarWO_sub_removeFromCluster_le [Fintype α] [DecidableEq α]
    (C₁ C₂ : Clustering α) {c : Finset α} {x : α}
    (hc : c ∈ C₁) (hx : x ∈ c) (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C₁) :
    |fStarWO C₁ C₂ - fStarWO (removeFromCluster C₁ c x hce) C₂| ≤
      4 * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card C₂.totalSize
        (gammaRemove C₁ C₂ c x hce) := by
  obtain ⟨heq, hc', hx', hins'⟩ := removeFromCluster_add_facts hc hx hce hrem
  have hbound := abs_fStarWO_sub_addToCluster_le _ C₂ hc' hx' hins'
  rwa [heq, abs_sub_comm] at hbound

/-- Adding a new singleton cluster `{x} ∉ C₁` changes $F^*_{wo}(C_1, C_2)$ by at most
`4 * robustBound |X| |X \ O₂| B (gammaSingleton C₂ x)`. -/
theorem abs_fStarWO_sub_addSingletonCluster_le [Fintype α] [DecidableEq α]
    (C₁ C₂ : Clustering α) {x : α} (hxs : {x} ∉ C₁) :
    |fStarWO C₁ C₂ - fStarWO (addSingletonCluster C₁ x) C₂| ≤
      4 * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card C₂.totalSize
        (gammaSingleton C₂ x) :=
  abs_fStarWO_sub_le_of_outliers_erase (outliers_addSingletonCluster C₁ x)
    (fun hC₁ ↦ le_trans (abs_asymWeightedFStar_sub_addSingletonCluster_le C₁ C₂ hC₁ hxs)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (abs_asymWeightedFStar_right_sub_addSingletonCluster_le C₁ C₂ x)

/-- Deleting an existing singleton cluster `{x} ∈ C₁` changes $F^*_{wo}(C_1, C_2)$ by at most
`4 * robustBound |X| |X \ O₂| B (gammaSingleton C₂ x)`. -/
theorem abs_fStarWO_sub_removeSingletonCluster_le [Fintype α] [DecidableEq α]
    (C₁ C₂ : Clustering α) {x : α} (hx : {x} ∈ C₁) :
    |fStarWO C₁ C₂ - fStarWO (removeSingletonCluster C₁ x) C₂| ≤
      4 * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card C₂.totalSize
        (gammaSingleton C₂ x) := by
  have hbound := abs_fStarWO_sub_addSingletonCluster_le (removeSingletonCluster C₁ x) C₂
    (show {x} ∉ removeSingletonCluster C₁ x by simp)
  rwa [addSingletonCluster_removeSingletonCluster hx, abs_sub_comm] at hbound

/-- Uniform $\mathcal{O}(\mathrm{robustBound})$ stability theorem for $F^*_{wo}$ across all four
non-colliding single-object edits. -/
theorem exists_const_fStarWO_robust :
    ∃ K : ℝ, 0 < K ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] (C₁ C₂ : Clustering α) (x : α),
        (∀ c ∈ C₁, x ∉ c → insert x c ∉ C₁ →
          |fStarWO C₁ C₂ - fStarWO (addToCluster C₁ c x) C₂| ≤
            K * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card
              C₂.totalSize (gammaAdd C₁ C₂ c x)) ∧
        (∀ c ∈ C₁, x ∈ c → ∀ hce : (c.erase x).Nonempty, c.erase x ∉ C₁ →
          |fStarWO C₁ C₂ - fStarWO (removeFromCluster C₁ c x hce) C₂| ≤
            K * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card
              C₂.totalSize (gammaRemove C₁ C₂ c x hce)) ∧
        ({x} ∉ C₁ →
          |fStarWO C₁ C₂ - fStarWO (addSingletonCluster C₁ x) C₂| ≤
            K * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card
              C₂.totalSize (gammaSingleton C₂ x)) ∧
        ({x} ∈ C₁ →
          |fStarWO C₁ C₂ - fStarWO (removeSingletonCluster C₁ x) C₂| ≤
            K * robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card
              C₂.totalSize (gammaSingleton C₂ x)) :=
  ⟨4, by norm_num, fun C₁ C₂ _ ↦
    ⟨fun _ hc hx hins ↦ abs_fStarWO_sub_addToCluster_le C₁ C₂ hc hx hins,
     fun _ hc hx hce hrem ↦ abs_fStarWO_sub_removeFromCluster_le C₁ C₂ hc hx hce hrem,
     fun hxs ↦ abs_fStarWO_sub_addSingletonCluster_le C₁ C₂ hxs,
     fun hx ↦ abs_fStarWO_sub_removeSingletonCluster_le C₁ C₂ hx⟩⟩

end RobustnessFStarWO

/-! ### Asymptotic Formulations, Bounded-Membership Remark, and Non-Vacuity Witness -/

section AsymptoticRobustness

open scoped Asymptotics

/-- Validity predicate for a non-colliding single-object edit `C₁ ↦ Ctilde` at object `x` with
reference clustering `C₂` and affected-cluster count `gammaCount` across all four edit modes:
adding `x ∉ c` to `c ∈ C₁`, removing `x ∈ c` from `c ∈ C₁` (leaving `c.erase x` nonempty),
inserting a new singleton cluster `{x} ∉ C₁` into `C₁`, or deleting an existing singleton
cluster `{x} ∈ C₁`. -/
inductive IsValidSingleObjectEdit {α : Type*} [DecidableEq α]
    (C₁ C₂ : Clustering α) (x : α) (Ctilde : Clustering α) (gammaCount : ℕ) : Prop where
  | addToCluster (c : Finset α) (hc : c ∈ C₁) (hx : x ∉ c) (hins : insert x c ∉ C₁)
      (hC : Ctilde = addToCluster C₁ c x) (hg : gammaCount = gammaAdd C₁ C₂ c x)
  | removeFromCluster (c : Finset α) (hc : c ∈ C₁) (hx : x ∈ c)
      (hce : (c.erase x).Nonempty) (hrem : c.erase x ∉ C₁)
      (hC : Ctilde = removeFromCluster C₁ c x hce) (hg : gammaCount = gammaRemove C₁ C₂ c x hce)
  | addSingletonCluster (hxs : {x} ∉ C₁)
      (hC : Ctilde = addSingletonCluster C₁ x) (hg : gammaCount = gammaSingleton C₂ x)
  | removeSingletonCluster (hx : {x} ∈ C₁)
      (hC : Ctilde = removeSingletonCluster C₁ x) (hg : gammaCount = gammaSingleton C₂ x)

/-- A bundled non-colliding single-object edit `C₁ ↦ Ctilde` at object `x` relative to reference
clustering `C₂`, together with its affected-cluster count `gammaCount` and validity proof. -/
structure ValidSingleObjectEdit (α : Type*) [DecidableEq α] where
  /-- The clustering before the single-object edit. -/
  C₁ : Clustering α
  /-- The reference clustering against which similarity is evaluated. -/
  C₂ : Clustering α
  /-- The edited object. -/
  x : α
  /-- The clustering after the single-object edit. -/
  Ctilde : Clustering α
  /-- The affected-cluster count (`gammaAdd`, `gammaRemove`, or `gammaSingleton`). -/
  gammaCount : ℕ
  /-- Proof that `C₁ ↦ Ctilde` is one of the four valid non-colliding single-object edits. -/
  valid : IsValidSingleObjectEdit C₁ C₂ x Ctilde gammaCount

attribute [nolint defsWithUnderscore] ValidSingleObjectEdit.C₁ ValidSingleObjectEdit.C₂
  ValidSingleObjectEdit.x ValidSingleObjectEdit.Ctilde ValidSingleObjectEdit.gammaCount

/-- Alias for `ValidSingleObjectEdit`. -/
@[nolint defsWithUnderscore]
abbrev SingleObjectEdit (α : Type*) [DecidableEq α] := ValidSingleObjectEdit α

/-- Pointwise `6 / C₁.totalSize` stability bound for $\hat{F}^*_w$ on any nonempty
`ValidSingleObjectEdit`. -/
theorem abs_asymWeightedFStar_singleObjectEdit_le {α : Type*} [DecidableEq α]
    (e : ValidSingleObjectEdit α) (hC₁ : e.C₁.clusters.Nonempty) :
    |asymWeightedFStar e.C₁ e.C₂ - asymWeightedFStar e.Ctilde e.C₂| ≤
      6 / (e.C₁.totalSize : ℝ) := by
  rcases e.valid with
    ⟨c, hc, hx, hins, hC, _⟩ | ⟨c, hc, hx, hce, hrem, hC, _⟩ | ⟨hxs, hC, _⟩ | ⟨hx, hC, _⟩
  · rw [hC]
    exact le_trans (abs_asymWeightedFStar_sub_addToCluster_le e.C₁ e.C₂ hc hx hins)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rw [hC]
    exact abs_asymWeightedFStar_sub_removeFromCluster_le e.C₁ e.C₂ hc hx hce hrem
  · rw [hC]
    exact le_trans (abs_asymWeightedFStar_sub_addSingletonCluster_le e.C₁ e.C₂ hC₁ hxs)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rw [hC]
    exact le_trans (abs_asymWeightedFStar_sub_removeSingletonCluster_le e.C₁ e.C₂ hx)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- Literal `Asymptotics.IsBigO ⊤` stability bound for $\hat{F}^*_w$: across all valid
non-colliding single-object edits `e` with `e.C₁` nonempty, the change in $\hat{F}^*_w$ is
$\mathcal{O}(1 / A)$ where $A = \sum_{C \in \mathcal{C}^{(1)}} |C|$. -/
theorem isBigO_asymWeightedFStar_singleObjectEdit {α : Type*} [DecidableEq α] :
    (fun e : {e : ValidSingleObjectEdit α // e.C₁.clusters.Nonempty} ↦
      |asymWeightedFStar e.1.C₁ e.1.C₂ - asymWeightedFStar e.1.Ctilde e.1.C₂|) =O[⊤]
    (fun e : {e : ValidSingleObjectEdit α // e.C₁.clusters.Nonempty} ↦
      1 / (e.1.C₁.totalSize : ℝ)) := by
  refine (Asymptotics.isBigOWith_iff (c := 6).mpr (Filter.Eventually.of_forall fun e ↦ ?_)).isBigO
  have h0 : 0 ≤ 1 / (e.1.C₁.totalSize : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg h0,
    show 6 * (1 / (e.1.C₁.totalSize : ℝ)) = 6 / (e.1.C₁.totalSize : ℝ) by ring]
  exact abs_asymWeightedFStar_singleObjectEdit_le e.1 e.2

/-- Uniform varying-`n` `Asymptotics.IsBigO ⊤` stability bound for $\hat{F}^*_w$ over all
finite object sets `Fin n` and nonempty `ValidSingleObjectEdit (Fin n)`. -/
theorem isBigO_asymWeightedFStar_singleObjectEdit_nat :
    (fun p : Σ n : ℕ, {e : ValidSingleObjectEdit (Fin n) // e.C₁.clusters.Nonempty} ↦
      |asymWeightedFStar p.2.1.C₁ p.2.1.C₂ - asymWeightedFStar p.2.1.Ctilde p.2.1.C₂|) =O[⊤]
    (fun p : Σ n : ℕ, {e : ValidSingleObjectEdit (Fin n) // e.C₁.clusters.Nonempty} ↦
      1 / (p.2.1.C₁.totalSize : ℝ)) := by
  refine (Asymptotics.isBigOWith_iff (c := 6).mpr (Filter.Eventually.of_forall fun p ↦ ?_)).isBigO
  have h0 : 0 ≤ 1 / (p.2.1.C₁.totalSize : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg h0,
    show 6 * (1 / (p.2.1.C₁.totalSize : ℝ)) = 6 / (p.2.1.C₁.totalSize : ℝ) by ring]
  exact abs_asymWeightedFStar_singleObjectEdit_le p.2.1 p.2.2

/-- Pointwise `4 * robustBound` stability bound for $F^*_{wo}$ on any
`ValidSingleObjectEdit`. -/
theorem abs_fStarWO_singleObjectEdit_le {α : Type*} [Fintype α] [DecidableEq α]
    (e : ValidSingleObjectEdit α) :
    |fStarWO e.C₁ e.C₂ - fStarWO e.Ctilde e.C₂| ≤
      4 * robustBound (Fintype.card α) (Finset.univ \ e.C₂.outliers).card
        e.C₂.totalSize e.gammaCount := by
  rcases e.valid with
    ⟨c, hc, hx, hins, hC, hg⟩ | ⟨c, hc, hx, hce, hrem, hC, hg⟩ | ⟨hxs, hC, hg⟩ | ⟨hx, hC, hg⟩
  · rw [hC, hg]; exact abs_fStarWO_sub_addToCluster_le e.C₁ e.C₂ hc hx hins
  · rw [hC, hg]; exact abs_fStarWO_sub_removeFromCluster_le e.C₁ e.C₂ hc hx hce hrem
  · rw [hC, hg]; exact abs_fStarWO_sub_addSingletonCluster_le e.C₁ e.C₂ hxs
  · rw [hC, hg]; exact abs_fStarWO_sub_removeSingletonCluster_le e.C₁ e.C₂ hx

/-- Uniform varying-`n` `Asymptotics.IsBigO ⊤` stability bound for $F^*_{wo}$: across all
object-set sizes `n : ℕ` and valid non-colliding single-object edits `e` on `Fin n`, the
change in $F^*_{wo}$ is
$\mathcal{O}\left(\frac{1}{n} \max\left\{1, \frac{|X \setminus O^{(2)}| \cdot
\mathrm{count}}{B}\right\}\right)$. -/
theorem isBigO_fStarWO_singleObjectEdit :
    (fun p : Σ n : ℕ, ValidSingleObjectEdit (Fin n) ↦
      |fStarWO p.2.C₁ p.2.C₂ - fStarWO p.2.Ctilde p.2.C₂|) =O[⊤]
    (fun p : Σ n : ℕ, ValidSingleObjectEdit (Fin n) ↦
      robustBound p.1 (Finset.univ \ p.2.C₂.outliers).card
        p.2.C₂.totalSize p.2.gammaCount) := by
  refine (Asymptotics.isBigOWith_iff (c := 4).mpr (Filter.Eventually.of_forall fun p ↦ ?_)).isBigO
  have h0 : 0 ≤ robustBound p.1 (Finset.univ \ p.2.C₂.outliers).card
      p.2.C₂.totalSize p.2.gammaCount :=
    le_trans (by positivity) (inv_le_robustBound _ _ _ _)
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  simpa only [Fintype.card_fin] using abs_fStarWO_singleObjectEdit_le p.2

/-- Since $|X \setminus O^{(2)}| = |\mathrm{covered}(\mathcal{C}^{(2)})| \le B$, bounding
`count ≤ d` yields `robustBound |X| |X \ O₂| B count ≤ (max 1 d) / |X|`. -/
lemma robustBound_le_of_count_le {α : Type*} [Fintype α] [DecidableEq α] (C₂ : Clustering α)
    {count d : ℕ} (hcount : count ≤ d) :
    robustBound (Fintype.card α) (Finset.univ \ C₂.outliers).card C₂.totalSize count ≤
      (max 1 (d : ℝ)) / (Fintype.card α : ℝ) := by
  have hcov : ((Finset.univ \ C₂.outliers).card : ℝ) ≤ (C₂.totalSize : ℝ) := by
    rw [C₂.univ_sdiff_outliers]; exact_mod_cast C₂.card_covered_le_totalSize
  have hc : (count : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcount
  have hfrac : (((Finset.univ \ C₂.outliers).card : ℝ) * (count : ℝ)) /
      (C₂.totalSize : ℝ) ≤ (d : ℝ) := by
    by_cases hB : C₂.totalSize = 0
    · simp [hB]
    · have hBpos : (0 : ℝ) < (C₂.totalSize : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
      calc (((Finset.univ \ C₂.outliers).card : ℝ) * (count : ℝ)) / (C₂.totalSize : ℝ)
          ≤ ((C₂.totalSize : ℝ) * (d : ℝ)) / (C₂.totalSize : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hcov hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hBpos.le
        _ = (d : ℝ) := mul_div_cancel_left₀ _ hBpos.ne'
  rw [robustBound_def, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (max_le_max_left 1 hfrac) (Nat.cast_nonneg _)

/-- When `e.gammaCount ≤ d` (for example, `gammaSingleton C₂ x ≤ d` for singleton edits when `x`
belongs to at most `d` clusters of `C₂`), any valid single-object edit changes $F^*_{wo}$ by at
most `(4 * max 1 d) / |X|`. -/
theorem abs_fStarWO_sub_le_inv_card_of_count_le {α : Type*} [Fintype α] [DecidableEq α]
    (e : ValidSingleObjectEdit α) {d : ℕ} (hcount : e.gammaCount ≤ d) :
    |fStarWO e.C₁ e.C₂ - fStarWO e.Ctilde e.C₂| ≤
      (4 * max 1 (d : ℝ)) / (Fintype.card α : ℝ) := by
  calc |fStarWO e.C₁ e.C₂ - fStarWO e.Ctilde e.C₂|
      ≤ 4 * robustBound (Fintype.card α) (Finset.univ \ e.C₂.outliers).card
          e.C₂.totalSize e.gammaCount := abs_fStarWO_singleObjectEdit_le e
    _ ≤ 4 * ((max 1 (d : ℝ)) / (Fintype.card α : ℝ)) :=
        mul_le_mul_of_nonneg_left (robustBound_le_of_count_le e.C₂ hcount) (by norm_num)
    _ = (4 * max 1 (d : ℝ)) / (Fintype.card α : ℝ) := by ring

/-- Uniform varying-`n` asymptotic $\mathcal{O}(1 / n)$ stability bound for single-object edits
with uniformly bounded `gammaCount ≤ d`. -/
theorem isBigO_fStarWO_inv_card_of_count_le (d : ℕ) :
    (fun p : {p : Σ n : ℕ, ValidSingleObjectEdit (Fin n) // p.2.gammaCount ≤ d} ↦
      |fStarWO p.1.2.C₁ p.1.2.C₂ - fStarWO p.1.2.Ctilde p.1.2.C₂|) =O[⊤]
    (fun p : {p : Σ n : ℕ, ValidSingleObjectEdit (Fin n) // p.2.gammaCount ≤ d} ↦
      1 / (p.1.1 : ℝ)) := by
  refine (Asymptotics.isBigOWith_iff (c := 4 * max 1 (d : ℝ)).mpr
    (Filter.Eventually.of_forall fun p ↦ ?_)).isBigO
  have h0 : 0 ≤ 1 / (p.1.1 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg h0,
    show (4 * max 1 (d : ℝ)) * (1 / (p.1.1 : ℝ)) =
      (4 * max 1 (d : ℝ)) / (p.1.1 : ℝ) by ring]
  simpa only [Fintype.card_fin] using abs_fStarWO_sub_le_inv_card_of_count_le p.1.2 p.2

/-- Bounded-membership $\mathcal{O}(1 / |X|)$ stability bound for $F^*_{wo}$: whenever every
object belongs to at most `d` clusters of `e.C₂`, any valid single-object edit `e` changes
$F^*_{wo}$ by at most `(4 + d) / |X|`. -/
theorem abs_fStarWO_sub_le_inv_card_of_maxMembership_le
    {α : Type*} [Fintype α] [DecidableEq α] (e : ValidSingleObjectEdit α) {d : ℕ}
    (hmax : ∀ y : α, (e.C₂.clusters.filter (fun c ↦ y ∈ c)).card ≤ d) :
    |fStarWO e.C₁ e.C₂ - fStarWO e.Ctilde e.C₂| ≤
      (4 + (d : ℝ)) / (Fintype.card α : ℝ) := by
  rcases e.valid with
    ⟨c, hc, hx, hins, hC, _⟩ | ⟨c, hc, hx, hce, hrem, hC, _⟩ | ⟨hxs, hC, _⟩ | ⟨hx, hC, _⟩
  · rw [hC]
    exact abs_fStarWO_sub_le_of_outliers_erase_of_membership_le (outliers_addToCluster hc)
      (fun _ ↦ abs_asymWeightedFStar_sub_addToCluster_le e.C₁ e.C₂ hc hx hins)
      (abs_asymWeightedFStar_right_sub_addToCluster_le_of_membership_le e.C₁ e.C₂ hc hx hmax)
  · obtain ⟨heq, hc', hx', hins'⟩ := removeFromCluster_add_facts hc hx hce hrem
    have hbound := abs_fStarWO_sub_le_of_outliers_erase_of_membership_le
      (outliers_addToCluster hc')
      (fun _ ↦ abs_asymWeightedFStar_sub_addToCluster_le _ e.C₂ hc' hx' hins')
      (abs_asymWeightedFStar_right_sub_addToCluster_le_of_membership_le _ e.C₂ hc' hx' hmax)
    rw [hC]; rwa [heq, abs_sub_comm] at hbound
  · rw [hC]
    exact abs_fStarWO_sub_addSingletonCluster_le_of_membership_le e.C₁ e.C₂ hxs hmax
  · have hbound := abs_fStarWO_sub_addSingletonCluster_le_of_membership_le
      (removeSingletonCluster e.C₁ e.x) e.C₂
      (show {e.x} ∉ removeSingletonCluster e.C₁ e.x by simp) hmax
    rw [hC]; rwa [addSingletonCluster_removeSingletonCluster hx, abs_sub_comm] at hbound

/-- Uniform varying-`n` asymptotic $\mathcal{O}(1 / n)$ stability bound for $F^*_{wo}$ whenever
every object belongs to at most `d` clusters of the reference clustering `C₂`. -/
theorem isBigO_fStarWO_inv_card_of_maxMembership_le (d : ℕ) :
    (fun p : {p : Σ n : ℕ, ValidSingleObjectEdit (Fin n) //
        ∀ y : Fin p.1, (p.2.C₂.clusters.filter (fun c ↦ y ∈ c)).card ≤ d} ↦
      |fStarWO p.1.2.C₁ p.1.2.C₂ - fStarWO p.1.2.Ctilde p.1.2.C₂|) =O[⊤]
    (fun p : {p : Σ n : ℕ, ValidSingleObjectEdit (Fin n) //
        ∀ y : Fin p.1, (p.2.C₂.clusters.filter (fun c ↦ y ∈ c)).card ≤ d} ↦
      1 / (p.1.1 : ℝ)) := by
  refine (Asymptotics.isBigOWith_iff (c := 4 + (d : ℝ)).mpr
    (Filter.Eventually.of_forall fun p ↦ ?_)).isBigO
  have h0 : 0 ≤ 1 / (p.1.1 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg h0,
    show (4 + (d : ℝ)) * (1 / (p.1.1 : ℝ)) = (4 + (d : ℝ)) / (p.1.1 : ℝ) by ring]
  simpa only [Fintype.card_fin] using
    abs_fStarWO_sub_le_inv_card_of_maxMembership_le p.1.2 p.2

/-- Non-vacuity witness on `Fin 4`: explicit clusterings `C₁` and `C₂` with overlapping clusters
and outliers simultaneously satisfying all four non-colliding single-object edit preconditions
(`addToCluster`, `removeFromCluster`, `addSingletonCluster`, `removeSingletonCluster`) and
strictly positive `robustBound`. -/
theorem witness_fStarWO_robust_edits :
    ∃ (C₁ C₂ : Clustering (Fin 4)) (cAdd cRem : Finset (Fin 4))
      (xAdd xRem xAddSing xRemSing : Fin 4) (hce : (cRem.erase xRem).Nonempty),
      (∃ a ∈ C₁, ∃ b ∈ C₁, a ≠ b ∧ (a ∩ b).Nonempty) ∧
      C₁.outliers.Nonempty ∧
      (∃ a ∈ C₂, ∃ b ∈ C₂, a ≠ b ∧ (a ∩ b).Nonempty) ∧
      C₂.outliers.Nonempty ∧
      (cAdd ∈ C₁ ∧ xAdd ∉ cAdd ∧ insert xAdd cAdd ∉ C₁ ∧
        IsValidSingleObjectEdit C₁ C₂ xAdd (addToCluster C₁ cAdd xAdd)
          (gammaAdd C₁ C₂ cAdd xAdd)) ∧
      (cRem ∈ C₁ ∧ xRem ∈ cRem ∧ cRem.erase xRem ∉ C₁ ∧
        IsValidSingleObjectEdit C₁ C₂ xRem (removeFromCluster C₁ cRem xRem hce)
          (gammaRemove C₁ C₂ cRem xRem hce)) ∧
      (C₁.clusters.Nonempty ∧ {xAddSing} ∉ C₁ ∧
        IsValidSingleObjectEdit C₁ C₂ xAddSing (addSingletonCluster C₁ xAddSing)
          (gammaSingleton C₂ xAddSing)) ∧
      ({xRemSing} ∈ C₁ ∧
        IsValidSingleObjectEdit C₁ C₂ xRemSing (removeSingletonCluster C₁ xRemSing)
          (gammaSingleton C₂ xRemSing)) ∧
      0 < robustBound (Fintype.card (Fin 4)) (Finset.univ \ C₂.outliers).card
        C₂.totalSize (gammaAdd C₁ C₂ cAdd xAdd) ∧
      0 < robustBound (Fintype.card (Fin 4)) (Finset.univ \ C₂.outliers).card
        C₂.totalSize (gammaRemove C₁ C₂ cRem xRem hce) ∧
      0 < robustBound (Fintype.card (Fin 4)) (Finset.univ \ C₂.outliers).card
        C₂.totalSize (gammaSingleton C₂ xAddSing) ∧
      0 < robustBound (Fintype.card (Fin 4)) (Finset.univ \ C₂.outliers).card
        C₂.totalSize (gammaSingleton C₂ xRemSing) := by
  let C₁ : Clustering (Fin 4) := ⟨{{0, 1}, {1, 2}, {0}}, by decide⟩
  let C₂ : Clustering (Fin 4) := ⟨{{0, 1}, {1, 2}}, by decide⟩
  have hce : (({1, 2} : Finset (Fin 4)).erase 1).Nonempty := by decide
  have hcAdd : ({0, 1} : Finset (Fin 4)) ∈ C₁ := by simp only [Clustering.mem_iff]; decide
  have hxAdd : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
  have hinsAdd : insert (2 : Fin 4) ({0, 1} : Finset (Fin 4)) ∉ C₁ := by
    simp only [Clustering.mem_iff]; decide
  have hcRem : ({1, 2} : Finset (Fin 4)) ∈ C₁ := by simp only [Clustering.mem_iff]; decide
  have hxRem : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have hrem : ({1, 2} : Finset (Fin 4)).erase 1 ∉ C₁ := by simp only [Clustering.mem_iff]; decide
  have hC₁ne : C₁.clusters.Nonempty := by decide
  have hxsAdd : ({3} : Finset (Fin 4)) ∉ C₁ := by simp only [Clustering.mem_iff]; decide
  have hxsRem : ({0} : Finset (Fin 4)) ∈ C₁ := by simp only [Clustering.mem_iff]; decide
  have hrb : ∀ count : ℕ,
      0 < robustBound (Fintype.card (Fin 4)) (Finset.univ \ C₂.outliers).card
        C₂.totalSize count := fun count ↦
    lt_of_lt_of_le (by norm_num) (inv_le_robustBound _ _ _ _)
  refine ⟨C₁, C₂, {0, 1}, {1, 2}, 2, 1, 3, 0, hce, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrb _, hrb _, hrb _, hrb _⟩
  · exact ⟨{0, 1}, hcAdd, {1, 2}, hcRem, by decide, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨{0, 1}, by simp only [Clustering.mem_iff]; decide,
      {1, 2}, by simp only [Clustering.mem_iff]; decide, by decide, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨hcAdd, hxAdd, hinsAdd,
      IsValidSingleObjectEdit.addToCluster {0, 1} hcAdd hxAdd hinsAdd rfl rfl⟩
  · exact ⟨hcRem, hxRem, hrem,
      IsValidSingleObjectEdit.removeFromCluster {1, 2} hcRem hxRem hce hrem rfl rfl⟩
  · exact ⟨hC₁ne, hxsAdd,
      IsValidSingleObjectEdit.addSingletonCluster hxsAdd rfl rfl⟩
  · exact ⟨hxsRem,
      IsValidSingleObjectEdit.removeSingletonCluster hxsRem rfl rfl⟩

end AsymptoticRobustness

end Papers.arxiv_2602_14855
