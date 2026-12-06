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

public import PaperLib.Topology.MetricSpace.JaccardMetric
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clusterings with Overlaps and Outliers and the $F^*_{wo}$ Similarity Measure

Core definitions and elementary API for the clustering similarity measure $F^*_{wo}$ from
`arXiv:2602.14855v2` (*A Pragmatic Method for Comparing Clusterings with Overlaps and Outliers*):

1. **Clusterings and outliers**: finite sets of nonempty clusters (`Clustering`), total cluster
   mass (`Clustering.totalSize`), covered elements (`Clustering.covered`), and outlier sets
   (`Clustering.outliers`), with injective embeddings and bijective relabellings.
2. **Cluster-level similarity**: precision (`precisionScore`), recall (`recallScore`), harmonic mean
   `f1Score`, and the Jaccard / $F^*$ similarity (`fStar`), including the bidirectional identities
   $F^* = F_1 / (2 - F_1)$ and $F_1 = 2 F^* / (1 + F^*)$, strict monotonicity in $F_1$, and
   coincidence with the canonical `Finset.jaccardSimilarity` on nonempty unions.
3. **Clustering-level scores**: best-match cluster score (`clusterMatchScore`), asymmetric and
   symmetric cluster-weighted scores (`asymWeightedFStar`, `symWeightedFStar`), and the
   outlier-aware asymmetric and symmetric scores (`asymFStarWO`, `fStarWO`), together with
   nonnegativity, unit upper bounds, equality characterizations, relabelling invariance,
   an explicit `Finset.jaccardSimilarity` reformulation of `asymFStarWO`, and an intended-domain
   witness on `Fin 4` with overlapping clusters and outliers.

## Main declarations

- `Papers.arxiv_2602_14855.Clustering`: finite set of nonempty subsets of objects.
- `Papers.arxiv_2602_14855.precisionScore`, `Papers.arxiv_2602_14855.recallScore`,
  `Papers.arxiv_2602_14855.f1Score`, `Papers.arxiv_2602_14855.fStar`: pairwise set
  similarity scores.
- `Papers.arxiv_2602_14855.clusterMatchScore`,
  `Papers.arxiv_2602_14855.asymWeightedFStar`,
  `Papers.arxiv_2602_14855.symWeightedFStar`,
  `Papers.arxiv_2602_14855.asymFStarWO`,
  `Papers.arxiv_2602_14855.fStarWO`: clustering comparison scores.

## Source correspondence

- Section 3 (*The Method*, `main.tex` lines 100–156): `Clustering`, `precisionScore`,
  `recallScore`, `f1Score`, `fStar`, `fStar_eq_f1Score_div`, `f1Score_eq_two_mul_fStar_div`,
  `clusterMatchScore`, `asymWeightedFStar`, `symWeightedFStar`, `Clustering.outliers`,
  `asymFStarWO`, and `fStarWO`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_14855

/-! ### Clusterings, Covered Objects, and Outliers -/

/-- A clustering on `α` is a finite set of nonempty subsets (clusters) of `α`.
The clustering itself may be empty, corresponding to all objects being outliers. -/
@[ext]
structure Clustering (α : Type*) where
  /-- The finite collection of distinct nonempty clusters. -/
  clusters : Finset (Finset α)
  /-- Every cluster in a clustering is nonempty. -/
  nonempty_mem : ∀ c ∈ clusters, c.Nonempty

attribute [nolint defsWithUnderscore] Clustering.clusters

namespace Clustering

variable {α β γ : Type*}

@[nolint defsWithUnderscore]
instance : Membership (Finset α) (Clustering α) where
  mem C c := c ∈ C.clusters

/-- Characterization of cluster membership in a `Clustering`. -/
lemma mem_iff {c : Finset α} {C : Clustering α} : c ∈ C ↔ c ∈ C.clusters := Iff.rfl

@[nolint defsWithUnderscore]
instance : EmptyCollection (Clustering α) where
  emptyCollection := ⟨∅, fun _ hc ↦ (Finset.notMem_empty _ hc).elim⟩

/-- The underlying finset of clusters of `∅` is `∅`. -/
lemma clusters_empty : (∅ : Clustering α).clusters = ∅ := rfl

/-- No set belongs to the empty clustering. -/
@[simp]
lemma notMem_empty (c : Finset α) : c ∉ (∅ : Clustering α) := Finset.notMem_empty c

/-- Every cluster belonging to `C` is nonempty. -/
lemma nonempty_of_mem {C : Clustering α} {c : Finset α} (hc : c ∈ C) : c.Nonempty :=
  C.nonempty_mem c hc

/-- Construct a single-cluster clustering from a nonempty subset. -/
@[expose, nolint defsWithUnderscore]
def singleton (c : Finset α) (hc : c.Nonempty) : Clustering α where
  clusters := {c}
  nonempty_mem c' hc' := by
    rw [Finset.mem_singleton] at hc'
    rwa [hc']

/-- The underlying finset of `Clustering.singleton`. -/
lemma clusters_singleton (c : Finset α) (hc : c.Nonempty) :
    (singleton c hc).clusters = {c} := rfl

/-- Membership in `Clustering.singleton`. -/
@[simp, grind =]
lemma mem_singleton {c c' : Finset α} (hc : c.Nonempty) :
    c' ∈ singleton c hc ↔ c' = c := by
  simp [singleton, mem_iff]

/-- Image of a clustering under an injective object map `f : α ↪ β`. -/
@[expose, nolint defsWithUnderscore]
def map (f : α ↪ β) (C : Clustering α) : Clustering β where
  clusters := C.clusters.map ⟨Finset.map f, Finset.map_injective f⟩
  nonempty_mem _ hc := by
    rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    exact Finset.Nonempty.map (f := f) (C.nonempty_mem c₀ hc₀)

/-- The clusters of `C.map f` are the images of the clusters of `C`. -/
lemma clusters_map (f : α ↪ β) (C : Clustering α) :
    (C.map f).clusters = C.clusters.map ⟨Finset.map f, Finset.map_injective f⟩ := rfl

/-- Membership characterization for `C.map f`. -/
@[simp, grind =]
lemma mem_map_iff {f : α ↪ β} {C : Clustering α} {d : Finset β} :
    d ∈ C.map f ↔ ∃ c ∈ C, c.map f = d := by
  simp [map, mem_iff]

/-- Mapping by `Function.Embedding.refl` leaves a clustering unchanged. -/
@[simp]
lemma map_id (C : Clustering α) : C.map (Function.Embedding.refl α) = C := by
  ext c
  simp [clusters_map]

/-- Functoriality of `Clustering.map` under embedding composition. -/
@[simp]
lemma map_comp (f : α ↪ β) (g : β ↪ γ) (C : Clustering α) :
    (C.map f).map g = C.map (f.trans g) := by
  ext d
  simp only [clusters_map, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, (Finset.map_map f g c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.map f, ⟨c, hc, rfl⟩, Finset.map_map f g c⟩

/-- Mapping by an embedding preserves the number of clusters. -/
@[simp]
lemma card_clusters_map (f : α ↪ β) (C : Clustering α) :
    (C.map f).clusters.card = C.clusters.card :=
  Finset.card_map (s := C.clusters) _

/-- Total sum of cluster sizes $\sum_{C \in \mathcal{C}} |C|$. -/
@[expose, nolint defsWithUnderscore]
def totalSize (C : Clustering α) : ℕ :=
  ∑ c ∈ C.clusters, c.card

/-- Unfolding lemma for `Clustering.totalSize`. -/
lemma totalSize_def (C : Clustering α) : C.totalSize = ∑ c ∈ C.clusters, c.card := rfl

/-- The empty clustering has total size `0`. -/
@[simp, grind =]
lemma totalSize_empty : (∅ : Clustering α).totalSize = 0 := by
  simp [totalSize, clusters_empty]

/-- A clustering has positive total size if and only if it has at least one cluster. -/
lemma totalSize_pos_iff (C : Clustering α) : 0 < C.totalSize ↔ C.clusters.Nonempty := by
  constructor
  · intro h
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [totalSize, hne] at h
  · rintro ⟨c, hc⟩
    have hcpos : 0 < c.card := (C.nonempty_mem c hc).card_pos
    exact lt_of_lt_of_le hcpos
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc)

/-- Every cluster's size is bounded by `C.totalSize`. -/
lemma card_le_totalSize {C : Clustering α} {c : Finset α} (hc : c ∈ C) :
    c.card ≤ C.totalSize :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc

/-- Mapping by an injective embedding preserves `totalSize`. -/
@[simp]
lemma totalSize_map (f : α ↪ β) (C : Clustering α) :
    (C.map f).totalSize = C.totalSize := by
  simp only [totalSize, clusters_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.card_map f

/-- The set of objects belonging to at least one cluster of `C`. -/
@[expose, nolint defsWithUnderscore]
def covered [DecidableEq α] (C : Clustering α) : Finset α :=
  C.clusters.biUnion id

/-- Unfolding lemma for `Clustering.covered`. -/
lemma covered_def [DecidableEq α] (C : Clustering α) :
    C.covered = C.clusters.biUnion id := rfl

/-- Membership characterization for `Clustering.covered`. -/
@[simp, grind =]
lemma mem_covered_iff [DecidableEq α] {C : Clustering α} {x : α} :
    x ∈ C.covered ↔ ∃ c ∈ C, x ∈ c := by
  simp [covered, mem_iff]

/-- The empty clustering covers no objects. -/
@[simp, grind =]
lemma covered_empty [DecidableEq α] : (∅ : Clustering α).covered = ∅ := by
  simp [covered, clusters_empty]

/-- A clustering covers no objects if and only if it is empty. -/
lemma covered_eq_empty_iff [DecidableEq α] (C : Clustering α) :
    C.covered = ∅ ↔ C = ∅ := by
  constructor
  · intro h
    ext c
    simp only [clusters_empty, Finset.notMem_empty, iff_false]
    intro hc
    obtain ⟨x, hx⟩ := C.nonempty_mem c hc
    have hxc : x ∈ C.covered := mem_covered_iff.mpr ⟨c, hc, hx⟩
    rw [h] at hxc
    exact Finset.notMem_empty x hxc
  · rintro rfl
    exact covered_empty

/-- The number of covered objects is at most the sum of cluster sizes. -/
lemma card_covered_le_totalSize [DecidableEq α] (C : Clustering α) :
    C.covered.card ≤ C.totalSize := by
  simpa [covered, totalSize] using Finset.card_biUnion_le (s := C.clusters) (t := id)

/-- Covered objects commute with injective embeddings. -/
lemma covered_map [DecidableEq α] [DecidableEq β] (f : α ↪ β) (C : Clustering α) :
    (C.map f).covered = C.covered.map f := by
  ext y
  simp only [mem_covered_iff, mem_map_iff, Finset.mem_map]
  constructor
  · rintro ⟨d, ⟨c, hc, rfl⟩, hyd⟩
    rcases Finset.mem_map.mp hyd with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨c, hc, hx⟩, rfl⟩
  · rintro ⟨x, ⟨c, hc, hx⟩, rfl⟩
    exact ⟨c.map f, ⟨c, hc, rfl⟩, Finset.mem_map_of_mem f hx⟩

/-- The set of outliers of `C`: objects in `α` belonging to no cluster of `C`. -/
@[expose, nolint defsWithUnderscore]
def outliers [Fintype α] [DecidableEq α] (C : Clustering α) : Finset α :=
  Finset.univ \ C.covered

/-- Unfolding lemma for `Clustering.outliers`. -/
lemma outliers_def [Fintype α] [DecidableEq α] (C : Clustering α) :
    C.outliers = Finset.univ \ C.covered := rfl

/-- Membership characterization for `Clustering.outliers`. -/
@[simp, grind =]
lemma mem_outliers_iff [Fintype α] [DecidableEq α] {C : Clustering α} {x : α} :
    x ∈ C.outliers ↔ ∀ c ∈ C, x ∉ c := by
  simp [outliers]

/-- All objects are outliers of the empty clustering. -/
@[simp, grind =]
lemma outliers_empty [Fintype α] [DecidableEq α] :
    (∅ : Clustering α).outliers = Finset.univ := by
  simp [outliers]

/-- All objects are outliers of `C` if and only if `C` is empty. -/
lemma outliers_eq_univ_iff [Fintype α] [DecidableEq α] (C : Clustering α) :
    C.outliers = Finset.univ ↔ C = ∅ := by
  rw [outliers_def, ← C.covered_eq_empty_iff]
  constructor
  · intro h
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hmem : x ∈ Finset.univ \ C.covered := by rw [h]; exact Finset.mem_univ x
    exact (Finset.mem_sdiff.mp hmem).2 hx
  · intro h
    simp [h]

/-- Complement of outliers in `Finset.univ` equals `C.covered`. -/
@[simp]
lemma univ_sdiff_outliers [Fintype α] [DecidableEq α] (C : Clustering α) :
    Finset.univ \ C.outliers = C.covered := by
  rw [C.outliers_def]
  ext x
  simp

/-- Outliers and covered objects partition `Finset.univ`. -/
lemma card_outliers_add_card_covered [Fintype α] [DecidableEq α] (C : Clustering α) :
    C.outliers.card + C.covered.card = Fintype.card α := by
  have hsub : C.covered ⊆ Finset.univ := Finset.subset_univ _
  rw [outliers_def, Finset.card_sdiff_of_subset hsub, Finset.card_univ]
  have hle : C.covered.card ≤ Fintype.card α := by
    simpa using Finset.card_le_univ C.covered
  omega

/-- Outliers commute with object bijections. -/
lemma outliers_map_equiv [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (C : Clustering α) :
    (C.map e.toEmbedding).outliers = C.outliers.map e.toEmbedding := by
  ext y
  simp only [mem_outliers_iff, mem_map_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hy
    refine ⟨e.symm y, fun c hc hmem ↦ ?_, e.apply_symm_apply y⟩
    have hymem : y ∈ c.map e.toEmbedding :=
      Finset.mem_map.mpr ⟨e.symm y, hmem, e.apply_symm_apply y⟩
    exact hy (c.map e.toEmbedding) ⟨c, hc, rfl⟩ hymem
  · rintro ⟨x, hx, rfl⟩ d ⟨c, hc, rfl⟩ hmem
    rcases Finset.mem_map.mp hmem with ⟨x', hx', heq⟩
    have hxx' : x' = x := e.injective heq
    subst hxx'
    exact hx c hc hx'

end Clustering

/-! ### Pairwise Cluster Similarity: Precision, Recall, $F_1$, and $F^*$ -/

section PairwiseSimilarity

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Precision $p(C_i, C_j) = |C_i \cap C_j| / |C_i|$. Evaluates to `0` if $C_i = \emptyset$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def precisionScore (A B : Finset α) : ℝ :=
  ((A ∩ B).card : ℝ) / (A.card : ℝ)

/-- Unfolding lemma for `precisionScore`. -/
lemma precisionScore_def (A B : Finset α) :
    precisionScore A B = ((A ∩ B).card : ℝ) / (A.card : ℝ) := rfl

/-- Recall $r(C_i, C_j) = |C_i \cap C_j| / |C_j|$. Evaluates to `0` if $C_j = \emptyset$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def recallScore (A B : Finset α) : ℝ :=
  ((A ∩ B).card : ℝ) / (B.card : ℝ)

/-- Unfolding lemma for `recallScore`. -/
lemma recallScore_def (A B : Finset α) :
    recallScore A B = ((A ∩ B).card : ℝ) / (B.card : ℝ) := rfl

/-- Recall is precision with arguments swapped. -/
lemma recallScore_eq_precisionScore_swap (A B : Finset α) :
    recallScore A B = precisionScore B A := by
  simp [recallScore_def, precisionScore_def, Finset.inter_comm]

/-- $F_1$ similarity $F_1(C_i, C_j) = 2 / (1 / p(C_i, C_j) + 1 / r(C_i, C_j))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def f1Score (A B : Finset α) : ℝ :=
  2 / (1 / precisionScore A B + 1 / recallScore A B)

/-- Unfolding lemma for `f1Score`. -/
lemma f1Score_def (A B : Finset α) :
    f1Score A B = 2 / (1 / precisionScore A B + 1 / recallScore A B) := rfl

/-- $F^*$ (Jaccard) similarity $F^*(C_i, C_j) = |C_i \cap C_j| / |C_i \cup C_j|$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fStar (A B : Finset α) : ℝ :=
  ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)

/-- Unfolding lemma for `fStar`. -/
lemma fStar_def (A B : Finset α) :
    fStar A B = ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := rfl

/-- Precision lies in $[0, 1]$. -/
lemma precisionScore_nonneg (A B : Finset α) : 0 ≤ precisionScore A B := by
  unfold precisionScore
  positivity

/-- Precision is at most `1`. -/
lemma precisionScore_le_one (A B : Finset α) : precisionScore A B ≤ 1 := by
  unfold precisionScore
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left

/-- Recall lies in $[0, 1]$. -/
lemma recallScore_nonneg (A B : Finset α) : 0 ≤ recallScore A B := by
  rw [recallScore_eq_precisionScore_swap]
  exact precisionScore_nonneg B A

/-- Recall is at most `1`. -/
lemma recallScore_le_one (A B : Finset α) : recallScore A B ≤ 1 := by
  rw [recallScore_eq_precisionScore_swap]
  exact precisionScore_le_one B A

/-- Algebraic formula $F_1(A, B) = 2 |A \cap B| / (|A| + |B|)$. -/
theorem f1Score_eq_two_mul_inter_div_add (A B : Finset α) :
    f1Score A B = 2 * ((A ∩ B).card : ℝ) / ((A.card : ℝ) + (B.card : ℝ)) := by
  rw [f1Score_def, precisionScore_def, recallScore_def]
  by_cases h : (A ∩ B).card = 0
  · simp [h]
  · have hpos : (0 : ℝ) < ((A ∩ B).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have ha : (0 : ℝ) < (A.card : ℝ) := by
      have : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      exact lt_of_lt_of_le hpos (by exact_mod_cast this)
    have hb : (0 : ℝ) < (B.card : ℝ) := by
      have : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      exact lt_of_lt_of_le hpos (by exact_mod_cast this)
    field_simp

/-- $F_1$ similarity is symmetric. -/
lemma f1Score_comm (A B : Finset α) : f1Score A B = f1Score B A := by
  rw [f1Score_eq_two_mul_inter_div_add, f1Score_eq_two_mul_inter_div_add, Finset.inter_comm,
    add_comm (A.card : ℝ)]

/-- $F_1$ similarity is nonnegative. -/
lemma f1Score_nonneg (A B : Finset α) : 0 ≤ f1Score A B := by
  rw [f1Score_eq_two_mul_inter_div_add]
  positivity

/-- $F_1$ similarity is at most `1`. -/
lemma f1Score_le_one (A B : Finset α) : f1Score A B ≤ 1 := by
  rw [f1Score_eq_two_mul_inter_div_add]
  rcases Nat.eq_zero_or_pos (A.card + B.card) with h0 | hpos
  · have ha : A.card = 0 := by omega
    have hb : B.card = 0 := by omega
    simp [Finset.card_eq_zero.mp ha]
  · rw [div_le_one (by exact_mod_cast hpos)]
    have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    exact_mod_cast (by omega : 2 * (A ∩ B).card ≤ A.card + B.card)

/-- Identity $F^*(A, B) = F_1(A, B) / (2 - F_1(A, B))$ relating $F^*$ and $F_1$. -/
theorem fStar_eq_f1Score_div (A B : Finset α) :
    fStar A B = f1Score A B / (2 - f1Score A B) := by
  rw [fStar_def, f1Score_eq_two_mul_inter_div_add]
  by_cases h : (A ∩ B).card = 0
  · simp [h]
  · have hpos : (0 : ℝ) < ((A ∩ B).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hu : ((A ∪ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) - ((A ∩ B).card : ℝ) := by
      have hcard := Finset.card_union_add_card_inter A B
      have hcardR : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast hcard
      linarith
    have hupos : (0 : ℝ) < ((A ∪ B).card : ℝ) := by
      have : (A ∩ B).card ≤ (A ∪ B).card :=
        Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
      exact lt_of_lt_of_le hpos (by exact_mod_cast this)
    have habpos : (0 : ℝ) < (A.card : ℝ) + (B.card : ℝ) := by linarith
    rw [hu]
    have hsubpos : (0 : ℝ) < (A.card : ℝ) + (B.card : ℝ) - ((A ∩ B).card : ℝ) := by linarith
    field_simp

/-- Inverse algebraic identity $F_1(A, B) = 2 F^*(A, B) / (1 + F^*(A, B))$. -/
theorem f1Score_eq_two_mul_fStar_div (A B : Finset α) :
    f1Score A B = 2 * fStar A B / (1 + fStar A B) := by
  rw [fStar_eq_f1Score_div]
  have h1 : 0 ≤ f1Score A B := f1Score_nonneg A B
  have h2 : f1Score A B ≤ 1 := f1Score_le_one A B
  have hd : 0 < 2 - f1Score A B := by linarith
  have hden : 0 < 1 + f1Score A B / (2 - f1Score A B) := by positivity
  field_simp
  ring

/-- Monotone transformation $t \mapsto t / (2 - t)$ is strictly increasing on $[0, 1]$:
`fStar` preserves the order of `f1Score`. -/
theorem fStar_le_fStar_iff_f1Score_le_f1Score (A B C D : Finset α) :
    fStar A B ≤ fStar C D ↔ f1Score A B ≤ f1Score C D := by
  rw [fStar_eq_f1Score_div, fStar_eq_f1Score_div]
  have h1 : f1Score A B ≤ 1 := f1Score_le_one A B
  have h2 : f1Score C D ≤ 1 := f1Score_le_one C D
  have d1 : 0 < 2 - f1Score A B := by linarith
  have d2 : 0 < 2 - f1Score C D := by linarith
  rw [div_le_div_iff₀ d1 d2]
  constructor <;> intro h <;> nlinarith

/-- Strict monotonicity of $F^*$ with respect to $F_1$. -/
theorem fStar_lt_fStar_iff_f1Score_lt_f1Score (A B C D : Finset α) :
    fStar A B < fStar C D ↔ f1Score A B < f1Score C D := by
  simpa only [not_le] using
    (fStar_le_fStar_iff_f1Score_le_f1Score C D A B).not

/-- $F^*$ similarity is nonnegative. -/
lemma fStar_nonneg (A B : Finset α) : 0 ≤ fStar A B := by
  unfold fStar
  positivity

/-- $F^*$ similarity is at most `1`. -/
lemma fStar_le_one (A B : Finset α) : fStar A B ≤ 1 := by
  unfold fStar
  rcases Nat.eq_zero_or_pos (A ∪ B).card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast Finset.card_le_card
      (Finset.inter_subset_left.trans Finset.subset_union_left)

/-- $F^*$ similarity is symmetric. -/
lemma fStar_comm (A B : Finset α) : fStar A B = fStar B A := by
  simp [fStar, Finset.inter_comm, Finset.union_comm]

/-- $F^*(\emptyset, B) = 0$. -/
@[simp, grind =]
lemma fStar_empty_left (B : Finset α) : fStar ∅ B = 0 := by
  simp [fStar]

/-- $F^*(A, \emptyset) = 0$. -/
@[simp, grind =]
lemma fStar_empty_right (A : Finset α) : fStar A ∅ = 0 := by
  simp [fStar]

/-- $F^*(A, A) = 1$ whenever $A$ is nonempty. -/
lemma fStar_self {A : Finset α} (hA : A.Nonempty) : fStar A A = 1 := by
  unfold fStar
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  simp [ne_of_gt hpos]

/-- Characterization of $F^*(A, B) = 1$ when at least one set is nonempty. -/
lemma fStar_eq_one_iff {A B : Finset α} (hAB : A.Nonempty ∨ B.Nonempty) :
    fStar A B = 1 ↔ A = B := by
  constructor
  · intro h
    unfold fStar at h
    have hu : (A ∪ B).Nonempty := by
      rcases hAB with hA | hB
      · exact hA.mono Finset.subset_union_left
      · exact hB.mono Finset.subset_union_right
    have hupos : (0 : ℝ) < ((A ∪ B).card : ℝ) := Nat.cast_pos.mpr hu.card_pos
    rw [div_eq_one_iff_eq (ne_of_gt hupos)] at h
    have hcard : (A ∩ B).card = (A ∪ B).card := by exact_mod_cast h
    have hsub : A ∩ B ⊆ A ∪ B := Finset.inter_subset_left.trans Finset.subset_union_left
    have heq : A ∩ B = A ∪ B := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    ext x
    constructor <;> intro hx
    · have : x ∈ A ∩ B := by rw [heq]; exact Finset.mem_union_left B hx
      exact (Finset.mem_inter.mp this).2
    · have : x ∈ A ∩ B := by rw [heq]; exact Finset.mem_union_right A hx
      exact (Finset.mem_inter.mp this).1
  · rintro rfl
    rcases hAB with hA | hA <;> exact fStar_self hA

/-- $F^*(A, B) = 0$ if and only if $A$ and $B$ are disjoint. -/
lemma fStar_eq_zero_iff (A B : Finset α) : fStar A B = 0 ↔ Disjoint A B := by
  unfold fStar
  rw [Finset.disjoint_iff_inter_eq_empty]
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with hnum | hden
    · have hc : (A ∩ B).card = 0 := by exact_mod_cast hnum
      exact Finset.card_eq_zero.mp hc
    · have hc : (A ∪ B).card = 0 := by exact_mod_cast hden
      have hu : A ∪ B = ∅ := Finset.card_eq_zero.mp hc
      exact Finset.subset_empty.mp ((Finset.inter_subset_left.trans Finset.subset_union_left).trans
        (le_of_eq hu))
  · intro h
    simp [h]

/-- $F^*(A, B) > 0$ if and only if $A \cap B$ is nonempty. -/
lemma fStar_pos_iff (A B : Finset α) : 0 < fStar A B ↔ (A ∩ B).Nonempty := by
  rw [lt_iff_le_and_ne, and_iff_right (fStar_nonneg A B), ne_comm, ne_eq, fStar_eq_zero_iff,
    Finset.disjoint_iff_inter_eq_empty, ← ne_eq, ← Finset.nonempty_iff_ne_empty]

/-- $F^*$ is invariant under injective embeddings. -/
@[simp]
lemma fStar_map (f : α ↪ β) (A B : Finset α) :
    fStar (A.map f) (B.map f) = fStar A B := by
  simp only [fStar]
  rw [← Finset.map_inter, ← Finset.map_union, Finset.card_map, Finset.card_map]

/-- When $A \cup B$ is nonempty, $F^*(A, B)$ coincides with `Finset.jaccardSimilarity A B`. -/
theorem fStar_eq_jaccardSimilarity_of_nonempty {A B : Finset α} (h : (A ∪ B).Nonempty) :
    fStar A B = Finset.jaccardSimilarity A B := by
  rw [fStar_def, Finset.jaccardSimilarity_eq_div_union h]

/-- On any pair of clusters belonging to clusterings $C_1, C_2$, $F^*(c_1, c_2)$ coincides with
`Finset.jaccardSimilarity c₁ c₂`. -/
theorem fStar_eq_jaccardSimilarity_of_mem {C₁ C₂ : Clustering α} {c₁ c₂ : Finset α}
    (hc₁ : c₁ ∈ C₁) (hc₂ : c₂ ∈ C₂) :
    fStar c₁ c₂ = Finset.jaccardSimilarity c₁ c₂ := by
  have h1 : c₁.card ≤ (c₁ ∪ c₂).card := Finset.card_le_card Finset.subset_union_left
  have h2 : c₂.card ≤ (c₁ ∪ c₂).card := Finset.card_le_card Finset.subset_union_right
  have hpos : 0 < c₁.card + c₂.card :=
    add_pos (C₁.nonempty_mem c₁ hc₁).card_pos (C₂.nonempty_mem c₂ hc₂).card_pos
  exact fStar_eq_jaccardSimilarity_of_nonempty (Finset.card_pos.mp (by omega))

end PairwiseSimilarity

/-! ### Clustering-Level Similarity Measures: $F^*_w$ and $F^*_{wo}$ -/

section ClusteringSimilarity

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Best-match similarity $F^*(C_i, \mathcal{C}^{(2)}) = \max_{C_j \in \mathcal{C}^{(2)}}
F^*(C_i, C_j)$, returning `0` when $\mathcal{C}^{(2)} = \emptyset$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clusterMatchScore (c : Finset α) (C : Clustering α) : ℝ :=
  if h : C.clusters.Nonempty then
    C.clusters.sup' h (fun c' ↦ fStar c c')
  else 0

/-- Unfolding lemma for `clusterMatchScore`. -/
lemma clusterMatchScore_def (c : Finset α) (C : Clustering α) :
    clusterMatchScore c C =
      if h : C.clusters.Nonempty then C.clusters.sup' h (fun c' ↦ fStar c c') else 0 := rfl

/-- Best-match similarity against the empty clustering is `0`. -/
@[simp, grind =]
lemma clusterMatchScore_empty (c : Finset α) :
    clusterMatchScore c (∅ : Clustering α) = 0 := by
  simp [clusterMatchScore, Clustering.clusters_empty]

/-- Best-match similarity is nonnegative. -/
lemma clusterMatchScore_nonneg (c : Finset α) (C : Clustering α) :
    0 ≤ clusterMatchScore c C := by
  unfold clusterMatchScore
  split_ifs with h
  · obtain ⟨c', hc'⟩ := h
    exact le_trans (fStar_nonneg c c') (Finset.le_sup' (fun d ↦ fStar c d) hc')
  · exact le_rfl

/-- Best-match similarity is at most `1`. -/
lemma clusterMatchScore_le_one (c : Finset α) (C : Clustering α) :
    clusterMatchScore c C ≤ 1 := by
  unfold clusterMatchScore
  split_ifs with h
  · exact Finset.sup'_le (s := C.clusters) h _ fun c' _ ↦ fStar_le_one c c'
  · exact zero_le_one

/-- Each pairwise similarity $F^*(c, c')$ for $c' \in C$ bounds `clusterMatchScore c C` below. -/
lemma fStar_le_clusterMatchScore {c c' : Finset α} {C : Clustering α} (hc' : c' ∈ C) :
    fStar c c' ≤ clusterMatchScore c C := by
  unfold clusterMatchScore
  have hne : C.clusters.Nonempty := ⟨c', hc'⟩
  split_ifs
  exact Finset.le_sup' (fun d ↦ fStar c d) hc'

/-- Upper-bound characterization for `clusterMatchScore`. -/
lemma clusterMatchScore_le_iff {c : Finset α} {C : Clustering α} {r : ℝ} (hr : 0 ≤ r) :
    clusterMatchScore c C ≤ r ↔ ∀ c' ∈ C, fStar c c' ≤ r := by
  unfold clusterMatchScore
  split_ifs with h
  · exact ⟨fun hsup c' hc' ↦ le_trans (Finset.le_sup' (fun d ↦ fStar c d) hc') hsup,
      fun hall ↦ Finset.sup'_le h _ hall⟩
  · constructor
    · intro _ c' hc'
      rw [Clustering.mem_iff, Finset.not_nonempty_iff_eq_empty.mp h] at hc'
      exact (Finset.notMem_empty _ hc').elim
    · intro _
      exact hr

/-- When $C$ is nonempty, `clusterMatchScore c C` is attained by some cluster $c' \in C$. -/
lemma exists_mem_eq_clusterMatchScore (c : Finset α) {C : Clustering α} (hC : C.clusters.Nonempty) :
    ∃ c' ∈ C, clusterMatchScore c C = fStar c c' := by
  unfold clusterMatchScore
  split_ifs
  obtain ⟨c', hc', hmax⟩ := Finset.exists_mem_eq_sup' hC (fun d ↦ fStar c d)
  exact ⟨c', hc', hmax⟩

/-- `clusterMatchScore c C = 1` if and only if $c$ is nonempty and belongs to $C$. -/
lemma clusterMatchScore_eq_one_iff {c : Finset α} {C : Clustering α} :
    clusterMatchScore c C = 1 ↔ c.Nonempty ∧ c ∈ C := by
  constructor
  · intro h
    have hC : C.clusters.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : clusterMatchScore c C = 0 := by simp [clusterMatchScore, hne]
      linarith
    obtain ⟨c', hc', heq⟩ := exists_mem_eq_clusterMatchScore c hC
    have hf : fStar c c' = 1 := heq.symm.trans h
    have hcne : c.Nonempty := by
      by_contra hc0
      rw [Finset.not_nonempty_iff_eq_empty] at hc0
      rw [hc0, fStar_empty_left] at hf
      linarith
    have hcc' : c = c' := (fStar_eq_one_iff (Or.inl hcne)).mp hf
    exact ⟨hcne, hcc' ▸ hc'⟩
  · rintro ⟨hcne, hc⟩
    exact le_antisymm (clusterMatchScore_le_one c C)
      (by simpa [fStar_self hcne] using fStar_le_clusterMatchScore (c := c) (c' := c) hc)

/-- `clusterMatchScore` is invariant under injective embeddings. -/
@[simp]
lemma clusterMatchScore_map (f : α ↪ β) (c : Finset α) (C : Clustering α) :
    clusterMatchScore (c.map f) (C.map f) = clusterMatchScore c C := by
  unfold clusterMatchScore
  by_cases hC : C.clusters.Nonempty
  · have hCf : (C.map f).clusters.Nonempty := by
      obtain ⟨d, hd⟩ := hC
      exact ⟨d.map f, Clustering.mem_map_iff.mpr ⟨d, hd, rfl⟩⟩
    split_ifs
    apply le_antisymm
    · refine Finset.sup'_le hCf _ fun d' hd' ↦ ?_
      rcases Clustering.mem_map_iff.mp hd' with ⟨d, hd, rfl⟩
      rw [fStar_map]
      exact Finset.le_sup' (fun x ↦ fStar c x) hd
    · refine Finset.sup'_le hC _ fun d hd ↦ ?_
      have hd' : d.map f ∈ (C.map f).clusters := Clustering.mem_map_iff.mpr ⟨d, hd, rfl⟩
      rw [← fStar_map f c d]
      exact Finset.le_sup' (fun x ↦ fStar (c.map f) x) hd'
  · have hCf : ¬ (C.map f).clusters.Nonempty := by
      intro ⟨d', hd'⟩
      rcases Clustering.mem_map_iff.mp hd' with ⟨d, hd, _⟩
      exact hC ⟨d, hd⟩
    split_ifs
    rfl

/-- Asymmetric size-weighted similarity
$\hat{F}^*_w(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) = \sum_{C_i \in \mathcal{C}^{(1)}}
\frac{|C_i|}{\sum_{C_k \in \mathcal{C}^{(1)}} |C_k|} F^*(C_i, \mathcal{C}^{(2)})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def asymWeightedFStar (C₁ C₂ : Clustering α) : ℝ :=
  ∑ c ∈ C₁.clusters, ((c.card : ℝ) / (C₁.totalSize : ℝ)) * clusterMatchScore c C₂

/-- Unfolding lemma for `asymWeightedFStar`. -/
lemma asymWeightedFStar_def (C₁ C₂ : Clustering α) :
    asymWeightedFStar C₁ C₂ =
      ∑ c ∈ C₁.clusters, ((c.card : ℝ) / (C₁.totalSize : ℝ)) * clusterMatchScore c C₂ := rfl

/-- $\hat{F}^*_w(\emptyset, \mathcal{C}^{(2)}) = 0$. -/
@[simp, grind =]
lemma asymWeightedFStar_empty_left (C₂ : Clustering α) :
    asymWeightedFStar (∅ : Clustering α) C₂ = 0 := by
  simp [asymWeightedFStar, Clustering.clusters_empty]

/-- $\hat{F}^*_w(\mathcal{C}^{(1)}, \emptyset) = 0$. -/
@[simp, grind =]
lemma asymWeightedFStar_empty_right (C₁ : Clustering α) :
    asymWeightedFStar C₁ (∅ : Clustering α) = 0 := by
  simp [asymWeightedFStar]

/-- $\hat{F}^*_w$ is nonnegative. -/
lemma asymWeightedFStar_nonneg (C₁ C₂ : Clustering α) :
    0 ≤ asymWeightedFStar C₁ C₂ := by
  unfold asymWeightedFStar
  refine Finset.sum_nonneg fun c _ ↦ ?_
  exact mul_nonneg (by positivity) (clusterMatchScore_nonneg c C₂)

omit [DecidableEq α] in
/-- The weights $\sum_{c \in C} |c| / |C|_{\mathrm{tot}}$ sum to `1` when $C \neq \emptyset$. -/
lemma sum_card_div_totalSize {C : Clustering α} (hC : C.clusters.Nonempty) :
    ∑ c ∈ C.clusters, ((c.card : ℝ) / (C.totalSize : ℝ)) = 1 := by
  rw [← Finset.sum_div]
  have hpos : (0 : ℝ) < (C.totalSize : ℝ) :=
    Nat.cast_pos.mpr (C.totalSize_pos_iff.mpr hC)
  have hsum : (∑ c ∈ C.clusters, (c.card : ℝ)) = (C.totalSize : ℝ) := by
    rw [Clustering.totalSize_def]
    push_cast
    rfl
  rw [hsum, div_self (ne_of_gt hpos)]

/-- $\hat{F}^*_w$ is at most `1`. -/
lemma asymWeightedFStar_le_one (C₁ C₂ : Clustering α) :
    asymWeightedFStar C₁ C₂ ≤ 1 := by
  by_cases hC₁ : C₁.clusters.Nonempty
  · unfold asymWeightedFStar
    calc
      ∑ c ∈ C₁.clusters, ((c.card : ℝ) / (C₁.totalSize : ℝ)) * clusterMatchScore c C₂
        ≤ ∑ c ∈ C₁.clusters, ((c.card : ℝ) / (C₁.totalSize : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (clusterMatchScore_le_one c C₂) (by positivity)
      _ = 1 := by simpa using sum_card_div_totalSize hC₁
  · rw [Finset.not_nonempty_iff_eq_empty] at hC₁
    simp [asymWeightedFStar, hC₁]

/-- $\hat{F}^*_w(C, C) = 1$ for any nonempty clustering $C$. -/
lemma asymWeightedFStar_self {C : Clustering α} (hC : C.clusters.Nonempty) :
    asymWeightedFStar C C = 1 := by
  unfold asymWeightedFStar
  have hterm : ∀ c ∈ C.clusters,
      ((c.card : ℝ) / (C.totalSize : ℝ)) * clusterMatchScore c C =
        (c.card : ℝ) / (C.totalSize : ℝ) := by
    intro c hc
    have hscore : clusterMatchScore c C = 1 :=
      clusterMatchScore_eq_one_iff.mpr ⟨C.nonempty_mem c hc, hc⟩
    rw [hscore, mul_one]
  rw [Finset.sum_congr rfl hterm]
  exact sum_card_div_totalSize hC

/-- $\hat{F}^*_w(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) = 1$ if and only if
$\mathcal{C}^{(1)} \neq \emptyset$ and $\mathcal{C}^{(1)} \subseteq \mathcal{C}^{(2)}$. -/
lemma asymWeightedFStar_eq_one_iff (C₁ C₂ : Clustering α) :
    asymWeightedFStar C₁ C₂ = 1 ↔
      C₁.clusters.Nonempty ∧ C₁.clusters ⊆ C₂.clusters := by
  constructor
  · intro h
    have hC₁ : C₁.clusters.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : asymWeightedFStar C₁ C₂ = 0 := by simp [asymWeightedFStar, hne]
      linarith
    refine ⟨hC₁, fun c hc ↦ ?_⟩
    have hsum1 : ∑ d ∈ C₁.clusters, ((d.card : ℝ) / (C₁.totalSize : ℝ)) = 1 :=
      sum_card_div_totalSize hC₁
    have hdiff0 : ∑ d ∈ C₁.clusters,
        ((d.card : ℝ) / (C₁.totalSize : ℝ)) * (1 - clusterMatchScore d C₂) = 0 := by
      have hcalc : ∑ d ∈ C₁.clusters,
          ((d.card : ℝ) / (C₁.totalSize : ℝ)) * (1 - clusterMatchScore d C₂) =
            (∑ d ∈ C₁.clusters, ((d.card : ℝ) / (C₁.totalSize : ℝ))) -
              asymWeightedFStar C₁ C₂ := by
        unfold asymWeightedFStar
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      linarith
    have hnonneg : ∀ d ∈ C₁.clusters,
        0 ≤ ((d.card : ℝ) / (C₁.totalSize : ℝ)) * (1 - clusterMatchScore d C₂) := by
      intro d _
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (clusterMatchScore_le_one d C₂))
    have hzero := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hdiff0 c hc
    have hpos_wt : 0 < (c.card : ℝ) / (C₁.totalSize : ℝ) := by
      have hcpos : (0 : ℝ) < (c.card : ℝ) := Nat.cast_pos.mpr (C₁.nonempty_mem c hc).card_pos
      have htot : (0 : ℝ) < (C₁.totalSize : ℝ) :=
        Nat.cast_pos.mpr (C₁.totalSize_pos_iff.mpr hC₁)
      exact div_pos hcpos htot
    have h1m : 1 - clusterMatchScore c C₂ = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos_wt)
    have hscore : clusterMatchScore c C₂ = 1 := by linarith
    exact (clusterMatchScore_eq_one_iff.mp hscore).2
  · rintro ⟨hC₁, hsub⟩
    unfold asymWeightedFStar
    have hterm : ∀ c ∈ C₁.clusters,
        ((c.card : ℝ) / (C₁.totalSize : ℝ)) * clusterMatchScore c C₂ =
          (c.card : ℝ) / (C₁.totalSize : ℝ) := by
      intro c hc
      have hscore : clusterMatchScore c C₂ = 1 :=
        clusterMatchScore_eq_one_iff.mpr ⟨C₁.nonempty_mem c hc, hsub hc⟩
      rw [hscore, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact sum_card_div_totalSize hC₁

/-- $\hat{F}^*_w$ is invariant under injective embeddings. -/
@[simp]
lemma asymWeightedFStar_map (f : α ↪ β) (C₁ C₂ : Clustering α) :
    asymWeightedFStar (C₁.map f) (C₂.map f) = asymWeightedFStar C₁ C₂ := by
  simp only [asymWeightedFStar, Clustering.clusters_map, Clustering.totalSize_map]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [Finset.card_map, clusterMatchScore_map]

/-- Symmetric cluster-weighted similarity
$F^*_w(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) =
\frac{1}{2} \hat{F}^*_w(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) +
\frac{1}{2} \hat{F}^*_w(\mathcal{C}^{(2)}, \mathcal{C}^{(1)})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def symWeightedFStar (C₁ C₂ : Clustering α) : ℝ :=
  (1 / 2 : ℝ) * asymWeightedFStar C₁ C₂ + (1 / 2 : ℝ) * asymWeightedFStar C₂ C₁

/-- Unfolding lemma for `symWeightedFStar`. -/
lemma symWeightedFStar_def (C₁ C₂ : Clustering α) :
    symWeightedFStar C₁ C₂ =
      (1 / 2 : ℝ) * asymWeightedFStar C₁ C₂ + (1 / 2 : ℝ) * asymWeightedFStar C₂ C₁ := rfl

/-- $F^*_w$ is symmetric. -/
lemma symWeightedFStar_comm (C₁ C₂ : Clustering α) :
    symWeightedFStar C₁ C₂ = symWeightedFStar C₂ C₁ := by
  simp only [symWeightedFStar, add_comm]

/-- $F^*_w$ is nonnegative. -/
lemma symWeightedFStar_nonneg (C₁ C₂ : Clustering α) :
    0 ≤ symWeightedFStar C₁ C₂ := by
  unfold symWeightedFStar
  have h1 := asymWeightedFStar_nonneg C₁ C₂
  have h2 := asymWeightedFStar_nonneg C₂ C₁
  linarith

/-- $F^*_w$ is at most `1`. -/
lemma symWeightedFStar_le_one (C₁ C₂ : Clustering α) :
    symWeightedFStar C₁ C₂ ≤ 1 := by
  unfold symWeightedFStar
  have h1 := asymWeightedFStar_le_one C₁ C₂
  have h2 := asymWeightedFStar_le_one C₂ C₁
  linarith

/-- $F^*_w(C, C) = 1$ for any nonempty clustering $C$. -/
lemma symWeightedFStar_self {C : Clustering α} (hC : C.clusters.Nonempty) :
    symWeightedFStar C C = 1 := by
  rw [symWeightedFStar_def, asymWeightedFStar_self hC]
  norm_num

/-- $F^*_w(C_1, C_2) = 1$ if and only if $C_1 = C_2$ and $C_1 \neq \emptyset$. -/
lemma symWeightedFStar_eq_one_iff (C₁ C₂ : Clustering α) :
    symWeightedFStar C₁ C₂ = 1 ↔ C₁.clusters.Nonempty ∧ C₁ = C₂ := by
  constructor
  · intro h
    unfold symWeightedFStar at h
    have h1le := asymWeightedFStar_le_one C₁ C₂
    have h2le := asymWeightedFStar_le_one C₂ C₁
    have h1 : asymWeightedFStar C₁ C₂ = 1 := by linarith
    have h2 : asymWeightedFStar C₂ C₁ = 1 := by linarith
    obtain ⟨hC₁, hsub1⟩ := (asymWeightedFStar_eq_one_iff C₁ C₂).mp h1
    obtain ⟨_, hsub2⟩ := (asymWeightedFStar_eq_one_iff C₂ C₁).mp h2
    exact ⟨hC₁, Clustering.ext (Finset.Subset.antisymm hsub1 hsub2)⟩
  · rintro ⟨hC₁, rfl⟩
    exact symWeightedFStar_self hC₁

/-- $F^*_w$ is invariant under injective embeddings. -/
@[simp]
lemma symWeightedFStar_map (f : α ↪ β) (C₁ C₂ : Clustering α) :
    symWeightedFStar (C₁.map f) (C₂.map f) = symWeightedFStar C₁ C₂ := by
  simp [symWeightedFStar]

/-- Asymmetric outlier-aware similarity
$\hat{F}^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) =
\frac{|O^{(1)}|}{|X|} F^*(O^{(1)}, O^{(2)}) +
\frac{|X \setminus O^{(1)}|}{|X|} \hat{F}^*_w(\mathcal{C}^{(1)}, \mathcal{C}^{(2)})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def asymFStarWO [Fintype α] (C₁ C₂ : Clustering α) : ℝ :=
  ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) * fStar C₁.outliers C₂.outliers +
    (((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ)) *
      asymWeightedFStar C₁ C₂

/-- Unfolding lemma for `asymFStarWO`. -/
lemma asymFStarWO_def [Fintype α] (C₁ C₂ : Clustering α) :
    asymFStarWO C₁ C₂ =
      ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) * fStar C₁.outliers C₂.outliers +
        (((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ)) *
          asymWeightedFStar C₁ C₂ := rfl

/-- $\hat{F}^*_{wo}$ is nonnegative. -/
lemma asymFStarWO_nonneg [Fintype α] (C₁ C₂ : Clustering α) :
    0 ≤ asymFStarWO C₁ C₂ := by
  unfold asymFStarWO
  have h1 := fStar_nonneg C₁.outliers C₂.outliers
  have h2 := asymWeightedFStar_nonneg C₁ C₂
  positivity

/-- $\hat{F}^*_{wo}$ is at most `1`. -/
lemma asymFStarWO_le_one [Fintype α] (C₁ C₂ : Clustering α) :
    asymFStarWO C₁ C₂ ≤ 1 := by
  unfold asymFStarWO
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · have hsum : (C₁.outliers.card : ℝ) + ((Finset.univ \ C₁.outliers).card : ℝ) =
        (Fintype.card α : ℝ) := by
      have hc := C₁.card_outliers_add_card_covered
      rw [← C₁.univ_sdiff_outliers] at hc
      exact_mod_cast hc
    have h1 := fStar_le_one C₁.outliers C₂.outliers
    have h2 := asymWeightedFStar_le_one C₁ C₂
    have ho1 : 0 ≤ (C₁.outliers.card : ℝ) / (Fintype.card α : ℝ) := by positivity
    have ho2 : 0 ≤ ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) := by positivity
    calc
      ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) * fStar C₁.outliers C₂.outliers +
          (((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ)) *
            asymWeightedFStar C₁ C₂
        ≤ ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) * 1 +
            (((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ)) * 1 := by
          gcongr
      _ = 1 := by
          have hne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hpos)
          field_simp
          linarith

/-- $\hat{F}^*_{wo}(C, C) = 1$ on any nonempty object set. -/
lemma asymFStarWO_self [Fintype α] [Nonempty α] (C : Clustering α) :
    asymFStarWO C C = 1 := by
  unfold asymFStarWO
  have hcardpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcardpos
  have hsum : (C.outliers.card : ℝ) + ((Finset.univ \ C.outliers).card : ℝ) =
      (Fintype.card α : ℝ) := by
    have hc := C.card_outliers_add_card_covered
    rw [← C.univ_sdiff_outliers] at hc
    exact_mod_cast hc
  by_cases hO : C.outliers.Nonempty
  · rw [fStar_self hO]
    by_cases hC : C.clusters.Nonempty
    · rw [asymWeightedFStar_self hC]
      field_simp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      have hCe : C = ∅ := Clustering.ext hC
      subst hCe
      simp [hne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hO
    have hC : C.clusters.Nonempty := by
      by_contra hneC
      rw [Finset.not_nonempty_iff_eq_empty] at hneC
      have hCe : C = ∅ := Clustering.ext hneC
      subst hCe
      simp only [Clustering.outliers_empty] at hO
      exact Finset.univ_nonempty.ne_empty hO
    rw [hO, asymWeightedFStar_self hC]
    simp [hne]

/-- Characterization of $\hat{F}^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) = 1$
on a nonempty object set: either $\mathcal{C}^{(1)} = \mathcal{C}^{(2)} = \emptyset$, or
$\mathcal{C}^{(1)} \neq \emptyset$, $\mathcal{C}^{(1)} \subseteq \mathcal{C}^{(2)}$, and
either $O^{(1)} = \emptyset$ or $O^{(1)} = O^{(2)}$. -/
lemma asymFStarWO_eq_one_iff [Fintype α] [Nonempty α] (C₁ C₂ : Clustering α) :
    asymFStarWO C₁ C₂ = 1 ↔
      (C₁ = ∅ ∧ C₂ = ∅) ∨
        (C₁.clusters.Nonempty ∧ C₁.clusters ⊆ C₂.clusters ∧
          (C₁.outliers = ∅ ∨ C₁.outliers = C₂.outliers)) := by
  have hcardpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hneCard : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcardpos
  have hsum : (C₁.outliers.card : ℝ) + ((Finset.univ \ C₁.outliers).card : ℝ) =
      (Fintype.card α : ℝ) := by
    have hc := C₁.card_outliers_add_card_covered
    rw [← C₁.univ_sdiff_outliers] at hc
    exact_mod_cast hc
  constructor
  · intro h
    unfold asymFStarWO at h
    have h1 := fStar_le_one C₁.outliers C₂.outliers
    have h2 := asymWeightedFStar_le_one C₁ C₂
    have ho1 : 0 ≤ (C₁.outliers.card : ℝ) / (Fintype.card α : ℝ) := by positivity
    have ho2 : 0 ≤ ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) := by positivity
    by_cases hC₁ : C₁.clusters.Nonempty
    · have hcov : (C₁.covered).Nonempty := by
        obtain ⟨c, hc⟩ := hC₁
        obtain ⟨x, hx⟩ := C₁.nonempty_mem c hc
        exact ⟨x, Clustering.mem_covered_iff.mpr ⟨c, hc, hx⟩⟩
      have hcovpos : (0 : ℝ) < ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) := by
        rw [C₁.univ_sdiff_outliers]
        exact div_pos (Nat.cast_pos.mpr hcov.card_pos) hcardpos
      have hw : asymWeightedFStar C₁ C₂ = 1 := by
        by_contra hne
        have hlt : asymWeightedFStar C₁ C₂ < 1 := lt_of_le_of_ne h2 hne
        have ht1 : ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) *
            fStar C₁.outliers C₂.outliers ≤
            (C₁.outliers.card : ℝ) / (Fintype.card α : ℝ) :=
          mul_le_of_le_one_right ho1 h1
        have ht2 : (((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ)) *
            asymWeightedFStar C₁ C₂ <
            ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) :=
          mul_lt_of_lt_one_right hcovpos hlt
        have htot : ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) +
            ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) = 1 := by
          field_simp; linarith
        linarith
      obtain ⟨_, hsub⟩ := (asymWeightedFStar_eq_one_iff C₁ C₂).mp hw
      refine Or.inr ⟨hC₁, hsub, ?_⟩
      by_cases hO₁ : C₁.outliers.Nonempty
      · right
        have hOpos : (0 : ℝ) < (C₁.outliers.card : ℝ) / (Fintype.card α : ℝ) :=
          div_pos (Nat.cast_pos.mpr hO₁.card_pos) hcardpos
        have hfs : fStar C₁.outliers C₂.outliers = 1 := by
          by_contra hne
          have hlt : fStar C₁.outliers C₂.outliers < 1 := lt_of_le_of_ne h1 hne
          have ht1 : ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) *
              fStar C₁.outliers C₂.outliers <
              (C₁.outliers.card : ℝ) / (Fintype.card α : ℝ) :=
            mul_lt_of_lt_one_right hOpos hlt
          have htot : ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) +
              ((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ) = 1 := by
            field_simp; linarith
          rw [hw, mul_one] at h
          linarith
        exact (fStar_eq_one_iff (Or.inl hO₁)).mp hfs
      · left
        exact Finset.not_nonempty_iff_eq_empty.mp hO₁
    · rw [Finset.not_nonempty_iff_eq_empty] at hC₁
      have hCe₁ : C₁ = ∅ := Clustering.ext hC₁
      subst hCe₁
      simp only [Clustering.outliers_empty, Finset.sdiff_self, Finset.card_empty,
        Nat.cast_zero, zero_div, zero_mul, add_zero, Finset.card_univ] at h
      rw [div_self hneCard, one_mul] at h
      have hOeq : (Finset.univ : Finset α) = C₂.outliers :=
        (fStar_eq_one_iff (Or.inl Finset.univ_nonempty)).mp h
      exact Or.inl ⟨rfl, (C₂.outliers_eq_univ_iff).mp hOeq.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hC₁, hsub, hO⟩)
    · exact asymFStarWO_self ∅
    · unfold asymFStarWO
      have hw : asymWeightedFStar C₁ C₂ = 1 :=
        (asymWeightedFStar_eq_one_iff C₁ C₂).mpr ⟨hC₁, hsub⟩
      rw [hw, mul_one]
      rcases hO with hOempty | hOeq
      · simp [hOempty, hneCard]
      · rw [← hOeq]
        by_cases hOne : C₁.outliers.Nonempty
        · rw [fStar_self hOne]
          field_simp
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hOne
          simp [hOne, hneCard]

/-- $\hat{F}^*_{wo}$ is invariant under object bijections. -/
@[simp]
lemma asymFStarWO_map_equiv [Fintype α] [Fintype β] (e : α ≃ β) (C₁ C₂ : Clustering α) :
    asymFStarWO (C₁.map e.toEmbedding) (C₂.map e.toEmbedding) = asymFStarWO C₁ C₂ := by
  unfold asymFStarWO
  rw [Clustering.outliers_map_equiv e C₁, Clustering.outliers_map_equiv e C₂,
    Fintype.card_congr e, Finset.card_map, fStar_map, asymWeightedFStar_map]
  have hdiff : ((Finset.univ \ C₁.outliers.map e.toEmbedding).card : ℝ) =
      ((Finset.univ \ C₁.outliers).card : ℝ) := by
    have h1 := C₁.card_outliers_add_card_covered
    have h2 := (C₁.map e.toEmbedding).card_outliers_add_card_covered
    rw [← C₁.univ_sdiff_outliers] at h1
    rw [← (C₁.map e.toEmbedding).univ_sdiff_outliers, Clustering.outliers_map_equiv,
      Finset.card_map, ← Fintype.card_congr e] at h2
    exact_mod_cast (by omega : (Finset.univ \ C₁.outliers.map e.toEmbedding).card =
      (Finset.univ \ C₁.outliers).card)
  rw [hdiff]

/-- Symmetric outlier-aware similarity
$F^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) =
\frac{1}{2} \hat{F}^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) +
\frac{1}{2} \hat{F}^*_{wo}(\mathcal{C}^{(2)}, \mathcal{C}^{(1)})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fStarWO [Fintype α] (C₁ C₂ : Clustering α) : ℝ :=
  (1 / 2 : ℝ) * asymFStarWO C₁ C₂ + (1 / 2 : ℝ) * asymFStarWO C₂ C₁

/-- Unfolding lemma for `fStarWO`. -/
lemma fStarWO_def [Fintype α] (C₁ C₂ : Clustering α) :
    fStarWO C₁ C₂ =
      (1 / 2 : ℝ) * asymFStarWO C₁ C₂ + (1 / 2 : ℝ) * asymFStarWO C₂ C₁ := rfl

/-- $F^*_{wo}$ is symmetric. -/
lemma fStarWO_comm [Fintype α] (C₁ C₂ : Clustering α) :
    fStarWO C₁ C₂ = fStarWO C₂ C₁ := by
  simp only [fStarWO, add_comm]

/-- $F^*_{wo}$ is nonnegative. -/
lemma fStarWO_nonneg [Fintype α] (C₁ C₂ : Clustering α) :
    0 ≤ fStarWO C₁ C₂ := by
  unfold fStarWO
  have h1 := asymFStarWO_nonneg C₁ C₂
  have h2 := asymFStarWO_nonneg C₂ C₁
  linarith

/-- $F^*_{wo}$ is at most `1`. -/
lemma fStarWO_le_one [Fintype α] (C₁ C₂ : Clustering α) :
    fStarWO C₁ C₂ ≤ 1 := by
  unfold fStarWO
  have h1 := asymFStarWO_le_one C₁ C₂
  have h2 := asymFStarWO_le_one C₂ C₁
  linarith

/-- $F^*_{wo}(C, C) = 1$ on any nonempty object set. -/
lemma fStarWO_self [Fintype α] [Nonempty α] (C : Clustering α) :
    fStarWO C C = 1 := by
  rw [fStarWO_def, asymFStarWO_self C]
  norm_num

/-- Characterization $F^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) = 1 \iff
\mathcal{C}^{(1)} = \mathcal{C}^{(2)}$ on any nonempty object set. -/
theorem fStarWO_eq_one_iff [Fintype α] [Nonempty α] (C₁ C₂ : Clustering α) :
    fStarWO C₁ C₂ = 1 ↔ C₁ = C₂ := by
  constructor
  · intro h
    unfold fStarWO at h
    have h1le := asymFStarWO_le_one C₁ C₂
    have h2le := asymFStarWO_le_one C₂ C₁
    have h1 : asymFStarWO C₁ C₂ = 1 := by linarith
    have h2 : asymFStarWO C₂ C₁ = 1 := by linarith
    have h1' := (asymFStarWO_eq_one_iff C₁ C₂).mp h1
    have h2' := (asymFStarWO_eq_one_iff C₂ C₁).mp h2
    rcases h1' with ⟨rfl, rfl⟩ | ⟨_, hsub1, _⟩
    · rfl
    · rcases h2' with ⟨rfl, rfl⟩ | ⟨_, hsub2, _⟩
      · rfl
      · exact Clustering.ext (Finset.Subset.antisymm hsub1 hsub2)
  · rintro rfl
    exact fStarWO_self C₁

/-- $F^*_{wo}$ is invariant under object bijections. -/
@[simp]
lemma fStarWO_map_equiv [Fintype α] [Fintype β] (e : α ≃ β) (C₁ C₂ : Clustering α) :
    fStarWO (C₁.map e.toEmbedding) (C₂.map e.toEmbedding) = fStarWO C₁ C₂ := by
  simp [fStarWO]

end ClusteringSimilarity

/-- Expression of `asymFStarWO` purely in terms of the canonical `Finset.jaccardSimilarity`. -/
theorem asymFStarWO_eq_jaccardSimilarity {α : Type*} [Fintype α] [DecidableEq α]
    (C₁ C₂ : Clustering α) :
    asymFStarWO C₁ C₂ =
      ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) *
          Finset.jaccardSimilarity C₁.outliers C₂.outliers +
        (((Finset.univ \ C₁.outliers).card : ℝ) / (Fintype.card α : ℝ)) *
          (∑ c ∈ C₁.clusters, ((c.card : ℝ) / (C₁.totalSize : ℝ)) *
            (if h : C₂.clusters.Nonempty then
              C₂.clusters.sup' h (fun c' ↦ Finset.jaccardSimilarity c c')
            else 0)) := by
  rw [asymFStarWO_def, asymWeightedFStar_def]
  have hout :
      ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) * fStar C₁.outliers C₂.outliers =
        ((C₁.outliers.card : ℝ) / (Fintype.card α : ℝ)) *
          Finset.jaccardSimilarity C₁.outliers C₂.outliers := by
    by_cases hO : C₁.outliers.Nonempty
    · rw [fStar_eq_jaccardSimilarity_of_nonempty (hO.mono Finset.subset_union_left)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      simp [hO]
  rw [hout]
  congr 2
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [clusterMatchScore_def]
  congr 1
  split_ifs with hC₂
  · apply le_antisymm
    · refine Finset.sup'_le hC₂ _ fun c' hc' ↦ ?_
      rw [fStar_eq_jaccardSimilarity_of_mem hc hc']
      exact Finset.le_sup' (fun d ↦ Finset.jaccardSimilarity c d) hc'
    · refine Finset.sup'_le hC₂ _ fun c' hc' ↦ ?_
      rw [← fStar_eq_jaccardSimilarity_of_mem hc hc']
      exact Finset.le_sup' (fun d ↦ fStar c d) hc'
  · rfl

/-- Intended-domain witness on `Fin 4`: `C₁` has overlapping clusters `{0, 1}` and `{1, 2}`
with outlier `3`, `C₂` has cluster `{0, 1, 2}` with outlier `3`, and
`fStarWO C₁ C₂ = 3 / 4`, satisfying `0 < fStarWO C₁ C₂ < 1`. -/
theorem witness_fStarWO_overlapping_outliers :
    ∃ C₁ C₂ : Clustering (Fin 4),
      (∃ c₁ ∈ C₁, ∃ c₂ ∈ C₁, c₁ ≠ c₂ ∧ (c₁ ∩ c₂).Nonempty) ∧
      C₁.outliers.Nonempty ∧ C₂.outliers.Nonempty ∧
      fStarWO C₁ C₂ = 3 / 4 ∧ 0 < fStarWO C₁ C₂ ∧ fStarWO C₁ C₂ < 1 := by
  let a : Finset (Fin 4) := {0, 1}
  let b : Finset (Fin 4) := {1, 2}
  let d : Finset (Fin 4) := {0, 1, 2}
  have hab : a ≠ b := by decide
  let C₁ : Clustering (Fin 4) :=
    ⟨{a, b}, by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> decide⟩
  let C₂ : Clustering (Fin 4) :=
    ⟨{d}, by
      intro c hc
      simp only [Finset.mem_singleton] at hc
      subst hc
      decide⟩
  have hO₁ : C₁.outliers = {3} := by decide
  have hO₂ : C₂.outliers = {3} := by decide
  have htot₁ : C₁.totalSize = 4 := by decide
  have htot₂ : C₂.totalSize = 3 := by decide
  have hfa : fStar a d = 2 / 3 := by
    rw [fStar_def]
    have h1 : (a ∩ d).card = 2 := by decide
    have h2 : (a ∪ d).card = 3 := by decide
    rw [h1, h2]
    norm_num
  have hfb : fStar b d = 2 / 3 := by
    rw [fStar_def]
    have h1 : (b ∩ d).card = 2 := by decide
    have h2 : (b ∪ d).card = 3 := by decide
    rw [h1, h2]
    norm_num
  have hma : clusterMatchScore a C₂ = 2 / 3 := by
    rw [clusterMatchScore_def]
    split_ifs with hne
    · change ({d} : Finset (Finset (Fin 4))).sup' hne (fun c' ↦ fStar a c') = 2 / 3
      rw [Finset.sup'_singleton, hfa]
    · exact (hne ⟨d, Finset.mem_singleton_self d⟩).elim
  have hmb : clusterMatchScore b C₂ = 2 / 3 := by
    rw [clusterMatchScore_def]
    split_ifs with hne
    · change ({d} : Finset (Finset (Fin 4))).sup' hne (fun c' ↦ fStar b c') = 2 / 3
      rw [Finset.sup'_singleton, hfb]
    · exact (hne ⟨d, Finset.mem_singleton_self d⟩).elim
  have hmd : clusterMatchScore d C₁ = 2 / 3 := by
    rw [clusterMatchScore_def]
    split_ifs with hne
    · change ({a, b} : Finset (Finset (Fin 4))).sup' hne (fun c' ↦ fStar d c') = 2 / 3
      rw [Finset.sup'_insert (s := {b}) (H := Finset.singleton_nonempty b),
        Finset.sup'_singleton, fStar_comm d a, fStar_comm d b, hfa, hfb, sup_idem]
    · exact (hne ⟨a, Finset.mem_insert_self a {b}⟩).elim
  have hw₁₂ : asymWeightedFStar C₁ C₂ = 2 / 3 := by
    rw [asymWeightedFStar_def, htot₁]
    change ∑ c ∈ ({a, b} : Finset (Finset (Fin 4))),
        ((c.card : ℝ) / (4 : ℝ)) * clusterMatchScore c C₂ = 2 / 3
    rw [Finset.sum_pair hab, hma, hmb]
    have hca : a.card = 2 := by decide
    have hcb : b.card = 2 := by decide
    rw [hca, hcb]
    norm_num
  have hw₂₁ : asymWeightedFStar C₂ C₁ = 2 / 3 := by
    rw [asymWeightedFStar_def, htot₂]
    change ∑ c ∈ ({d} : Finset (Finset (Fin 4))),
        ((c.card : ℝ) / (3 : ℝ)) * clusterMatchScore c C₁ = 2 / 3
    rw [Finset.sum_singleton, hmd]
    have hcd : d.card = 3 := by decide
    rw [hcd]
    norm_num
  have hfo : fStar ({3} : Finset (Fin 4)) {3} = 1 :=
    fStar_self ⟨3, Finset.mem_singleton_self 3⟩
  have hcard_univ : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hcard_o : ({3} : Finset (Fin 4)).card = 1 := by decide
  have hcard_sdiff : ((Finset.univ : Finset (Fin 4)) \ {3}).card = 3 := by decide
  have ha₁₂ : asymFStarWO C₁ C₂ = 3 / 4 := by
    rw [asymFStarWO_def, hO₁, hO₂, hfo, hw₁₂, hcard_univ, hcard_o, hcard_sdiff]
    norm_num
  have ha₂₁ : asymFStarWO C₂ C₁ = 3 / 4 := by
    rw [asymFStarWO_def, hO₁, hO₂, hfo, hw₂₁, hcard_univ, hcard_o, hcard_sdiff]
    norm_num
  have hfwo : fStarWO C₁ C₂ = 3 / 4 := by
    rw [fStarWO_def, ha₁₂, ha₂₁]
    norm_num
  refine ⟨C₁, C₂, ?_, ?_, ?_, hfwo, ?_, ?_⟩
  · exact ⟨a, Finset.mem_insert_self a {b}, b,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab,
      ⟨1, by decide⟩⟩
  · rw [hO₁]
    exact ⟨3, Finset.mem_singleton_self 3⟩
  · rw [hO₂]
    exact ⟨3, Finset.mem_singleton_self 3⟩
  · linarith
  · linarith

end Papers.arxiv_2602_14855
