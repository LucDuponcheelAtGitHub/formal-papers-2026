module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Tactic.FinCases

/-!
# Fully Observed Blocks, Bipartite Design Graph, and Biclique Peeling Decomposition

This module formalizes the missing-data block framework, bipartite design graph representation,
and greedy maximum-edge biclique peeling decomposition from Appendix A,
Figure 4, Definition 1, Remark 3, and Appendix A.1 (Algorithm 2,
Remark 5) of Guo, Toulis, and Wang (2026), *Finite-sample Valid Permutation Inference under
Multi-way Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `observedSet`, `observedFinset`, `observedCount`, `maskOfSet`: Missingness mask and observed
  dyadic cell representations.
* `IsFullyObservedBlock`, `IsDisjointBlockFamily`, `blockFamilySize`,
  `blockFamilySize_le_observedCount`, `blockFamilySize_le_sq`: Fully observed blocks and total
  block sample size bounds.
* `fig1Mask`, `fig1Blocks`, `fig1Mask_swap_zero_two_infeasible`,
  `fig1Mask_swap_one_two_invariant`, `isDisjointBlockFamily_fig1Blocks`: $4 \times 4$ missing-data
  benchmark.
* `bipartiteDesignGraph`, `isFullyObservedBlock_iff_bipartiteDesignGraph_adj`,
  `maxBicliqueArea`, `chooseMaxBiclique`, `peelBicliqueMask`, `algBicliqueDecomp`,
  `isDisjointBlockFamily_algBicliqueDecomp`: Bipartite design graph and sequential maximum-edge
  biclique peeling decomposition.

## Source correspondence

* Remark 3 (line 320), Appendix A, Figure 4, Definition 1.
* Appendix A.1, Algorithm 2,
  Remark 5 (line 900).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open scoped Finset

/-! ### 1. Missingness masks, fully observed blocks, and $4 \times 4$ benchmark -/

section FullyObservedBlocks

/-- The set of observed dyadic cells `{(i, j) | M i j = true}` of a missingness mask
`M : Fin m → Fin n → Bool`. -/
def observedSet {m n : ℕ} (M : Fin m → Fin n → Bool) : Set (Fin m × Fin n) :=
  {p | M p.1 p.2 = true}

theorem observedSet_def {m n : ℕ} (M : Fin m → Fin n → Bool) :
    observedSet M = {p | M p.1 p.2 = true} := by rfl

@[simp, grind =]
theorem mem_observedSet {m n : ℕ} (M : Fin m → Fin n → Bool) (p : Fin m × Fin n) :
    p ∈ observedSet M ↔ M p.1 p.2 = true := Iff.rfl

/-- The finset of observed dyadic cells `{(i, j) | M i j = true}` of a missingness mask `M`. -/
@[expose] def observedFinset {m n : ℕ} (M : Fin m → Fin n → Bool) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ M p.1 p.2 = true

theorem observedFinset_def {m n : ℕ} (M : Fin m → Fin n → Bool) :
    observedFinset M = Finset.univ.filter fun p ↦ M p.1 p.2 = true := by rfl

@[simp, grind =]
theorem mem_observedFinset {m n : ℕ} (M : Fin m → Fin n → Bool) (p : Fin m × Fin n) :
    p ∈ observedFinset M ↔ M p.1 p.2 = true := by simp [observedFinset_def]

@[simp, grind =]
theorem coe_observedFinset {m n : ℕ} (M : Fin m → Fin n → Bool) :
    (observedFinset M : Set (Fin m × Fin n)) = observedSet M := by ext p; simp

/-- Total number of observed dyadic cells in a mask `M : Fin m → Fin n → Bool`. -/
@[expose] def observedCount {m n : ℕ} (M : Fin m → Fin n → Bool) : ℕ := #(observedFinset M)

theorem observedCount_def {m n : ℕ} (M : Fin m → Fin n → Bool) :
    observedCount M = #(observedFinset M) := by rfl

/-- The number of observed cells in an $m \times n$ mask is at most $m \cdot n$. -/
theorem observedCount_le_mul {m n : ℕ} (M : Fin m → Fin n → Bool) :
    observedCount M ≤ m * n := by
  calc observedCount M ≤ #(Finset.univ : Finset (Fin m × Fin n)) := Finset.card_filter_le _ _
    _ = m * n := by simp

/-- The number of observed cells in an $n \times n$ mask is at most $n^2$. -/
theorem observedCount_le_sq {n : ℕ} (M : Fin n → Fin n → Bool) :
    observedCount M ≤ n ^ 2 := by
  simpa [sq] using observedCount_le_mul M

/-- `observedCount M = 0` if and only if no entry of `M` is `true`. -/
theorem observedCount_eq_zero_iff {m n : ℕ} (M : Fin m → Fin n → Bool) :
    observedCount M = 0 ↔ ∀ (i : Fin m) (j : Fin n), M i j = false := by
  rw [observedCount_def, observedFinset_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [Prod.forall]

/-- `0 < observedCount M` if and only if `M` has at least one observed entry. -/
theorem observedCount_pos_iff {m n : ℕ} (M : Fin m → Fin n → Bool) :
    0 < observedCount M ↔ ∃ (i : Fin m) (j : Fin n), M i j = true := by
  rw [observedCount_def, observedFinset_def, Finset.card_pos, Finset.filter_nonempty_iff]
  simp [Prod.exists]

/-- Boolean missingness mask associated with a set of observed dyadic cells
`G : Set (Fin m × Fin n)`. -/
def maskOfSet {m n : ℕ} (G : Set (Fin m × Fin n)) [DecidablePred (· ∈ G)] :
    Fin m → Fin n → Bool := fun i j ↦ decide ((i, j) ∈ G)

theorem maskOfSet_def {m n : ℕ} (G : Set (Fin m × Fin n)) [DecidablePred (· ∈ G)] :
    maskOfSet G = fun i j ↦ decide ((i, j) ∈ G) := by rfl

@[simp, grind =]
theorem maskOfSet_apply {m n : ℕ} (G : Set (Fin m × Fin n)) [DecidablePred (· ∈ G)]
    (i : Fin m) (j : Fin n) : maskOfSet G i j = true ↔ (i, j) ∈ G := decide_eq_true_iff

@[simp, grind =]
theorem observedSet_maskOfSet {m n : ℕ} (G : Set (Fin m × Fin n)) [DecidablePred (· ∈ G)] :
    observedSet (maskOfSet G) = G := by ext ⟨i, j⟩; simp

/-- A pair of row and column index subsets $I \subseteq [m], J \subseteq [n]$ forms a *fully
observed block* $I \times J$ under mask $M$ if $M_{ij} = 1$ for all $(i, j) \in I \times J$. -/
@[expose] def IsFullyObservedBlock {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, M i j = true

/-- Decidability of `IsFullyObservedBlock M I J`. -/
instance instDecidableIsFullyObservedBlock {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : Decidable (IsFullyObservedBlock M I J) :=
  inferInstanceAs (Decidable (∀ i ∈ I, ∀ j ∈ J, M i j = true))

theorem isFullyObservedBlock_def {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    IsFullyObservedBlock M I J ↔ ∀ i ∈ I, ∀ j ∈ J, M i j = true := Iff.rfl

@[simp, grind =]
theorem isFullyObservedBlock_iff_subset_observedSet {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    IsFullyObservedBlock M I J ↔
      ((I ×ˢ J : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ⊆ observedSet M := by
  simp [IsFullyObservedBlock, Set.subset_def]; tauto

/-- `IsFullyObservedBlock M I J` holds if and only if
$I \times J \subseteq \mathrm{observedFinset}(M)$. -/
theorem isFullyObservedBlock_iff_subset_observedFinset {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    IsFullyObservedBlock M I J ↔ I ×ˢ J ⊆ observedFinset M := by
  rw [← Finset.coe_subset, coe_observedFinset, isFullyObservedBlock_iff_subset_observedSet]

/-- The empty row set forms a fully observed block with any column set. -/
theorem isFullyObservedBlock_empty_left {m n : ℕ} (M : Fin m → Fin n → Bool)
    (J : Finset (Fin n)) :
    IsFullyObservedBlock M ∅ J := by simp [IsFullyObservedBlock]

/-- The empty column set forms a fully observed block with any row set. -/
theorem isFullyObservedBlock_empty_right {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) :
    IsFullyObservedBlock M I ∅ := by simp [IsFullyObservedBlock]

/-- `IsFullyObservedBlock` is downward closed under subset inclusion of row and column sets. -/
theorem IsFullyObservedBlock.mono {m n : ℕ} {M : Fin m → Fin n → Bool}
    {I I' : Finset (Fin m)} {J J' : Finset (Fin n)} (h : IsFullyObservedBlock M I J)
    (hI : I' ⊆ I) (hJ : J' ⊆ J) : IsFullyObservedBlock M I' J' :=
  fun i hi j hj ↦ h i (hI hi) j (hJ hj)

/-- A family $\mathcal{F}_M = \{I_q \times J_q\}_{q=1}^Q$ is a *disjoint family of fully observed
blocks* under mask $M$ if every $I_q \times J_q$ is a fully observed block under $M$ and
$I_q \cap I_{q'} = J_q \cap J_{q'} = \emptyset$ for all $q \ne q'$. -/
def IsDisjointBlockFamily {m n Q : ℕ} (M : Fin m → Fin n → Bool)
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) : Prop :=
  (∀ q : Fin Q, IsFullyObservedBlock M (F q).1 (F q).2) ∧
    ∀ q q' : Fin Q, q ≠ q' → Disjoint (F q).1 (F q').1 ∧ Disjoint (F q).2 (F q').2

theorem isDisjointBlockFamily_def {m n Q : ℕ} (M : Fin m → Fin n → Bool)
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) :
    IsDisjointBlockFamily M F ↔
      (∀ q : Fin Q, IsFullyObservedBlock M (F q).1 (F q).2) ∧
        ∀ q q' : Fin Q, q ≠ q' → Disjoint (F q).1 (F q').1 ∧ Disjoint (F q).2 (F q').2 :=
  Iff.rfl

/-- Effective block sample size
$\widetilde{N} = |\mathcal{F}_M| = \sum_{q=1}^Q |I_q| \cdot |J_q|$. -/
@[expose] def blockFamilySize {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n)) : ℕ :=
  ∑ q : Fin Q, #(F q).1 * #(F q).2

theorem blockFamilySize_def {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n)) :
    blockFamilySize F = ∑ q : Fin Q, #(F q).1 * #(F q).2 := by rfl

/-- For any disjoint family of fully observed blocks under `M`, the total block sample size
$\widetilde{N} = \sum_{q=1}^Q |I_q| \cdot |J_q|$ is bounded above by `observedCount M`. -/
theorem blockFamilySize_le_observedCount {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F) :
    blockFamilySize F ≤ observedCount M := by
  have hdisj : ((Finset.univ : Finset (Fin Q)) : Set (Fin Q)).PairwiseDisjoint
      (fun q : Fin Q ↦ (F q).1 ×ˢ (F q).2) := by
    intro q _ q' _ hqq'
    change Disjoint ((F q).1 ×ˢ (F q).2) ((F q').1 ×ˢ (F q').2)
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact Finset.disjoint_left.mp (hF.2 q q' hqq').1 (Finset.mem_product.mp hp).1
      (Finset.mem_product.mp hp').1
  have hsub : (Finset.univ : Finset (Fin Q)).biUnion (fun q ↦ (F q).1 ×ˢ (F q).2) ⊆
      observedFinset M := by
    rw [Finset.biUnion_subset]
    exact fun q _ ↦ (isFullyObservedBlock_iff_subset_observedFinset M (F q).1 (F q).2).mp (hF.1 q)
  calc blockFamilySize F = ∑ q : Fin Q, #((F q).1 ×ˢ (F q).2) := by
          simp [blockFamilySize_def, Finset.card_product]
    _ = #((Finset.univ : Finset (Fin Q)).biUnion fun q ↦ (F q).1 ×ˢ (F q).2) :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ #(observedFinset M) := Finset.card_le_card hsub
    _ = observedCount M := by rfl

/-- For any disjoint family of fully observed blocks under an $m \times n$ mask `M`,
$\widetilde{N} = \sum_{q=1}^Q |I_q| \cdot |J_q| \le m \cdot n$. -/
theorem blockFamilySize_le_mul {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F) :
    blockFamilySize F ≤ m * n :=
  (blockFamilySize_le_observedCount hF).trans (observedCount_le_mul M)

/-- For any disjoint family of fully observed blocks under an $n \times n$ mask `M`,
$\widetilde{N} = \sum_{q=1}^Q |I_q| \cdot |J_q| \le n^2$. -/
theorem blockFamilySize_le_sq {n Q : ℕ} {M : Fin n → Fin n → Bool}
    {F : Fin Q → Finset (Fin n) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F) :
    blockFamilySize F ≤ n ^ 2 :=
  (blockFamilySize_le_observedCount hF).trans (observedCount_le_sq M)

/-- The $4 \times 4$ missingness mask matrix with $M_{0,0} = 1$, $M_{i,j} = 1$ for
$i, j \in \{1, 2, 3\}$, and $0$ elsewhere (Figure 4). -/
@[expose] def fig1Mask : Fin 4 → Fin 4 → Bool :=
  fun i j ↦ (i == 0 && j == 0) || (i != 0 && j != 0)

theorem fig1Mask_def :
    fig1Mask = fun i j : Fin 4 ↦ (i == 0 && j == 0) || (i != 0 && j != 0) := by rfl

@[simp, grind =]
theorem observedCount_fig1Mask : observedCount fig1Mask = 10 := by decide

/-- Swapping row/column $0$ and row/column $2$ (`Equiv.swap 0 2`) is infeasible under `fig1Mask`
because it maps observed cells to missing cells. -/
theorem fig1Mask_swap_zero_two_infeasible :
    ∃ i j : Fin 4,
      fig1Mask i j = true ∧ fig1Mask (Equiv.swap 0 2 i) (Equiv.swap 0 2 j) = false := by decide

/-- Swapping row/column $1$ and row/column $2$ (`Equiv.swap 1 2`) preserves `fig1Mask`
everywhere. -/
theorem fig1Mask_swap_one_two_invariant :
    ∀ i j : Fin 4, fig1Mask (Equiv.swap 1 2 i) (Equiv.swap 1 2 j) = fig1Mask i j := by decide

/-- The two-block decomposition
$\mathcal{F}_M = \{\{0\} \times \{0\},\; \{1,2,3\} \times \{1,2,3\}\}$ of `fig1Mask`. -/
@[expose] def fig1Blocks : Fin 2 → Finset (Fin 4) × Finset (Fin 4) :=
  ![({0}, {0}), ({1, 2, 3}, {1, 2, 3})]

theorem fig1Blocks_def : fig1Blocks = ![({0}, {0}), ({1, 2, 3}, {1, 2, 3})] := by rfl

/-- `fig1Blocks` is a disjoint family of fully observed blocks under `fig1Mask`. -/
theorem isDisjointBlockFamily_fig1Blocks : IsDisjointBlockFamily fig1Mask fig1Blocks := by
  refine ⟨fun q ↦ by fin_cases q <;> decide, fun q q' hqq' ↦ ?_⟩
  fin_cases q <;> fin_cases q'
  · exact False.elim (hqq' rfl)
  · decide
  · decide
  · exact False.elim (hqq' rfl)

@[simp, grind =]
theorem blockFamilySize_fig1Blocks : blockFamilySize fig1Blocks = 10 := by decide

end FullyObservedBlocks

/-! ### 2. Bipartite design graph and maximum-edge biclique peeling decomposition -/

section BipartiteDesignGraphAndPeeling

/-- The bipartite design graph $G = (U, V, M)$ on vertex set `Fin m ⊕ Fin n` where row vertex
`Sum.inl i` and column vertex `Sum.inr j` are adjacent if and only if `M i j = true`, with no
edges within `U` or within `V` (Appendix A.1). -/
def bipartiteDesignGraph {m n : ℕ} (M : Fin m → Fin n → Bool) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => M i j = true
    | Sum.inr j, Sum.inl i => M i j = true
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp, grind =]
theorem bipartiteDesignGraph_adj_inl_inr {m n : ℕ} (M : Fin m → Fin n → Bool)
    (i : Fin m) (j : Fin n) :
    (bipartiteDesignGraph M).Adj (Sum.inl i) (Sum.inr j) ↔ M i j = true := Iff.rfl

@[simp, grind =]
theorem bipartiteDesignGraph_adj_inr_inl {m n : ℕ} (M : Fin m → Fin n → Bool)
    (i : Fin m) (j : Fin n) :
    (bipartiteDesignGraph M).Adj (Sum.inr j) (Sum.inl i) ↔ M i j = true := Iff.rfl

@[simp]
theorem not_bipartiteDesignGraph_adj_inl_inl {m n : ℕ} (M : Fin m → Fin n → Bool)
    (i i' : Fin m) :
    ¬ (bipartiteDesignGraph M).Adj (Sum.inl i) (Sum.inl i') := id

@[simp]
theorem not_bipartiteDesignGraph_adj_inr_inr {m n : ℕ} (M : Fin m → Fin n → Bool)
    (j j' : Fin n) :
    ¬ (bipartiteDesignGraph M).Adj (Sum.inr j) (Sum.inr j') := id

/-- $(I, J)$ is a fully observed block under mask `M` if and only if $(I, J)$ forms a biclique
(complete bipartite subgraph between `Sum.inl '' I` and `Sum.inr '' J`) in
`bipartiteDesignGraph M` (Appendix A.1). -/
theorem isFullyObservedBlock_iff_bipartiteDesignGraph_adj {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    IsFullyObservedBlock M I J ↔
      ∀ i ∈ I, ∀ j ∈ J, (bipartiteDesignGraph M).Adj (Sum.inl i) (Sum.inr j) := Iff.rfl

/-- The finset of all pairs `(I, J)` forming a fully observed block (biclique) under `M`. -/
def fullyObservedBlocksFinset {m n : ℕ} (M : Fin m → Fin n → Bool) :
    Finset (Finset (Fin m) × Finset (Fin n)) :=
  Finset.univ.filter fun P ↦ ∀ i ∈ P.1, ∀ j ∈ P.2, M i j = true

theorem fullyObservedBlocksFinset_def {m n : ℕ} (M : Fin m → Fin n → Bool) :
    fullyObservedBlocksFinset M =
      Finset.univ.filter fun P ↦ ∀ i ∈ P.1, ∀ j ∈ P.2, M i j = true := by rfl

@[simp, grind =]
theorem mem_fullyObservedBlocksFinset {m n : ℕ} (M : Fin m → Fin n → Bool)
    (P : Finset (Fin m) × Finset (Fin n)) :
    P ∈ fullyObservedBlocksFinset M ↔ IsFullyObservedBlock M P.1 P.2 := by
  simp [fullyObservedBlocksFinset_def, IsFullyObservedBlock]

/-- The empty pair `(∅, ∅)` belongs to `fullyObservedBlocksFinset M`. -/
theorem empty_mem_fullyObservedBlocksFinset {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ((∅, ∅) : Finset (Fin m) × Finset (Fin n)) ∈ fullyObservedBlocksFinset M := by simp

/-- `fullyObservedBlocksFinset M` is always nonempty. -/
theorem fullyObservedBlocksFinset_nonempty {m n : ℕ} (M : Fin m → Fin n → Bool) :
    (fullyObservedBlocksFinset M).Nonempty := ⟨(∅, ∅), empty_mem_fullyObservedBlocksFinset M⟩

/-- Number of edges $|I| \cdot |J|$ of a block candidate `P = (I, J)`. -/
def bicliqueArea {m n : ℕ} (P : Finset (Fin m) × Finset (Fin n)) : ℕ := #P.1 * #P.2

@[simp, grind =]
theorem bicliqueArea_def {m n : ℕ} (P : Finset (Fin m) × Finset (Fin n)) :
    bicliqueArea P = #P.1 * #P.2 := by rfl

/-- Maximum edge count $\max_{(I, J) \text{ biclique of } G} |I| \cdot |J|$ among all fully
observed blocks under `M`. -/
def maxBicliqueArea {m n : ℕ} (M : Fin m → Fin n → Bool) : ℕ :=
  ((fullyObservedBlocksFinset M).image bicliqueArea).max'
    ((fullyObservedBlocksFinset_nonempty M).image bicliqueArea)

theorem maxBicliqueArea_def {m n : ℕ} (M : Fin m → Fin n → Bool) :
    maxBicliqueArea M =
      ((fullyObservedBlocksFinset M).image bicliqueArea).max'
        ((fullyObservedBlocksFinset_nonempty M).image bicliqueArea) := by rfl

/-- Any fully observed block $(I, J)$ under `M` has area
$|I| \cdot |J| \le \mathrm{maxBicliqueArea}(M)$. -/
theorem bicliqueArea_le_maxBicliqueArea {m n : ℕ} {M : Fin m → Fin n → Bool}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (h : IsFullyObservedBlock M I J) :
    #I * #J ≤ maxBicliqueArea M := by
  rw [maxBicliqueArea_def]
  exact Finset.le_max' _ (#I * #J) (Finset.mem_image.mpr
    ⟨(I, J), (mem_fullyObservedBlocksFinset M (I, J)).mpr h, rfl⟩)

/-- There exists a fully observed block $P = (I_*, J_*)$ attaining `maxBicliqueArea M`. -/
theorem exists_maxBiclique {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ∃ P : Finset (Fin m) × Finset (Fin n),
      IsFullyObservedBlock M P.1 P.2 ∧ bicliqueArea P = maxBicliqueArea M := by
  have hmem : maxBicliqueArea M ∈ (fullyObservedBlocksFinset M).image bicliqueArea :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨P, hP, harea⟩
  exact ⟨P, (mem_fullyObservedBlocksFinset M P).mp hP, harea⟩

/-- `0 < maxBicliqueArea M` if and only if `M` has at least one observed cell. -/
theorem maxBicliqueArea_pos_iff {m n : ℕ} (M : Fin m → Fin n → Bool) :
    0 < maxBicliqueArea M ↔ ∃ (i : Fin m) (j : Fin n), M i j = true := by
  constructor
  · intro hpos
    obtain ⟨P, hP, harea⟩ := exists_maxBiclique M
    have hmul : 0 < #P.1 * #P.2 := by rw [← bicliqueArea_def, harea]; exact hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hmul)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hmul)
    exact ⟨i, j, hP i hi j hj⟩
  · rintro ⟨i, j, hij⟩
    have hblock : IsFullyObservedBlock M {i} {j} := fun i' hi' j' hj' ↦ by
      rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']; exact hij
    exact Nat.lt_of_lt_of_le (by simp) (bicliqueArea_le_maxBicliqueArea hblock)

/-- Greedy maximum-edge biclique selector $(I_*, J_*) \in \arg\max_{(I, J)} |I| \cdot |J|$. -/
noncomputable def chooseMaxBiclique {m n : ℕ} (M : Fin m → Fin n → Bool) :
    Finset (Fin m) × Finset (Fin n) := (exists_maxBiclique M).choose

/-- `chooseMaxBiclique M` is a fully observed block under `M`. -/
theorem isFullyObservedBlock_chooseMaxBiclique {m n : ℕ} (M : Fin m → Fin n → Bool) :
    IsFullyObservedBlock M (chooseMaxBiclique M).1 (chooseMaxBiclique M).2 :=
  (exists_maxBiclique M).choose_spec.1

/-- `chooseMaxBiclique M` attains `maxBicliqueArea M`. -/
theorem bicliqueArea_chooseMaxBiclique {m n : ℕ} (M : Fin m → Fin n → Bool) :
    bicliqueArea (chooseMaxBiclique M) = maxBicliqueArea M :=
  (exists_maxBiclique M).choose_spec.2

/-- When `0 < observedCount M`, both row and column sets of `chooseMaxBiclique M` are nonempty. -/
theorem chooseMaxBiclique_nonempty_of_observedCount_pos {m n : ℕ} {M : Fin m → Fin n → Bool}
    (hpos : 0 < observedCount M) :
    (chooseMaxBiclique M).1.Nonempty ∧ (chooseMaxBiclique M).2.Nonempty := by
  have hmax : 0 < maxBicliqueArea M :=
    (maxBicliqueArea_pos_iff M).mpr ((observedCount_pos_iff M).mp hpos)
  rw [← bicliqueArea_chooseMaxBiclique M, bicliqueArea_def] at hmax
  exact ⟨Finset.card_pos.mp (Nat.pos_of_mul_pos_right hmax),
    Finset.card_pos.mp (Nat.pos_of_mul_pos_left hmax)⟩

/-- Peeling a biclique $(I_*, J_*)$ from mask `M` by setting $M_{ij} \gets 0$ whenever
$i \in I_*$ or $j \in J_*$. -/
def peelBicliqueMask {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Fin m → Fin n → Bool := fun i j ↦ if i ∈ I ∨ j ∈ J then false else M i j

theorem peelBicliqueMask_def {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    peelBicliqueMask M I J = fun i j ↦ if i ∈ I ∨ j ∈ J then false else M i j := by rfl

@[simp, grind =]
theorem peelBicliqueMask_eq_true_iff {m n : ℕ} (M : Fin m → Fin n → Bool)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (i : Fin m) (j : Fin n) :
    peelBicliqueMask M I J i j = true ↔ i ∉ I ∧ j ∉ J ∧ M i j = true := by
  simp [peelBicliqueMask_def, and_assoc]

/-- Any fully observed block of `peelBicliqueMask M I J` is a fully observed block of `M`. -/
theorem IsFullyObservedBlock.of_peelBicliqueMask {m n : ℕ} {M : Fin m → Fin n → Bool}
    {I I' : Finset (Fin m)} {J J' : Finset (Fin n)}
    (h : IsFullyObservedBlock (peelBicliqueMask M I J) I' J') :
    IsFullyObservedBlock M I' J' :=
  fun i hi j hj ↦ ((peelBicliqueMask_eq_true_iff M I J i j).mp (h i hi j hj)).2.2

/-- Any nonempty fully observed block $(I', J')$ of `peelBicliqueMask M I J` has row set disjoint
from $I$ and column set disjoint from $J$. -/
theorem IsFullyObservedBlock.disjoint_of_peelBicliqueMask {m n : ℕ} {M : Fin m → Fin n → Bool}
    {I I' : Finset (Fin m)} {J J' : Finset (Fin n)}
    (h : IsFullyObservedBlock (peelBicliqueMask M I J) I' J')
    (hI' : I'.Nonempty) (hJ' : J'.Nonempty) : Disjoint I I' ∧ Disjoint J J' := by
  obtain ⟨i₀, hi₀⟩ := hI'; obtain ⟨j₀, hj₀⟩ := hJ'
  refine ⟨Finset.disjoint_right.mpr fun i hi' ↦ ?_, Finset.disjoint_right.mpr fun j hj' ↦ ?_⟩
  · exact ((peelBicliqueMask_eq_true_iff M I J i j₀).mp (h i hi' j₀ hj₀)).1
  · exact ((peelBicliqueMask_eq_true_iff M I J i₀ j).mp (h i₀ hi₀ j hj')).2.1

/-- Peeling a nonempty fully observed block $(I, J)$ strictly shrinks `observedFinset`. -/
theorem observedFinset_peelBicliqueMask_ssubset {m n : ℕ} {M : Fin m → Fin n → Bool}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (h : IsFullyObservedBlock M I J)
    (hI : I.Nonempty) (hJ : J.Nonempty) :
    observedFinset (peelBicliqueMask M I J) ⊂ observedFinset M := by
  obtain ⟨i₀, hi₀⟩ := hI; obtain ⟨j₀, hj₀⟩ := hJ
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨(i₀, j₀), (mem_observedFinset M (i₀, j₀)).mpr (h i₀ hi₀ j₀ hj₀), by simp [hi₀]⟩
  · rintro ⟨i, j⟩ hp
    rw [mem_observedFinset, peelBicliqueMask_eq_true_iff] at hp
    exact (mem_observedFinset M (i, j)).mpr hp.2.2

/-- Peeling a nonempty fully observed block $(I, J)$ strictly decreases `observedCount`. -/
theorem observedCount_peelBicliqueMask_lt {m n : ℕ} {M : Fin m → Fin n → Bool}
    {I : Finset (Fin m)} {J : Finset (Fin n)} (h : IsFullyObservedBlock M I J)
    (hI : I.Nonempty) (hJ : J.Nonempty) :
    observedCount (peelBicliqueMask M I J) < observedCount M :=
  Finset.card_lt_card (observedFinset_peelBicliqueMask_ssubset h hI hJ)

/-- Sequential maximum-edge biclique peeling decomposition constructing a list of disjoint nonempty
fully observed blocks $\mathcal{F}_M$. -/
noncomputable def algBicliqueDecomp {m n : ℕ} (M : Fin m → Fin n → Bool) :
    List (Finset (Fin m) × Finset (Fin n)) :=
  if _h : observedCount M = 0 then []
  else
    chooseMaxBiclique M ::
      algBicliqueDecomp (peelBicliqueMask M (chooseMaxBiclique M).1 (chooseMaxBiclique M).2)
termination_by observedCount M
decreasing_by
  obtain ⟨hI, hJ⟩ := chooseMaxBiclique_nonempty_of_observedCount_pos (Nat.pos_of_ne_zero _h)
  exact observedCount_peelBicliqueMask_lt (isFullyObservedBlock_chooseMaxBiclique M) hI hJ

/-- Every block returned by `algBicliqueDecomp M` is nonempty and is a fully observed block under
`M`. -/
theorem mem_algBicliqueDecomp_spec {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ∀ P ∈ algBicliqueDecomp M,
      IsFullyObservedBlock M P.1 P.2 ∧ P.1.Nonempty ∧ P.2.Nonempty := by
  induction M using algBicliqueDecomp.induct with
  | case1 M hzero =>
    intro P hP; rw [algBicliqueDecomp] at hP; simp [hzero] at hP
  | case2 M hne ih =>
    intro P hP
    rw [algBicliqueDecomp] at hP
    simp only [hne, ↓reduceDIte] at hP
    rcases List.mem_cons.mp hP with rfl | htail
    · exact ⟨isFullyObservedBlock_chooseMaxBiclique M,
        chooseMaxBiclique_nonempty_of_observedCount_pos (Nat.pos_of_ne_zero hne)⟩
    · obtain ⟨hblock, hI, hJ⟩ := ih P htail
      exact ⟨hblock.of_peelBicliqueMask, hI, hJ⟩

/-- The blocks returned by `algBicliqueDecomp M` have pairwise disjoint row sets and pairwise
disjoint column sets. -/
theorem algBicliqueDecomp_pairwise_disjoint {m n : ℕ} (M : Fin m → Fin n → Bool) :
    (algBicliqueDecomp M).Pairwise fun P Q ↦ Disjoint P.1 Q.1 ∧ Disjoint P.2 Q.2 := by
  induction M using algBicliqueDecomp.induct with
  | case1 M hzero =>
    rw [algBicliqueDecomp]; simp [hzero]
  | case2 M hne ih =>
    rw [algBicliqueDecomp]
    simp only [hne, ↓reduceDIte, List.pairwise_cons]
    refine ⟨fun Q hQ ↦ ?_, ih⟩
    obtain ⟨hblock, hI, hJ⟩ :=
      mem_algBicliqueDecomp_spec
        (peelBicliqueMask M (chooseMaxBiclique M).1 (chooseMaxBiclique M).2) Q hQ
    exact hblock.disjoint_of_peelBicliqueMask hI hJ

/-- Indexing `algBicliqueDecomp M` by `Fin (algBicliqueDecomp M).length` yields a certified
`IsDisjointBlockFamily M`. -/
theorem isDisjointBlockFamily_algBicliqueDecomp {m n : ℕ} (M : Fin m → Fin n → Bool) :
    IsDisjointBlockFamily M (algBicliqueDecomp M).get := by
  refine ⟨fun q ↦ (mem_algBicliqueDecomp_spec M _ (List.get_mem _ q)).1, fun q q' hqq' ↦ ?_⟩
  have hpair := algBicliqueDecomp_pairwise_disjoint M
  rcases lt_or_gt_of_ne hqq' with hlt | hgt
  · exact List.pairwise_iff_get.mp hpair q q' hlt
  · obtain ⟨h1, h2⟩ := List.pairwise_iff_get.mp hpair q' q hgt
    exact ⟨h1.symm, h2.symm⟩

end BipartiteDesignGraphAndPeeling

end Papers.arxiv_2601_08610
