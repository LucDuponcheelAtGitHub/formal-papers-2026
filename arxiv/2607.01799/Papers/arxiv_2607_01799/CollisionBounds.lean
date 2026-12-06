module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Expander Sparse
   Autoencoders: Parameter-Efficient Dictionaries for Mechanistic Interpretability",
   arXiv:2607.01799 (v1), https://arxiv.org/abs/2607.01799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_01799.Defs
public import PaperLib.Combinatorics.ExpanderRouting.UnbalancedExpander
public import PaperLib.InformationTheory.Coding.ExpanderCode

/-!
# Expander Collision Bounds, Bipartite Graph Bridges, Counting Bounds, and Clustered Controls

This module develops the combinatorial expander estimates and canonical `BipartiteGraph` bridges
for `arXiv:2607.01799v1`:

1. **Canonical bipartite graph bridges (`PaperLib` `BipartiteGraph.ofMatrixSupport`)**:
   equivalence between `IsLeftRegularMask` / `IsExpanderMask` and
   `BipartiteGraph.IsLeftRegular`, `BipartiteGraph.IsVertexExpander`,
   `BipartiteGraph.IsUniqueNeighborExpander`, and `BipartiteGraph.IsUnbalancedExpander`.
2. **Prefix collision bounds (Lemmas I.1 and I.2)**: `prefixSet`, `collisionSet`,
   `collisionCount`, telescoping identity `card_neighborhood_prefixSet_add_sum_collisionCount`,
   uniform prefix bound `sum_collisionCount_prefix_le`, and Abel summation-by-parts bound
   `weighted_collision_bound`.
3. **Asymptotic counting necessity and active-support collision diagnostics**: the neighborhood
   packing bound $2 (1 - \varepsilon) d \rho \le 1$, active-support row degrees `rowActiveDegree`,
   duplicate-edge counts `duplicateEdgeCount`, empirical expansion deficit
   `empiricalExpansionDeficit`, and exact conservation
   `|\Gamma(S)| + \mathrm{duplicateEdgeCount}(M, S) = d |S|`.
4. **Clustered-sparse control non-expansion**: block-clustered masks `blockClusteredMask` and the
   exact deficit identity $1 - 1/|S|$ breaking $(s, \varepsilon, d)$-expansion for
   $\varepsilon < 1 - 1/|S|$.

## Main declarations

- `Papers.arxiv_2607_01799.neighborhood_eq_rightNeighbors_ofMatrixSupport`,
  `Papers.arxiv_2607_01799.isLeftRegular_ofMatrixSupport_iff`,
  `Papers.arxiv_2607_01799.IsExpanderMask.isVertexExpander_ofMatrixSupport`,
  `Papers.arxiv_2607_01799.IsExpanderMask.isUnbalancedExpander_ofMatrixSupport`.
- `Papers.arxiv_2607_01799.prefixSet`, `Papers.arxiv_2607_01799.collisionSet`,
  `Papers.arxiv_2607_01799.collisionCount`,
  `Papers.arxiv_2607_01799.card_neighborhood_prefixSet_add_sum_collisionCount`,
  `Papers.arxiv_2607_01799.sum_collisionCount_prefix_le`,
  `Papers.arxiv_2607_01799.sum_collisionCount_le`,
  `Papers.arxiv_2607_01799.weighted_collision_bound`.
- `Papers.arxiv_2607_01799.two_mul_one_sub_eps_mul_degree_mul_rho_le_one`,
  `Papers.arxiv_2607_01799.rowActiveDegree`, `Papers.arxiv_2607_01799.duplicateEdgeCount`,
  `Papers.arxiv_2607_01799.empiricalExpansionDeficit`,
  `Papers.arxiv_2607_01799.card_neighborhood_add_duplicateEdgeCount`.
- `Papers.arxiv_2607_01799.blockClusteredMask`,
  `Papers.arxiv_2607_01799.clustered_block_not_isExpanderMask`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.01799v1`):
- Section 2.1:
  `isLeftRegular_ofMatrixSupport_iff`, `IsExpanderMask.isVertexExpander_ofMatrixSupport`.
- Section 3 (counting bound, line 462): `two_mul_one_sub_eps_mul_degree_mul_rho_le_one`.
- Appendix B: `rowActiveDegree`, `duplicateEdgeCount`,
  `empiricalExpansionDeficit`, `card_neighborhood_add_duplicateEdgeCount`.
- Appendix C.1: `blockClusteredMask`,
  `clustered_block_not_isExpanderMask`.
- Appendix I.1:
  `prefixSet`, `collisionSet`, `collisionCount`, `sum_collisionCount_prefix_le`,
  `weighted_collision_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01799

/-! ### 1. Canonical bipartite graph bridges (`BipartiteGraph.ofMatrixSupport`) -/

section BipartiteGraphBridges

variable {m n : Type*} [Fintype m]

/-- For a binary mask `M`, the subset neighborhood `neighborhood M S` coincides with
`(BipartiteGraph.ofMatrixSupport M).rightNeighbors S`. -/
theorem neighborhood_eq_rightNeighbors_ofMatrixSupport {M : Matrix m n ℝ} (hM : IsBinaryMask M)
    (S : Finset n) :
    (BipartiteGraph.ofMatrixSupport M).rightNeighbors S = neighborhood M S := by
  ext i
  simp only [BipartiteGraph.mem_rightNeighbors_iff, BipartiteGraph.ofMatrixSupport_adj,
    mem_neighborhood_iff]
  exact exists_congr fun j ↦ and_congr_right fun _ ↦ hM.ne_zero_iff_eq_one i j

/-- For a binary mask `M` with `[DecidableEq m]`, `topNeighborSetFinset` on
`BipartiteGraph.ofMatrixSupport M` agrees with `neighborhood M S`. -/
theorem neighborhood_eq_topNeighborSetFinset_ofMatrixSupport [DecidableEq m] {M : Matrix m n ℝ}
    (hM : IsBinaryMask M) [DecidableRel (BipartiteGraph.ofMatrixSupport M).Adj] (S : Finset n) :
    (BipartiteGraph.ofMatrixSupport M).topNeighborSetFinset S = neighborhood M S := by
  ext i
  simp only [BipartiteGraph.mem_topNeighborSetFinset, BipartiteGraph.ofMatrixSupport_adj,
    mem_neighborhood_iff]
  exact exists_congr fun j ↦ and_congr_right fun _ ↦ hM.ne_zero_iff_eq_one i j

/-- A binary mask `M` is left $d$-regular iff its support bipartite graph
`BipartiteGraph.ofMatrixSupport M` is left $d$-regular. -/
theorem isLeftRegular_ofMatrixSupport_iff {d : ℕ} {M : Matrix m n ℝ} (hM : IsBinaryMask M) :
    (BipartiteGraph.ofMatrixSupport M).IsLeftRegular d ↔ IsLeftRegularMask d M := by
  classical
  rw [BipartiteGraph.isLeftRegular_iff, isLeftRegularMask_iff]
  refine ⟨fun h ↦ ⟨hM, fun j ↦ ?_⟩, fun ⟨_, h⟩ j ↦ ?_⟩
  · have hfilt : (Finset.univ.filter fun i : m ↦ (BipartiteGraph.ofMatrixSupport M).Adj j i) =
        colNeighbors M j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        BipartiteGraph.ofMatrixSupport_adj, mem_colNeighbors_iff]
      exact hM.ne_zero_iff_eq_one i j
    rw [← hfilt]
    exact h j
  · have hfilt : (Finset.univ.filter fun i : m ↦ (BipartiteGraph.ofMatrixSupport M).Adj j i) =
        colNeighbors M j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        BipartiteGraph.ofMatrixSupport_adj, mem_colNeighbors_iff]
      exact hM.ne_zero_iff_eq_one i j
    rw [hfilt]
    exact h j

/-- Any $(s, \varepsilon, d)$-expander mask with $s > 0$, $d > 0$, $\varepsilon < 1$, and
nonempty column set induces a `BipartiteGraph.IsVertexExpander`. -/
theorem IsExpanderMask.isVertexExpander_ofMatrixSupport [Fintype n] [Nonempty n] {s d : ℕ}
    {ε : ℝ} {M : Matrix m n ℝ} (hM : IsExpanderMask s ε d M) (hs : 0 < s) (hd : 0 < d)
    (hε : ε < 1) :
    (BipartiteGraph.ofMatrixSupport M).IsVertexExpander
      ((s : ℝ) / (Fintype.card n : ℝ)) ((1 - ε) * (d : ℝ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < (s : ℝ) / (Fintype.card n : ℝ) := div_pos (Nat.cast_pos.mpr hs) hn_pos
  have hγ_pos : 0 < (1 - ε) * (d : ℝ) := mul_pos (sub_pos.mpr hε) (Nat.cast_pos.mpr hd)
  refine (BipartiteGraph.isVertexExpander_iff _ _ _).mpr ⟨hδ_pos, hγ_pos, fun S hS ↦ ?_⟩
  rw [neighborhood_eq_rightNeighbors_ofMatrixSupport hM.isLeftRegularMask.isBinaryMask S]
  have hcard : (S.card : ℝ) ≤ (s : ℝ) := by
    calc (S.card : ℝ)
      _ ≤ ((s : ℝ) / (Fintype.card n : ℝ)) * (Fintype.card n : ℝ) := hS
      _ = (s : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
  have hS_nat : S.card ≤ s := by exact_mod_cast hcard
  exact hM.expansion_bound hS_nat

/-- Converse: a binary left $d$-regular vertex expander with parameters
`((s : ℝ) / |n|, (1 - ε) * d)` is an $(s, \varepsilon, d)$-expander mask. -/
theorem isExpanderMask_of_isVertexExpander [Fintype n] [Nonempty n] {s d : ℕ} {ε : ℝ}
    {M : Matrix m n ℝ} (hbin : IsBinaryMask M)
    (hreg : (BipartiteGraph.ofMatrixSupport M).IsLeftRegular d)
    (hve : (BipartiteGraph.ofMatrixSupport M).IsVertexExpander
      ((s : ℝ) / (Fintype.card n : ℝ)) ((1 - ε) * (d : ℝ))) :
    IsExpanderMask s ε d M := by
  refine isExpanderMask_iff.mpr ⟨(isLeftRegular_ofMatrixSupport_iff hbin).mp hreg, fun S hS ↦ ?_⟩
  rw [← neighborhood_eq_rightNeighbors_ofMatrixSupport hbin S]
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_le : (S.card : ℝ) ≤ ((s : ℝ) / (Fintype.card n : ℝ)) * (Fintype.card n : ℝ) := by
    rw [div_mul_cancel₀ _ hn_pos.ne']
    exact_mod_cast hS
  exact hve.bound hS_le

/-- When $\varepsilon < 1/2$, an $(s, \varepsilon, d)$-expander mask is also a unique-neighbor
expander with expansion factor $(1 - 2\varepsilon) d$. -/
theorem IsExpanderMask.isUniqueNeighborExpander_ofMatrixSupport [Fintype n] [Nonempty n] {s d : ℕ}
    {ε : ℝ} {M : Matrix m n ℝ} (hM : IsExpanderMask s ε d M) (hs : 0 < s) (hd : 0 < d)
    (hε : ε < 1 / 2) :
    (BipartiteGraph.ofMatrixSupport M).IsUniqueNeighborExpander
      ((s : ℝ) / (Fintype.card n : ℝ)) ((1 - 2 * ε) * (d : ℝ)) := by
  have hreg : (BipartiteGraph.ofMatrixSupport M).IsLeftRegular d :=
    (isLeftRegular_ofMatrixSupport_iff hM.isLeftRegularMask.isBinaryMask).mpr hM.isLeftRegularMask
  have hve := hM.isVertexExpander_ofMatrixSupport hs hd (by linarith)
  have huniq := BipartiteGraph.IsVertexExpander.isUniqueNeighborExpander
    (α := 1 - ε) hreg hd (by linarith) hve
  have heq : (2 * (1 - ε) - 1) * (d : ℝ) = (1 - 2 * ε) * (d : ℝ) := by ring
  simpa only [heq] using huniq

/-- Equivalence with `BipartiteGraph.IsUnbalancedExpander`: an $(s, \varepsilon, d)$-expander mask
is an `((s : ℝ) / |n|, 1 - ε)`-unbalanced expander with uniform top degree `d`. -/
theorem IsExpanderMask.isUnbalancedExpander_ofMatrixSupport [Fintype n] [Nonempty n]
    [DecidableEq m] {s d : ℕ} {ε : ℝ} {M : Matrix m n ℝ} (hM : IsExpanderMask s ε d M)
    [DecidableRel (BipartiteGraph.ofMatrixSupport M).Adj] :
    (BipartiteGraph.ofMatrixSupport M).IsUnbalancedExpander
      ((s : ℝ) / (Fintype.card n : ℝ)) (1 - ε) d d := by
  have hbin := hM.isLeftRegularMask.isBinaryMask
  refine (BipartiteGraph.isUnbalancedExpander_iff _).mpr ⟨fun j ↦ ?_, fun S hS ↦ ?_⟩
  · have hdeg : (BipartiteGraph.ofMatrixSupport M).topDegree j = d := by
      have hfilt : (BipartiteGraph.ofMatrixSupport M).topNeighborsFinset j = colNeighbors M j := by
        ext i
        simp only [BipartiteGraph.mem_topNeighborsFinset, BipartiteGraph.ofMatrixSupport_adj,
          mem_colNeighbors_iff]
        exact hbin.ne_zero_iff_eq_one i j
      rw [BipartiteGraph.topDegree_def, hfilt, hM.isLeftRegularMask.card_colNeighbors j]
    exact ⟨hdeg.ge, hdeg.le⟩
  · have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hS_nat : S.card ≤ s := by
      have hcard : (S.card : ℝ) ≤ (s : ℝ) := by
        calc (S.card : ℝ)
          _ ≤ ((s : ℝ) / (Fintype.card n : ℝ)) * (Fintype.card n : ℝ) := hS
          _ = (s : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
      exact_mod_cast hcard
    have hcut : ((BipartiteGraph.ofMatrixSupport M).cutEdgeCount S : ℝ) =
        (d : ℝ) * (S.card : ℝ) := by
      have hdeg_all : ∀ j ∈ S, (BipartiteGraph.ofMatrixSupport M).topDegree j = d := by
        intro j _
        have hfilt : (BipartiteGraph.ofMatrixSupport M).topNeighborsFinset j =
            colNeighbors M j := by
          ext i
          simp only [BipartiteGraph.mem_topNeighborsFinset, BipartiteGraph.ofMatrixSupport_adj,
            mem_colNeighbors_iff]
          exact hbin.ne_zero_iff_eq_one i j
        rw [BipartiteGraph.topDegree_def, hfilt, hM.isLeftRegularMask.card_colNeighbors j]
      have hnat : (BipartiteGraph.ofMatrixSupport M).cutEdgeCount S = d * S.card := by
        rw [BipartiteGraph.cutEdgeCount_def]
        calc ∑ j ∈ S, (BipartiteGraph.ofMatrixSupport M).topDegree j
          _ = ∑ _j ∈ S, d := Finset.sum_congr rfl hdeg_all
          _ = d * S.card := by simp [mul_comm]
      exact_mod_cast hnat
    rw [hcut, ← mul_assoc, neighborhood_eq_topNeighborSetFinset_ofMatrixSupport hbin S]
    exact hM.expansion_bound hS_nat

end BipartiteGraphBridges

/-! ### 2. Prefix collision sets, counts, and cumulative collision bounds -/

section PrefixCollisions

variable {m n : Type*}

/-- The $r$-element prefix subset $S_r = \{\mathrm{seq}(q) : q < r\}$ of an indexed column
sequence `seq : Fin s → n`. -/
noncomputable def prefixSet {s : ℕ} (seq : Fin s → n) (r : ℕ) : Finset n := by
  classical exact (Finset.univ.filter fun q : Fin s ↦ q.1 < r).image seq

/-- Definitional unfolding of `prefixSet`. -/
lemma prefixSet_def {s : ℕ} (seq : Fin s → n) (r : ℕ) :
    prefixSet seq r =
      (by classical exact (Finset.univ.filter fun q : Fin s ↦ q.1 < r).image seq) := by rfl

/-- Membership characterization for `prefixSet`. -/
lemma mem_prefixSet_iff {s : ℕ} {seq : Fin s → n} {r : ℕ} {j : n} :
    j ∈ prefixSet seq r ↔ ∃ q : Fin s, q.1 < r ∧ seq q = j := by
  classical simp [prefixSet]

@[simp, grind =] lemma prefixSet_zero {s : ℕ} (seq : Fin s → n) :
    prefixSet seq 0 = ∅ := by
  ext j; simp [mem_prefixSet_iff]

/-- Adding the $(r+1)$-st element extends `prefixSet seq r` by inserting `seq ⟨r, hr⟩`. -/
lemma prefixSet_succ_of_lt {s : ℕ} (seq : Fin s → n) {r : ℕ} (hr : r < s) :
    prefixSet seq (r + 1) = by classical exact insert (seq ⟨r, hr⟩) (prefixSet seq r) := by
  classical
  ext j
  simp only [mem_prefixSet_iff, Finset.mem_insert]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
    · exact Or.inr ⟨q, hlt, rfl⟩
    · left; congr; exact Fin.ext heq
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
    · exact ⟨q, Nat.lt_succ_of_lt hq, rfl⟩

/-- The cardinality of `prefixSet seq r` is at most $r$. -/
lemma card_prefixSet_le {s : ℕ} (seq : Fin s → n) (r : ℕ) :
    (prefixSet seq r).card ≤ r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
      by_cases hr : r < s
      · rw [prefixSet_succ_of_lt seq hr]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
      · have heq : prefixSet seq (r + 1) = prefixSet seq r := by
          ext j
          simp only [mem_prefixSet_iff]
          exact exists_congr fun q ↦ and_congr_left fun _ ↦
            ⟨fun _ ↦ lt_of_lt_of_le q.2 (not_lt.mp hr), fun h ↦ Nat.lt_succ_of_lt h⟩
        rw [heq]
        exact ih.trans (Nat.le_succ r)

/-- For an injective column sequence `seq : Fin s → n`, `prefixSet seq r` has exact cardinality
`r` whenever `r ≤ s`. -/
lemma card_prefixSet_of_injective {s : ℕ} {seq : Fin s → n} (hinj : Function.Injective seq)
    {r : ℕ} (hr : r ≤ s) : (prefixSet seq r).card = r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
      have hr_lt : r < s := Nat.lt_of_succ_le hr
      rw [prefixSet_succ_of_lt seq hr_lt]
      have hnotMem : seq ⟨r, hr_lt⟩ ∉ prefixSet seq r := by
        rw [mem_prefixSet_iff]
        rintro ⟨q, hq, hseq⟩
        have hqe : q.1 = r := congrArg Fin.val (hinj hseq)
        omega
      rw [Finset.card_insert_of_notMem hnotMem, ih (Nat.le_of_succ_le hr)]

/-- For an injective sequence `seq : Fin s → n`, `prefixSet seq s` equals
`Finset.univ.map ⟨seq, hinj⟩`. -/
lemma prefixSet_full_of_injective {s : ℕ} {seq : Fin s → n} (hinj : Function.Injective seq) :
    prefixSet seq s = Finset.univ.map ⟨seq, hinj⟩ := by
  ext j
  simp [mem_prefixSet_iff]

variable [Fintype m]

/-- The collision set $B_q = \Gamma(\{\mathrm{seq}(q)\}) \cap \Gamma(S_q)$ of neighbors of column
$\mathrm{seq}(q)$ already in the neighborhood of earlier columns in the prefix. -/
noncomputable def collisionSet {s : ℕ} (M : Matrix m n ℝ) (seq : Fin s → n) (q : Fin s) :
    Finset m := by
  classical exact colNeighbors M (seq q) ∩ neighborhood M (prefixSet seq q.1)

/-- Definitional unfolding of `collisionSet`. -/
lemma collisionSet_def {s : ℕ} (M : Matrix m n ℝ) (seq : Fin s → n) (q : Fin s) :
    collisionSet M seq q =
      (by classical exact colNeighbors M (seq q) ∩ neighborhood M (prefixSet seq q.1)) := by rfl

@[simp, grind =] lemma mem_collisionSet_iff {s : ℕ} {M : Matrix m n ℝ} {seq : Fin s → n}
    {q : Fin s} {i : m} :
    i ∈ collisionSet M seq q ↔ M i (seq q) = 1 ∧ ∃ j ∈ prefixSet seq q.1, M i j = 1 := by
  classical simp [collisionSet]

/-- Every colliding row of column `seq q` belongs to `colNeighbors M (seq q)`. -/
lemma collisionSet_subset_colNeighbors {s : ℕ} (M : Matrix m n ℝ) (seq : Fin s → n) (q : Fin s) :
    collisionSet M seq q ⊆ colNeighbors M (seq q) := by
  intro i hi
  exact mem_colNeighbors_iff.mpr (mem_collisionSet_iff.mp hi).1

/-- The collision count $b_q = |B_q|$ of column $\mathrm{seq}(q)$ against the preceding prefix
$S_q$. -/
noncomputable def collisionCount {s : ℕ} (M : Matrix m n ℝ) (seq : Fin s → n) (q : Fin s) : ℕ :=
  (collisionSet M seq q).card

/-- Definitional unfolding of `collisionCount`. -/
lemma collisionCount_def {s : ℕ} (M : Matrix m n ℝ) (seq : Fin s → n) (q : Fin s) :
    collisionCount M seq q = (collisionSet M seq q).card := by rfl

/-- In a left $d$-regular mask, every step's collision count is at most $d$. -/
lemma collisionCount_le_degree {d s : ℕ} {M : Matrix m n ℝ} (hM : IsLeftRegularMask d M)
    (seq : Fin s → n) (q : Fin s) : collisionCount M seq q ≤ d := by
  rw [collisionCount_def]
  exact (Finset.card_le_card (collisionSet_subset_colNeighbors M seq q)).trans
    (hM.card_colNeighbors (seq q)).le

/-- Stepwise neighborhood-collision recurrence:
$|\Gamma(S_{r+1})| + b_r = |\Gamma(S_r)| + d$. -/
theorem card_neighborhood_prefixSet_succ {d s : ℕ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) (seq : Fin s → n) {r : ℕ} (hr : r < s) :
    (neighborhood M (prefixSet seq (r + 1))).card + collisionCount M seq ⟨r, hr⟩ =
      (neighborhood M (prefixSet seq r)).card + d := by
  classical
  rw [prefixSet_succ_of_lt seq hr, neighborhood_insert, collisionCount_def, collisionSet_def]
  change (colNeighbors M (seq ⟨r, hr⟩) ∪ neighborhood M (prefixSet seq r)).card +
      (colNeighbors M (seq ⟨r, hr⟩) ∩ neighborhood M (prefixSet seq r)).card =
      (neighborhood M (prefixSet seq r)).card + d
  rw [Finset.card_union_add_card_inter, hM.card_colNeighbors (seq ⟨r, hr⟩), add_comm]

/-- Telescoping neighborhood-collision identity: for every prefix length $r \le s$,
$|\Gamma(S_r)| + \sum_{q < r} b_q = d r$. -/
theorem card_neighborhood_prefixSet_add_sum_collisionCount {d s : ℕ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) (seq : Fin s → n) {r : ℕ} (hr : r ≤ s) :
    (neighborhood M (prefixSet seq r)).card +
      ∑ q ∈ Finset.univ.filter (fun q : Fin s ↦ q.1 < r), collisionCount M seq q = d * r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr_lt : r < s := Nat.lt_of_succ_le hr
      have hfilter : Finset.univ.filter (fun q : Fin s ↦ q.1 < r + 1) =
          insert ⟨r, hr_lt⟩ (Finset.univ.filter (fun q : Fin s ↦ q.1 < r)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : ⟨r, hr_lt⟩ ∉ Finset.univ.filter (fun q : Fin s ↦ q.1 < r) := by simp
      rw [hfilter, Finset.sum_insert hnotMem]
      have hstep := card_neighborhood_prefixSet_succ hM seq hr_lt
      have hprev := ih (Nat.le_of_succ_le hr)
      linarith

/-- Prefix collision bound: if $M$ is an $(s_0, \varepsilon, d)$-expander and `seq : Fin s → n` is
an injective sequence of $s \le s_0$ columns, then for every prefix length $r \le s$,
$\sum_{q < r} b_q \le \varepsilon d r$. -/
theorem sum_collisionCount_prefix_le {s₀ d s : ℕ} {ε : ℝ} {M : Matrix m n ℝ}
    (hM : IsExpanderMask s₀ ε d M) {seq : Fin s → n} (hinj : Function.Injective seq)
    (hs : s ≤ s₀) {r : ℕ} (hr : r ≤ s) :
    (∑ q ∈ Finset.univ.filter (fun q : Fin s ↦ q.1 < r), (collisionCount M seq q : ℝ)) ≤
      ε * (d : ℝ) * (r : ℝ) := by
  have htel : ((neighborhood M (prefixSet seq r)).card : ℝ) +
      ∑ q ∈ Finset.univ.filter (fun q : Fin s ↦ q.1 < r), (collisionCount M seq q : ℝ) =
      (d : ℝ) * (r : ℝ) := by
    exact_mod_cast card_neighborhood_prefixSet_add_sum_collisionCount hM.isLeftRegularMask seq hr
  have hcard : (prefixSet seq r).card = r := card_prefixSet_of_injective hinj hr
  have hexp := hM.expansion_bound (S := prefixSet seq r) (by omega)
  rw [hcard] at hexp
  linarith

/-- Full-sequence prefix collision bound: for an injective sequence of $s \le s_0$ columns in an
$(s_0, \varepsilon, d)$-expander, $\sum_{q < s} b_q \le \varepsilon d s$. -/
theorem sum_collisionCount_le {s₀ d s : ℕ} {ε : ℝ} {M : Matrix m n ℝ}
    (hM : IsExpanderMask s₀ ε d M) {seq : Fin s → n} (hinj : Function.Injective seq)
    (hs : s ≤ s₀) :
    (∑ q : Fin s, (collisionCount M seq q : ℝ)) ≤ ε * (d : ℝ) * (s : ℝ) := by
  have h := sum_collisionCount_prefix_le hM hinj hs le_rfl
  have hfilter : Finset.univ.filter (fun q : Fin s ↦ q.1 < s) = Finset.univ := by
    ext q; simp
  rwa [hfilter] at h

private lemma sum_filter_lt_castSucc {s : ℕ} (b : Fin (s + 1) → ℝ) {r : ℕ} (hr : r ≤ s) :
    (∑ q ∈ Finset.univ.filter (fun q : Fin s ↦ q.1 < r), b q.castSucc) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (s + 1) ↦ q.1 < r), b q := by
  have hmap : (Finset.univ.filter (fun q : Fin s ↦ q.1 < r)).map
      ⟨Fin.castSucc, Fin.castSucc_injective s⟩ =
      Finset.univ.filter (fun q : Fin (s + 1) ↦ q.1 < r) := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun hq ↦ ?_⟩
    have hne : q ≠ Fin.last s := by
      intro heq; subst heq; simp only [Fin.val_last] at hq; omega
    exact ⟨q.castPred hne, by simpa using hq, Fin.castSucc_castPred q hne⟩
  rw [← hmap, Finset.sum_map]
  rfl

private lemma sum_mul_le_of_prefix_le :
    ∀ {s : ℕ} {b : Fin s → ℝ} {c : ℝ}
      (_hprefix : ∀ r ≤ s,
        (∑ q ∈ Finset.univ.filter (fun q : Fin s ↦ q.1 < r), b q) ≤ c * (r : ℝ))
      {a : Fin s → ℝ} (_hanti : Antitone a) (_ha : ∀ q : Fin s, 0 ≤ a q),
      (∑ q : Fin s, b q * a q) ≤ c * ∑ q : Fin s, a q
  | 0, _, _, _, _, _, _ => by simp
  | s + 1, b, c, hprefix, a, hanti, ha => by
      let a' : Fin s → ℝ := fun q ↦ a q.castSucc - a (Fin.last s)
      have hanti' : Antitone a' := fun i j hij ↦
        sub_le_sub_right (hanti (Fin.castSucc_le_castSucc_iff.mpr hij)) _
      have ha' : ∀ q : Fin s, 0 ≤ a' q := fun q ↦
        sub_nonneg.mpr (hanti (Fin.le_last q.castSucc))
      have hprefix' : ∀ r ≤ s,
          (∑ q ∈ Finset.univ.filter (fun q : Fin s ↦ q.1 < r), b q.castSucc) ≤ c * (r : ℝ) := by
        intro r hr
        rw [sum_filter_lt_castSucc b hr]
        exact hprefix r (hr.trans (Nat.le_succ s))
      have ih := sum_mul_le_of_prefix_le hprefix' hanti' ha'
      have hfull : (∑ q : Fin (s + 1), b q) ≤ c * ((s + 1 : ℕ) : ℝ) := by
        have h1 := hprefix (s + 1) le_rfl
        have hfilter : Finset.univ.filter (fun q : Fin (s + 1) ↦ q.1 < s + 1) = Finset.univ := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact q.2
        rwa [hfilter] at h1
      have hlast : (∑ q : Fin (s + 1), b q) * a (Fin.last s) ≤
          (c * ((s + 1 : ℕ) : ℝ)) * a (Fin.last s) :=
        mul_le_mul_of_nonneg_right hfull (ha (Fin.last s))
      have hL : (∑ q : Fin (s + 1), b q * a q) =
          (∑ q : Fin s, b q.castSucc * a' q) + (∑ q : Fin (s + 1), b q) * a (Fin.last s) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := b)]
        simp only [a', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      have hR : c * (∑ q : Fin (s + 1), a q) =
          c * (∑ q : Fin s, a' q) + (c * ((s + 1 : ℕ) : ℝ)) * a (Fin.last s) := by
        rw [Fin.sum_univ_castSucc]
        simp only [a', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      linarith

/-- Weighted collision bound via summation by parts: for any antitone nonnegative weight sequence
$a_1 \ge a_2 \ge \cdots \ge a_s \ge 0$ and any injective sequence of $s \le s_0$ columns in an
$(s_0, \varepsilon, d)$-expander, $\sum_{q=1}^s b_q a_q \le \varepsilon d \sum_{q=1}^s a_q$. -/
theorem weighted_collision_bound {s₀ d s : ℕ} {ε : ℝ} {M : Matrix m n ℝ}
    (hM : IsExpanderMask s₀ ε d M) {seq : Fin s → n} (hinj : Function.Injective seq)
    (hs : s ≤ s₀) {a : Fin s → ℝ} (hanti : Antitone a) (ha : ∀ q : Fin s, 0 ≤ a q) :
    (∑ q : Fin s, (collisionCount M seq q : ℝ) * a q) ≤ ε * (d : ℝ) * ∑ q : Fin s, a q :=
  sum_mul_le_of_prefix_le (fun _ hr ↦ sum_collisionCount_prefix_le hM hinj hs hr) hanti ha

end PrefixCollisions

/-! ### 3. Counting bound and active-support collision diagnostics -/

section CountingAndDiagnostics

variable {m n : Type*}

/-- Neighborhood packing bound: if $M \in \{0, 1\}^{m \times n}$ is a
$(2k, \varepsilon, d)$-expander with $2k \le |n|$, then $2 (1 - \varepsilon) d k \le |m|$. -/
theorem two_mul_one_sub_eps_mul_degree_mul_le_card [Fintype m] [Fintype n] {k d : ℕ} {ε : ℝ}
    {M : Matrix m n ℝ} (hM : IsExpanderMask (2 * k) ε d M) (hk : 2 * k ≤ Fintype.card n) :
    2 * (1 - ε) * (d : ℝ) * (k : ℝ) ≤ (Fintype.card m : ℝ) := by
  obtain ⟨S, -, hS_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (by simpa using hk)
  have hexp := hM.expansion_bound hS_card.le
  rw [hS_card, Nat.cast_mul, Nat.cast_ofNat] at hexp
  have hsub : ((neighborhood M S).card : ℝ) ≤ (Fintype.card m : ℝ) := by
    exact_mod_cast (neighborhood M S).card_le_univ
  linarith

/-- Normalized sparsity counting bound: if $M$ is a $(2k, \varepsilon, d)$-expander with
$2k \le |n|$, $|m| > 0$, and $k = \rho |m|$, then $2 (1 - \varepsilon) d \rho \le 1$. -/
theorem two_mul_one_sub_eps_mul_degree_mul_rho_le_one [Fintype m] [Fintype n] [Nonempty m]
    {k d : ℕ} {ε ρ : ℝ} {M : Matrix m n ℝ} (hM : IsExpanderMask (2 * k) ε d M)
    (hk : 2 * k ≤ Fintype.card n) (hρ : (k : ℝ) = ρ * (Fintype.card m : ℝ)) :
    2 * (1 - ε) * (d : ℝ) * ρ ≤ 1 := by
  have hm_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbound := two_mul_one_sub_eps_mul_degree_mul_le_card hM hk
  rw [hρ] at hbound
  have hmul : (2 * (1 - ε) * (d : ℝ) * ρ) * (Fintype.card m : ℝ) ≤ 1 * (Fintype.card m : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hmul hm_pos

/-- Active degree $\deg_i(S) = |\{j \in S : M_{i,j} = 1\}|$ of row $i \in m$ with respect to an
active feature support $S \subseteq n$. -/
noncomputable def rowActiveDegree (M : Matrix m n ℝ) (S : Finset n) (i : m) : ℕ := by
  classical exact (S.filter fun j ↦ M i j = 1).card

/-- Definitional unfolding of `rowActiveDegree`. -/
lemma rowActiveDegree_def (M : Matrix m n ℝ) (S : Finset n) (i : m) :
    rowActiveDegree M S i = (by classical exact (S.filter fun j ↦ M i j = 1).card) := by rfl

variable [Fintype m]

/-- Duplicate-edge count $\sum_{i \in m} \max(0, \deg_i(S) - 1)$ on an active support $S$. -/
noncomputable def duplicateEdgeCount (M : Matrix m n ℝ) (S : Finset n) : ℕ :=
  ∑ i : m, (rowActiveDegree M S i - 1)

/-- Definitional unfolding of `duplicateEdgeCount`. -/
lemma duplicateEdgeCount_def (M : Matrix m n ℝ) (S : Finset n) :
    duplicateEdgeCount M S = ∑ i : m, (rowActiveDegree M S i - 1) := by rfl

/-- Integer form showing `duplicateEdgeCount M S` agrees with
$\sum_i \max(0, \deg_i(S) - 1)$ in $\mathbb{Z}$. -/
theorem duplicateEdgeCount_coe_int (M : Matrix m n ℝ) (S : Finset n) :
    (duplicateEdgeCount M S : ℤ) = ∑ i : m, max 0 ((rowActiveDegree M S i : ℤ) - 1) := by
  rw [duplicateEdgeCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  omega

/-- Empirical expansion deficit $1 - |\Gamma(S)| / (d |S|)$ on an active feature support $S$. -/
noncomputable def empiricalExpansionDeficit (d : ℕ) (M : Matrix m n ℝ) (S : Finset n) : ℝ :=
  1 - ((neighborhood M S).card : ℝ) / ((d : ℝ) * (S.card : ℝ))

/-- Definitional unfolding of `empiricalExpansionDeficit`. -/
lemma empiricalExpansionDeficit_def (d : ℕ) (M : Matrix m n ℝ) (S : Finset n) :
    empiricalExpansionDeficit d M S =
      1 - ((neighborhood M S).card : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by rfl

/-- A row belongs to `neighborhood M S` iff its active degree on $S$ is strictly positive. -/
lemma mem_neighborhood_iff_rowActiveDegree_pos {M : Matrix m n ℝ} {S : Finset n} {i : m} :
    i ∈ neighborhood M S ↔ 0 < rowActiveDegree M S i := by
  classical
  rw [mem_neighborhood_iff, rowActiveDegree_def, Finset.card_pos, Finset.Nonempty]
  simp

/-- Double counting of incident active edges: for any left $d$-regular mask,
$\sum_{i \in m} \deg_i(S) = d |S|$. -/
theorem sum_rowActiveDegree_eq_degree_mul_card {d : ℕ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) (S : Finset n) :
    ∑ i : m, rowActiveDegree M S i = d * S.card := by
  classical
  have h1 : ∀ i : m, rowActiveDegree M S i = ∑ j ∈ S, if M i j = 1 then 1 else 0 := by
    intro i
    rw [rowActiveDegree_def, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ j ∈ S, ∑ i : m, (if M i j = 1 then 1 else 0)
    _ = ∑ j ∈ S, (colNeighbors M j).card := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [colNeighbors_def, Finset.card_filter]
    _ = ∑ _j ∈ S, d := Finset.sum_congr rfl fun j _ ↦ hM.card_colNeighbors j
    _ = d * S.card := by simp [mul_comm]

/-- Exact active-support edge conservation identity: for any left $d$-regular mask $M$ and subset
$S \subseteq n$, $|\Gamma(S)| + \sum_{i \in m} \max(0, \deg_i(S) - 1) = d |S|$. -/
theorem card_neighborhood_add_duplicateEdgeCount {d : ℕ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) (S : Finset n) :
    (neighborhood M S).card + duplicateEdgeCount M S = d * S.card := by
  classical
  have hrow : ∀ i : m,
      (if i ∈ neighborhood M S then 1 else 0) + (rowActiveDegree M S i - 1) =
        rowActiveDegree M S i := by
    intro i
    by_cases hi : i ∈ neighborhood M S
    · have hpos : 0 < rowActiveDegree M S i := mem_neighborhood_iff_rowActiveDegree_pos.mp hi
      simp [hi]
      omega
    · have h0 : rowActiveDegree M S i = 0 := by
        by_contra hne
        exact hi (mem_neighborhood_iff_rowActiveDegree_pos.mpr (Nat.pos_of_ne_zero hne))
      simp [hi, h0]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset m) = Finset.univ) fun i _ ↦ hrow i
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at hsum
  simpa only [duplicateEdgeCount_def, sum_rowActiveDegree_eq_degree_mul_card hM S,
    Nat.cast_id] using hsum

/-- Under any injective ordering `seq : Fin s → n` of $S$, `duplicateEdgeCount M S` equals the
prefix collision sum $\sum_{q < s} b_q$. -/
theorem duplicateEdgeCount_eq_sum_collisionCount {d s : ℕ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) {seq : Fin s → n} (hinj : Function.Injective seq) :
    duplicateEdgeCount M (prefixSet seq s) = ∑ q : Fin s, collisionCount M seq q := by
  have h1 := card_neighborhood_add_duplicateEdgeCount hM (prefixSet seq s)
  rw [card_prefixSet_of_injective hinj le_rfl] at h1
  have h2 := card_neighborhood_prefixSet_add_sum_collisionCount hM seq le_rfl
  have hfilter : Finset.univ.filter (fun q : Fin s ↦ q.1 < s) = Finset.univ := by
    ext q; simp
  rw [hfilter] at h2
  omega

/-- Ratio identity for `empiricalExpansionDeficit`: for a left $d$-regular mask with $d > 0$ and
nonempty $S$, $1 - |\Gamma(S)| / (d |S|) = \mathrm{duplicateEdgeCount}(M, S) / (d |S|)$, which is
bounded above by $\varepsilon$ whenever $M$ is an $(s_0, \varepsilon, d)$-expander and
$|S| \le s_0$. -/
theorem empiricalExpansionDeficit_eq_duplicateEdgeCount_div {d : ℕ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) (hd : 0 < d) {S : Finset n} (hS : S.Nonempty) :
    empiricalExpansionDeficit d M S =
      (duplicateEdgeCount M S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  have hden : (d : ℝ) * (S.card : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
      (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne')
  have hcons : ((neighborhood M S).card : ℝ) + (duplicateEdgeCount M S : ℝ) =
      (d : ℝ) * (S.card : ℝ) := by
    exact_mod_cast card_neighborhood_add_duplicateEdgeCount hM S
  rw [empiricalExpansionDeficit_def]
  field_simp [hden]
  linarith

/-- On an $(s_0, \varepsilon, d)$-expander with $d > 0$, any nonempty active support $S$ with
$|S| \le s_0$ satisfies `empiricalExpansionDeficit d M S ≤ ε`. -/
theorem empiricalExpansionDeficit_le_of_isExpanderMask {s₀ d : ℕ} {ε : ℝ} {M : Matrix m n ℝ}
    (hM : IsExpanderMask s₀ ε d M) (hd : 0 < d) {S : Finset n} (hSne : S.Nonempty)
    (hS : S.card ≤ s₀) :
    empiricalExpansionDeficit d M S ≤ ε := by
  have hden_pos : 0 < (d : ℝ) * (S.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr (Finset.card_pos.mpr hSne))
  rw [empiricalExpansionDeficit_def]
  have hexp := hM.expansion_bound hS
  have hdiv : 1 - ε ≤ ((neighborhood M S).card : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  linarith

end CountingAndDiagnostics

/-! ### 4. Clustered-sparse control masks and non-expansion lower bound -/

section ClusteredSparseControl

variable {m n : Type*}

/-- If every column $j \in S$ of a nonempty set $S$ has the same neighborhood $B$, then
`neighborhood M S = B`. -/
theorem neighborhood_eq_of_forall_colNeighbors_eq [Fintype m] {M : Matrix m n ℝ} {S : Finset n}
    (hS : S.Nonempty) {B : Finset m} (hcol : ∀ j ∈ S, colNeighbors M j = B) :
    neighborhood M S = B := by
  ext i
  simp only [mem_neighborhood_iff]
  constructor
  · rintro ⟨j, hjS, hij⟩
    rw [← hcol j hjS, mem_colNeighbors_iff]
    exact hij
  · intro hiB
    obtain ⟨j₀, hj₀⟩ := hS
    refine ⟨j₀, hj₀, ?_⟩
    rw [← mem_colNeighbors_iff, hcol j₀ hj₀]
    exact hiB

/-- If a nonempty subset $S$ of $|S| \le s$ columns lies inside a single block $B$ of cardinality
$d$ ($d > 0$), then the empirical expansion deficit equals $1 - 1/|S|$ and $M$ fails
$(s, \varepsilon, d)$-expansion for every $\varepsilon < 1 - 1/|S|$. -/
theorem clustered_block_not_isExpanderMask [Fintype m] {s d : ℕ} {ε : ℝ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) (hd : 0 < d) {S : Finset n} (hSne : S.Nonempty)
    (hS : S.card ≤ s) {B : Finset m} (hcol : ∀ j ∈ S, colNeighbors M j = B)
    (hε : ε < 1 - 1 / (S.card : ℝ)) :
    empiricalExpansionDeficit d M S = 1 - 1 / (S.card : ℝ) ∧ ¬ IsExpanderMask s ε d M := by
  obtain ⟨j₀, hj₀⟩ := hSne
  have hB_card : B.card = d := by
    rw [← hcol j₀ hj₀, hM.card_colNeighbors j₀]
  have hN_card : (neighborhood M S).card = d := by
    rw [neighborhood_eq_of_forall_colNeighbors_eq ⟨j₀, hj₀⟩ hcol, hB_card]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdef : empiricalExpansionDeficit d M S = 1 - 1 / (S.card : ℝ) := by
    rw [empiricalExpansionDeficit_def, hN_card]
    field_simp [hd_pos.ne', hS_pos.ne']
  refine ⟨hdef, fun hexp ↦ ?_⟩
  have hle := empiricalExpansionDeficit_le_of_isExpanderMask hexp hd ⟨j₀, hj₀⟩ hS
  linarith

/-- Block-clustered binary mask assigning each feature column `j : n` to a fixed row block
`block (g j) ⊆ m`. -/
noncomputable def blockClusteredMask {α : Type*} (block : α → Finset m) (g : n → α) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ by classical exact if i ∈ block (g j) then 1 else 0

/-- Definitional unfolding of `blockClusteredMask`. -/
lemma blockClusteredMask_def {α : Type*} (block : α → Finset m) (g : n → α) :
    blockClusteredMask block g =
      Matrix.of (fun i j ↦ by classical exact if i ∈ block (g j) then 1 else 0) := by rfl

@[simp, grind =] lemma blockClusteredMask_apply {α : Type*} (block : α → Finset m) (g : n → α)
    (i : m) (j : n) :
    blockClusteredMask block g i j = by classical exact if i ∈ block (g j) then 1 else 0 := by
  rfl

/-- Every block-clustered mask with $d$-element blocks is left $d$-regular. -/
theorem isLeftRegularMask_blockClusteredMask [Fintype m] {α : Type*} {d : ℕ}
    (block : α → Finset m) (hblock : ∀ a, (block a).card = d) (g : n → α) :
    IsLeftRegularMask d (blockClusteredMask block g) := by
  classical
  refine isLeftRegularMask_iff.mpr ⟨isBinaryMask_iff.mpr fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [blockClusteredMask_apply]
    split_ifs <;> simp
  · have hcol : colNeighbors (blockClusteredMask block g) j = block (g j) := by
      ext i
      simp only [mem_colNeighbors_iff, blockClusteredMask_apply]
      split_ifs with hi <;> simp [hi]
    rw [hcol]
    exact hblock (g j)

/-- Pigeonhole refutation for block-clustered masks: if `(s - 1) * |α| < |n|` with $s \ge 1$, then
some size-$s$ subset of columns shares the same block and breaks $(s, \varepsilon, d)$-expansion
for all $\varepsilon < 1 - 1/s$. -/
theorem blockClusteredMask_not_isExpanderMask [Fintype m] [Fintype n] {α : Type*} [Fintype α]
    {d s : ℕ} {ε : ℝ} (block : α → Finset m) (hblock : ∀ a, (block a).card = d)
    (g : n → α) (hd : 0 < d) (hs : 1 ≤ s) (hpig : (s - 1) * Fintype.card α < Fintype.card n)
    (hε : ε < 1 - 1 / (s : ℝ)) :
    ¬ IsExpanderMask s ε d (blockClusteredMask block g) := by
  classical
  have hsum_gt : ∑ _a : α, (s - 1) < ∑ a : α, (Finset.univ.filter fun j : n ↦ g j = a).card := by
    have hpart : ∑ a : α, (Finset.univ.filter fun j : n ↦ g j = a).card = Fintype.card n := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext j
        simp
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun j _ ha hb ↦ hab (ha.symm.trans hb)
    rw [hpart, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    exact hpig
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_lt_of_sum_lt hsum_gt
  let fiber : Finset n := Finset.univ.filter fun j : n ↦ g j = a₀
  have hfiber_le : s ≤ fiber.card := by
    change s ≤ (Finset.univ.filter fun j : n ↦ g j = a₀).card
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hfiber_le
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcol : ∀ j ∈ S, colNeighbors (blockClusteredMask block g) j = block a₀ := by
    intro j hj
    have hgj : g j = a₀ := (Finset.mem_filter.mp (hS_sub hj)).2
    ext i
    simp only [mem_colNeighbors_iff, blockClusteredMask_apply, hgj]
    split_ifs with hi <;> simp [hi]
  have hreg := isLeftRegularMask_blockClusteredMask block hblock g
  have hε_S : ε < 1 - 1 / (S.card : ℝ) := by simpa [hS_card] using hε
  exact (clustered_block_not_isExpanderMask hreg hd hS_ne hS_card.le hcol hε_S).2

end ClusteredSparseControl

end Papers.arxiv_2607_01799
