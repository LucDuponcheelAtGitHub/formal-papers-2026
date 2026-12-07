# A Note on the Submonoids of the Tied-Symmetric Monoid Containing the Symmetric Group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 of Diego Arcis, *"A note on the submonoids of the tied-symmetric monoid containing the symmetric group"* (`arXiv:2607.03727v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A note on the submonoids of the tied-symmetric monoid containing the symmetric group*
- **Author**: Diego Arcis
- **e-Print**: `arXiv:2607.03727v1` (<https://arxiv.org/abs/2607.03727>)
- **Copyright**: Original paper copyright (c) 2026 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranties**: Provided without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Adaptation notice**: Adapted (AI-generated Lean 4 formalization) from the LaTeX source above; mathematical statements and proofs are translated and formalized in Lean 4. No endorsement by the original author is implied.

## Overview & Scope

For each integer $n \ge 0$, the tied-symmetric monoid $T\mathfrak{S}_n = \mathcal{P}_n \rtimes \mathfrak{S}_n$ is the semidirect product of the join-semilattice monoid $\mathcal{P}_n$ of set partitions of $\{0, \dots, n-1\}$ by the symmetric group $\mathfrak{S}_n$. This formalization covers all definitions, structural propositions, lemmas, main theorems, corollaries, and concrete $n = 3, 4$ examples in `arXiv:2607.03727v1` unconditionally under standard Lean axioms.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2607_03727.lean`](Papers/arxiv_2607_03727/) | Root module re-exporting all formalization modules |
| [`Papers/arxiv_2607_03727/Defs.lean`](Papers/arxiv_2607_03727/Defs.lean) | $T\mathfrak{S}_n = \mathcal{P}_n \rtimes \mathfrak{S}_n$, simple transpositions $s_1, \dots, s_{n-1}$, block-size types $\|e\| \in \mathrm{Par}_n$, $\mathrm{Par}_n^*$, $\mathcal{J}$-classes $J_\lambda$, product order $\preceq$, and $\varsigma(\lambda)$ |
| [`Papers/arxiv_2607_03727/PartitionOrder.lean`](Papers/arxiv_2607_03727/PartitionOrder.lean) | Characterization of $\lambda \preceq \lambda'$ via coarsening and $\varsigma(\lambda) \le \varsigma(\lambda')$, and partial order on $\mathrm{Par}_n$ and $\mathrm{Par}_n^*$ |
| [`Papers/arxiv_2607_03727/StructureAndUnion.lean`](Papers/arxiv_2607_03727/StructureAndUnion.lean) | Propositions 2.1–2.3, Lemmas 2.4–2.5, Theorem 1.1 (distributive lattice), and Corollary 2.6 |
| [`Papers/arxiv_2607_03727/GeneratorsAndExamples.lean`](Papers/arxiv_2607_03727/GeneratorsAndExamples.lean) | Corollary 2.7 (down-set and antichain order isomorphisms), Theorem 1.2 (minimal generating sets), Corollary 2.8, and Figures 0–3 on $T\mathfrak{S}_3$ and $T\mathfrak{S}_4$ |

## Source-to-Lean Correspondence

| Source Reference | Lean Declaration(s) |
|:--- |:--- |
| Section 1: $T\mathfrak{S}_n$, $\mathfrak{S}_n$, $\mathcal{P}_n$, $s_i$, $\|e\|$, $\preceq$, $\mathrm{Par}_n^*$ | `PartitionMonoid`, `TiedSymmetricMonoid`, `simpleTransposition`, `subgroupClosure_range_simpleTransposition`, `partitionType`, `ProperPartition`, `PartitionProdLE` |
| Section 1, Theorem 1.1 | `unionSymContainingSubmonoid`, `instDistribLatticeSymContainingSubmonoid` |
| Section 1, Theorem 1.2 | `submonoid_eq_closure_simpleTranspositions_union_antichain`, `submonoid_eq_closure_simpleTranspositions_union_fin_antichain` |
| Section 2, Proposition 2.1 | `partitionSubmonoidOf_smul_mem`, `submonoidSemidirectEquiv` |
| Section 2, Proposition 2.2 | `star_mem_submonoid`, `submonoidInverseMonoid` |
| Section 2, Proposition 2.3 | `greenJ_iff_partitionType_eq`, `jClass_eq_doubleCoset`, `jClass_eq_greenJClass` |
| Section 2, Lemma 2.4 | `jClass_subset_of_not_disjoint`, `submonoid_eq_biUnion_jClass` |
| Section 2, Equation  | `minNonOnePart`, `partitionProdLE_iff_isCoarser_and_minNonOnePart`, `instPartialOrderPartition`, `instPartialOrderProperPartition` |
| Section 2, Lemma 2.5 | `symGenByPartition`, `mem_symGenByPartition_iff_partitionProdLE`, `symGenByPartition_eq_symSubmonoid_union_biUnion_jClass` |
| Section 2, Corollary 2.6 | `partitionSubmonoidOf_union_eq`, `unionSymContainingSubmonoidSemidirectEquiv` |
| Section 2, Corollary 2.7 | `downsetOfSymContainingSubmonoid`, `symContainingSubmonoidOfDownset`, `downsetOrderIsoSymContainingSubmonoid` |
| Subsection 2.2, antichain bijection | `antichainOrderIsoSymContainingSubmonoid` |
| Section 2, Corollary 2.8 | `partitionSubmonoidOf_eq_closure_perm_orbit`, `map_partitionSubmonoidOf_eq_closure_conj` |
| Figures 0–3 (–) | `figureZero_commutation_finFour`, `card_tiedSymmetricMonoid_three`, `properPartitionFour_poset_relations`, `indiscretePartitionFour_central_and_card` |
