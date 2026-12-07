# Conflict-Free Chromatic Index of Bipartite Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuxin Jin and Yuping Gao, *"Conflict-free chromatic index of bipartite graphs"* (`arXiv:2604.24183v1`).

## Source & Attribution

- **Title**: *Conflict-free chromatic index of bipartite graphs*
- **Author(s)**: Yuxin Jin, Yuping Gao
- **Copyright**: Copyright © 2026 Yuxin Jin, Yuping Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.24183 (`arXiv:2604.24183v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, intermediate lemma, theorem, corollary, conjecture resolution, and tightness observation in `arXiv:2604.24183v1` is formalized on canonical Mathlib `SimpleGraph` carriers inside `namespace Papers.arxiv_2604_24183` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no unproved assumptions or conditional conjecture hypotheses. Problem 1.8, cited in the paper as an open structural characterization problem for trees with $\chi'_{\mathrm{CF}}(T) = 3$, is accompanied by the complementary edge-subset negation criterion deduced from Theorem 1.9 and $\chi'_{\mathrm{CF}}(T) \le 3$, together with an explicit 8-vertex tree achieving $\chi'_{\mathrm{CF}}(T) = 3$.

The reusable foundations for closed edge neighborhoods, conflict-free edge colorings ($\chi'_{\mathrm{CF}}(G)$), subgraph/partial conflict-free edge colorings ($\chi'_{\mathrm{sCF}}(G)$), exact cycle evaluations ($\chi'_{\mathrm{CF}}(C_n) = 2$ for $n \ge 3$), and recursive dyadic halving on complete graphs ($\chi'_{\mathrm{CF}}(K_n) \le \lceil \log_2(n - 1) \rceil + 1$ for $n \ge 2$) are developed in `PaperLib.Combinatorics.EdgeColoring.{ConflictFree,SubgraphConflictFree,ConflictFreeBounds}`.

## Module & Theorem Map

| Module | Main Lean declarations | Source correspondence (`arxiv.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_24183/Defs.lean` | `IsYDominating`, `IsMinimalYDominating`, `privateNeighborSet`, `isMinimalYDominating_iff_forall_privateNeighborSet_nonempty`, `privateNeighborSet_pairwise_disjoint`, `exists_isMatching_induce_privateNeighborSet`, `lem_private_neighbor` | Subsection 2.1, Lemma 2.1 (parts (i)–(iii)) |
| `Papers/arxiv_2604_24183/BipartiteBounds.lean` | `lem_basic_relation`, `isSubgraphConflictFreeEdgeColorable_two_of_isBipartite`, `thm_bipartite`, `conj_bipartite`, `thm_general_bound` | Conjecture 1.1, Lemma 1.2, Theorem 1.3 and Subsection 2.2, Theorem 1.4 and Subsection 2.3 |
| `Papers/arxiv_2604_24183/DeltaBound.lean` | `lem_complete_delta`, `lem_cycle`, `thm_Delta`, `thm_general_bound_logb`, `thm_Delta_logb`, `conflictFreeChromaticIndex_completeBipartiteGraph`, `subgraphConflictFreeChromaticIndex_completeBipartiteGraph`, `completeBipartiteGraph_fin_three_tightness` | Corollary 1.5, Lemma 1.6, Lemma 1.7, and $K_{n,m}$ ($\min\{n, m\} \ge 3$) tightness remarks |
| `Papers/arxiv_2604_24183/TreeCharacterization.lean` | `edgeSubsetDegree`, `conflictFreeChromaticIndex_le_three_of_isTree`, `thm_tree`, `thm_tree_fromEdgeSet`, `conflictFreeChromaticIndex_eq_three_iff_of_isTree`, `conflictFreeChromaticIndex_pathGraph_four`, `conflictFreeChromaticIndex_subdividedStarWithLeaf` | Problem 1.8, Theorem 1.9 (conditions (i) and (ii)), and Section 3 |
