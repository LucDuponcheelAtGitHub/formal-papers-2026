# Lean 4 Formalization of `arXiv:2603.07501`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Xinyu Hu, Jiang
Zhou, and Changjiang Bu, *"Spectral bounds for the independence number of graphs and even uniform
hypergraphs"*
(`Unified_bounds_for_the_independence_number_of_graphs.tex`).

- **Umbrella target**: `Papers.arxiv_2603_07501` (`Papers/arxiv_2603_07501.lean`)
- **Namespace**: `Papers.arxiv_2603_07501`
- **Layer 3 (`PaperLib`) reusable theory added**:
  - `PaperLib.LinearAlgebra.Matrix.GroupInverse` (+ `PaperLib/LinearAlgebra/Matrix`)
  - `PaperLib.Combinatorics.SpectralGraph.ShannonCapacity` (+ `PaperLib/Combinatorics/SpectralGraph/ShannonCapacity`)
  - `PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep` (+ `PaperLib/Combinatorics/Hypergraph`)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
- **Formalization notes**: None (see `## Formalization Notes`)

## Source & Attribution

- **Title**: *Spectral bounds for the independence number of graphs and even uniform hypergraphs*
- **Author(s)**: Xinyu Hu, Jiang Zhou, Changjiang Bu
- **Source**: [https://arxiv.org/abs/2603.07501](https://arxiv.org/abs/2603.07501) (latest arXiv record: [`arXiv:2603.07501v1`](https://arxiv.org/abs/2603.07501v1), 2026-03-08)
- **Copyright**: Copyright © 2026 Xinyu Hu, Jiang Zhou, Changjiang Bu (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2603_07501.lean` and `Papers/arxiv_2603_07501/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Section-to-Module Correspondence

| Paper Source Item (`Unified_bounds_for_the_independence_number_of_graphs.tex`) | Module (`Papers/arxiv_2603_07501/...`) | Key Declarations (`Papers.arxiv_2603_07501.*`) |
| --- | --- | --- |
| §1 Theorem 1.1 | `HypergraphBounds.lean` | `regular_graph_hoffman_from_theorem_t` |
| §1 Theorem 1.2 (lines 120–125) | `JoinComparison.lean` | `haemersRatioBound`, `haemersRatioBound_def`, `indepNum_le_haemersRatioBound` |
| §1 Theorem 1.3 (lines 127–132) | `JoinComparison.lean` | `laplacianRatioBound`, `laplacianRatioBound_def`, `indepNum_le_laplacianRatioBound` |
| §2 Lemma 2.1 (line 153) | `Preliminaries.lean` | `lovasz_sandwich` |
| §2 Group inverse characterization, rank criterion, uniqueness (line 160) | `Preliminaries.lean` | `groupInverse_iff`, `isGroupInvertible_iff_rank_eq_rank_sq`, `eq_of_groupInverse` |
| §2 Lemma 2.2 (lines 161–171) | `Preliminaries.lean` | `LovaszGroupFeasible`, `lovaszGroupObj`, `lovaszGroupObjSet`, `lovaszTheta_le_lovaszGroupObj`, `exists_lovaszGroupFeasible_eq_lovaszTheta`, `isLeast_lovaszGroupObjSet`, `indepNum_le_sInf_lovaszGroupObjSet_eq_lovaszTheta` |
| §3 Theorem 3.1 (lines 200–209) | `HypergraphBounds.lean` | `even_hypergraph_tIndepNum_le`, `even_hypergraph_tIndepNum_eq_iff` |
| §3 Example 3.2 (lines 256–258) | `HypergraphBounds.lean` | `regular_even_odd_bipartite_hypergraph_realization` |
| §3 Corollary 3.3 (lines 260–267) | `HypergraphBounds.lean` | `even_hypergraph_tIndepNum_one_le`, `even_hypergraph_tIndepNum_one_eq_iff` |
| §3 Remark 1 & order-`2` graph bridges (lines 269–271) | `HypergraphBounds.lean` | `incEdgeFinset_toUniformHypergraph_two`, `degree_toUniformHypergraph_two`, `size_toUniformHypergraph_two`, `minDegree_toUniformHypergraph_two`, `ncard_incEdges_hit_toUniformHypergraph_two`, `regular_graph_hoffman_from_theorem_t` |
| §3 Signed adjacency tensor Theorem 3.4 (lines 278–284) | `HypergraphBounds.lean` | `even_hypergraph_signed_adjTensor_tIndepNum_le` |
| §4 Corollary 4.1 (lines 319–323) | `LovaszBounds.lean` | `graph_indepNum_le_ratio_bound`, `graph_indepNum_eq_ratio_bound_iff` |
| §4 Theorem 4.2 (lines 329–338) | `LovaszBounds.lean` | `indepNum_shannonCapacity_lovaszTheta_eq_of_isIndepSet` |
| §4 Example 4.3 (pendant-vertex graph, lines 359–374) | `LovaszBounds.lean` | `pendantGraph`, `pendantVertices`, `posSemidef_pendantGraph_adjMatrix_add_smul_one`, `pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq`, `pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq_fin` |
| §4 Theorem 4.4 (lines 380–391) | `LovaszBounds.lean`, `JoinComparison.lean` | `indepNum_le_lovaszTheta_le_ratio_bound`, `lovaszRatioBound`, `lovaszRatioBound_def`, `lovaszTheta_le_lovaszRatioBound`, `indepNum_and_lovaszTheta_le_lovaszRatioBound` |
| §4 Example 4.5 (join-graph bound comparison, lines 393–434) | `JoinComparison.lean` | `lovaszRatioBound`, `haemersRatioBound`, `laplacianRatioBound`, `betaOne`, `betaTwo`, `betaThree`, `lapEigenvalues₀_zero_join`, `adjEigenvalues₀_zero_join_of_regular`, `adjEigenvalues₀_last_join_of_regular`, `join_ratio_bounds_strict_chain`, `join_ratio_bounds_strict_chain_uniform`, `cycleGraph_six_join_top_fin_two_strict_chain` |

## Formalization Notes

None.
