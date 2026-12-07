# Hardness and Tractability of $T_{h+1}$-Free Edge Deletion (`arXiv:2602.00644`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all theorems, lemmas, and corollaries in
*"Hardness and Tractability of $T_{h+1}$-Free Edge Deletion"* (`arXiv:2602.00644v1`,
`sn-article.tex`).

## Source & Attribution

- **Title**: *Hardness and Tractability of T_{h+1}-Free Edge Deletion*
- **Author(s)**: Ajinkya Gaikwad, Soumen Maity, Leeja R
- **Copyright**: Copyright © 2026 Ajinkya Gaikwad, Soumen Maity, Leeja R (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00644 (`arXiv:2602.00644v1`); DOI: https://doi.org/10.1016/j.tcs.2026.116312
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Theorem Mapping

All declarations live in `namespace Papers.arxiv_2602_00644` and are publicly exported from
`Papers/arxiv_2602_00644/Umbrella.lean`.

| Paper Result | Lean Declaration(s) | Module |
|---|---|---|
| Problem definition & tree-free equivalence | `HasTFreeEdgeDeletion`, `hasBoundedComponents_iff_no_tree_copy`, `hasTFreeEdgeDeletion_iff_min_le` | `Papers/arxiv_2602_00644/Defs.lean` |
| Structural parameters & Figure 1 hierarchy | `IsTwinCover`, `clusterVertexDeletionNumber_le_twinCoverNumber`, `clusterVertexDeletionNumber_le_vdc`, `IsStarForest.hasTreedepthLe_two` | `Papers/arxiv_2602_00644/Defs.lean` |
| **Theorem 1**: W[1]-hardness by modulator to $\mathcal{F}$ | `unaryBinPacking_iff_hasTFreeEdgeDeletion`, `binPackGraph_isModulator`, `binPackGraph_distanceToClass_le`, `card_binPackVertex` | `Papers/arxiv_2602_00644/Hardness.lean` |
| **Corollary 2**: W[1]-hardness for distance to cliques, paths, stars, and twin cover number | `binPackGraph_cliques_cvd_le`, `binPackGraph_paths_distance_le`, `binPackGraph_stars_distance_le`, `binPackGraph_cliques_isTwinCover`, `binPackGraph_cliques_twinCoverNumber_le` | `Papers/arxiv_2602_00644/Hardness.lean` |
| **Corollary 3**: W[1]-hardness for treedepth, cluster vertex deletion number, and modular width | `binPackGraph_stars_treedepth_le`, `binPackGraph_cliques_cvd_le`, `binPackGraph_cliques_modularWidth_le` | `Papers/arxiv_2602_00644/Hardness.lean` |
| **Lemma 4**: At most one component of size $< h$ in $C'$ | `lemma4_at_most_one_small_component`, `lemma4_exists_size_h_component` | `Papers/arxiv_2602_00644/ClusterDeletion.lean` |
| **Lemma 5**: Safeness of Reduction Rule 1 | `lemma5_reductionRule1_safe` | `Papers/arxiv_2602_00644/ClusterDeletion.lean` |
| **Theorem 6**: FPT in `cvd + h` via bounded pathwidth | `theorem6_reduced_component_card_le`, `theorem6_pathwidth_le`, `theorem6_dp_state_card` | `Papers/arxiv_2602_00644/ClusterDeletion.lean` |
| **Theorem 7**: FPT in `vdc` via IQP | `theorem7_reduced_vertex_bound`, `theorem7_claim1_balanced_partition`, `theorem7_claim2_part_count_bound`, `theorem7_claim3_iqp_to_solution`, `theorem7_claim3_partition_to_iqp`, `theorem7_iqp_characterization`, `theorem7_iqp_numVars_le`, `theorem7_iqp_guess_count_le` | `Papers/arxiv_2602_00644/CliqueModulatorIQP.lean` |
| **Theorem 9**: FPT in `nd + h` via ILP | `theorem9_ilp_to_solution`, `theorem9_solution_to_ilp`, `theorem9_ilp_characterization`, `theorem9_type_count_le`, `theorem9_var_bound`, `theorem9_objective_bound`, `theorem9_neighborhoodDiversity_ilp` | `Papers/arxiv_2602_00644/NeighborhoodDiversityILP.lean` |
| Kernelization ($2kh$ vertices, $2kh^2 + k$ edges) | `kernel_equiv`, `kernel_card_le`, `kernel_edge_card_le` | `Papers/arxiv_2602_00644/ApproxAndDAG.lean` |
| **Theorem 10**: $(4k, h)$-bicriteria FPT approximation | `exists_balanced_cut_of_yes`, `exactCutOracle_valid`, `theorem10_sound`, `theorem10_complete` | `Papers/arxiv_2602_00644/ApproxAndDAG.lean` |
| **Theorem 11**: W[2]-hardness on DAGs | `dagRedGraph_acyclic`, `dagRedGraph_card_le`, `theorem11_hittingSet_iff_dagArcDeletion` | `Papers/arxiv_2602_00644/ApproxAndDAG.lean` |
| **Theorem 12**: NP-completeness on split graphs | `splitRedGraph_isSplitPartition`, `splitRedGraph_isSplit`, `theorem12_unaryBinPacking_iff_split` | `Papers/arxiv_2602_00644/SplitGraphs.lean` |
| **Corollary 13**: NP-completeness on chordal graphs | `corollary13_splitRedGraph_isChordal`, `theorem12_unaryBinPacking_iff_split` | `Papers/arxiv_2602_00644/SplitGraphs.lean` |
| **Theorem 14**: FPT on split graphs parameterized by $k$ | `split_clique_stays_connected`, `split_case1_no_of_lt`, `split_case1_iff_subset`, `split_case1_greedy_iff`, `theorem14_split_case2_characterization`, `theorem14_split_case2_coloring_card_le` | `Papers/arxiv_2602_00644/SplitGraphsFPT.lean` |
| Interval graphs & nice clique path decompositions | `IsIntervalGraph`, `IsCliquePathDecomposition`, `IsNiceCliquePathDecomposition`, `IsIntervalGraph.exists_isNiceCliquePathDecomposition` | `Papers/arxiv_2602_00644/IntervalGraph.lean` |
| **Lemma 15**: At most one component of size $> k+1$ crossing a bag | `lemma15_interval_at_most_one_large`, `lemma15_not_both_gt_k_add_one` | `Papers/arxiv_2602_00644/IntervalGraphsDP.lean` |
| **Theorem 16**: FPT on interval graphs parameterized by $k$ | `theorem16_small_h_kernel_card`, `theorem16_small_h_kernel_edges`, `intervalDP_sound`, `intervalDP_complete`, `theorem16_dp_iff_hasTFreeEdgeDeletion`, `theorem16_pruning_sound`, `theorem16_pruned_card_large_bag`, `theorem16_pruned_card_small_bag` | `Papers/arxiv_2602_00644/IntervalGraphsDP.lean`, `Papers/arxiv_2602_00644/IntervalGraphsFPT.lean` |
| Concrete finite-graph non-vacuity witnesses | `witness_unaryBinPacking_theorems1_and_12`, `witness_theorem11_dag`, `witness_interval_and_approx`, `witness_split_and_iqp` | `Papers/arxiv_2602_00644/Umbrella.lean` |

## Upstream Library Reuse

- `PaperLib.Combinatorics.GraphMinor.Treewidth`
- `PaperLib.Combinatorics.SimpleGraph.Chordal.Defs`, `JunctionTree`, `Perfection`
- `PaperLib.Combinatorics.StructuralDecomposition.ModularWidth`, `NeighborhoodDiversity`,
  `Pathwidth`, `Split`, `Twin`
- `Mathlib.Combinatorics.SimpleGraph.*` and `Mathlib.Combinatorics.Digraph.Basic`

## Formalization Notes

1. **Lemma 15 sharpening (`IntervalGraphsDP.lean`)**: The paper states Lemma 15 for an interval
   graph with clique path decomposition and an optimal deletion set of size at most $k$, concluding
   that at most one connected component intersecting a bag $B_i$ can have size strictly exceeding
   $k+1$ (with the proof counting at least $k+1$ deleted edges between two components of size
   $\ge k+2$). Our formal proof (`lemma15_interval_at_most_one_large`) establishes the slightly
   tighter bound for any deletion set $F$ of size at most $k$: the smaller of any two distinct
   components intersecting a bag has size at most $k$ (since each vertex of the smaller component
   that lies in the bag or connects to the bag forces a disjoint deleted edge, or yields a clique
   cut of size $\ge k+1$), from which `lemma15_not_both_gt_k_add_one` follows immediately.
2. **Theorem 16 DP Introduce Case 2 & component-faithful completeness (`IntervalGraphsDP.lean`,
   `IntervalGraphsFPT.lean`)**: In the Introduce step when the newly introduced vertex $v$ forms a
   singleton block $P_q = \{v\}$ in the current bag $S$, its component in the prefix graph
   $G_i \setminus F_i$ is $\{v\}$ of size $1$; we make this condition $\alpha(\{v\}) = 1$ explicit
   in `IntervalDPFeasible`. In the completeness proof (`intervalDP_complete`), given any feasible
   deletion set $F$ of size $\le k$, we first pass to the component-faithful subset
   $F' \subseteq F$ that deletes precisely the edges of $G$ whose endpoints lie in different
   connected components of $G \setminus F$. This preserves every connected component of
   $G \setminus F$ and satisfies $|F'| \le |F| \le k$, ensuring that the edge count in the
   Introduce transition matches $|S| - |P_q|$ with exact equality rather than inequality.
3. **Non-degeneracy hypotheses in reductions (`ApproxAndDAG.lean`, `SplitGraphs.lean`)**: In
   Theorem 11 (`theorem11_hittingSet_iff_dagArcDeletion`) and Theorem 12
   (`theorem12_unaryBinPacking_iff_split`), we explicitly record the natural non-degeneracy
   hypotheses $2 \le n$ (and nonempty sets in `HittingSetInstance`, validity in
   `UnaryBinPackingInstance`). Both hypotheses are satisfied by non-trivial instances, as
   witnessed by `witness_unaryBinPacking_theorems1_and_12` and `witness_theorem11_dag` in
   `Papers/arxiv_2602_00644/Umbrella.lean`.
4. **Algorithmic complexity bounds**: As standard in pure Lean 4 formalizations without a
   machine-step cost model, FPT results (Theorems 6, 7, 9, 10, 14, and 16) are formalized as exact
   mathematical equivalences (soundness and completeness of the kernel, DP, ILP, IQP, or greedy
   characterization) paired with explicit quantitative bounds on the reduced instance size,
   variable/guess counts, or pruned DP state space (`theorem6_dp_state_card`,
   `theorem7_iqp_numVars_le`, `theorem7_iqp_guess_count_le`, `theorem9_type_count_le`,
   `theorem14_split_case2_coloring_card_le`, `theorem16_pruned_card_large_bag`,
   `theorem16_pruned_card_small_bag`).
5. **Source scope**: In `sn-article.tex`, `\end{document}` occurs
   at line 1427; uncompiled draft text after `\end{document}` is excluded from the formalization.
