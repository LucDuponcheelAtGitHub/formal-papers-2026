# A Coarse Block-Cut Tree Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.07111v1` (*A coarse block-cut tree theorem* by Júlia Baligács,
Václav Blažej, Jadwiga Czyżewska, Michał Pilipczuk, and Evangelos Protopapas).

## Formalization Notes

- **Implicit nonemptiness and `d = 0` refinement in Theorem 2 (`thm_Menger`)**: The source statement
  of Theorem 2 asserts the existence of a vertex $w \in V(G)$ whose radius-$129d$ ball intersects
  every $S$–$T$ path. Because the empty graph has no vertices, `thm_Menger` (along with
  `thm_Menger_edistToSet` and `thm_Menger_distinct_paths`) makes the implicit nonemptiness convention
  explicit via `[Nonempty V]`. In addition, `thm_Menger_distinct_paths` records the `d = 0`
  refinement where the hypothesis asks for two distinct $S$–$T$ paths at pairwise distance at least
  $d$.
- **Arbitrary connected graphs and finite counterparts**: Although Section 2 of the paper adopts a
  standing finiteness convention, the structural results (`obs_parent_block`,
  `obs_path_to_descendants`, `obs_valid_decomposition`, `lem_S_close`, `lem_path_to_root`,
  `thm_block_cut_tree`, `cut_flow_duality`, `cor_block_cut_tree_dual`) are formalized for arbitrary
  connected graphs using `ℕ∞`-valued distances (`edist`, `weakEdiam`), with finite-graph `ℕ`-metric
  counterparts provided in `thm_block_cut_tree_finite` and `cor_block_cut_tree_dual_finite`.
- **Cut–flow duality proof detail (Lemma 4)**: In `cut_flow_duality_backward`, the strict path
  separation $\mathrm{dist}_G(P_1, P_2) > d$ is handled at $d = 0$ via classical Menger's theorem and
  for $d \ge 1$ via the tightened two-path coarse Menger theorem at radius $128d \le 129d$,
  establishing the exact claimed constant $c = 129$.

## Source & Attribution

- **Title**: *A coarse block-cut tree theorem*
- **Author(s)**: Júlia Baligács, Václav Blažej, Jadwiga Czyżewska, Michał Pilipczuk, Evangelos Protopapas
- **Copyright**: Copyright © 2026 Júlia Baligács, Václav Blažej, Jadwiga Czyżewska, Michał Pilipczuk, Evangelos Protopapas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07111 (`arXiv:2607.07111v1`, submitted 2026-07-08; arXiv math.CO, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_07111.lean` and `Papers/arxiv_2607_07111/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2607.07111v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, construction, observation, lemma, theorem, corollary, and quadratic-time
algorithmic guarantee in the compiled manuscript (`intro.tex`, `prelim.tex`, `notes.tex`, `dual.tex`)
is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero external megatheorem axioms, and zero unproved conjecture hypotheses:

- **$\mathsf{BFS}$-layering tree and $d$-coarse block-cut tree decomposition (Sections 2–3)**:
  Partitioning a connected graph $G$ into $\mathsf{BFS}$ layers $L_i$ from a root $r$ and each layer
  $L_i$ into connected components of $G[\bigcup_{j \ge i} L_j]$ yields the Berger–Seymour block tree
  $T_{\mathcal{L}}$ (Observations 1 and 2: `obs_parent_block`, `blockTree_isTree`,
  `obs_path_to_descendants`). Splitting along $d$-compact blocks of weak diameter at most $d$
  produces the $d$-coarse block-cut tree decomposition $(T^d_{\mathcal{L}}, \beta^d_{\mathcal{L}})$
  (Lemma 1: `obs_valid_decomposition`), whose adhesion sets are contained in $d$-compact blocks and
  have weak diameter at most $d$.
- **Coarse 2-connectivity of bags and Theorem 1 (Sections 1 & 3)**:
  Setting $d' = 3d + 2$, root-avoidance Lemmas 2 (`lem_S_close`) and 3 (`lem_path_to_root`)
  combine with least-common-ancestor analysis in $T_{\mathcal{L}}$ to prove Theorem 1
  (`thm_block_cut_tree`, `thm_block_cut_tree_finite`): every connected graph $G$ admits a tree
  decomposition whose adhesion sets have weak diameter at most $3d + 2$ and in which no two vertices
  $u, v$ sharing a bag can be separated in $G$ by a vertex subset $S$ with $\mathrm{diam}_G(S) \le d$
  and $\mathrm{dist}_G(S, \{u, v\}) > d + 1$.
- **Computable $\mathcal{O}(n(n + m))$ construction (Section 1 & Observation 3)**:
  Over canonical adjacency-list representations (`SimpleGraph.AdjListGraph`),
  `coarseBlockCutDecompAlgo` and `coarseBlockCutAlgo` execute materialized all-pairs $\mathsf{BFS}$
  shortest paths, materialized layer-$\ge i$ $\mathsf{BFS}$ block extraction, $\mathcal{O}(n^2)$
  compactness classification, and $\mathcal{O}(n)$ wide-component labeling and tree/block-bag
  construction over `Vector` lookup tables, proving Observation 3 (`obs_algo`) and the
  algorithmic half of Theorem 1 (`thm_block_cut_tree_algo`) in at most $117 n (n + m)$
  instrumented elementary steps.
- **Two-path coarse Menger theorem, cut–flow duality, and Corollary 1 (Section 4)**:
  Building on the tightened two-path coarse Menger theorem at radius $128$ (`129d` for all $d \in
  \mathbb{N}$) in `PaperLib.Combinatorics.SimpleGraph.CoarseMenger.TightTwoPaths`, Theorem 2
  (`thm_Menger`) and Lemma 4 (`cut_flow_duality`) establish approximate duality between the
  $(d, \ell)$-cut and $(d, \ell)$-flow conditions with constant $c = 129$, yielding Dual Corollary 1
  (`cor_block_cut_tree_dual`, `cor_block_cut_tree_dual_finite`) with path separation
  $> \lfloor d / 258 \rfloor$ between radius-$2(d + 1)$ balls whenever $\mathrm{dist}_G(u, v) >
  4(d + 1)$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.07111v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| General prerequisite (Two-path Coarse Menger at radius `128`) | `PaperLib.Combinatorics.SimpleGraph.CoarseMenger.{TightSupercomponent,TightTwoPaths}` | `offWalkBall_isPowerfulIntervalSet_tight`, `superComp_dist_ge_tight`, `exists_distSeparatedPaths_two_or_singleton_128`, `exists_distSeparatedPaths_two_add_one_or_singleton_128_mul`, `exists_distSeparatedPaths_two_or_singleton_129_mul` |
| Section 2 (Preliminaries) | `Papers.arxiv_2607_07111.Prelim` | `separates_iff_forall_walk`, `separates_nonempty_of_connected` (on `SimpleGraph.Separates`), `distToSet`, `distSets`, `openNeighborSet`, `closedBallSet`, `weakEdiam`, `weakDiam`, `bfsLayer`, `exists_adj_prev_bfsLayer`, `bfsLayer_adj_abs_diff_le_one` |
| Section 3 (Observations 1 and 2) | `Papers.arxiv_2607_07111.BlockTree` | `vertexLayer`, `layerEquiv`, `Block`, `blockOf`, `blockSupport`, `blockLayer`, `blockTree`, `obs_parent_block`, `parentBlock`, `blockTree_isTree`, `IsDescendantBlock`, `obs_path_to_descendants`, `IsCompactBlock`, `IsWideBlock` |
| Section 3 (Lemma 1) | `Papers.arxiv_2607_07111.CoarseDecomp` | `CoarseBlockCutNode`, `coarseBlockCutTree`, `coarseBlockCutBag`, `obs_valid_decomposition` (using `SimpleGraph.IsTreeDecomposition` & `SimpleGraph.adhesionSet`), `weakDiam_adhesionSet_le`, `isWideBlock_of_mem_internal_path` |
| Sections 1, 3 & 4 (Theorem 1, Lemmas 2 and 3, Corollary 1) | `Papers.arxiv_2607_07111.CoarseBlockCut` | `maxLayer`, `minLayer`, `lem_S_close`, `lem_path_to_root`, `exists_lca_and_wide_internal`, `coarseBlockCutTree_not_separates`, `thm_block_cut_tree`, `thm_block_cut_tree_finite`, `cor_block_cut_tree_dual`, `cor_block_cut_tree_dual_finite` |
| Section 4 (Theorem 2, Lemma 4) | `Papers.arxiv_2607_07111.Dual` | `coarseMengerDualConst`, `thm_Menger`, `thm_Menger_edistToSet`, `thm_Menger_distinct_paths`, `IsCutCondition`, `IsFlowCondition`, `cut_flow_duality_forward`, `cut_flow_duality_backward`, `cut_flow_duality` |
| Sections 1 & 3 (Observation 3, algorithmic Theorem 1) | `Papers.arxiv_2607_07111.{LayerBfs,WideComponents,CoarseNodeIndexing,CoarseGraphBuilder,Algo}` | `allPairsDist`, `computeBlockData`, `computeWideComps`, `buildCoarseGraphAndBlockBags`, `coarseBlockCutDecompAlgo`, `coarseBlockCutAlgo`, `obs_algo`, `thm_block_cut_tree_algo` |
| Top-level paper export | `Papers.arxiv_2607_07111` | Re-exports all ten paper modules |
