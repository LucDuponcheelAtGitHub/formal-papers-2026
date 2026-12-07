# The asymptotic maximum oriented diameter of graphs (`arXiv:2610.04660`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiangdong Ai, Yaokun Feng, Hui Lei, and Zijian Ren, *The asymptotic maximum oriented diameter of graphs* (`arXiv:2610.04660`), built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero new axioms.

## Source & Attribution

- **Title**: *The asymptotic maximum oriented diameter of graphs*
- **Author(s)**: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian Ren
- **Copyright**: Copyright © 2026 Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04660 (`arXiv:2610.04660v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered definition, lemma, proposition, theorem, and corollary of the compiled manuscript (`new4__2_.tex`) is formalized in `namespace Papers.arxiv_2610_04660` under standard Lean axioms. For Remark `rem:algorithm`, the formalization captures the combinatorial invariants of the indexing tree (`2n - 2` nodes/darts, `2n - 3` edges, degree at most `3`) together with explicit mathematical constructions for BFS spanning trees, tree decompositions, branch labelings, asymmetric cycle grouping, and shortest anchored ears; polynomial-time computational complexity bounds are outside the combinatorial graph theory model.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2610_04660.lean](Papers/arxiv_2610_04660/) | Umbrella module re-exporting all 11 leaf modules |
| [Defs.lean](Papers/arxiv_2610_04660/Defs.lean) | Edge-cycle invariant `etaParam`, `maxOrientedDiam`, ear predicates `IsSetEar` / `IsAnchoredEar`, and quadratic/metric inequalities |
| [CentralBag.lean](Papers/arxiv_2610_04660/CentralBag.lean) | Central-bag Helly lemma (`exists_central_bag`), BFS spanning trees (`exists_bfs_spanningTree_center`), and 3-colorings of tree complements |
| [EarExtension.lean](Papers/arxiv_2610_04660/EarExtension.lean) | Shortest-ear distance profile (`anchoredEar_profile`) and multi-round orientation extension (`ear_extension`) |
| [IndexingTree.lean](Papers/arxiv_2610_04660/IndexingTree.lean) | Degree-`≤ 3` indexing tree `calT`, node/edge counts, treehood (`calT_isTree`), and path-lifting lemmas |
| [ExcursionDeletion.lean](Papers/arxiv_2610_04660/ExcursionDeletion.lean) | Single-boundary and two-boundary excursion deletion and pullback distances along embeddings (`comapDigraph`) |
| [CactusConstruction.lean](Papers/arxiv_2610_04660/CactusConstruction.lean) | Recursive rooted cactus `cactusBlock` (`B_r`), cactus certification, connectivity, and `2`-edge-connectivity |
| [CactusRoot.lean](Papers/arxiv_2610_04660/CactusRoot.lean) | Cycle-graph strong-orientation dichotomy and root eccentricity bounds (`cactusBlock_strong_orientation_root_ecc`) |
| [CycleBags.lean](Papers/arxiv_2610_04660/CycleBags.lean) | Fundamental-cycle subgraphs `cycleBagSubgraph` (`H_t`), tree decomposition `cycleBag`, spanning trees `cycleBagTree`, and cycle bounds |
| [AsymmetricGrouping.lean](Papers/arxiv_2610_04660/AsymmetricGrouping.lean) | Asymmetric two-group orientation combination on rooted spanning trees (`asymmetric_grouping`) |
| [CoreAndMain.lean](Papers/arxiv_2610_04660/CoreAndMain.lean) | Oriented core (`exists_oriented_core`), main upper bound (`main_strong_orientation_bound`, `maxOrientedDiam_le_quadratic`), and quantitative tree counts (`indexingTree_algorithmic_counts`) |
| [LowerBound.lean](Papers/arxiv_2610_04660/LowerBound.lean) | Even and odd bridgeless cactus constructions (`evenCactus`, `oddCactus`), sharpness lower bound (`cactus_lower_bound`), and asymptotic corollaries (`asymptotic_maxOrientedDiam_bounds`, `asymptotic_maxOrientedDiam_isBigO`, `tendsto_maxOrientedDiam_div_sq`) |

## Source Correspondence

| Source item (`new4__2_.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1 (`\ell_G(e)`, `\eta(G)`, `f(d)`) | `edgeMinCycleLen`, `etaParam`, `maxOrientedDiamSet`, `maxOrientedDiam` |
| Theorem `thm:main` & Equation `eq:main` | `main_strong_orientation_bound`, `nonempty_maxOrientedDiamSet`, `bddAbove_maxOrientedDiamSet`, `maxOrientedDiam_le_quadratic_nat`, `maxOrientedDiam_le_quadratic` |
| Theorem `thm:core` & Equation `eq:group-root` | `exists_oriented_core` |
| Lemma `lem:ear-extension` & Equation `eq:ear-profile` | `IsSetEar`, `IsAnchoredEar`, `minAnchoredEarLen`, `anchoredEar_profile`, `ear_extension` |
| Lemma `lem:central` | `exists_central_bag` |
| Lemma `lem:cycle-bags` | `calT`, `calT_degree_le_three`, `calT_isTree`, `cycleBagSubgraph`, `cycleBag`, `cycleBag_isTreeDecomposition`, `cycleBagSubgraph_nontrivial`, `cycleBagSubgraph_connected`, `cycleBagSubgraph_isEdgeConnected_two`, `cycleBagTree`, `cycleBagTree_isTree`, `cycleBagSubgraph_fundamentalCycle_mem_root_and_length_le`, `cycleBagSubgraph_fundamentalCycle_length_le` |
| Lemma `lem:asymmetric` | `IsGroupTwoChord`, `IsGroupOneChord`, `groupOneDigraph`, `groupTwoDigraph`, `asymmetricDigraph`, `asymmetric_grouping` |
| Remark `rem:algorithm` (quantitative invariants) | `indexingTree_algorithmic_counts` |
| Section 4 (`B_r`, `a_r`) | `BVertOther`, `BVert`, `aSeq`, `cactusBlock`, `cactusBlock_isCactus`, `cactusBlock_connected`, `cactusBlock_isEdgeConnected_two` |
| Lemma `lem:cactus-root` | `cactusBlock_root_eccent`, `cactusBlock_strong_orientation_root_ecc` |
| Proposition `prop:lower` | `evenCactus`, `oddCactus`, `cactus_lower_bound` |
| Corollary `cor:asymptotic` | `asymptotic_maxOrientedDiam_bounds`, `asymptotic_maxOrientedDiam_isBigO`, `tendsto_maxOrientedDiam_div_sq` |
