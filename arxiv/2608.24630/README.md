# Online and Incremental Fractional Vertex Cover on Trees (`arXiv:2608.24630`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Online and Incremental Fractional Vertex Cover on Trees* by Júlia Baligács, Bartłomiej Bosek, Yann Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, and Anna Zych-Pawlewicz (`arXiv:2608.24630`, DOI `10.4230/LIPIcs.ESA.2026.158`). All definitions, algorithms, lemmas, observations, propositions, theorems, remarks, and concrete witnesses in the paper are formalized and verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Online and Incremental Fractional Vertex Cover on Trees*
- **Author(s)**: Júlia Baligács, Bartłomiej Bosek, Yann Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, Anna Zych-Pawlewicz
- **Copyright**: © 2026 Júlia Baligács, Bartłomiej Bosek, Yann Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, Anna Zych-Pawlewicz
- **Source**: https://arxiv.org/abs/2608.24630 (`arXiv:2608.24630v1`); DOI: https://doi.org/10.4230/LIPIcs.ESA.2026.158
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Open conjecture statement (not assumed as an axiom):** The open problem from Section 3.1 (lines 541–543) is formalized as a `Prop` definition `Papers.arxiv_2608_24630.IntegralThreeHalvesConjecture`.

## Modules

- `Papers/arxiv_2608_24630.lean` (`Papers.arxiv_2608_24630`): Root export module.
- `Papers/arxiv_2608_24630/Defs.lean`: Fractional vertex covers (`IsFracVertexCover`, `fracVertexCoverWeight`, `optFrac`), fractional matchings (`IsFracMatching`, `fracMatchingWeight`), weak LP duality, bipartite and forest integrality via König–Egerváry, edge arrival orders (`EdgeOrder`, `EdgeOrder.prefixGraph`), incremental fractional vertex covers (`IsIncrementalFracVertexCover`, `IsIntegralCover`, `IsHalfIntegralCover`), competitive ratio (`IsCompetitive`), subgraph monotonicity (`exists_extension_edgeOrder_of_le`, `isCompetitive_restrict_of_extension`), and rooted forest orientations (`IsForestParent`).
- `Papers/arxiv_2608_24630/RGB.lean`: Section 2 — the online `11/6`-competitive algorithm `RGB` (`rgbCover`, `rgbCover_online`, `rgbCover_isIncrementalFracVertexCover`, `rgb_competitive`, and non-degenerate witness `rgb_witness_star3`).
- `Papers/arxiv_2608_24630/TwoChild.lean`: Section 3.1 — the offline incremental `3/2`-competitive half-integral algorithm `TwoChildRule` (`twoChildCover`, `twoChildTreeCover`, `twoChildCover_isHalfIntegral`, `twoChildCover_isIncrementalFracVertexCover`, `twoChildCover_leaf_eq_half`, `twoChildCover_one_child_eq_zero`, `twoChild_competitive`, `twoChildTree_competitive`, `IntegralThreeHalvesConjecture`, and non-degenerate witness `twoChild_witness_tree4`).
- `Papers/arxiv_2608_24630/IntegralLower.lean`: Section 3.1 — the `5/3` lower bound for local rooted integral incremental algorithms (`LocalRootedIntegralAlg`, non-vacuity witness `greedyLocalIntegralAlg`, 11-vertex tree `symTree`/`symTreeOrder`, `local_integral_lower_bound`, and the asymmetric `3/2`-competitive integral solution `exists_asymmetric_three_halves_integral_solution`).
- `Papers/arxiv_2608_24630/LowerBound.lean`: Section 3.2 — the universal `3/2` lower bound for incremental fractional vertex cover on trees (`binaryTree`, `binaryTreeOrder`, `binaryTreeOrder_prefix_connected`, `binaryTree_opt_le`, `PrimalFeasible`, `DualFeasible`, `lp_weak_duality`, `dual_explicit_lower_bound`, `fractional_incremental_lower_bound_depth`, `fractional_incremental_lower_bound`, `vertexArrivalGraph`, `vertexArrivalGraph_binaryTree_eq`, and `fractional_incremental_lower_bound_vertex_arrival`).

## Statement-to-Formalization Mapping

All declarations live in `namespace Papers.arxiv_2608_24630`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §1–§2 Model: fractional vertex cover, OPT, incremental covers, competitive ratio, bipartite/forest integrality (L214–243, L396–430) | `IsFracVertexCover`, `optFrac`, `IsFracMatching`, `fracMatchingWeight_le_optFrac`, `optFrac_eq_vertexCoverNum_of_isBipartite`, `optFrac_eq_vertexCoverNum_of_isAcyclic`, `EdgeOrder`, `IsIncrementalFracVertexCover`, `IsIntegralCover`, `IsHalfIntegralCover`, `IsCompetitive`, `isCompetitive_restrict_of_extension` |
| §2 Definition `def:rgb` & Algorithm 1 `alg:rgb`: RGB Algorithm (L245–278) | `RGBColor`, `rgbChooseColor`, `rgbProcess`, `rgbCover`, `rgbCover_online` |
| §2 Lemma: RGB maintains a valid incremental fractional vertex cover (L282–303) | `rgbCover_isIncrementalFracVertexCover` |
| §2 Theorem: RGB is `11/6`-competitive on forests (L307–390) | `rgb_competitive` (with witness `rgb_witness_star3`) |
| §3.1 Algorithm 2 `alg:leftfirst`: `TwoChildRule` (L436–453) | `twoChildCover`, `twoChildTreeCover` |
| §3.1 Observation 1: `TwoChildRule` produces a valid increasing half-integral fractional vertex cover (L455–464) | `twoChildCover_isHalfIntegral`, `twoChildCover_isIncrementalFracVertexCover` |
| §3.1 Observation 2 (`obs:upper_bound`, `obs:leaf`, `obs:one_child`): structural invariants of `TwoChildRule` (L469–489) | `twoChildCover_leaf_eq_half`, `twoChildCover_one_child_eq_zero` |
| §3.1 Theorem: `TwoChildRule` is `3/2`-competitive on forests and trees (L493–535) | `twoChild_competitive`, `twoChildTree_competitive` (with witness `twoChild_witness_tree4`) |
| §3.1 Conjecture: existence of an integral `3/2`-competitive incremental algorithm on forests (L541–543) | `IntegralThreeHalvesConjecture` |
| §3.1 Proposition `prop:integral_lower` & Figure 1 `fig:integral_example`: `5/3` lower bound for local rooted integral algorithms (L548–645) | `ancDescVerts`, `AncDescIso`, `LocalRootedIntegralAlg`, `greedyLocalIntegralAlg`, `symTree`, `symTree_isTree`, `symTreeOrder`, `local_integral_lower_bound` |
| §3.1 Figure 2 `fig:asymmetric_solution`: asymmetric `3/2`-competitive integral solution on `symTree` (L647–677) | `exists_asymmetric_three_halves_integral_solution` |
| §3.2 Equation `eq:opt`, LP `(LP)`, dual `(D)`, and Theorem `thm:lower-bound`: `3/2` lower bound for fractional incremental vertex cover on trees (L683–774) | `binaryTree`, `binaryTree_isTree`, `binaryTreeOrder`, `binaryTree_opt_le`, `PrimalFeasible`, `DualFeasible`, `lp_weak_duality`, `dual_explicit_lower_bound`, `fractional_incremental_lower_bound_depth`, `fractional_incremental_lower_bound` |
| §3.2 Remark: vertex arrival model & connected prefix graphs (L776–779) | `binaryTreeOrder_prefix_connected`, `vertexArrivalGraph`, `vertexArrivalGraph_binaryTree_eq`, `fractional_incremental_lower_bound_vertex_arrival` |

## Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsTree`, `SimpleGraph.IsVertexCover`, `SimpleGraph.IsBipartite`, `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.dist`, `Sym2`, `Finset`, and real/order/big-operator libraries.
- **`PaperLib`**:
  - `PaperLib.Combinatorics.SimpleGraph.KonigEgervary` (`IsBipartite.exists_isMatching_isVertexCover_card_eq`, proving `optFrac = vertexCoverNum` on bipartite graphs and forests).
  - `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`IsTree.IsAncestor`, `IsTree.IsChild`, `isChild_iff_adj_and_dist_eq`, `uniquePath`, `uniquePath_isPath`, `uniquePath_eq_of_isPath`, `isAncestor_def`, `isAncestor_root_iff`).
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic` (`SimpleGraph.parentTree`, `parentTree_adj`, `parentTree_adj_self`, `parentTree_isTree`, used to construct and certify trees for `starThreeGraph`, `symTree`, `binaryTree`, and the 4-vertex witness tree in `twoChild_witness_tree4`).
