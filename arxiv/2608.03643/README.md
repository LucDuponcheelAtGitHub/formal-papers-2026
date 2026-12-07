# Removable Trees and Matchings in $k$-Connected and $k$-Edge-Connected Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Adam D. W. Clay, Tibor Jordán
- **Title**: *Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
- **Source**: `arXiv:2608.03643v1` (https://arxiv.org/abs/2608.03643)

## Formalization Notes

- **Authors**: Adam D. W. Clay, Tibor Jordán
- **Title**: *Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
- **Version**: `arXiv:2608.03643v1`

None.

## Source & Attribution

- **Title**: *Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
- **Author(s)**: Adam D. W. Clay, Tibor Jordán
- **Copyright**: Copyright © 2026 Adam D. W. Clay, Tibor Jordán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03643 (`arXiv:2608.03643v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2608.03643v1` inside
`namespace Papers.arxiv_2608_03643`. Every numbered lemma, theorem, corollary, and open
conjecture statement in the compiled paper is formalized on `SimpleGraph V` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition to proving all results of the paper, `RemovableTrees.lean` discharges the external
preprint hypothesis `SimpleGraph.ClayJordanRemovableTreeHypothesis` (from
`PaperLib.Combinatorics.SimpleGraph.RemovableTree`) unconditionally under standard Lean axioms
(`clayJordanRemovableTreeHypothesis_holds`), while `Defs.lean` formulates Conjecture 6.1
(`RemovableForestVertexConjecture`, `RemovableForestEdgeConjecture`, `RemovableForestConjecture`)
and `RemovableForests.lean` establishes it for all forests with $\omega \le 4$ connected components (Theorem 1.2).

## Module Architecture

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_03643/Defs.lean` | Sections 1, 2, 4, 6 | Set degrees $d_G(X, v)$, cut degrees $d_G(X)$, submodularity of $d_G$ (Eq. (6)), MA orderings (Eq. (2)), ordering forests $F$, iterated forest decompositions $E_k = F_1 \cup \dots \cup F_k$, maximal forests, local $k$-(edge-)connectivity certificates, minimally $k$-(edge-)connected graphs, matchings, and Conjecture 6.1 (`RemovableForestConjecture`). |
| `Papers/arxiv_2608_03643/MaxAdjacency.lean` | Section 2 | Existence of MA orderings extending a clique or prescribed prefix/edge, earliest-appearance tie-breaking MA orderings, maximal forest property of $F_i$, isolation of the first $k$ vertices in $G - E_k$, Lemma 2.1, Lemma 2.2, and local $k$-(edge-)connectivity certificate property of $G_k$ and $G_{k-1} \cup F'$. |
| `Papers/arxiv_2608_03643/RemovableTrees.lean` | Section 3 (Part 1) | Greedy MA tree-embedding algorithm, Claim 3.1 (, Eq. (3)), Theorem 1.3, Theorem 1.1 (, resolving Hasunuma's conjecture), single-vertex-avoiding corollary ($X = \{v\}, q = 1$), Theorem 3.2 (local certificate version), and unconditional proof of `SimpleGraph.ClayJordanRemovableTreeHypothesis`. |
| `Papers/arxiv_2608_03643/RemovableForests.lean` | Section 3 (Part 2) & Section 6 | Theorem 1.2 for forests of order $m$ with $\omega \le 4$ connected components in $k$-connected and $k$-edge-connected graphs with $\delta(G) \ge k + m - \omega$ and $k \ge \omega - 1$, and verification of Conjecture 6.1 for $\omega \le 4$. |
| `Papers/arxiv_2608_03643/MinimallyConnected.lean` | Section 4 (Part 1) | Lemma 4.1, Lemma 4.2, Theorem 1.5(a) ((a)), and Theorem 4.3 (, both $k$-edge-connected and $k$-connected versions). |
| `Papers/arxiv_2608_03643/RemovableMatchings.lean` | Section 4 (Part 2) | Theorem 1.4 (, both $k$-connected and $k$-edge-connected versions), Theorem 4.4 (, Mader's removable vertex theorem in $k$-edge-connected graphs), and Theorem 1.5(b) ((b)). |
| `Papers/arxiv_2608_03643/RemovableThreeMatchings.lean` | Section 5 | Theorem 5.1, Theorem 5.2 (, Mader's essential cycle theorem), and Theorem 5.3. |

## Main Formalized Results

| Paper Item | Lean 4 Declaration(s) (`namespace Papers.arxiv_2608_03643`) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 | `exists_copy_isVertexConnected_deleteEdges`, `exists_copy_isEdgeConnected_deleteEdges`, `clayJordanRemovableTreeHypothesis_holds` | `RemovableTrees.lean` |
| Theorem 1.2 | `exists_copy_forest_isVertexConnected_deleteEdges`, `exists_copy_forest_isEdgeConnected_deleteEdges`, `exists_copy_forest_isLocalBiConnCert_deleteEdges` | `RemovableForests.lean` |
| Theorem 1.3 | `exists_copy_avoiding_isVertexConnected_deleteEdges`, `exists_copy_avoiding_isEdgeConnected_deleteEdges`, `exists_copy_avoiding_isLocalConnCert_deleteEdges` | `RemovableTrees.lean` |
| Corollary of Theorem 1.3 ($X = \{v\}$) | `exists_copy_avoiding_vertex_isVertexConnected_deleteEdges`, `exists_copy_avoiding_vertex_isEdgeConnected_deleteEdges` | `RemovableTrees.lean` |
| Theorem 1.4 | `exists_matching_two_isVertexConnected_deleteEdges`, `exists_matching_two_isEdgeConnected_deleteEdges` | `RemovableMatchings.lean` |
| Theorem 1.5(a) ((a)) | `exists_matching_isEdgeConnected_deleteEdges`, `exists_matching_isEdgeConnected_deleteEdges_of_minDegree` | `MinimallyConnected.lean` |
| Theorem 1.5(b) ((b)) | `exists_matching_succ_isEdgeConnected_deleteEdges`, `exists_matching_succ_isEdgeConnected_deleteEdges_of_minDegree` | `RemovableMatchings.lean` |
| Lemma 2.1 | `isVertexConnected_maSpanningSubgraph`, `isEdgeConnected_maSpanningSubgraph`, `isLocalVertexConnCert_maSpanningSubgraph`, `isLocalEdgeConnCert_maSpanningSubgraph`, `isMAOrdering_maResidualGraph` | `MaxAdjacency.lean` |
| Lemma 2.2 | `isLocalVertexConnCert_maSpanningSubgraph_sup_of_isMaximalForest`, `isLocalEdgeConnCert_maSpanningSubgraph_sup_of_isMaximalForest`, `isVertexConnected_maSpanningSubgraph_sup_of_isMaximalForest`, `isEdgeConnected_maSpanningSubgraph_sup_of_isMaximalForest` | `MaxAdjacency.lean` |
| Claim 3.1 | `HasClaimBackDegreeBound`, `claim_backDegree_lower_bound_base`, `claim_backDegree_lower_bound_step`, `card_free_left_neighbors_ge_of_claim` | `RemovableTrees.lean` |
| Theorem 3.2 (Section 3, p. 8) | `exists_copy_isLocalVertexConnCert_deleteEdges`, `exists_copy_isLocalEdgeConnCert_deleteEdges` | `RemovableTrees.lean` |
| Lemma 4.1 | `isIsolated_induce_inter_of_minimal_cutDegree_eq` | `MinimallyConnected.lean` |
| Lemma 4.2 | `exists_removable_edge_in_induce` | `MinimallyConnected.lean` |
| Theorem 4.3 | `card_degree_eq_ge_of_isMinEdgeConnected`, `card_degree_eq_ge_of_isMinVertexConnected` | `MinimallyConnected.lean` |
| Theorem 4.4 | `exists_vertex_isEdgeConnected_induce_compl`, `exists_vertex_isEdgeConnected_induce_compl_of_minDegree` | `RemovableMatchings.lean` |
| Theorem 5.1 | `exists_three_matching_isEdgeConnected_deleteEdges`, `exists_three_matching_isEdgeConnected_deleteEdges_of_minDegree` | `RemovableThreeMatchings.lean` |
| Theorem 5.2 | `exists_degree_eq_of_isCycle_of_isEssentialEdge` | `RemovableThreeMatchings.lean` |
| Theorem 5.3 | `exists_three_matching_isVertexConnected_deleteEdges`, `exists_three_matching_isVertexConnected_deleteEdges_of_minDegree` | `RemovableThreeMatchings.lean` |
| Conjecture 6.1 | `RemovableForestVertexConjecture`, `RemovableForestEdgeConjecture`, `RemovableForestConjecture` | `Defs.lean` |
