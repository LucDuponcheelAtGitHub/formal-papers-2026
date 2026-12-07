# Connectivity Bounds for GHZ Graphs (`arXiv:2610.22190v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Connectivity Bounds for GHZ Graphs*
- **Author(s)**: L. Sunil Chandran, Rishikesh Gajjala
- **Copyright**: Copyright © 2026 L. Sunil Chandran, Rishikesh Gajjala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22190 (`arXiv:2610.22190v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, observations, lemmas, theorems, and the statement of the Krenn--Gu conjecture from L. Sunil Chandran and Rishikesh Gajjala, *"Connectivity Bounds for GHZ Graphs"* (`arXiv:2610.22190v1`), including the combinatorial case analysis encoded in Figures 1--7 (`figures/`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The open Krenn--Gu conjecture (`Conjecture 1`) is defined as the `Prop` predicates `Graph.KrennGuConjecture` and `SimpleGraph.KrennGuConjectureAt` in `PaperLib/Combinatorics/SimpleGraph/Ghz/Basic.lean`; no conjecture axioms are introduced.

## Modules

### Shared Foundations (`PaperLib/`)

- [`PaperLib/Combinatorics/SimpleGraph/Ghz/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Ghz/Basic.lean): Matching weights, inherited vertex colorings, coloring weights, GHZ multigraphs (`Graph.IsGhzGraph`), GHZ dimension (`Graph.ghzDimension`), matching index (`Graph.matchingIndex`, `SimpleGraph.matchingIndex`), skeleton matching index (`matchingIndexSkel`, `matchingIndexSkel_top_fin_two` for $K_2^{(t)}$), disconnected matching-index characterization, and the Krenn--Gu conjecture (`Graph.KrennGuConjecture`, `SimpleGraph.KrennGuConjectureAt`).
- [`PaperLib/Combinatorics/SimpleGraph/Ghz/Bogdanov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Ghz/Bogdanov.lean): Bogdanov's three-matching lemma (`Graph.exists_nonmonochromatic_perfectMatching_of_three_disjoint`), Bogdanov's GHZ dimension bound (`Graph.ghzDimension_le_two_of_no_nonmonochromatic_matching`), and $K_4$ sharpness (`SimpleGraph.three_le_matchingIndex_top_fin_four`).

### Paper Formalization (`Papers/arxiv_2610_22190/`)

- [`Papers/arxiv_2610_22190.lean`](Papers/arxiv_2610_22190/): Root umbrella re-exporting all modules in `namespace Papers.arxiv_2610_22190`.
- [`Papers/arxiv_2610_22190/Basic.lean`](Papers/arxiv_2610_22190/Basic.lean): Neighbour and incident-edge degrees ($\Delta_v, \delta_v, \Delta_e, \delta_e$), color-class degrees ($\Delta_i, \delta_i$), edge connectivity convention $\lambda(G)$, redundant edges and matching-covered graph $\operatorname{mcg}(G)$, redundant color-class pruning, induced-subgraph coloring weights $w(\mathbf{i}_S)$, and the color-split and component-partition factorization lemmas.
- [`Papers/arxiv_2610_22190/ParallelReduction.lean`](Papers/arxiv_2610_22190/ParallelReduction.lean): Contributing edges, parallel-edge bundle reduction preserving GHZ validity and dimension without increasing neighbour degrees, the parallel different-color non-contributing observation, and the minimum neighbour-degree upper bounds $\mu(G) \le \delta_v(G)$ and $\mu(G) \le \delta(G)$.
- [`Papers/arxiv_2610_22190/MaxDegree.lean`](Papers/arxiv_2610_22190/MaxDegree.lean): Color-degree-2 bound via Bogdanov's theorem, $\Delta_v(G) \le 3 \implies \mu(G) \le 2$, $\Delta_v(G) \ge 4 \implies \mu(G) \le \Delta_v(G) - 2$, and Theorem 2 ($\mu(G) \le |V(G)| - 3$ for $|V(G)| > 4$).
- [`Papers/arxiv_2610_22190/EdgeConnectivity.lean`](Papers/arxiv_2610_22190/EdgeConnectivity.lean): Proof of Theorem 4 ($\mu(G) \le \lambda(G)$ for every connected loopless multigraph $G$) via parity analysis of a minimum edge cut.
- [`Papers/arxiv_2610_22190/VertexConnectivity.lean`](Papers/arxiv_2610_22190/VertexConnectivity.lean): Vertex connectivity $\kappa(G)$, the separator bound $\mu(G) \le 2^{|T|-1} + |E(T)|$, and Theorem 5 ($\mu(G) \le 2^{\kappa(G)-1} + \binom{\kappa(G)}{2}$ for simple connected graphs with $|V(G)| \ge 4$).
- [`Papers/arxiv_2610_22190/SixVertices.lean`](Papers/arxiv_2610_22190/SixVertices.lean): Combinatorial proof of the $6$-vertex case of Theorem 6 ($\mu(G) \le 2$ for simple graphs on $6$ vertices).
- [`Papers/arxiv_2610_22190/EightVertices.lean`](Papers/arxiv_2610_22190/EightVertices.lean): Combinatorial case analysis (Figures 4--7) for the $8$-vertex case ($\mu(G) \le 3$ for simple graphs on $8$ vertices) and combined Theorem 6 (`thm_six_eight_vertices`).

## Statement Correspondence (`main.tex`)

| Paper Item | Label (`main.tex`) | Lean Declaration |
| :--- | :--- | :--- |
| Definitions 1--4 | `sec:intro` | `Graph.matchingWeight`, `Graph.coloringWeight`, `Graph.IsGhzGraph`, `Graph.ghzDimension`, `Graph.matchingIndex` (`PaperLib/Combinatorics/SimpleGraph/Ghz/Basic.lean`) |
| Conjecture 1 | `krenn_conjecture` | `Graph.KrennGuConjecture`, `SimpleGraph.KrennGuConjectureAt` (`PaperLib/Combinatorics/SimpleGraph/Ghz/Basic.lean`) |
| Theorem 2 | `thm:max_degree` | `Papers.arxiv_2610_22190.thm_max_degree`, `Papers.arxiv_2610_22190.matchingIndex_le_ncard_sub_three` (`MaxDegree.lean`) |
| Observation 3 | `obs:hat_min_degree` | `Papers.arxiv_2610_22190.obs_hat_min_degree` (`ParallelReduction.lean`) |
| Theorem 4 | `thm:edge_connectivity` | `Papers.arxiv_2610_22190.thm_edge_connectivity` (`EdgeConnectivity.lean`) |
| Theorem 5 | `thm:vertex_connectivity` | `Papers.arxiv_2610_22190.thm_vertex_connectivity` (`VertexConnectivity.lean`) |
| Theorem 6 | `thm:six_eight_vertices` | `Papers.arxiv_2610_22190.thm_six_eight_vertices`, `matchingIndex_le_two_of_card_eq_six`, `matchingIndex_le_three_of_card_eq_eight` (`SixVertices.lean`, `EightVertices.lean`) |
| Observation 7 | `colour_split_lemma` | `Papers.arxiv_2610_22190.coloringWeight_eq_prod_inducedColoringWeight`, `coloringWeight_eq_prod_Icc` (`Basic.lean`) |
| Observation 8 | `partition_split_lemma` | `Papers.arxiv_2610_22190.inducedColoringWeight_eq_prod_components` (`Basic.lean`) |
| Observation 9 | `obs:contri_edges` | `Papers.arxiv_2610_22190.not_isContributingEdge_of_parallel_diff_color` (`ParallelReduction.lean`) |
| Observation 10 | `min_degree_bound` | `Papers.arxiv_2610_22190.matchingIndex_le_minNeighborDegree` (`ParallelReduction.lean`) |
| Lemma 11 | `max_deg_two` | `Papers.arxiv_2610_22190.max_deg_two` (`MaxDegree.lean`) |
| Lemma 12 | `maximum_degree_3` | `Papers.arxiv_2610_22190.maximum_degree_3` (`MaxDegree.lean`) |
| Lemma 13 | `max_deg_atleast_four` | `Papers.arxiv_2610_22190.max_deg_atleast_four` (`MaxDegree.lean`) |
| Lemma 14 | `vertex_conn_strong_version` | `Papers.arxiv_2610_22190.vertex_conn_strong_version` (`VertexConnectivity.lean`) |

## Formalization Notes

None.
