# A Tight Lower Bound for Malicious Online Bipartite Matching with Limited Recourse Budget

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, observations, lemmas, propositions, and theorems of *A tight lower bound for malicious online bipartite matching with limited recourse budget* (`arXiv:2608.22524`), proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2608_22524`.

## Source & Attribution

- **Title**: *A tight lower bound for malicious online bipartite matching with limited recourse budget*
- **Author(s)**: Júlia Baligács, Bartłomiej Bosek, Paweł Putra, Marek Sokołowski, Anna Zych-Pawlewicz
- **Copyright**: Copyright © 2026 Júlia Baligács, Bartłomiej Bosek, Paweł Putra, Marek Sokołowski, Anna Zych-Pawlewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22524 (`arXiv:2608.22524v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Result Correspondence

Every compiled numbered item in `main.tex` (`arXiv:2608.22524`) is formalized in `namespace Papers.arxiv_2608_22524`:

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_22524.*`) | Module |
| :--- | :--- | :--- |
| Section 2 (`sec:preliminaries`, L275–310): Model & `SAP` optimality | `BipartiteGraph`, `IsMatching`, `IsMaxMatching`, `IsAugmentingPath`, `MaliciousInstance`, `ValidExecution`, `MaliciousAlgorithm`, `sapAlgorithm`, `sapAlgorithm_optimal` | `Model` |
| Theorem 1 (`thm:lowerbound`, L200–203) | `thm_lowerbound`, `thm_lowerbound_algorithms` | `LowerBound` |
| Subcubic remark (L209) | `incidenceBipartiteGraph_subcubic`, `thm_lowerbound_subcubic` | `LowerBound` |
| Theorem 2 (`thm:expanders` / `thm:expanders-formal`, L218–224) | `thm_expanders` (`n ≥ 2`, bound `C * n * log₂ n`), `thm_expanders_all_n` (all `n`, bound `C * n * (log₂ n + 1)`) | `ExpanderUpperBound` |
| Proposition 3 (`prop:matching_instance`, L336–344) | `prop_matching_instance` | `IncidenceLowerBound` |
| Proposition 4 (`prop:construction_G`, L350–360) | `prop_construction_G` | `HighGirthGraph` |
| Definition 5 (`def:matching_instance`, L453–466) | `incidenceBipartiteGraph`, `incidenceBipartiteGraph_hasPerfectMatching` | `IncidenceGraph` |
| Observation 6 (`obs:dead_vertices`, L479–483) | `obs_dead_vertices` | `IncidenceGraph` |
| Lemma 7 (`lem:paths_incidence_graph`, L494–503) | `lem_paths_incidence_graph` | `IncidenceGraph` |
| Lemma 8 (`lem:tree_covering`, L588–592) | `lem_tree_covering` | `IncidenceLowerBound` |
| Lemma 9 (`lem:girth_subdivide`, L665–673) | `lem_girth_subdivide` | `GirthSubdivision` |
| Lemma 10 (`lem:add_matching`, L693–697) | `lem_add_matching` | `MatchingAddition` |

## Formalization Notes

- **Theorem 2 (`thm_expanders` vs. `thm_expanders_all_n`)**: Because `Real.logb 2 1 = 0` while a 1-client instance with a perfect matching incurs recourse `1`, `thm_expanders` carries the standard asymptotic side condition `2 ≤ Fintype.card C_t` for the literal multiplicative bound `C * n * log₂ n`, while `thm_expanders_all_n` establishes the companion bound `C * n * (log₂ n + 1)` uniformly for all `n ∈ ℕ`.
- **Non-vacuity**: `thm_lowerbound_subcubic` constructs explicit subcubic instances of arbitrarily large size; `hasRegularExpanderSpanningSubgraph_K22_witness` exhibits a concrete non-degenerate `2`-regular `1`-edge-expanding instance (`K_{2,2}`) satisfying all hypotheses of `thm_expanders`.

## Module Structure

- `Papers/arxiv_2608_22524.lean`: root module re-exporting all eight submodules.
- `Papers/arxiv_2608_22524/Model.lean`: bipartite graphs (`BipartiteGraph`), matchings, Berge augmenting paths, malicious online matching instances and executions, and optimality of the Shortest Augmenting Path algorithm (`sapAlgorithm_optimal`).
- `Papers/arxiv_2608_22524/IncidenceGraph.lean`: Hamiltonian chord sets, incidence bipartite graph construction (`incidenceBipartiteGraph`), dead-vertex lemma (`obs_dead_vertices`), and augmenting-path correspondence (`lem_paths_incidence_graph`).
- `Papers/arxiv_2608_22524/IncidenceLowerBound.lean`: forest-covering lemma (`lem_tree_covering`) and reduction from Hamiltonian chord graphs to malicious matching instances (`prop_matching_instance`).
- `Papers/arxiv_2608_22524/GirthSubdivision.lean`: Hamiltonian-cycle subdivision (`subdivideCycleGraph`) and girth doubling (`lem_girth_subdivide`).
- `Papers/arxiv_2608_22524/MatchingAddition.lean`: greedy high-girth matching augmentation (`lem_add_matching`).
- `Papers/arxiv_2608_22524/HighGirthGraph.lean`: inductive layered high-girth chord graph family (`prop_construction_G`).
- `Papers/arxiv_2608_22524/LowerBound.lean`: subcubic degree bound (`incidenceBipartiteGraph_subcubic`), relabeling invariance, and Theorem 1 (`thm_lowerbound_subcubic`, `thm_lowerbound`, `thm_lowerbound_algorithms`).
- `Papers/arxiv_2608_22524/ExpanderUpperBound.lean`: edge expansion (`edgeBoundary`, `IsEdgeExpander`), regular spanning expanders (`HasRegularExpanderSpanningSubgraph`), Hall perfect matchings (`regular_bipartite_hasPerfectMatching`), alternating layer growth, Theorem 2 (`thm_expanders`, `thm_expanders_all_n`), and the `K_{2,2}` witness.
