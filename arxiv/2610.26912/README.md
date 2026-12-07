# Vertex Removal and Vertex-Edge Domination (`arXiv:2610.26912v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) of Minhui Li, Shumin Zhang, and Fengming Dong, *Vertex Removal and Vertex-Edge Domination* (`arXiv:2610.26912v1`).

## Source & Attribution

- **Title**: *Vertex Removal and Vertex-Edge Domination*
- **Author(s)**: Minhui Li, Shumin Zhang, Fengming Dong
- **Copyright**: Copyright © 2026 Minhui Li, Shumin Zhang, Fengming Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26912 (`arXiv:2610.26912v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes all definitions, observations, lemmas, propositions, theorems, corollaries, sharpness constructions, and figure examples in Sections 1–3 of `VE-domination-LMH-2026-9-15.tex` (`arXiv:2610.26912v1`) under standard Lean axioms:

- **Vertex-edge domination foundations**: vertex-edge domination `SimpleGraph.VertexEdgeDominates` / `SimpleGraph.IsVertexEdgeDominatingSet`, the vertex-edge domination number $\gamma_{ve}(G)$ (`SimpleGraph.vertexEdgeDominationNumber`, also known as the isolation number $\iota(G)$), minimum $ve$-dominating sets $\mathcal{S}(G)$ (`SimpleGraph.minVertexEdgeDominatingSets`), Caro–Hansberg edgelessness characterization of $G - N[S]$, additivity over disjoint unions and connected components, invariance under isolated vertex deletion, and evaluation on star graphs.
- **Vertex removal partition and sharp bounds (Sections 1 & 2)**: vertex classes $V^-(G), V^0(G), V^+(G)$, vertex-edge domination vertex-critical graphs $\mathcal{CVR}_{ve}$, classification into $\gamma_{ve}(G)$-good, bad, fixed, and free vertices, sharp bounds $\gamma_{ve}(G) - 1 \le \gamma_{ve}(G - v) \le \gamma_{ve}(G) + d(v) - 1$ (Theorem 2.1) with $K_{1,k}$ and subdivided $K_{1,r}$ sharpness witnesses, and Corollary 2.2.
- **Characterization of $V^-(G)$ and $V^+(G)$ (Sections 2.1 & 2.2)**: private edges $pe_G[v, S]$, Observation 2.3, private-edge characterization of $V^-(G)$ and $\mathcal{CVR}_{ve}$ (Theorem 2.4, Corollary 2.5), deletion monotonicity of bad/fixed vertices (Proposition 2.6), Observation 2.7, inclusion $V^+(G) \subseteq V_{\mathrm{fix}}(G)$ (Proposition 2.8), the exchange number $\rho_S(v, R)$ and min-exchange formula (Lemma 2.9), exchange characterization of $V^+(G)$ (Theorem 2.10), induced $2K_2$ or $C_5$ subgraphs (Lemma 2.11, Theorem 2.12), distance separation $d(u, v) \ge 2$ between $V^+(G)$ and $V^-(G)$ (Theorem 2.13, Corollary 2.14), and Figure 1 sharpness graphs.
- **Characterization of $V^0(G)$, counting bounds, and trees (Section 2.3)**: decomposition $V^0(G) = V_{\mathrm{fix}}^0(G) \cup V_{\mathrm{free}}^0(G) \cup V_{\mathrm{bad}}(G)$ (Observation 2.15), Figure 2 witness for $V_{\mathrm{fix}}^0(G) \ne \emptyset$, exchange characterization of $V^0(G)$ (Theorem 2.16), vertex-deletion properties (Proposition 2.17), disjoint private-edge neighbor sets $X_v$ (Theorem 2.18), the weighted inequality $|V^0(G)| \ge 3|V_{\mathrm{fix}}^0(G)| + \sum_{v \in V^+(G)} (\gamma_{ve}(G - v) - \gamma_{ve}(G) + 1)$ and $|V_{\mathrm{fix}}(G)| \le (|V(G)| - |V^-(G)|)/3$ (Corollary 2.19), equivalence $G \in \mathcal{CVR}_{ve} \iff V(G) = V^-(G)$ (Corollary 2.20), nonemptiness of $V^0(T)$ for every tree $T$ of order $n \ge 3$ (Theorem 2.21), proof that every vertex in $V_{\mathrm{fix}}^0(G)$ lies on a cycle (Theorem 2.22), and $V_{\mathrm{fix}}(F) = V^+(F)$ for every forest $F$ (Corollary 2.23).
- **Forests, paths, and cycles in $\mathcal{CVR}_{ve}$ (Section 3)**: characterization of nonempty forests in $\mathcal{CVR}_{ve}$ as disjoint unions of $K_2$ components, exact formulas $\gamma_{ve}(P_m) = \lceil(m - 1)/4\rceil$ ($m \ge 1$) and $\gamma_{ve}(C_n) = \lceil n / 4 \rceil$ ($n \ge 3$), and $C_n \in \mathcal{CVR}_{ve} \iff n \equiv 1, 2 \pmod 4$.

## Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 ($ve$-domination foundations) | `PaperLib/Combinatorics/Domination/VertexEdgeDomination.lean` | `SimpleGraph.VertexEdgeDominates`, `SimpleGraph.IsVertexEdgeDominatingSet`, `SimpleGraph.vertexEdgeDominationNumber`, `SimpleGraph.minVertexEdgeDominatingSets`, `SimpleGraph.vertexEdgeDominationNumber_eq_sum_connectedComponents` |
| Section 1, Theorem 2.1, Corollary 2.2 | `Papers/arxiv_2610_26912/Basic.lean` | `veRemoveMinus`, `veRemoveZero`, `veRemovePlus`, `IsVeVertexCritical`, `veGoodVertices`, `veBadVertices`, `veFixedVertices`, `veFreeVertices`, `veFixedShift`, `vertexEdgeDominationNumber_le_deleteVertex_add_one`, `deleteVertex_vertexEdgeDominationNumber_add_one_le`, `sharpness_lower_starGraph`, `sharpness_upper_subdividedStarGraph` |
| Section 2.1, Section 2.2 (Obs. 2.7–Thm. 2.10) | `Papers/arxiv_2610_26912/MinusAndPlus.lean` | `vePrivateEdges`, `insert_mem_minVertexEdgeDominatingSets_of_mem_veRemoveMinus`, `mem_veRemoveMinus_iff_exists_vePrivateEdges`, `veRemoveMinus_eq_univ_iff`, `veRemoveMinus_eq_veFreeMinus`, `veRemovePlus_subset_veFixedVertices`, `veExchangeNumber`, `deleteVertex_vertexEdgeDominationNumber_eq_sub_one_add_inf_exchange`, `mem_veRemovePlus_iff_exists_exchange` |
| Section 2.2 (Lem. 2.11–Cor. 2.14, Fig. 1) | `Papers/arxiv_2610_26912/ForbiddenAndDistance.lean` | `HasInducedTwoK2`, `HasCycleFive`, `hasInducedTwoK2_or_hasCycleFive_of_two_le_vertexEdgeDominationNumber`, `hasInducedTwoK2_or_hasCycleFive_privateEdges_induce`, `two_le_edist_of_mem_veRemovePlus_of_mem_veRemoveMinus`, `neighborSet_subset_veRemovePlus_union_veRemoveZero`, `fig1aGraph_sharpness`, `fig1bGraph_adjacent_veRemovePlus` |
| Section 2.3 (Obs. 2.15–Cor. 2.20, Fig. 2) | `Papers/arxiv_2610_26912/ZeroAndCounting.lean` | `veRemoveZero_eq_veFixedZero_union_veFreeZero_union_veBad`, `fig2Graph`, `zero_mem_veFixedZero_fig2Graph`, `mem_veRemoveZero_iff_veBad_or_exists_exchange`, `privateEdgeNeighbors`, `disjoint_privateEdgeNeighbors`, `card_veRemoveZero_ge_three_mul_veFixedZero_add_sum`, `isVeVertexCritical_iff_veRemoveMinus_eq_univ` |
| Section 2.3 (Thm. 2.21, Thm. 2.22) | `Papers/arxiv_2610_26912/TreesAndCycles.lean` | `veRemoveZero_nonempty_of_isTree`, `exists_isCycle_of_mem_veFixedZero` |
| Section 2.3 (Cor. 2.23), Section 3 (forests) | `Papers/arxiv_2610_26912/ForestsInCVR.lean` | `veFixedVertices_eq_veRemovePlus_of_isAcyclic`, `isAcyclic_isVeVertexCritical_iff_forall_component_card_eq_two`, `isAcyclic_isVeVertexCritical_iff_forall_component_iso_top_fin_two` |
| Section 3 (paths and cycles) | `Papers/arxiv_2610_26912/PathsAndCycles.lean` | `vertexEdgeDominationNumber_pathGraph`, `cycleGraphDeleteVertexIsoPathGraph`, `vertexEdgeDominationNumber_cycleGraph`, `cycleGraph_veRemoveMinus_eq_univ_iff` |
| Umbrella export | `Papers/arxiv_2610_26912.lean` | Exports all modules above under `Papers.arxiv_2610_26912` |
