# Ollivier–Ricci Curvature on Graphs Obtained by Removing Edges from Complete Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yui Asai and Taiki Yamada, *"Ollivier Ricci curvature on graphs obtained by removing edges from complete graphs"* (`arXiv:2605.30830v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Ollivier Ricci curvature on graphs obtained by removing edges from complete graphs*
- **Author(s)**: Yui Asai, Taiki Yamada
- **Copyright**: Copyright © 2026 Yui Asai, Taiki Yamada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.30830 (`arXiv:2605.30830v2`); arXiv math.CO, math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in Sections 2, 3, and 4 of `arXiv:2605.30830v2`—including the Kantorovich–Rubinstein duality representation, the Jost–Liu lower and upper curvature bounds, the common-neighbor / triangle counts, the exact piecewise Ollivier–Ricci curvature formulas for matching removal `K_n - {m e}`, star removal `K_n - [m e]`, and cycle removal `K_n - C_m`, and concrete finite witnesses corresponding to Figures 1–5—are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` simple-graph and optimal-transport carriers (`SimpleGraph`, `SimpleGraph.deleteEdges`, `SimpleGraph.commonNeighborCount`, `SimpleGraph.graphTransportDist`, `SimpleGraph.ollivierRicci`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Source Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 2–3: Definitions 2.1–2.5, Remark 2.2, Definitions 3.1, 3.3, 3.4, Proposition 3.2 (Kantorovich–Rubinstein), Theorems 3.5–3.6 (Jost–Liu bounds) | `Papers/arxiv_2605_30830/Curvature.lean` | `graphTransportDist_eq_wassersteinEDist_toReal`, `graphTransportDist_eq_sSup_dist_lipschitz`, `wassersteinEDist_finiteProbMeasure_toReal_eq_sSup_lipschitz`, `ollivierRicci_eq_one_sub_graphTransportDist_div`, `ollivierRicci_ge_of_isDiscreteCoupling`, `ollivierRicci_le_of_lipschitz`, `ollivierRicci_eq_one_sub_sSup_lipschitz`, `ollivierRicci_eq_one_sub_sSup_dist_lipschitz`, `jost_liu_lower_bound_le_ollivierRicci`, `ollivierRicci_le_commonNeighborCount_div_max`, `ollivierRicci_eq_of_jost_liu_tight` |
| Sections 2 & 4.1: Definition 2.6, Lemma 4.1, Proposition 4.2, Corollary 4.3, Figure 1 (`K_6 - {2e}`) | `Papers/arxiv_2605_30830/MatchingRemoval.lean` | `degree_completeGraph_delete_matching_unmatched`, `degree_completeGraph_delete_matching_matched`, `connected_completeGraph_delete_matching`, `commonNeighborCount_matching_unmatched_unmatched`, `commonNeighborCount_matching_unmatched_matched`, `commonNeighborCount_matching_matched_matched`, `ollivierRicci_completeGraph_delete_matching`, `ollivierRicci_completeGraph_delete_matching_nonneg`, `ollivierRicci_completeGraph_delete_perfectMatching`, `witness_k6_delete_two_matching` |
| Sections 2 & 4.2: Definition 2.7, Lemma 4.4, Proposition 4.5, Corollary 4.6, Figure 2 (`K_6 - [3e]`) | `Papers/arxiv_2605_30830/StarRemoval.lean` | `degree_completeGraph_delete_star_center`, `degree_completeGraph_delete_star_leaf`, `degree_completeGraph_delete_star_full`, `connected_completeGraph_delete_star`, `commonNeighborCount_star_full_full`, `commonNeighborCount_star_full_leaf`, `commonNeighborCount_star_leaf_leaf`, `commonNeighborCount_star_full_center`, `ollivierRicci_completeGraph_delete_star`, `ollivierRicci_completeGraph_delete_star_nonneg`, `ollivierRicci_completeGraph_delete_star_max`, `witness_k6_delete_three_star` |
| Section 4.3 (structure & tight cases): Lemma 4.7, Proposition 4.8 (Jost–Liu-tight cases) | `Papers/arxiv_2605_30830/CycleBasic.lean` | `exists_zmod_param_of_iso_cycleGraph`, `degree_completeGraph_delete_cycle_off`, `degree_completeGraph_delete_cycle_on`, `connected_completeGraph_delete_cycle`, `commonNeighborCount_cycle_off_off`, `commonNeighborCount_cycle_off_on`, `commonNeighborCount_cycle_on_on_four`, `commonNeighborCount_cycle_on_on_shared`, `commonNeighborCount_cycle_on_on_disjoint`, `ollivierRicci_cycle_off_off`, `ollivierRicci_cycle_off_on_small`, `ollivierRicci_cycle_on_on_four`, `ollivierRicci_cycle_on_on_shared` |
| Section 4.3 (off-to-on couplings): Proposition 4.8 (`κ(v_i, u_j) = (n - 4) / (n - 1)`) | `Papers/arxiv_2605_30830/CycleOffOnCoupling.lean` | `ollivierRicci_cycle_off_on` |
| Section 4.3 (disjoint non-neighbor couplings): Proposition 4.8 (`κ(u'_i, u'_j) = (n - 6) / (n - 3)`) | `Papers/arxiv_2605_30830/CycleDisjointCoupling.lean` | `ollivierRicci_cycle_on_on_disjoint` |
| Section 4.3 (unified formula, corollaries & witnesses): Proposition 4.8, Corollary 4.9, Figures 3–5 (`K_{10} - C_6, C_7, C_8`) | `Papers/arxiv_2605_30830/CycleRemoval.lean` | `ollivierRicci_completeGraph_delete_cycle`, `ollivierRicci_completeGraph_delete_cycle_nonneg`, `ollivierRicci_completeGraph_delete_cycle_pos`, `ollivierRicci_completeGraph_delete_cycle_self`, `witness_k10_delete_cycles` |
| Barrel export | `Papers/arxiv_2605_30830.lean` | Re-exports all modules in `Papers.arxiv_2605_30830` |

## Formalization Notes

All 12 propositions, theorems, lemmas, and corollaries of `arXiv:2605.30830v2` (Sections 3–4) are formalized faithfully with no substantive divergences from the source manuscript:

- **Carrier conventions**: Graph-theoretic and optimal-transport definitions are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`SimpleGraph`, `SimpleGraph.deleteEdges`, `SimpleGraph.commonNeighborCount`, `SimpleGraph.graphTransportDist`, `SimpleGraph.ollivierRicci`) over finite vertex types `[Fintype V]`.
- **Slight generalizations**: In Proposition 4.2, the bounds `2 * m ≤ n` and `3 ≤ n` follow automatically from `IsMatchingSet` and adjacency; in Proposition 4.5, the piecewise curvature formula is proved uniformly for `1 ≤ m ≤ n - 2`, subsuming both Proposition 4.5 (`1 ≤ m ≤ n - 3`) and Corollary 4.6 (`m = n - 2`).
