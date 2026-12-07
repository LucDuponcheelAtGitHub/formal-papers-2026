# Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7*
- **Author(s)**: Sogol Jahanbekam
- **Copyright**: Copyright © 2026 Sogol Jahanbekam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30354 (`arXiv:2609.30354v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains the Lean 4 formalization of Sogol Jahanbekam, *"Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7"* (`arXiv:2609.30354v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For integers $n \ge 1$ and $\delta \ge 1$, let $l(n, \delta)$ denote the largest integer $m$ such that every connected $n$-vertex simple graph of minimum degree at least $\delta$ has a spanning tree with at least $m$ leaves; equivalently (for $n \ge 3$ and $\delta < n$), $n - l(n, \delta)$ equals the largest connected domination number $\gamma_c(G)$ among such graphs. The paper introduces a polynomial-time multi-stage greedy tree-expansion algorithm parameterized by

$$a_\delta = \left\lceil \frac{2\delta - 1}{3} \right\rceil = \left\lfloor \frac{2\delta + 1}{3} \right\rfloor, \qquad \beta_i = \left\lceil \frac{2\delta - 4 - 3i}{6} \right\rceil = \left\lfloor \frac{2\delta + 1 - 3i}{6} \right\rfloor \quad (0 \le i \le I_\delta), \qquad I_\delta = \left\lceil \frac{2\delta - 7}{3} \right\rceil = \left\lfloor \frac{2\delta - 5}{3} \right\rfloor = a_\delta - 2,$$

and proves a general recursive lower bound $l(n, \delta) \ge \eta_{I_\delta} n$ for every valid execution order and every valid final leaf attachment (Theorem 7, and valid for all $\delta \ge 3$ per Remark 10), specializing to

$$l(n, 7) \ge \frac{25200}{46189}\, n > 0.5455\, n$$

for minimum degree $\delta = 7$ (Theorem 1 and Corollary 8), as well as exact rational and 4-decimal-place lower bounds and Linial's conjectured values for all $7 \le \delta \le 25$ (Corollary 9), Remark 10 ($\delta = 8$ exact value $\frac{399}{682}$ and validity for $3 \le \delta \le 6$), and Remark 11 (polynomial-time complexity via a fully computable implementation).

All declarations live inside `namespace Papers.arxiv_2609_30354` on canonical `Mathlib` and `PaperLib` graph carriers (`SimpleGraph V`, `SimpleGraph.Subgraph G`, `SimpleGraph.Subgraph.IsSubtree`, `SimpleGraph.SpanningTree`, `SimpleGraph.leaves`, `SimpleGraph.internalNodes`, `SimpleGraph.IsConnectedDominatingSet`, `SimpleGraph.connectedDominationNumber`, `SimpleGraph.minDegree`, and `SimpleGraph.maxDegree`).

## Section-to-Module Mapping

| Source Section / Item (`jahanbekam-delta7-general.tex`) | Lean 4 Module | Key Declarations (`namespace Papers.arxiv_2609_30354`) |
|:--- |:--- |:--- |
| Section 1: Extremal leaf guarantee $l(n,\delta)$ and connected domination bound $n - l(n,\delta)$ | `Papers/arxiv-2609.30354/Defs.lean` | `HasSpanningTreeWithLeaves`, `maxLeafGuarantee`, `connectedDominationBound`, `le_maxLeafGuarantee_of_forall`, `hasSpanningTreeWithLeaves_maxLeafGuarantee`, `maxLeafGuarantee_eq_sSup_unbounded` |
| Section 1: Equivalence between $n - l(n,\delta)$ and maximum connected domination number $\gamma_c(G)$ | `Papers/arxiv-2609.30354/ConnectedDomination.lean` | `internalNodes_isConnectedDominatingSet`, `hasSpanningTreeWithLeaves_iff_connectedDominationNumber_le`, `connectedDominationBound_eq_sSup_connectedDominationNumber` |
| Section 2: Parameters $a_\delta, I_\delta, \beta_i$ and vertex partition $V(G) = X \cup Y \cup Z$ | `Papers/arxiv-2609.30354/Defs.lean` | `aDelta`, `iMax`, `beta`, `aDelta_eq_div`, `iMax_eq_div`, `beta_eq_div`, `vertFinset`, `treeLeaves`, `nonLeaves`, `extVerts`, `xCount`, `yCount`, `zCount`, `nzNeighbors`, `xCount_add_yCount_add_zCount` |
| Section 2: Vertex expansion $\mathrm{expand}(v)$, initial star $T$, and Observation 2 (`\label{obs:inv}`) | `Papers/arxiv-2609.30354/Expansion.lean` | `attachPendant`, `isSubtree_attachPendant`, `expandVertex`, `isSubtree_expandVertex`, `initialStar`, `isSubtree_initialStar`, `maxDegreeVertex`, `NoNonLeafExtNeighbor`, `ExpandReachable`, `obs_inv_at_every_moment`, `obs_inv_neighbor_is_leaf` |
| Section 2: Extension rules $(\mathrm{E1}_i)$, $(\mathrm{E2}_i)$, $(\mathrm{E3})$ and one-step increments $(\Delta x, \Delta y)$ | `Papers/arxiv-2609.30354/Extensions.lean` | `IsValidE1`, `applyE1`, `step_applyE1`, `IsValidE2`, `applyE2`, `step_applyE2`, `IsValidE3`, `applyE3`, `step_applyE3` |
| Section 2: Arbitrary-order multi-stage execution, Lemma 5 (`\label{lem:ratio}`), Lemma 4 (`\label{lem:struct}`), and Lemma 3 (`\label{lem:final}`) | `Papers/arxiv-2609.30354/Algorithm.lean` | `StageStep`, `StageExec`, `ValidStageRun`, `ValidStageRun.steps_le_card`, `ValidStageRun.totalSteps_le_card`, `kappa`, `ValidStageRun.lem_ratio_zero`, `ValidStageRun.lem_ratio_step`, `ValidStageRun.lem_struct`, `IsValidAttachMap`, `finalSpanningTree`, `lem_final_of_validRun`, `canonicalStageRun`, `algorithmOutput`, `lem_final` |
| Section 2 & Remark 11: Computable polynomial-time algorithm and explicit operation bound | `Papers/arxiv-2609.30354/Computable.lean` | `TreeState`, `computeMaxDegreeVertex`, `findStageStep`, `computeStageAt`, `computableStageRun`, `computableSpanningTree`, `computableTotalCost`, `remark_polytime` |
| Section 2: Lemma 6 (`\label{lem:z}`, $z_i \le c_i y_i$) | `Papers/arxiv-2609.30354/MainResults.lean` | `cCoeff`, `zyEdgeCountSubgraph`, `ValidStageRun.lem_z_double_count`, `ValidStageRun.lem_z`, `lem_z_double_count`, `lem_z` |
| Section 2: Theorem 7 (`\label{thm:main}`, $l(n,\delta) \ge \eta_{I_\delta} n$) and connected domination corollary | `Papers/arxiv-2609.30354/MainResults.lean` | `eta`, `eta_zero`, `eta_of_one_le`, `sum_kappa_mul_sub_eq`, `ValidStageRun.eq_rec`, `ValidStageRun.eta_mul_card_le_yCount`, `thm_main_of_validRun`, `thm_main_computable`, `thm_main_algorithm`, `thm_main_maxLeafGuarantee`, `thm_main_connectedDominationBound` |
| Section 1 & Section 2: Theorem 1 (`\label{thm:7}`) and Corollary 8 (`\label{cor:seven}`) | `Papers/arxiv-2609.30354/MainResults.lean` | `aDelta_seven`, `iMax_seven`, `beta_seven`, `cCoeff_seven`, `kappa_seven`, `eta_seven_zero`, `eta_seven_one`, `eta_seven_two`, `eta_seven_three`, `cor_seven`, `thm_seven_computable`, `thm_seven_algorithm`, `thm_seven_maxLeafGuarantee` |
| Section 2 & Abstract: Corollary 9 (`\label{cor:table}`), Remark 10 ($\delta = 8$ and $3 \le \delta \le 6$), and $K_8$ / $K_7 \square K_2$ witnesses | `Papers/arxiv-2609.30354/MainResults.lean` | `fastEta`, `eta_eq_fastEta`, `remark_eight_exact`, `remark_small_delta`, `tableApprox`, `linialConjectureCoeff`, `linialTableApprox`, `cor_table_improves_simarova`, `abstract_bounds_eight_nine_ten`, `witness_completeGraph_fin_eight`, `witness_prism_k7_noncomplete` |
