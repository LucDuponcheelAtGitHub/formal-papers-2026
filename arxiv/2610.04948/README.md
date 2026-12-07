# Social Optimality Does Not Imply Coalitional Stability in Unweighted Max-$k$-Cut Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hritiz Gogoi, *Social Optimality Does Not Imply Coalitional Stability in Unweighted Max-$k$-Cut Games* (`arXiv:2610.04948v1`).

## Formalization Notes

Source: Hritiz Gogoi, *Social Optimality Does Not Imply Coalitional Stability in Unweighted Max-$k$-Cut Games* (`arXiv:2610.04948v1`, `main_revised.tex`).

None.

## Source & Attribution

- **Title**: *Social Optimality Does Not Imply Coalitional Stability in Unweighted Max-k-Cut Games*
- **Author(s)**: Hritiz Gogoi
- **Copyright**: Copyright © 2026 Hritiz Gogoi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04948 (`arXiv:2610.04948v1`); arXiv math.OC, cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate lemmas, propositions, theorems, corollaries, and counterexample constructions in `arXiv:2610.04948v1` (`main_revised.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_04948.lean` | Top-level module re-exporting all five submodules. |
| `Papers/arxiv_2610_04948/Defs.lean` | Game-theoretic definitions (`playerUtility`, `cutValue`, `monoEdgeCount`, `colorNeighborCount`, `inducedEdgeCount`, `inducedMonoEdgeCount`, `IsOptimalColoring`, `IsNashEquilibrium`, `IsStrongDeviation`, `IsStrongEquilibrium`, `IsRStrongEquilibrium`, `OptimalColoringImpliesStrongEquilibrium`) and Section 1 double-counting and unilateral-recoloring identities. |
| `Papers/arxiv_2610_04948/CounterexampleGraph.lean` | Construction of the $(16 + 25k)$-vertex counterexample graph $G_k$ ($k \ge 3$), connectivity, edge count $625\binom{k}{2} + 96k - 108$, coalition $Q$ ($|Q| = 16$), colorings $\sigma$ and $\tau$, unit utility gain $u_v(\tau) - u_v(\sigma) = 1$, strong deviation $(Q, \tau)$, and monochromatic edge counts $M_Q(\sigma) = 16$, $M_Q(\tau) = 0$, $M(\sigma) = M(\tau) = 24$. |
| `Papers/arxiv_2610_04948/AnchorRigidity.lean` | Complete $k$-partite conflict gap (Lemma 3), anchor rigidity when $M(\rho) < 25$, and allowed-color recoloring reduction (Lemma 4). |
| `Papers/arxiv_2610_04948/OptimalityAndMain.lean` | $5 \times 5$ optimality certificate $M(\rho) \ge 24$ (Lemma 5), optimality of $\sigma$ and $\tau$, Theorem 2 (`exists_optimal_not_strong` and `exists_optimal_not_strong_preserving_welfare`), and disproof of Conjecture 1 (`not_optimalColoringImpliesStrongEquilibrium`). |
| `Papers/arxiv_2610_04948/InternalConflicts.lean` | Deviation identity (Lemma 7), necessary internal conflicts at optimal colorings (Theorem 8), bounded maximum degree stability $\Delta(G) \le 2k - 1$ (Corollary 9), post-deviation conflict bound $M_S(\tau) \le \lfloor(2e(S) - |S|)/4\rfloor$ (Proposition 10), tightness construction with unbounded ratio $M_S(\tau)/|S|$ (Example 11), and density threshold $2e(S) \le 5|S|$ / $|S| \ge 7$ (Corollary 12). |

## Summary of Main Results

| Source Reference | Lean Declaration(s) |
|:--- |:--- |
| Section 1 | `sum_playerUtility_eq_two_mul_cutValue`, `cutValue_add_monoEdgeCount`, `isOptimalColoring_iff_forall_sum_playerUtility_le`, `cutValue_update_sub_cutValue`, `IsOptimalColoring.isNashEquilibrium` |
| Conjecture 1 | `OptimalColoringImpliesStrongEquilibrium`, `not_optimalColoringImpliesStrongEquilibrium` |
| Theorem 2 | `exists_optimal_not_strong`, `exists_optimal_not_strong_preserving_welfare` |
| Section 2.1 | `counterexampleGraph`, `card_counterexampleVertex`, `connected_counterexampleGraph`, `card_edgeFinset_counterexampleGraph` |
| Section 2.2 | `playerUtility_tau_sub_sigma_eq_one`, `isStrongDeviation_sigma_coreCoalition_tau`, `monoEdgeCount_sigma`, `monoEdgeCount_tau`, `cutValue_sigma_eq_tau` |
| Lemma 3 | `completeMultipartiteGraph_isOptimalColoring_or_monoEdgeCount_ge`, `isOptimalColoring_completeMultipartiteGraph_iff_monoEdgeCount_eq_zero` |
| Lemma 4 | `exists_allowed_recoloring_monoEdgeCount_lt`, `exists_all_allowed_monoEdgeCount_le` |
| Lemma 5 | `monoEdgeCount_ge_24_of_allowed`, `monoEdgeCount_ge_24` |
| Lemma 7 | `deviation_identity` |
| Theorem 8 | `necessary_internal_conflicts`, `IsStrongEquilibrium.of_forall_inducedMonoEdgeCount_lt` |
| Corollary 9 | `isStrongEquilibrium_of_maxDegree_le`, `isStrongEquilibrium_of_maxDegree_le_five` |
| Proposition 10 | `post_deviation_conflicts`, `exists_post_deviation_conflicts_eq` |
| Example 11 | `postConflictGraph`, `isNashEquilibrium_postConflictSigma`, `isStrongDeviation_postConflictTau`, `inducedMonoEdgeCount_postConflictTau_eq_bound`, `postConflictTau_gt_card`, `exists_postConflictTau_ratio_gt` |
| Corollary 12 | `inducedMonoEdgeCount_le_card_of_two_mul_inducedEdgeCount_le`, `two_mul_inducedEdgeCount_ge_and_card_ge_seven_of_gt` |
