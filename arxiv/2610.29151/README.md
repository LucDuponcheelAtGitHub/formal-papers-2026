# Link-Based Algorithm for Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold (`arXiv:2610.29151`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical model, algorithms, exactness proof, and structural properties of Takeshi Nagae's preprint *A Link-Based Algorithm for Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold* (`arXiv:2610.29151`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical discrepancies were found in the compiled theorems or formulas of Takeshi Nagae, *A Link-Based Algorithm for Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold* (`arXiv:2610.29151`, `bcmldt.tex`). The following boundary-domain notes record how edge cases are handled in the formalization:

1. **Strict positivity of link costs in Footnote 1 and local detouredness (`bcmldt.tex`, lines 64–67, 240–242, 288)**:
   In `\eqref{eq:ldt}` and Footnote 1, the coincidence of minimum segment cost with node-to-node minimum cost $d(i, j)$ and the strict positivity of $d(i, j)$ in the denominator of $(C_k(i \to j) - d(i, j)) / d(i, j)$ rely on all link costs being strictly positive ($t_a > 0$), as noted explicitly in `Appendix A` (`Lemma`, line 240) and `Appendix B.2 Footnote 4` (line 288). In Lean, real division by zero is totalized ($x / 0 = 0$), so `detourRatio_eq_zero_of_shortestPathCost_eq_zero` and `fin4_zeroFreeFlow_footnote4_witness` explicitly record this degeneracy when zero-cost links occur, while `isPath_of_walkCost_eq_shortestPathCost` and `prunedDFS_exact_enumeration` require strictly positive link costs (`∀ u v (e : Q u v), 0 < t e`).

2. **Non-vanishing total path weight in choice probabilities (`bcmldt.tex`, lines 69, 106, 111)**:
   Equations `\eqref{eq:prob}`, `\eqref{eq:prob-weight}`, and `\eqref{eq:loading}` divide by the OD total path weight $\Pi^w = \sum_{k' \in K_w} \pi_{k'}$. Since $\tau > 1$ and $\gamma > 0$, any shortest path $k^*$ between distinct connected nodes $r \neq s$ under positive link costs satisfies $C_{k^*} = d_w < \tau d_w$ and $\phi_{k^*} = 0 < \gamma$, ensuring $\Pi^w > 0$ (`totalWeight_pos_of_ne`). In the degenerate case where no path has positive weight ($\Pi^w = 0$), Lean's totalized division yields $P_k = 0$ and $L_a(\mathbf{t}) = 0$.

## Source & Attribution

- **Title**: *A Link-Based Algorithm for Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold*
- **Author(s)**: Takeshi Nagae
- **Copyright**: Copyright © 2026 Takeshi Nagae (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29151 (`arXiv:2610.29151v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, fixed-point reformulations, recursive pruned depth-first search (`Algorithm 1.1`), link-based loading (`Algorithm 1`), Appendix A exact-once path enumeration (`Lemma`), Anderson acceleration update and safeguards (`Algorithm 2`), BPR link cost functions, OD-node pass-through restriction, choice-set monotonicity, and relative-cost tail-share properties from `bcmldt.tex` (`arXiv:2610.29151`), together with concrete non-degenerate 4-node BPR network witnesses. The empirical runtime and path-count benchmarks on the Anaheim, Winnipeg, Chicago Sketch, Barcelona, and Chicago Regional transportation networks in Section 4 and Appendix B are computational experiments rather than mathematical theorems and are not formalized.

## Module Overview

All Lean declarations are isolated inside `namespace Papers.arxiv_2610_29151`:

- [`Papers/arxiv_2610_29151.lean`](Papers/arxiv_2610_29151/): Root module re-exporting all six formalization modules.
- [`Papers/arxiv_2610_29151/Defs.lean`](Papers/arxiv_2610_29151/Defs.lean): Network path costs `pathCost`, detour ratio `detourRatio`, local detouredness `localDetouredness` (`\eqref{eq:ldt}`), incremental prefix update `walkDetouredness_cons`, BCM-LDT path weights `pathWeight`, choice probabilities `choiceProb`, link loading `linkLoading`, path/link fixed-point maps `pathUpdate` / `linkUpdate` (`\eqref{eq:prob}`–`\eqref{eq:loading}`), BPR link cost `bprLinkCost`, OD-node subquiver `odSubquiver`, and relative-cost tail share `tailShare`.
- [`Papers/arxiv_2610_29151/AndersonSUE.lean`](Papers/arxiv_2610_29151/AndersonSUE.lean): Euclidean link-flow isomorphism `assignmentEquivEuclidean`, difference-form Anderson update `bcmAndersonUpdate` (`\eqref{eq:anderson}`), MSA specialization (`bcmAndersonUpdate_depth_zero_eq_msaStep`), least-squares equivalence (`isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer`), positive-part projection safeguard `projectedCostMap` (Footnote a), and monotone step-halving/restart safeguard `safeguardedAndersonStep` (Footnote b).
- [`Papers/arxiv_2610_29151/PrunedDFS.lean`](Papers/arxiv_2610_29151/PrunedDFS.lean): Pruning criteria `(C1)`–`(C3)`, recursive `prunedDFS` (`Algorithm 1.1`), link-based loading `bcmLdtLoadingAlg` (`Algorithm 1`), exact-once path enumeration `prunedDFS_exact_enumeration` (`Appendix A Lemma`), weight-accumulation identities `bcmLdtLoadingAlg_eq_linkLoading`, and invariance under per-OD positive weight scaling `bcmLdtLoadingAlg_eq_div_scale`.
- [`Papers/arxiv_2610_29151/Equilibrium.lean`](Papers/arxiv_2610_29151/Equilibrium.lean): Path-flow and link-flow SUE predicates `IsPathSUE` / `IsLinkSUE`, canonical bijection `pathSUEEquivLinkSUE`, positive-part projected fixed-point equivalence `fixedPt_projectedCostMap_iff_isLinkSUE`, choice-set independence from scaling parameters `choiceSet_eq_choiceSet_of_pos`, monotonicity in `τ` and `γ` (`choiceSet_mono_tau`, `choiceSet_mono_gamma`), cost-based BCM containment `choiceSet_subset_costBoundedChoiceSet`, vanishing tail share above `τ` (`IsPathSUE.tailShare_eq_zero_of_ge_tau`), shortest-walk simplicity under positive link costs `isPath_of_walkCost_eq_shortestPathCost` (Footnote 1), and OD-subquiver bijection `odSubquiver.simplePathODEquiv`.
- [`Papers/arxiv_2610_29151/NetworkWitnesses.lean`](Papers/arxiv_2610_29151/NetworkWitnesses.lean): Non-degenerate 4-node directed detour network `Fin4DetourHom` with BPR link costs `fin4BprCost`, exact shortest-path and local-detouredness certificates, `(C2)`/`(C3)` pruning and choice-set separation `fin4_pruning_and_choiceSet_separation`, and OD-subquiver shortest-path separation `fin4_odSubquiver_separation`.
- [`Papers/arxiv_2610_29151/TailShareAndBprSUE.lean`](Papers/arxiv_2610_29151/TailShareAndBprSUE.lean): End-to-end integration witnesses on `Fin4DetourHom` for `Algorithm 1.1` / `Algorithm 1` (`fin4_prunedDFS_and_loading_witness`), nonlinear BPR SUE (`fin4_bpr_sue_equilibrium_witness`), one-step Anderson collapse of a Picard 2-cycle (`fin4_bpr_anderson_cycle_collapse_witness`), two-tier relative-cost tail share (`fin4_twoTier_tailShare_witness`), and zero-free-flow collapse (`fin4_zeroFreeFlow_footnote4_witness`, Appendix B.2 Footnote 4).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_29151'
lake exe axioms --module 'Papers.arxiv_2610_29151'
```
