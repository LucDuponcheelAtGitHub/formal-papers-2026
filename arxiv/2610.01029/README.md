# A Connectedness Result for Convex Polynomial Multi-Objective Optimization Without Boundedness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vu Trung Hieu, *A connectedness result for convex polynomial multi-objective optimization without boundedness* (`arXiv:2610.01029`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

Given arbitrary convex polynomials $f_1, \dots, f_m$ and $g_1, \dots, g_s$ on $\mathbb{R}^n$ with feasible set $K = \{x \in \mathbb{R}^n : g_j(x) \le 0,\, j = 1, \dots, s\}$, the weak Pareto solution set $\operatorname{Sol}^w(K, f)$ is connected (including under the empty-set convention when $\operatorname{Sol}^w(K, f) = \emptyset$), and path-connected whenever it is nonempty, requiring neither boundedness of $K$ nor any constraint qualification.

All statements and proofs in `connected.tex` (`arXiv:2610.01029`) are formalized in `Papers/arxiv_2610_01029/`:

- **`Papers.arxiv_2610_01029.Defs`** (`Papers/arxiv_2610_01029/Defs.lean`): polynomial evaluation (`polyEval`), convexity (`IsConvexPoly`), feasible constraint set (`polyConstraintSet`, Equation (1)), scalarization mapping `Θ` (`scalarSolutionMap`) and effective domain `Λ` (`effectiveDomain`), recession function (`polyRecessionFun`, Equation (4)), common constancy cone `D` (`commonConstancyCone`), bicriteria slices (`bicriteriaPoly`, `bicriteriaSlice`, `bicriteriaUnion`, Equation (7)), and topological lemmas `(T1)`–`(T3)`.
- **`Papers.arxiv_2610_01029.RecessionAndFrankWolfe`** (`Papers/arxiv_2610_01029/RecessionAndFrankWolfe.lean`): affine behavior along finite-recession directions (`lm_lindec`, Lemma 2), recession dichotomy (`cor_dicho`, Corollary 3), constraint linear decrease (`cor_constr`, Corollary 4), orthogonal hyperplane splitting (`SplitData`, Proposition 11), Belousov–Klatte's Frank–Wolfe attainment theorem (`thm_FW`, Theorem 5), system presentation of `Θ(ξ)` (`scalarSolutionMap_eq_polyConstraintSet`, Equation (5)), and convexity of `Λ` (`convex_effectiveDomain`, Equation (6)).
- **`Papers.arxiv_2610_01029.ScalarizationAndBicriteria`** (`Papers/arxiv_2610_01029/ScalarizationAndBicriteria.lean`): scalarization identity (`weakParetoSet_eq_iUnion_scalarSolutionMap`, Equation (3)), segment lemma (`lm_segment_nonempty`, `lm_segment_bound`, Lemma 7), nondegenerate sublevel compactness (`lm_Kc`, Lemma 9) and bicriteria connectedness (`prop_nondeg`, Proposition 10), degenerate dimensional reduction homeomorphisms (`prop_deg_nonempty`, `prop_deg_empty`, Proposition 13, Equation (9)), and bicriteria connectedness by dimension induction (`prop_bi`, Proposition 15).
- **`Papers.arxiv_2610_01029.SemialgebraicPathConnected`** (`Papers/arxiv_2610_01029/SemialgebraicPathConnected.lean`): existential projection closure (`isSemialgebraic_setOf_exists_sum`), semialgebraicity of weak Pareto solution sets (`isSemialgebraic_weakParetoSet`), semialgebraic curve selection (`exists_continuous_curve_of_mem_closure`), and path-connectedness of connected semialgebraic sets (`isPathConnected_of_isConnected_of_isSemialgebraic`, Section 4.2).
- **`Papers.arxiv_2610_01029.MainTheoremAndExamples`** (`Papers/arxiv_2610_01029/MainTheoremAndExamples.lean`): core-and-wings decomposition (`wingSet`, `eq_corewing`, `rmk_core_two_wings`, Equation (11), Remark 16), main theorem (`thm_main_isPreconnected`, `thm_main`, Theorem 1), weak vs. Pareto inclusions (`rmk_pareto_inclusions`, Remark 17), Tikhonov estimate (`rmk_segment_tikhonov`, Remark 8), and worked examples (`ex_unbounded_theta`, `rmk_D_not_subspace`, `ex_deg_quadratic_threshold`, Equation (2), Remark 6, Remark 12, Example 14).
- **`Papers.arxiv_2610_01029`** (`Papers/arxiv_2610_01029.lean`): top-level umbrella module exporting the formalization.

## Building

```bash
lake build
```

## Formalization Notes

Source checked: `connected.tex` (`arXiv:2610.01029`, Vu Trung Hieu, *A connectedness result for convex polynomial multi-objective optimization without boundedness*, 2026).

None.

## Source & Attribution

- **Title**: *A connectedness result for convex polynomial multi-objective optimization without boundedness*
- **Author(s)**: Vu Trung Hieu
- **Copyright**: Copyright © 2026 Vu Trung Hieu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01029 (`arXiv:2610.01029v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
