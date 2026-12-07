# Trade-Off Invariance for Weighted Scalarizations in Multi-Objective Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jona Klemenc and Alessandro Scagliotti, *"Trade-off invariance for weighted scalarizations in multi-objective optimization"* (`arXiv:2606.24493v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Trade-off invariance for weighted scalarizations in multi-objective optimization*
- **Author(s)**: Jona Klemenc, Alessandro Scagliotti
- **Copyright**: Copyright © 2026 Jona Klemenc, Alessandro Scagliotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24493 (`arXiv:2606.24493v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and examples of `arXiv:2606.24493v2` in full abstract generality:

- Arbitrary decision set `U : Type*` with no topology, convexity, compactness, or lower semicontinuity assumptions, and extended-real objectives $f_1, \dots, f_N : U \to \mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`) with nonempty effective feasibility domain $\operatorname{dom} f \neq \emptyset$ and $N \ge 2$.
- Reusable Trade-Off Invariance Principle for anchored regularized functionals (`PaperLib.Optimization.Multiobjective.TradeoffInvariance`): proved directly from concave directional-slope countability, upper semicontinuity, Tonelli/Fubini product measure decomposition, and Lipschitz Hausdorff measure bounds.
- Open probability simplex $\Delta_N^\circ$, ray rescaling invariance, reduction to anchored coordinates, and preservation of Lebesgue-negligible sets under the ratio chart (`Papers/arxiv_2606_24493/Basic.lean`).
- Generic objective-space uniqueness for minimizers and minimizing sequences with respect to the $(N-1)$-dimensional Hausdorff/Lebesgue measure on $\Delta_N^\circ$, countable exceptional sets for $N = 2$, attainable set $Y = f(\operatorname{dom} f) \subset \mathbb{R}^N$, exposed and nondominated objective sets, Pareto efficiency on $\operatorname{dom} f$, and characterization and generic uniqueness of asymptotically exposed objective vectors in $\overline{Y}$ (`Papers/arxiv_2606_24493/GenericUniqueness.lean`).
- $L^p$-scalarizations ($1 \le p < +\infty$) with finite ideal point $z^{\mathrm{id}} \in \mathbb{R}^N$ (generic objective uniqueness, Pareto efficiency, and the $p = 1$ shift identity; Remark 5) and the linear Pareto front $f(t) = (t, 1 - t)$ on $[0, 1]$ (Example 1) (`Papers/arxiv_2606_24493/LpAndExample.lean`).

## Module Map

| Source reference | Lean module & declarations |
|:--- |:--- |
| Background Trade-Off Invariance Principle & ratio-chart transport | `PaperLib/Optimization/Multiobjective/TradeoffInvariance.lean` (`Multiobjective.countable_exceptional_one_param`, `Multiobjective.volume_exceptional_multi_param`) and `PaperLib/Optimization/Multiobjective/SimplexRatioTransport.lean` (`Multiobjective.hausdorffMeasure_simplexRatioInv_image_eq_zero`, `Multiobjective.hausdorffMeasure_openSimplexSet_pos`) |
| Section 2, Lemmas 2.1–2.3 | `Papers/arxiv_2606_24493/Basic.lean`: `domain`, `openSimplex`, `weightedSum`, `valueFun`, `minimizers`, `IsMinimizingSeq`, `ray_invariance`, `reduction_to_anchored`, `negligible_normalization` |
| Section 3, Theorems 3.1–3.2, Corollary 3.3, Remarks 3–4, Definition 1, Proposition 3.4, Corollary 3.5, Remark 6 | `Papers/arxiv_2606_24493/GenericUniqueness.lean`: `objective_invariance_minimizers`, `objective_invariance_min_seq`, `bi_objective_countable_exceptional`, `attainableSet`, `valueFun_eq_iInf_attainableSet`, `exposedSet`, `exposedSet_eq_inter`, `exposedSet_subsingleton_ae`, `isEfficient_of_mem_minimizers`, `nondominated_of_mem_exposedSet`, `asymptoticallyExposed`, `asymptoticallyExposed_eq_closure_inter`, `asymptoticallyExposed_unique_ae`, `nondominated_of_mem_asymptoticallyExposed` |
| Subsection 3.1, Remark 5 & Example 1 | `Papers/arxiv_2606_24493/LpAndExample.lean`: `idealPoint`, `lpScalarization`, `lpMinimizers`, `lpMinimizers_eq_minimizers`, `lpScalarization_objective_invariance_minimizers`, `isEfficient_of_mem_lpMinimizers`, `lpScalarization_one_eq`, `linearFrontReal`, `linearFrontObj`, `linearFront_attainableSet`, `linearFront_all_nondominated`, `linearFront_minimizers_gt`, `linearFront_minimizers_lt`, `linearFront_minimizers_half`, `linearFrontLpMinimizerPoint`, `linearFront_lpMinimizer_unique`, `linearFront_lpMinimizer_surjective_interior` |

## Formalization Notes

- **Indexing and extended-real representation**: Coordinates use 0-based `Fin N` indexing in Lean rather than the 1-based indexing `1, ..., N` of `.source/main.tex` (e.g., `lam 0, lam 1` in `Papers/arxiv_2606_24493/LpAndExample.lean` correspond to $\lambda_1, \lambda_2$ in Example 1, `main.tex:551-579`). Extended-real objectives $f_i : U \to \mathbb{R} \cup \{+\infty\}$ are typed as `Fin N → U → WithTop ℝ`, while infima (`valueFun`, `idealPoint`) take values in `EReal` (`[-∞, +∞]`).
- **Effective-domain attainable set and standing hypotheses**: Following Eq. (2.2) (`main.tex:198-203`), `attainableSet f` and `exposedSet f lam` are subsets of `Fin N → ℝ` (`f(dom f)` and `f(M_λ)`), and `isEfficient_of_mem_minimizers` (Remark 4, `main.tex:488-494`) states Pareto efficiency on `domain f` under the standing feasibility hypothesis `(domain f).Nonempty` (`main.tex:186-196`). Similarly, Remark 5 (`main.tex:496-531`) assumes `(domain f).Nonempty` and `∀ i, ⊥ < idealPoint f i` so the ideal point lies in `ℝ^N`.
