# Duality in Optimization: A Visual Tutorial (`arXiv:2609.23751`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohini Bariya, *Duality in Optimization: A Visual Tutorial* (`arXiv:2609.23751`, submitted 2026-09-20), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Mohini Bariya, *Duality in Optimization: A Visual Tutorial* (`arXiv:2609.23751`, submitted 2026-09-20; source file `main.tex`).

### 1. Dual Multiplier Sign in Section 2 (`main.tex`, line 220)

- **Source text**: In Section 2, the primal constraint is $x \le 0$, the linear penalty is $I(x) = -\lambda x$ with $\lambda \le 0$ (`main.tex`, lines 186–188), and the Lagrangian is $L(x, \lambda) = f(x) - \lambda x$ (`main.tex`, line 197). The primal min-max problem is written $\min_x \max_{\lambda \le 0} L(x, \lambda)$ (`main.tex`, line 212), and all subsequent dual expressions in the paper (`main.tex`, lines 234, 307, 341) take the maximum over $\lambda \le 0$. However, on line 220 of `main.tex`, the dual problem is displayed as
  $$\max_{\lambda \ge 0} \min_x L(x, \lambda).$$
- **Discrepancy & counterexample**: With $L(x, \lambda) = f(x) - \lambda x$ and primal feasible set $x \le 0$, maximizing over $\lambda \ge 0$ reverses the sign of the penalty and does not give a lower bound on the primal optimum. In `Papers.arxiv_2609_23751.dual_nonneg_weak_duality_counterexample` (`Papers/arxiv-2609.23751/LagrangianDuality.lean`), taking the smooth strictly convex objective $f(x) = (x + 1)^2$ yields primal optimal value $\inf_{x \le 0} f(x) = f(-1) = 0$, whereas at $\lambda = 2 \ge 0$ we have $g(2) = \inf_x ((x + 1)^2 - 2x) = 1 > 0$, so $\sup_{\lambda \ge 0} g(\lambda) > \inf_{x \le 0} f(x)$.
- **Formalization repair**: Weak duality (`Papers.arxiv_2609_23751.dualOptValue_le_primalValue` and `general_weak_duality`) is formalized over the dual-feasible domain $\lambda \le 0$, matching lines 188, 201, 212, 234, 307, and 341 of `main.tex`.

### 2. Feasibility of the Unconstrained Minimizer in Section 3.1 (`main.tex`, lines 322–337)

- **Source text**: When the unconstrained maximizer $\hat\lambda$ of the concave dual function $g(\lambda)$ satisfies $\hat\lambda > 0$, Section 3.1 concludes that the dual maximizer on $\lambda \le 0$ is $\lambda^* = 0$ with $g(0) = \min_x f(x)$, corresponding to the unconstrained optimum of the original problem.
- **Formalization note**: Under the hypotheses of `Papers.arxiv_2609_23751.primal_dual_optimal_point_dichotomy` (global Lagrangian minimizers $x^*(\lambda)$ for all $\lambda$, stationarity $g'(\hat\lambda) = -x^*(\hat\lambda) = 0$, and $\hat\lambda > 0$), primal feasibility $x^*(0) \le 0$, zero duality gap $g(0) = f(x^*(0)) = \inf_{x \in \mathbb{R}} f(x)$, and complementary slackness hold unconditionally without assuming convexity of $f$, because $f(x^*(0)) \le f(0) \le f(x^*(0)) - \hat\lambda x^*(0)$ forces $\hat\lambda x^*(0) \le 0$ and hence $x^*(0) \le 0$. Separately, `Papers.arxiv_2609_23751.convexOn_global_min_nonpos_of_pos_deriv_zero` shows that any global minimizer $x_0$ of a convex function $f$ differentiable at $0$ with $f'(0) > 0$ satisfies $x_0 \le 0$.

## Source & Attribution

- **Title**: *Duality in Optimization: A Visual Tutorial*
- **Author(s)**: Mohini Bariya (Rhiza Research)
- **Copyright**: Copyright © 2026 Mohini Bariya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23751v1 (`arXiv:2609.23751v1`, submitted 2026-09-20); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, derivations, and theorems across Sections 2–3 and Appendix A of `arXiv:2609.23751` under standard Lean axioms, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` optimization and convex-analysis carriers (`VariationalAnalysis.charIndicator`, `Optimization.iSup_iInf_le_iInf_iSup`, `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, and `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq`):

1. **Constrained Optimization, Lagrangian Relaxation, Two-Player Games & Dual Concavity** (`Papers/arxiv-2609.23751/LagrangianDuality.lean`):
   - Extended-real feasibility indicator $I[x] = \chi_{(-\infty, 0]}(x)$ (`feasibilityIndicator`), penalized objective $J(x) = f(x) + I[x]$ (`penalizedObjective`), linear penalty relaxation $I(x) = -\lambda x$ (`linearPenalty`), and global lower-bound inequality $I(x) \le I[x]$ for $\lambda \le 0$ (`linearPenalty_le_feasibilityIndicator`).
   - Lagrangian $L(x, \lambda) = f(x) - \lambda x$ (`lagrangian`) and general scalar inequality Lagrangian $L(x, \lambda) = f(x) - \lambda c(x)$ (`generalLagrangian`), exact recovery $\sup_{\lambda \le 0} L(x, \lambda) = J(x)$ (`iSup_Iic_zero_lagrangian_eq_penalizedObjective`), and primal min-max reformulation $\inf_{x \le 0} f(x) = \inf_x \sup_{\lambda \le 0} L(x, \lambda)$ (`primal_minmax_eq_primalValue`).
   - Weak duality $\sup_{\lambda \le 0} g(\lambda) \le \inf_{x \le 0} f(x)$ (`dualOptValue_le_primalValue` and `general_weak_duality`), together with a formal counterexample (`dual_nonneg_weak_duality_counterexample`) addressing the $\lambda \ge 0$ sign typo on line 220 of `main.tex`.
   - Two-player game saddle-point optimality equivalence (`saddlePoint_optimality`, `saddlePoint_of_primal_dual_eq`).
   - Concavity of the dual function $g(\lambda) = \inf_x [f(x) - \lambda x]$ (`convex_hypograph_dualFun`, `concaveOn_dualValue`, `concaveOn_generalDualValue`) for arbitrary (possibly nonconvex) objectives $f$.
2. **The Fenchel Dual & Supporting Hyperplanes** (`Papers/arxiv-2609.23751/FenchelDuality.lean`):
   - Fenchel conjugate $f^*(\lambda) = \sup_x (\lambda x - f(x))$ (`fenchelDual` and real-valued `fenchelDualValue`) and the exact negation identity $-g(\lambda) = f^*(\lambda)$ (`neg_dualFun_eq_fenchelDual`, `dualFun_eq_neg_fenchelDual`, `neg_dualValue_eq_fenchelDualValue`).
   - Supporting hyperplane parameterization (`fenchelDual_le_coe_iff_forall_sub_le`, `sub_fenchelDualValue_le`, `sub_fenchelDualValue_eq_iff_isMaxOn`), equivalence with subgradients (`mem_subdifferential_iff_isMaxOn_sub`), and tangent lines of differentiable convex functions (`hasDerivAt_convexOn_supporting_line`).
   - Convexity of $f^*(\lambda)$ for arbitrary $f$ (`convex_epigraph_fenchelDual`, `convexOn_fenchelDualValue`) and Fenchel–Moreau biconjugate recovery $f^{**}(x) = f(x)$ for continuous convex functions (`fenchelDual_biconjugate_eq_of_convexOn_continuous`).
3. **Envelope Theorem, Primal-Dual Optimal Point Dichotomy & Shadow Price** (`Papers/arxiv-2609.23751/OptimalityAndEnvelope.lean`):
   - Both the smooth chain-rule derivation (`envelope_deriv_smooth`, `envelope_deriv_general_smooth`) and an analytic sandwich envelope theorem requiring only continuity of $x^*(\lambda)$ (`envelope_deriv_of_isMinOn_continuousAt`, `envelope_deriv_general_of_isMinOn_continuousAt`) for $g'(\lambda) = -x^*(\lambda)$ (and $g'(\lambda) = -c(x^*(\lambda))$).
   - Concave dual maximization dichotomy on $(-\infty, 0]$ (`concaveOn_dual_maximizer_dichotomy`), full primal-dual optimality characterization (`primal_dual_optimal_point_dichotomy`), complementary slackness $\lambda^* x^* = 0$, and gradient stationarity $f'(x^*) = \lambda^*$.
   - Constraint-perturbation value function $v(\varepsilon) = \inf_{x \le \varepsilon} f(x)$ (`perturbedPrimalValue`), global shadow-price lower bound $f(x^*) + \lambda^* \varepsilon \le v(\varepsilon)$ (`perturbedPrimalValue_ge_shadow_price_bound`), marginal shadow-price derivative $v'(0) = \lambda^*$ (`shadow_price_hasDerivAt_of_active_branch`), and concrete quadratic witnesses (`constrained_quadratic_witness`, `unconstrained_quadratic_witness`).

## Source Correspondence

| Paper section / label (`main.tex`) | Lean declarations (`Papers.arxiv_2609_23751.*`) |
|:--- |:--- |
| Section 2 (Fig. 2, lines 158–223) | `feasibilityIndicator`, `penalizedObjective`, `linearPenalty`, `lagrangian`, `linearPenalty_le_feasibilityIndicator`, `iSup_Iic_zero_lagrangian_eq_penalizedObjective`, `primal_minmax_eq_primalValue`, `dualOptValue_le_primalValue`, `dual_nonneg_weak_duality_counterexample` |
| Section 2.1 & 2.1.1 (Fig. 5, lines 224–246) | `dualFun`, `dualValue`, `dualFun_zero`, `dualFun_le_f_zero`, `saddlePoint_optimality`, `saddlePoint_of_primal_dual_eq` |
| Section 2.1.2 (lines 248–270) | `convex_hypograph_dualFun`, `concaveOn_dualValue`, `convex_hypograph_generalDualFun`, `concaveOn_generalDualValue` |
| Section 3 (Figs. 8–9, lines 271–305) | `fenchelDual`, `fenchelDualValue`, `neg_dualFun_eq_fenchelDual`, `dualFun_eq_neg_fenchelDual`, `fenchelDual_le_coe_iff_forall_sub_le`, `sub_fenchelDualValue_le`, `sub_fenchelDualValue_eq_iff_isMaxOn`, `hasDerivAt_convexOn_supporting_line`, `convex_epigraph_fenchelDual`, `convexOn_fenchelDualValue`, `fenchelDual_biconjugate_eq_of_convexOn_continuous` |
| Section 3.1 (Fig. 10, footnote 3, lines 306–343) | `general_unconstrained_dual_critical_active`, `concaveOn_isMaxOn_of_hasDerivAt_zero`, `concaveOn_monotoneOn_Iic_of_isMaxOn`, `concaveOn_dual_maximizer_dichotomy`, `convexOn_global_min_nonpos_of_pos_deriv_zero`, `primal_dual_optimal_point_dichotomy` |
| Section 3.2 (lines 345–348) | `perturbedPrimalValue`, `perturbedPrimalValue_zero`, `perturbedPrimalValue_ge_shadow_price_bound`, `shadow_price_hasDerivAt_of_active_branch` |
| Appendix A (lines 352–372) | `envelope_deriv_smooth`, `envelope_deriv_general_smooth`, `envelope_deriv_of_isMinOn_continuousAt`, `envelope_deriv_general_of_isMinOn_continuousAt` |
