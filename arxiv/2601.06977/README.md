# Alternating Direction Method of Multipliers for Nonlinear Constrained Convex Problems (`arXiv:2601.06977v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, convergence theorems, ergodic
convergence rates, distributed reformulations, and Douglas–Rachford splitting derivations in:

> Zhengjie Xiong and Yangyang Xu, *"Alternating Direction Method of Multipliers for nonlinear
> constrained convex problems and applications to distributed resource allocation and constrained
> machine learning"*, [`arXiv:2601.06977v2`](https://arxiv.org/abs/2601.06977) (math.OC, 2026).

## Verification Scope

All declarations live in `namespace Papers.arxiv_2601_06977` and are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Empirical
convergence plots and communication-round tables in Section 4 (`fig:gap-*`, `fig:kkt-*`,
`tab:quad_comm`) are numerical experiments and are outside the scope of formal proof; all convex
optimization models in Section 4 (including quadratic and logistic-loss formulations and Slater
regularity) are formalized.

## Module Guide

* `Papers/arxiv_2601_06977.lean` — Top-level umbrella module re-exporting all submodules below.
* `Papers/arxiv_2601_06977/ProblemAndAlgorithm.lean` — Structured two-block nonlinearly constrained
  convex optimization problem `(P)`, KKT optimality conditions (`Assumption 1`,
  ), Nonlinear ADMM (`Algorithm 1`, ), and equivalence
  with the slack-augmented variable-splitting reformulation.
* `Papers/arxiv_2601_06977/CoreInequality.lean` — Subproblem optimality inequalities, the one-step primal-dual inequality (`Lemma 3.1`, ), the KKT
  saddle-point inequality (`Lemma 3.2`, ), and the primal objective lower bound.
* `Papers/arxiv_2601_06977/LyapunovAnalysis.lean` — Golden-ratio over-relaxation threshold
  `(1 + √5) / 2`, Lyapunov energy functional `V_k`, ergodic rate constants (`c₁, c₂, c₃, c₄, M`),
  ergodic averages (`x̄^K, ȳ^K, r̄₁^K, r̄₂^K`), dual-ball maximization, and
  deterministic quasi-Fejér convergence lemmas.
* `Papers/arxiv_2601_06977/ApplicationsAndDRS.lean` — Distributed resource allocation
  ( ↔ ), distributed worker/server
  updates (–),
  distributed constrained machine learning consensus reformulation ( ↔
  ) and closed-form server/averaging update, convexity and Slater regularity of
  the quadratic and logistic-loss models in Section 4, and the Appendix A Douglas–Rachford splitting
  dual derivation and rescaling.
* `Papers/arxiv_2601_06977/Convergence.lean` — Lyapunov descent inequality,
  telescoping dual-step summability,
  and global convergence of feasibility residuals and objective values (`Theorem 3.3`,
  ).
* `Papers/arxiv_2601_06977/ConvergenceRate.lean` — Ergodic variational inequality,
  `O(1/K)` ergodic convergence rates for constraint violations and two-sided objective gaps
  (`Theorem 3.4`), a concrete counterexample (`rateM_literal_counterexample`) for the omitted
  `k = 1` dual-step term in the literal `c₄` formula, and a concrete `2 × 2` nonlinearly
  constrained non-vacuity witness (`witnessProblem_nonvacuous`).

## Formalization Notes

1. **Initial `k = 1` dual-step term in the ergodic rate constant `c₄`
   (`main.tex:1309-1310` vs. `main.tex:1407-1412`, `arXiv:2601.06977v2`)**:
   In the proof of Theorem 3.4 (`main.tex:1407-1412`), the sum of dual-step residuals over
   $k = 1, \ldots, K$ splits off the $k = 1$ term
   $c_1(\|\mathbf{u}_1^1 - \mathbf{u}_1^0\|^2 + \|\mathbf{u}_2^1 - \mathbf{u}_2^0\|^2)$ before
   bounding the tail $k = 2, \ldots, K$ by $c_1 c_3$. In the theorem statement
   (`main.tex:1309-1310`), the formula for $c_4$ omits this $k = 1$ initial step term
   (effectively assuming $\mathbf{u}_1^1 = \mathbf{u}_1^0$ and $\mathbf{u}_2^1 = \mathbf{u}_2^0$).
   * **Counterexample**: Under all standing assumptions of Theorem 3.4, on the 1D problem
     $f(x) = |x|$, $g(y) = 0$, equality constraint $x - y = 0$ (and trivial $h \equiv 0$, $B = 0$)
     with $\beta_1 = \beta_2 = 1$, $\gamma_1 = \gamma_2 = 6/5 \in (0, (1+\sqrt{5})/2)$,
     $x^0 = y^0 = u_1^0 = s^0 = 0$, $u_2^0 = 5$, and $K = 1$, we have
     $(x^*, y^*, u_1^*, u_2^*) = (0, 0, 0, 0)$ and $\bar{x}^1 = x^2 = 1$, $\bar{y}^1 = y^2 = 0$,
     giving objective gap $1 > 0.993 > M_{\mathrm{literal}}(0.001, 0.001) / 1$, formalized in
     `Papers.arxiv_2601_06977.rateM_literal_counterexample`
     (`Papers/arxiv_2601_06977/ConvergenceRate.lean`).
   * **Formalization**: Include the $k = 1$ term
     $c_1(\|\mathbf{u}_1^1 - \mathbf{u}_1^0\|^2 + \|\mathbf{u}_2^1 - \mathbf{u}_2^0\|^2)$ in
     $c_4$ (`rateC4Sharp` / `rateMSharp` in `Papers/arxiv_2601_06977/LyapunovAnalysis.lean` and
     `Papers/arxiv_2601_06977/ConvergenceRate.lean`), which makes Theorem 3.4 (`ergodic_constraint_rate`,
     `ergodic_objective_rate`) hold for arbitrary initializations without requiring
     $\mathbf{u}^1 = \mathbf{u}^0$.

## Source & Attribution

* **Title**: *Alternating Direction Method of Multipliers for nonlinear constrained convex problems
  and applications to distributed resource allocation and constrained machine learning*
* **Authors / Creators**: Zhengjie Xiong, Yangyang Xu
* **Copyright**: Copyright © 2026 Zhengjie Xiong, Yangyang Xu
* **Source Identifier**: `arXiv:2601.06977v2` (math.OC, 2026-02-27),
  https://arxiv.org/abs/2601.06977
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties of
  any kind, as set forth in Section 5 of the CC BY 4.0 legal code.
* **Adaptation / Modification Notice**: This directory and `Papers/arxiv_2601_06977.lean`
  constitute an adapted work containing an AI-generated Lean 4 formalization and accompanying
  documentation translated and formalized from `arXiv:2601.06977v2`.
* **Non-Endorsement**: No endorsement of this formalization by Zhengjie Xiong or Yangyang Xu is
  implied.
