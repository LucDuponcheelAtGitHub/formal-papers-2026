# Generation of Custom Solvers in Rust for Convex Optimization (`arXiv:2609.13875v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Hao Zhu, Joschka Boedecker
- **Title**: *Generation of Custom Solvers in Rust for Convex Optimization*
- **Source**: `arXiv:2609.13875v1` (`math.OC`, 2026-09-12), `article.tex`
- **Umbrella module**: `Papers.arxiv_2609_13875` (`Papers/arxiv_2609_13875.lean`)

## Source & Attribution

- **Title**: *Generation of Custom Solvers in Rust for Convex Optimization*
- **Author(s)**: Hao Zhu, Joschka Boedecker
- **Copyright**: Copyright © 2026 Hao Zhu, Joschka Boedecker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13875v1 (`arXiv:2609.13875v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

`arXiv:2609.13875v1` introduces `cvxgenrust`, a code generator that canonicalizes parameterized
convex optimization families into Clarabel quadratic cone programs offline and generates custom
Rust solver crates for runtime parameter updates and affine solution extraction.

This directory formalizes the mathematical content of `arXiv:2609.13875v1` in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproven
conjecture hypotheses:

- Parameterized convex optimization problem families (§1, Eq. (1)),
  convexity of feasible and optimal solution sets, and global optimality of local minimizers.
- Clarabel canonical quadratic cone programs (§2.1, Eq. (2)), their real
  module structure, positive-semidefinite objective convexity, conic Karush–Kuhn–Tucker optimality
  sufficiency, and Clarabel's six primitive cone classes (zero, nonnegative, second-order, positive
  semidefinite, three-dimensional primal/dual exponential, and three-dimensional $\alpha$-power
  cones) together with finite $L^2$ product cones.
- The affine-solve-affine canonicalization and solution-recovery workflow (§2.2,
  $\tilde{\omega} = F[\omega; 1]$ and $x^\star = G[\tilde{x}^\star; 1]$), including the linear
  isomorphism between Euclidean affine maps and homogeneous block matrices and exact preservation
  of feasibility, extended-real optimal values, and global minimizers.
- The worked nonnegative least-squares canonicalization (§2.3, Eq. (3))
  with explicit block matrices $(P, q, A(C), b(d))$ over $\{0\}^m \times \mathbb{R}_+^n$.
- Convexity, feasibility characterizations, attainment theorems, explicit non-degenerate witnesses,
  and Clarabel quadratic-cone canonicalizations for all twelve Appendix benchmark problem families
  (§5: §5.1 Basic examples, §5.2 Semidefinite programming examples, §5.3 Machine learning examples,
  and §5.4 Control and finance examples).

Software API listings in Python/CVXPY and Rust (§2.3) and empirical wall-clock benchmark timings on
an AMD Ryzen 9 7950X CPU (§3) are software and empirical artifacts outside mathematical scope.

## Module Overview

| Paper Section | Module | Mathematical Contents |
|:--- |:--- |:--- |
| §1 (Eq. (1)), §2.1 (Eq. (2)), §2.2 | `Papers/arxiv_2609_13875/ParameterizedConvex.lean` | `Optimization.ParamOptFamily` convexity & local-to-global optimality; `Optimization.QuadraticConeProgram` module structure, PSD convexity & KKT sufficiency; homogeneous matrix correspondence `Optimization.affineMapEquivHomogMatrix`; `Optimization.ConeQPReduction` & `Optimization.AffineCanonicalizer` solution/value transfer |
| §2.1 (cones), §2.3 (Eq. (3)), §5.1 (Benchmark 1) | `Papers/arxiv_2609_13875/NonnegLeastSquares.lean` | Finite $L^2$ product cones `Optimization.clarabelPiCone` & six supported Clarabel cone classes; exact block-matrix canonicalization of nonnegative least squares over $\{0\}^m \times \mathbb{R}_+^n$, homogeneous recovery $G = [I_n\;\; 0\;\; 0]$, attainment, uniqueness under injectivity, and `Fin 2 × Fin 2` KKT witness |
| §5.1 (Benchmarks 2–4) | `Papers/arxiv_2609_13875/BasicBenchmarks.lean` | Box and equality constrained QP (`boxEqQP*`), probability-simplex SOCP (`simplexSOCP*`, sharp threshold $1/\sqrt{n} \le \rho$), and parametric convex QP with matrix parameter $P \in \mathbf{S}_+^n$ (`paramConvexQP*`), with jointly affine Clarabel canonicalizers |
| §5.2 (Benchmarks 5–6) | `Papers/arxiv_2609_13875/SemidefiniteBenchmarks.lean` | Trace-constrained spectraplex SDP (`traceSDP*`, Rayleigh-quotient identity & isometric `svec` canonicalizer) and covariance estimation (`covEst*`, $S_{ii} \ge 0$ feasibility dichotomy, positive-definite weighted `svec` operator, unique attainment & affine canonicalizer) |
| §5.3 (Benchmarks 7–9) | `Papers/arxiv_2609_13875/MachineLearningBenchmarks.lean` | Lasso regression (`lasso*`), soft-margin support vector machine (`svm*`, global attainment for all $y \in \{-1, 1\}^m$), and logistic regression (`logreg*`, exponential-cone canonicalization via `ProperCone.exponentialCone`) |
| §5.4 (Benchmark 10) | `Papers/arxiv_2609_13875/MpcBenchmark.lean` | Finite-horizon linear-quadratic tracking model predictive control on $\mathbb{R}^3 \times \mathbb{R}^2$ (`mpc*`, causal rollout, trajectory compactness, and affine tracking-residual canonicalizer) |
| §5.4 (Benchmarks 11–12) | `Papers/arxiv_2609_13875/ControlFinanceBenchmarks.lean` | Capacitated multi-commodity network flow (`netFlow*`, vertex-edge incidence conservation & LP canonicalizer) and long-only factor-risk portfolio optimization with $\ell_1$ turnover penalty (`portfolio*`, jointly affine canonicalizer in $(\gamma, \mu, w^{\mathrm{prev}}, r^{\mathrm{tar}})$) |

Reusable general foundations for the three-dimensional primal/dual exponential cones and
three-dimensional primal/dual $\alpha$-power cones reside in
`PaperLib/Optimization/Conic/ExponentialCone.lean` and
`PaperLib/Optimization/Conic/PowerCone.lean`.
