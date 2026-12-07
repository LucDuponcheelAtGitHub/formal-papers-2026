# A Unified Control-Theoretic Framework for Saddle-Point Dynamics in Constrained Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2604.09252v2`:

> Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
> *"A Unified Control-Theoretic Framework for Saddle-Point Dynamics in Constrained Optimization"*,
> `arXiv:2604.09252v2` (2026).

---

## Formalization Notes

The notes below document two technical points encountered while formalizing
Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*"A Unified Control-Theoretic Framework for Saddle-Point Dynamics in Constrained Optimization"*
(`arXiv:2604.09252v2`): a regularity repair in Theorem 4.1(ii) and a subspace-refined
derivative-gain tightening complementing the literal Theorem 4.2 statement. Both items correspond
to `sections/unifying_framework.tex`, and all core results hold under standard Lean axioms.

---

### 1. Differentiability Order of the Coordinate Diffeomorphism in Theorem 4.1(ii)

- **Source location (`arXiv:2604.09252v2`)**: `sections/unifying_framework.tex`, Section 4.1,
  Theorem 4.1, item (ii) (coordinate transformation $T(x, \lambda) = (x, \lambda - k_p h(x))$),
  and its proof.
- **Statement in `arXiv:2604.09252v2`**: Theorem 4.1 assumes that $f : \mathbb{R}^n \to \mathbb{R}$
  is continuously differentiable ($C^1$) and $h : \mathbb{R}^n \to \mathbb{R}^m$ is twice
  continuously differentiable ($C^2$), with $k_p \ge 0$, $k_i > 0$, and $k_d \ge 0$. Item (ii)
  states that if $k_d = 0$, the coordinate transformation
  $T(x, \lambda) = (x, \lambda - k_p h(x))$ is a *smooth* ($C^\infty$) global diffeomorphism, and
  its proof begins *"note that since $h$ is smooth, the map $T$ is smooth, and so is its inverse"*.
- **Note**: For $k_p > 0$, the dual component of $T(x, \lambda)$ subtracts $k_p h(x)$, so
  $T$ inherits the exact differentiability class of $h$. When $h \in C^2 \setminus C^3$, $T$ and
  $T^{-1}$ are global $C^2$ diffeomorphisms (with nonsingular Fréchet derivative everywhere), not
  $C^\infty$ diffeomorphisms.
- **Formal counterexample (`Papers/arxiv_2604_09252/UnifiedFramework.lean`)**:
  `Papers.arxiv_2604_09252.c2NonSmoothProblem` and
  `Papers.arxiv_2604_09252.c2NonSmoothProblem_counterexample` construct the feasible
  $(n, m) = (1, 1)$ problem with $f(x) = \frac{1}{2}\|x\|^2 \in C^\infty$,
  $h(x)_0 = x_0^2 |x_0| \in C^2$ ($h(0) = 0$), and admissible gains $(k_p, k_i, k_d) = (1, 1, 0)$,
  verifying that `Papers.arxiv_2604_09252.pidCoordTransform` and its inverse are $C^2$ while
  `¬ ContDiff ℝ 3 (Papers.arxiv_2604_09252.pidCoordTransform Papers.arxiv_2604_09252.c2NonSmoothProblem.h 1)`
  (and hence $T \notin C^\infty$).
- **Amended statements (`Papers/arxiv_2604_09252/UnifiedFramework.lean`)**:
  - `Papers.arxiv_2604_09252.pidCoordDiffeomorph`: for any $r \in \mathbb{N} \cup \{\infty, \omega\}$
    and $h \in C^r$, $T$ is a global $C^r$ diffeomorphism on $\mathbb{R}^n \times \mathbb{R}^m$;
  - `Papers.arxiv_2604_09252.pidCoordDiffeomorphTwo` and
    `Papers.arxiv_2604_09252.EqConstrainedProblem.unified_pid_framework`:
    under the stated hypothesis $h \in C^2$, $T$ is a global $C^2$ diffeomorphism;
  - `Papers.arxiv_2604_09252.pidCoordDiffeomorphOne`: under $h \in C^1$ (matching the remark
    following Theorem 4.1 in Section 4.1 of `sections/unifying_framework.tex`), $T$ is a global
    $C^1$ diffeomorphism;
  - `Papers.arxiv_2604_09252.pidCoordDiffeomorphSmooth`: under $h \in C^\infty$, $T$ is a global
    $C^\infty$ diffeomorphism.

---

### 2. Theorem 4.2 Literal Rate and Subspace-Refined Derivative-Gain Tightening

- **Source location (`arXiv:2604.09252v2`)**: `sections/unifying_framework.tex`, Section 4.2,
  Theorem 4.2 (definitions of $P$, $\alpha$, and $c$, and proof via Lemma A.1).
- **Literal Theorem 4.2 formalization (`Papers/arxiv_2604_09252/AffineConvergence.lean`)**:
  Under Assumptions (A1)–(A2) ($\rho$-strongly convex, $L$-smooth $f : \mathbb{R}^n \to \mathbb{R}$
  and $a_{\min} I_m \preceq A A^\top \preceq a_{\max} I_m$ with $a_{\min}, a_{\max} > 0$),
  Theorem 4.2 states that for any $k_p \ge 0$, $k_i > 0$, and $k_d \ge 0$, the affine PID
  saddle-point flow is strongly infinitesimally contracting with respect to $\|\cdot\|_P$ at rate
  $$c = \frac{1}{2} \alpha k_i \frac{a_{\min}}{1 + k_d a_{\max}}, \qquad
    \alpha = \frac{1}{2} \min\left\{\frac{1}{L + k_p a_{\max}},\,
      k_i^{-1} \frac{\rho}{a_{\max}}\right\},$$
  deduced from Lemma A.1 with $m_{\min} = 1$, $m_{\max} = 1 + k_d a_{\max}$, $b_{\min} = \rho$,
  and $b_{\max} = L + k_p a_{\max}$. This is formalized verbatim by
  `Papers.arxiv_2604_09252.affinePIDAlpha`, `Papers.arxiv_2604_09252.affinePIDRate`,
  `Papers.arxiv_2604_09252.posDef_affinePIDLyapunovMatrix`,
  `Papers.arxiv_2604_09252.affine_pid_contractivity`,
  `Papers.arxiv_2604_09252.isStronglyContractingAutonomousOn_affinePIDSaddleWeightedField`,
  `Papers.arxiv_2604_09252.affinePIDLyapunovFunction_le_exp_mul`, and
  `Papers.arxiv_2604_09252.norm_primalDualToWeighted_sub_equilibrium_le_of_disturbance`.
- **Subspace-refined rate tightening (`Papers/arxiv_2604_09252/SaddleMatrix.lean`, `AffineConvergence.lean`, and `AffineConvergenceSharp.lean`)**:
  When $m < n$ and $k_d > 0$, the metric $M = I_n + k_d A^\top A$ satisfies $M x = x$ on $\ker A$,
  so $(1 + k_d a_{\min}) I_n \preceq M$ does not hold on $\ker A$ (which is why
  `arXiv:2604.09252v2` sets $m_{\min} = 1$). Replacing $M$ in the intermediate LMI proof by the
  subspace-modified matrix $\tilde{M} = (1 + k_d a_{\min})(I_n - P_A) + P_A + k_d A^\top A$
  (where $P_A = A^\top (A A^\top)^{-1} A$) leaves $P S$ unchanged and satisfies $P \preceq \tilde{P}$,
  so the tighter numerator $1 + k_d a_{\min} \ge 1$ remains valid for all $m \le n$
  (`Papers.arxiv_2604_09252.saddle_contractivity_lmi_one_add_smul` in `SaddleMatrix.lean`).
  The sharpened definitions and theorem `Papers.arxiv_2604_09252.affinePIDAlphaSharp`,
  `Papers.arxiv_2604_09252.affinePIDRateSharp`,
  `Papers.arxiv_2604_09252.posDef_affinePIDLyapunovMatrix_sharp`, and
  `Papers.arxiv_2604_09252.affine_pid_contractivity_sharp` (together with
  `affinePIDAlpha_le_affinePIDAlphaSharp` and `affinePIDRate_le_affinePIDRateSharp`)
  establish $c_{\mathrm{sharp}} \ge c$ for all admissible parameters.
- **Note on earlier `v1` parameters (`Papers/arxiv_2604_09252/AffineConvergence.lean`)**:
  An earlier preprint draft (`v1`) had used $b_{\min} = \rho + k_p a_{\min}$ alongside
  $m_{\min} = 1 + k_d a_{\min}$ in Theorem 4.2 before `arXiv:2604.09252v2` updated Theorem 4.2
  to use $b_{\min} = \rho$ and $m_{\min} = 1$. For completeness,
  `Papers/arxiv_2604_09252/AffineConvergence.lean` retains the `v1` rate definitions
  `Papers.arxiv_2604_09252.affinePIDAlphaPaper` and `Papers.arxiv_2604_09252.affinePIDRatePaper`,
  `Papers.arxiv_2604_09252.affine_pid_contractivity_paper` (proving that rate holds when
  $k_p = 0$ or $m = n$), and `Papers.arxiv_2604_09252.affineRatePaper_counterexample` on
  $(n, m) = (2, 1)$ with $f(x_0, x_1) = x_0^2 + \frac{1}{2} x_1^2$, $A = [1 \;\; 0]$, and
  $(k_p, k_i, k_d) = (18, 190, 1)$, confirming why $b_{\min} = \rho$ is required on $\ker A$ when
  $m < n$ and $k_p > 0$.

## Source & Attribution

- **Title**: *A Unified Control-Theoretic Framework for Saddle-Point Dynamics in Constrained Optimization*
- **Authors**: Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros (Automatic Control Laboratory, ETH Zürich; Control and Automation Group, inspire AG; supported as part of NCCR Automation funded by the Swiss National Science Foundation, grant number `51NF40_225155`)
- **Copyright**: Copyright © 2026 Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros, retained under the license below
- **Source**: https://arxiv.org/abs/2604.09252 (formalized version: `arXiv:2604.09252v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2604_09252/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2604.09252v2`, translating its mathematical definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors, ETH Zürich, inspire AG, or the Swiss National Science Foundation is implied.

---

## Scope

- **Mathematical coverage**: Covers all mathematical definitions, lemmas, theorems, special-case flow reductions, singular-perturbation projector limits, quadratic-programming KKT formulas, bilevel optimization reductions, and appendix block-matrix linear matrix inequalities in `arXiv:2604.09252v2` under standard Lean axioms:
  - Contraction theory on $P$-weighted Euclidean spaces, matrix logarithmic norms $\mu_P(A)$, Lyapunov LMIs, smooth and Rademacher strong infinitesimal contraction, incremental exponential trajectory bounds, unique equilibria, and input-to-state stability (ISS);
  - Equality-constrained optimization problems, Lagrangians, stationary points, open-loop primal-dual plant dynamics, PID multiplier feedback, PID-CMO, state-dependent Riemannian metric $M(x) = I_n + k_d J_h(x)^\top J_h(x) \succ 0$, augmented Lagrangian $L_{\mathrm{aug}}$, and closed-loop PID saddle-point flows (PID-SPF);
  - Theorem 4.1 (integral-state reduction, coincidence of PID-CMO equilibria, PID-SPF equilibria, and stationary points, global $C^r$ proportional coordinate diffeomorphism $T(x, \lambda) = (x, \lambda - k_p h(x))$ and PI trajectory conjugacy, Riemannian saddle-point flow representation, Arrow–Hurwicz–Uzawa and augmented Lagrangian special cases, and the $k_d \to \infty$ Woodbury convergence to the null-space projector $I_n - A^\top (A A^\top)^{-1} A$);
  - Lemma A.1 (positive definiteness of the block Lyapunov matrix $P$, Schur-complement contractivity LMI $S^\top P + P S \preceq -2 c P$, and $P$-weighted logarithmic norm bound $\mu_P(S) \le -c$, together with subspace-refined metric bounds for $M = I_n + k_d A^\top A$ when $m \le n$);
  - Theorem 4.2 and Section 4.2 (pointwise Rademacher Hessian symmetry and Loewner sandwich $\rho I_n \preceq \nabla^2 f(x) \preceq L I_n$ without assuming $f \in C^2$, global exponential contraction for all admissible PID gains with subspace-refined rate tightening via $1 + k_d a_{\min}$, unique primal-dual equilibrium and unique global constrained minimizer with quadratic growth, exponential decay of the quadratic Lyapunov function $V(x, \xi)$, and bounded-disturbance ISS);
  - Section 5 mathematical models (equality-constrained quadratic programming closed-form KKT solution and $(n, m) = (10, 2)$ benchmark across $k_d \in \{0, 4, 8\}$, strongly convex lower-level bilevel optimization reduction to single-level equality-constrained optimization, smoothness and joint convexity of the log-sum-exp / quadratic leader-follower objective, and derivative-gain primal noise attenuation).
- **Empirical plots**: Forward-Euler / SciPy numerical trajectory plots in Figures 2 and 3 (`sections/numerical_results.tex`) are empirical illustrations; all underlying analytical formulas, parameter regimes, and rate comparisons are formalized in `Applications.lean`.
- **Formalization notes**: The $C^2$ vs. $C^\infty$ regularity repair for $T$ under $h \in C^2$ in Theorem 4.1(ii) and the subspace-refined $1 + k_d a_{\min}$ rate tightening complementing the literal Theorem 4.2 formalization (together with the retained `v1` diagnostic counterexample) are documented in `## Formalization Notes`.

---

## Module Architecture & Section Mapping

| Paper section (`arXiv:2604.09252v2`) | Lean module | Principal contents |
|:--- |:--- |:--- |
| Section 2 (`sections/preliminaries.tex`) | `PaperLib.Analysis.ODE.Contraction` | `Matrix.WeightedEuclidean`, `Matrix.PosDef.weightedLogNorm`, Bullo's LMI equivalence `Matrix.PosDef.weightedLogNorm_le_iff`, `ODE.IsStronglyContractingOn`, `ODE.IsStronglyContractingAutonomousOn`, Rademacher and smooth contraction bridges, unique equilibrium and ISS theorems |
| Section 3 & Section 4.1 (`sections/problem_setup.tex`, `sections/unifying_framework.tex`) | `Papers.arxiv_2604_09252.Defs` | `Papers.arxiv_2604_09252.jacobian`, `Papers.arxiv_2604_09252.EqConstrainedProblem`, `lagrangian`, `IsStationaryPoint`, `isStationaryPoint_iff_isOpenLoopEquilibrium` (Lemma 3.1), `pidController`, `IsPIDCMOTrajectory`, `pidMetric`, `posDef_pidMetric`, `augLagrangian`, `IsPIDSPFTrajectory`, `riemannianSaddleVectorField`, `quadraticBenchmark` |
| Section 4.1 (`sections/unifying_framework.tex`) | `Papers.arxiv_2604_09252.UnifiedFramework` | Integral-state reduction `isOpenLoopTrajectory_iff_isPIDSPFTrajectory`, equilibrium equivalences `isPIDCMOEquilibrium_iff_isPIDSPFEquilibrium` and `isPIDSPFEquilibrium_iff_isStationaryPoint`, `pidCoordDiffeomorph` ($C^r$, $C^1$, $C^2$, $C^\infty$) and `c2NonSmoothProblem_counterexample`, PI conjugacy `isPIDCMOTrajectory_zero_kd_iff_isPIDSPFTrajectory`, Riemannian flow equivalence `isPIDSPFTrajectory_iff_riemannianSaddle`, Theorem 4.1 `unified_pid_framework`, Arrow–Hurwicz–Uzawa & augmented Lagrangian specializations, `nullSpaceProjector`, Woodbury identity & $k_d \to \infty$ limit `tendsto_inv_one_add_smul_transpose_mul_atTop` |
| Appendix A (`sections/appendix.tex`) | `Papers.arxiv_2604_09252.SaddleMatrix` | `scaledSaddleMatrix`, `saddleLyapunovMatrix`, `saddleAlpha`, `saddleRate`, Lemma A.1 `posDef_saddleLyapunovMatrix`, `saddle_contractivity_lmi`, `saddle_contractivity_lmi_iff_weightedLogNorm`, `weightedLogNorm_scaledSaddleMatrix_le`, and subspace-refined metric bounds `posDef_saddleLyapunovMatrix_one_add_smul`, `saddle_contractivity_lmi_one_add_smul`, `weightedLogNorm_scaledSaddleMatrix_one_add_smul_le` |
| Section 4.2 (`sections/unifying_framework.tex`) | `Papers.arxiv_2604_09252.AffineConvergence` | `affineEqConstrainedProblem`, `affinePIDSaddleVectorField`, `primalDualToWeighted`, Rademacher Hessian symmetry `isSymm_hessianMatrix` and Loewner bounds `hessianMatrix_bounds`, Theorem 4.2 (`affinePIDAlpha`, `affinePIDRate`, `posDef_affinePIDLyapunovMatrix`, `affine_pid_contractivity`), unique equilibrium & global constrained minimizer `existsUnique_affine_equilibrium_and_constrained_min`, quadratic Lyapunov decay `affinePIDLyapunovFunction_le_exp_mul`, ISS `norm_primalDualToWeighted_sub_equilibrium_le_of_disturbance`, and retained `v1` rate theorem `affine_pid_contractivity_paper` / counterexample `affineRatePaper_counterexample` |
| Section 4.2 (`sections/unifying_framework.tex`) | `Papers.arxiv_2604_09252.AffineConvergenceSharp` | Comparison lemmas `affinePIDAlpha_le_affinePIDAlphaSharp`, `affinePIDRate_le_affinePIDRateSharp`, and subspace-refined contractivity `affine_pid_contractivity_sharp` |
| Section 5 (`sections/numerical_results.tex`) | `Papers.arxiv_2604_09252.Applications` | `quadraticProgram`, closed-form KKT solution `isStationaryPoint_quadraticProgram_iff` & `existsUnique_isMinOn_feasibleSet_quadraticProgram`, $(n, m) = (10, 2)$ benchmark `tenVarQPMatrixQ` / `tenVarQPMatrixA` & `kd ∈ {0, 4, 8}` rate monotonicity, `BilevelProblem` & strongly convex reduction `stronglyConvex_bilevel_reduction`, `logSumExpUpperObjective` smoothness & convexity, `quadraticLowerObjective` & `bilevelCoupledMatrix`, and derivative-gain noise attenuation `norm_inv_one_add_smul_transpose_mul_toEuclideanLin_le_of_norm_le` |
