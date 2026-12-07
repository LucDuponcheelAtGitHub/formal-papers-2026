# Learning Parametric Monotone Games (`arXiv:2609.02494v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Learning Parametric Monotone Games* by Alberto Bemporad and Tatiana
Tatarenko (`arXiv:2609.02494v1`).

## Formalization Notes

The notes below record three statement and typographical discrepancies in the compiled LaTeX source
`main.tex` of Alberto Bemporad and Tatiana Tatarenko, *Learning
Parametric Monotone Games* (`arXiv:2609.02494v1`), together with their formalized counterexamples
and repairs under standard Lean axioms.

---

### 1. Remark 4.2 (, `main.tex` lines 358–367): Shared vs. Per-Agent Coupled Epigraph Constraints

- **Compiled source statement**: For a nonsmooth pointwise-maximum convex potential
  $\Phi(x) = \max_{j=1,\dots,M} \Phi_j(x)$, Remark 4.2 introduces per-agent slack variables $y_i$
  and rewrites the unconstrained Nash equilibrium problem with costs
  $J_i(x) = \Phi(x) + \Psi_H(x) + \sum_{j \neq i} x_i^\top S_{ij} x_j + r_i^\top x_i + \phi_i(x_{-i})$
  as a generalized Nash equilibrium (GNE) problem with shared constraints
  $\Phi_j(x) \le y_i$ for $j = 1, \dots, M$ and $i = 1, \dots, N$.
- **Note**: Under the standard Rosen shared-constraint GNE condition over the joint feasible
  set $\mathcal{C} = \{(x, y) : \Phi_j(x) \le y_k \ \forall j, k\}$, unilateral deviations
  $(x_i, y_i)$ of agent $i$ with rival variables $(x_{-i}^\star, y_{-i}^\star)$ held fixed must
  also satisfy the rival slack inequalities $\Phi_j(x_i, x_{-i}^\star) \le y_k^\star$ for
  $k \neq i$. While slack tightness $y_i^\star = \max_j \Phi_j(x^\star)$ and forward lifting of
  every unconstrained Nash equilibrium to a Rosen shared-constraint GNE hold unconditionally, the
  rival slack bounds can block profitable unilateral deviations in $x_i$ and introduce spurious
  equilibria. For example, with $N = 2$, $n_1 = n_2 = 1$, $M = 1$, $\Phi_1(x) = x_1 + x_2$,
  $\Psi_H \equiv 0$, $S = 0$, $\phi_i \equiv 0$, and $r = (-2, -2)^\top$, the profile
  $(x^\star, y^\star) = ((0, 0), (0, 0))$ is a Rosen shared-constraint GNE (since rival $2$'s fixed
  slack $y_2^\star = 0$ restricts agent $1$ to $x_1 \le 0$, where $y_1 - 2 x_1 \ge -x_1 \ge 0$),
  whereas the original nonsmooth game $J_i(x) = x_1 + x_2 - 2 x_i$ has strictly decreasing
  unilateral slices $x_i \mapsto x_{-i} - x_i$ and admits no unconstrained Nash equilibrium.
- **Counterexample & repair in Lean**:
  `Papers.arxiv_2609_02494.epigraphSharedGNE_not_isUnconstrainedNE_counterexample` proves the
  two-agent counterexample on `IsEpigraphSharedGNE`,
  `Papers.arxiv_2609_02494.eq_maxPotential_of_isEpigraphSharedGNE` and
  `Papers.arxiv_2609_02494.isEpigraphSharedGNE_of_isUnconstrainedNE` establish slack tightness
  and forward lifting for Rosen shared constraints, and
  `Papers.arxiv_2609_02494.isEpigraphCoupledGNE_iff_isUnconstrainedNE_and_eq_maxPotential` proves
  exact equilibrium equivalence when each agent $i$ enforces its own coupled epigraph inequalities
  $\Phi_j(x_i, x_{-i}^\star) \le y_i$ (`IsEpigraphCoupledGNE` in
  `Papers/arxiv_2609_02494/Splitting.lean`).

---

### 2. Section 5.1.2 (`\eqref{eq:sdp-monotone}`, `main.tex` lines 502–514): Trace Normalization $\mathrm{tr}(A) = n$ vs. $\mu > 1$

- **Compiled source statement**: The convex SDP formulation `(15)` (`\eqref{eq:sdp-monotone}`)
  imposes $\frac{1}{2}(A + A^\top) \succeq \mu I$, $A_{ii} = A_{ii}^\top$ ($i = 1, \dots, N$), and
  $\mathrm{tr}(A) = n$, noting that $\mathrm{tr}(A) = n$ avoids the trivial zero solution at
  $\mu = 0$ and corresponds to a positive scaling of the learned costs.
- **Note**: Positive semidefiniteness of $\frac{1}{2}(A + A^\top) - \mu I$ implies
  $A_{rr} \ge \mu$ for every diagonal entry $r \in \{1, \dots, n\}$, hence
  $\mathrm{tr}(A) \ge \mu n$. Whenever $n > 0$ and $\mu > 1$, this contradicts $\mathrm{tr}(A) = n$
  (because fixing $\mathrm{tr}(A) = n$ fixes the positive cost-scaling factor and thereby caps the
  normalized strong-monotonicity modulus at $1$), making `(15)` infeasible.
- **Counterexample & repair in Lean**:
  `Papers.arxiv_2609_02494.nonempty_isSDPMonotoneFeasible_iff` proves that for `0 < totalDim n`,
  `IsSDPMonotoneFeasible μ` is nonempty if and only if `μ ≤ 1`, with explicit counterexample
  `Papers.arxiv_2609_02494.not_exists_isSDPMonotoneFeasible_fin2_mu_two` at $N = 2$,
  $n_1 = n_2 = 1$, $\mu = 2$. Replacing $\mathrm{tr}(A) = n$ by a general trace scale
  $\mathrm{tr}(A) = \tau$ (`IsSDPMonotoneFeasibleScaled` in
  `Papers/arxiv_2609_02494/Quadratic.lean`) yields a convex feasible set that is nonempty if and
  only if $\mu n \le \tau$ (`nonempty_isSDPMonotoneFeasibleScaled_iff`), and setting
  $\tau = \max(n, \mu n + 1)$ guarantees a nonzero feasible matrix $A$ for every $\mu \in \mathbb{R}$
  (`exists_isSDPMonotoneFeasibleScaled_max`).

---

### 3. Section 5.1.3 (`main.tex` lines 518–537, display `(16)` and `\eqref{eq:ls}`–`\eqref{eq:two-stage}`): Index and Dimension of $f_{1i}$

- **Compiled source statement**: In the two-stage least-squares/SDP formulation for affine
  parameter dependence $q_i(p) = q_{0i} + q_{1i} p$ ($q_{0i} \in \mathbb{R}^{n_i}$,
  $q_{1i} \in \mathbb{R}^{n_i \times m}$), display `(16)` (`main.tex` line 521) defines
  $f_{ji} \triangleq -A_{ii}^{-1} q_{0i} \in \mathbb{R}^{n_i}$ for $j = 0, 1$, while `(17)`
  (`\eqref{eq:ls}`) writes $P_i x_{k,-i} + f_{i0} + f_{i1} p_k - x_{k,i}$, `(18)`
  (`\eqref{eq:A-reconstruction}`) writes $A_{ii} f_{ji} = -q_{ji}$ ($j = 0, 1$), and `(19)`
  (`\eqref{eq:two-stage}`) concatenates $[P_i\ f_{i0}\ f_{i1}]$ with $[A_{i,-i}\ q_{i0}\ q_{i1}]$.
- **Note**: Display `(16)` contains a typographical repetition of $q_{0i} \in \mathbb{R}^{n_i}$
  for $j = 1$ in place of $q_{1i} \in \mathbb{R}^{n_i \times m}$. Even when $m = 1$ (so
  $\mathbb{R}^{n_i \times 1} \cong \mathbb{R}^{n_i}$), setting $f_{1i} = -A_{ii}^{-1} q_{0i}$
  violates $A_{ii} f_{1i} = -q_{1i}$ in `(18)` and disagrees with the affine best response
  $-A_{ii}^{-1}(A_{i,-i} x_{-i} + q_{0i} + q_{1i} p)$ whenever $q_{1i} \neq q_{0i}$ (for instance
  when $q_{0i} = 0$ and $q_{1i} = 1$).
- **Counterexample & repair in Lean**:
  `Papers.arxiv_2609_02494.erratum_stage1_literal_f1_counterexample` proves on $N = 2$,
  $n_1 = n_2 = 1$, $m = 1$, $A = I_2$, $q_0 = 0$, $q_{1i} = [1]$, $p = 1$, $x = 0$ that the literal
  $j = 1$ formula $-A_{ii}^{-1} q_{0i}$ violates both `(18)` and the affine best response. The
  intended parameter-gain matrix `stage1RepairedF1 A q1 i = -(agentBlock A i i)⁻¹ * q1 i` in
  `Matrix (Fin (n i)) (Fin m) ℝ` satisfies `(18)` (`stage1Repaired_reconstruction`), matches the
  Stage-2 Frobenius objective `(19)` (`stage2FrobeniusObjective_eq_blockMatrix`), and makes the
  Stage-1 objective `(17)` equal to `inverseBRLoss` (`stage1TotalLSLoss_repaired_eq_inverseBRLoss`
  in `Papers/arxiv_2609_02494/Quadratic.lean`).

## Source & Attribution

- **Title**: *Learning Parametric Monotone Games*
- **Author(s)**: Alberto Bemporad, Tatiana Tatarenko
- **Copyright**: Copyright © 2026 Alberto Bemporad, Tatiana Tatarenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02494 (`arXiv:2609.02494v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2609_02494/` live in `namespace Papers.arxiv_2609_02494` and
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external `megatheorem` axioms and no conditional conjecture or preprint hypotheses.

The formalization covers Sections 1.2–6 and the analytical parametric trigonometric counterexample
of Section 7.2 in `main.tex`. Numerical Python/JAX training
experiments, runtime/accuracy benchmark tables, and simulated closed-loop stirred-tank reactor
trajectories in Section 7 (Sections 7.1 and 7.3–7.5) are empirical evaluations outside theorem
scope.

## Module Map

### Paper Modules (`Papers/arxiv_2609_02494/`)

- `Papers/arxiv_2609_02494.lean`: Top-level umbrella exporting all modules for `arXiv:2609.02494v1`.
- `Papers/arxiv_2609_02494/Defs.lean`: Multi-agent $\ell^2$ product spaces (`AgentSpace`,
  `TotalSpace`, `totalDim`), unilateral agent slices and updates (`agentSlice`, `otherAgents`,
  `otherVec`, `insertAgent`, `agentUpdate`, `agentSingleCLM`), isometric flattening equivalences
  (`blockEquiv`, `totalFinEquiv`, `agentFinEquiv`), and agent-partitioned block matrices
  (`agentBlock`, `matrixOfBlocks`, `agentOffDiagRow`, `otherSubmatrix`, `agentMatCLM`,
  `norm_agentMatCLM`).
- `Papers/arxiv_2609_02494/Equilibria.lean`: Section 2 game pseudogradient (`pseudoGradient`),
  flattened Jacobians and Hessians (`agentJacobian`, `agentHessian`, `pseudoGradientJacobian`),
  Definition 2.1 parametric $\mu$-monotonicity (`IsParametricMonotoneGame`), Fréchet and symmetric
  Jacobian PSD equivalences (`isParametricMonotoneGame_iff_forall_inner_fderiv`,
  `isParametricMonotoneGame_iff_posSemidef_jacobianMatrix`), unilateral $\mu$-strong convexity and
  $C^1$ regularity, unconstrained Nash equilibria (`IsUnconstrainedNE`,
  `isUnconstrainedNE_iff_pseudoGradient_eq_zero`), and variational GNEs (`IsVariationalGNE`,
  `existsUnique_isVariationalGNE_of_isParametricMonotoneGame`,
  `existsUnique_isUnconstrainedNE_of_stronglyMonotone`).
- `Papers/arxiv_2609_02494/Penalties.lean`: Sections 2.1–2.3 unconstrained best responses
  (`IsAgentBestResponse`, `agentBestResponse`), direct cost loss (`directCostLoss`), inverse
  bilevel best-response loss (`inverseBRLoss`), optional NE sample losses (`nePseudogradLoss`,
  `neCostLoss`, `neBRLoss`), Section 3 monotonicity violation penalties (`monotonePenaltyPairwise`,
  `monotonePenaltyMinEig`, `monotonePenaltyHessian`, `totalLearningLoss`), penalty soundness
  theorems, and a finite-sample non-sufficiency witness
  (`exists_zero_monotonePenalty_not_monotone_fin2`).
- `Papers/arxiv_2609_02494/Splitting.lean`: Section 4 Lemma 4.1 symmetric/skew-symmetric
  pseudogradient splitting theorem (`lemma_splitting`), monotonicity-by-construction cost
  parameterization (`offDiagMatrix`, `splitParametricCost`,
  `isParametricMonotoneGame_splitParametricCost`) and Section 4.1 Remark 4.5 parameter-dependent
  quadratic regularization (`paramRegPotential`), smooth Softplus box-barrier potential
  (`smoothBoxBarrier`), Remark 4.2 nonsmooth pointwise-maximum potentials and lifted epigraph GNE
  formulations (`maxPotential`, `epigraphSharedSet`, `IsEpigraphCoupledGNE`, `IsEpigraphSharedGNE`,
  `epigraphSharedGNE_not_isUnconstrainedNE_counterexample`), and Remark 4.3 / Section 7.2 parametric
  trigonometric counterexample (`parametricTrigCounterexampleCost`,
  `isParametricMonotoneGame_parametricTrigCounterexampleCost`,
  `existsUnique_isUnconstrainedNE_parametricTrigCounterexampleCost`,
  `not_exists_splitting_parametricTrigCounterexampleCost`).
- `Papers/arxiv_2609_02494/Quadratic.lean`: Section 4 Lemma 4.4 completeness of the monotone
  quadratic parameterization (`IsBlockStrictlyUpperTriangular`, `quadraticPseudogradMatrix`,
  `quadraticNormalizedCost`, `lemma_quadratic_complete`), Section 5.1.1 affine zero-gradient best
  responses and single-level NLS (`quadraticAffineBR`, `quadraticNLSLoss`,
  `quadraticNLSLoss_eq_bilevel`), Section 5.1.2 convex SDP formulation and trace-scaling dichotomy
  (`IsSDPMonotoneFeasible`, `IsSDPMonotoneFeasibleScaled`, `sdpMonotoneObjective`,
  `nonempty_isSDPMonotoneFeasible_iff`, `nonempty_isSDPMonotoneFeasibleScaled_iff`), Section 5.1.3
  two-stage LS+SDP cascade (`stage1TotalLSLoss`, `stage1TotalLSLoss_eq_sum_agents`,
  `stage1Repaired_reconstruction`, `stage2FrobeniusObjective`), and Section 5.1.4 non-quadratic
  residual NLS and shared polyhedral GNEP extensions (`nonquadraticResidualNLSLoss`,
  `polyhedralSharedSet`, `IsConstrainedAgentBestResponse`,
  `existsUnique_isConstrainedAgentBestResponse`, `constrainedInverseBRLoss`).
- `Papers/arxiv_2609_02494/Lipschitz.lean`: Section 6 Proposition 6.1 spectral Jacobian/Hessian
  bounds and global gradient Lipschitz bound for Softplus input-convex neural networks on
  `AgentSpace n` (`ficnnAgentPotential`, `ficnnSoftplusBounds_recurrence`,
  `norm_agentHessian_ficnnAgentPotential_le`, `lipschitzWith_gradient_ficnnAgentPotential`),
  surrogate pseudogradient Lipschitz constant (`surrogatePseudoGradient`,
  `surrogateLipschitzBound`, `lipschitzWith_surrogatePseudoGradient`), parametric surrogate cost
  equilibria (`surrogateParametricCost`), and a non-degenerate multi-agent witness
  (`exists_nondegenerate_surrogateParametricGame_witness`).

### Reusable Upstream Modules Added (`PaperLib/`)

- `PaperLib/Analysis/Calculus/KillingField.lean`: Skew-symmetric continuous linear operators on
  real inner product spaces, Hilbert-space Poincaré convex $C^2$ potentials for $C^1$ fields with
  symmetric positive-semidefinite Fréchet derivative, affine rigidity of $C^2$ Killing vector
  fields, and differential/matrix characterizations of $\mu$-strong monotonicity.
- `PaperLib/Optimization/InputConvexNetwork/Smooth.lean`: Global $C^\infty$ smoothness, global
  convexity under nonnegative weights, recursive spectral-norm Jacobian and Hessian bounds, and
  global gradient Lipschitz continuity for Softplus-activated fully input-convex neural networks.
