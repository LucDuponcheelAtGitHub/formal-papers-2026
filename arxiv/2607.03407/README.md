# Optimal Mean-Time Path Planning for Unmanned Underwater Vehicles: A Hamilton–Jacobi Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee,
*Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
(`arXiv:2607.03407v1`, submitted 2026-07-03).

All mathematical definitions, propositions, remarks, algorithmic operators, analytical test-case
derivations, and proofs in the compiled paper are formalized inside
`namespace Papers.arxiv_2607_03407` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom or external axioms. Empirical floating-point
contour plots, runtime timing tables, and random MATLAB simulation runs in Examples 1–5 are
computational benchmarks rather than mathematical statements; all mathematical equations,
reductions, symmetry claims, and Appendix A derivations accompanying those examples are
formalized.

## Formalization Notes

The notes below record minor typographical discrepancies encountered while formalizing the
compiled LaTeX source `SpringerJournal/revision_v1_nocolor_nocomments.tex` of
`arXiv:2607.03407v1` (*Optimal mean-time path planning for unmanned underwater vehicles: a
Hamilton-Jacobi approach*, Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee). Each item is
accompanied by a Lean counterexample constructed on subcritical parameters satisfying the
standing assumptions of the paper.

### 1. Reference-Model Time Argument in Remark 2 (`revision_v1_nocolor_nocomments.tex`, line 547)

In Section 2.5, Remark 2 (lines 542–550) notes that replacing the perturbation step
$dS = \Delta t \cdot s_1(\theta, \mathbf{x}, T_1)\mathbf{e}_\theta$ by the $j$-th model step
$dS = \Delta t \cdot s_j(\theta, \mathbf{x}, T_j)\mathbf{e}_\theta$ yields an alternative
Hamilton–Jacobi equation for $u$. On line 547, the display equation writes $T_1$ rather than
$T_j$ inside the numerator of the corrective sum:
$$
\min_{\theta \in [0, 2\pi)} \left\{
  -\nabla u \cdot s_{j,\max}(\theta, \mathbf{x}, T_j)\mathbf{e}_\theta
  + \sum_{i=1}^n p(i) \frac{s_{j,\max}(\theta, \mathbf{x}, T_1)}{s_{i,\max}(\theta, \mathbf{x}, T_i)}
\right\} = 0.
$$
Following the derivation in lines 493–511 with path length
$|dS| = \Delta t \cdot s_{j,\max}(\theta, \mathbf{x}, T_j)$, the numerator in the corrective ratio
is $s_{j,\max}(\theta, \mathbf{x}, T_j)$ (evaluated at $T_j$, matching the gradient term).

- **Formalized statement**: `Papers.arxiv_2607_03407.hjObjective_index_scale` and
  `Papers.arxiv_2607_03407.isLeast_hjObjective_zero_iff_index`
  (`HamiltonianMinimization.lean`) prove that with $s_{j,\max}(\theta, \mathbf{x}, T_j)$ in the
  numerator, the $j$-th objective is a positive scalar multiple of the $1$-st objective and
  defines the exact same Hamilton–Jacobi equation and $[0, 2\pi)$ minimizer set.
- **Counterexample to the printed numerator**: `Papers.arxiv_2607_03407.remark2_numeratorTypo_witness`
  (`HamiltonianMinimization.lean`) exhibits a regular subcritical two-member time-dependent
  ensemble (`sMax = 2`, `p = (1/2, 1/2)`, $T_1 = 2/3 < T_2$) where $\nabla u$ satisfies both
  `\eqref{eqn:unc-hj}` and the repaired $j = 2$ equation, whereas the printed expression with
  $s_{2,\max}(\theta, \mathbf{x}, T_1)$ in the numerator is strictly negative at $\theta = 0 \in [0, 2\pi)$
  and therefore cannot have minimum $0$ on $[0, 2\pi)$.

### 2. Cross-Term Sign Under the Radical in Section 4.1 and Appendix A (`revision_v1_nocolor_nocomments.tex`, lines 1010, 1789, 1795, 1801)

In Appendix A, line 1788 derives the expression
$$
\sqrt{s_{\max}^2 - \left(-\frac{T^* \tilde{v}_c^{(2)}}{2} - \hat{v}_c^{(2)}\right)^2}
+ \frac{T^* \tilde{v}_c^{(1)}}{2} + \hat{v}_c^{(1)}.
$$
When expanding the square on line 1789 (and in lines 1795, 1801, and Section 4.1 line 1010,
where line 1010 also appends a trailing `= t \tilde{\bv}_c + \hat{\bv}_c` from the current
definition), the cross-term inside the radical is written with a `+` sign:
$$
s_{\max}^2 - \frac{(T^* \tilde{v}_c^{(2)})^2}{4}
+ T^* \tilde{v}_c^{(2)} \hat{v}_c^{(2)} - (\hat{v}_c^{(2)})^2.
$$
Because $\left(-A - B\right)^2 = A^2 + 2AB + B^2$, subtracting this square from $s_{\max}^2$
produces $- T^* \tilde{v}_c^{(2)} \hat{v}_c^{(2)}$ rather than $+ T^* \tilde{v}_c^{(2)} \hat{v}_c^{(2)}$.
In Example 1 (Section 4.1, line 1001), $\hat{\mathbf{v}}_c = \mathbf{0}$, so the cross-term
vanishes and the numerical convergence test in Example 1 is unaffected
(`Papers.arxiv_2607_03407.example1_implicitDenominator_eq`).

- **Formalized statement**: `Papers.arxiv_2607_03407.linearInTimeImplicitDenominator`,
  `Papers.arxiv_2607_03407.linearInTime_radicand_eq`,
  `Papers.arxiv_2607_03407.linearInTime_optimal_control_attains`, and
  `Papers.arxiv_2607_03407.linearInTime_optimal_time_le` (`LinearInTimeAnalytical.lean`).
- **Counterexample to the `+` cross-term sign**: `Papers.arxiv_2607_03407.linearInTime_signErratum_witness`
  (`LinearInTimeAnalytical.lean`) verifies on subcritical parameters
  $\tilde{\mathbf{v}}_c = (0, 1)$, $\hat{\mathbf{v}}_c = (0, 1)$, $s_{\max} = 3$, and $T^* = 1$
  ($\lVert \mathbf{v}_c(\mathbf{0}, t) \rVert \le 2 < 3$ on $[0, 1]$) that the exact denominator
  is $\sqrt{27 / 4}$, whereas the `+` cross-term expression evaluates to $\sqrt{35 / 4} \ne \sqrt{27 / 4}$.

### 3. Missing Outer Parentheses After Multiplying by $T^*$ in Appendix A (`revision_v1_nocolor_nocomments.tex`, line 1795)

In Appendix A, multiplying the inequality for $l / T^*$ (lines 1787–1789) by $T^* > 0$ on line
1795 is written without outer parentheses around the three-term denominator sum:
$$
l \le T^* \sqrt{s_{\max}^2 - \dots} + \frac{T^* \tilde{v}_c^{(1)}}{2} + \hat{v}_c^{(1)},
$$
whereas multiplying the entire right-hand side of line 1788 by $T^*$ yields
$$
l \le T^* \left(
  \sqrt{s_{\max}^2 - \left(\frac{T^* \tilde{v}_c^{(2)}}{2} + \hat{v}_c^{(2)}\right)^2}
  + \frac{T^* \tilde{v}_c^{(1)}}{2} + \hat{v}_c^{(1)}
\right),
$$
consistent with the quotient formula for $T^*$ on line 1801.

- **Formalized statement**: `Papers.arxiv_2607_03407.linearInTimeReachDist` and
  `Papers.arxiv_2607_03407.linearInTime_travelTime_le` (`LinearInTimeAnalytical.lean`).
- **Counterexample to the unparenthesized inequality**:
  `Papers.arxiv_2607_03407.linearInTime_parenthesesErratum_witness`
  (`LinearInTimeAnalytical.lean`) constructs an admissible constant-propulsion trajectory under
  subcritical current $\tilde{\mathbf{v}}_c = \mathbf{0}$, $\hat{\mathbf{v}}_c = (1/2, 0)$ with
  $s_{\max} = 1$ and $T^* = 2$ reaching $(l, 0) = (3, 0)$, where the parenthesized bound gives
  $3 \le 2 \cdot (1 + 1/2) = 3$ while the unparenthesized right-hand side evaluates to
  $2 \cdot 1 + 0 + 1/2 = 5/2 < 3$.

## Source & Attribution

- **Title**: *Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
- **Author(s)**: Jonathan Valyou, Jeremy Brandman, Sanghyun Lee
- **Copyright**: Copyright © 2026 Jonathan Valyou, Jeremy Brandman, Sanghyun Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03407 (`arXiv:2607.03407v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2607.03407v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Guide

Every module exports its declarations through `Papers/arxiv_2607_03407.lean` inside
`namespace Papers.arxiv_2607_03407` on shared carriers (`EuclideanSpace ℝ (Fin 2)`,
`InnerProductSpace.polarUnitVec` / `InnerProductSpace.polarTanVec`,
`ProbabilityTheory.IsProbDist`, `HasGradientAt` / `gradient`, `Matrix`,
`ODE.IsCaratheodoryLipschitzOn`, `Optimization.newtonLineSearchStep` /
`Optimization.newtonStep1D`, and `forwardEulerStep`):

1. **`TransportModel.lean`** (Sections 2.1, 2.2, 2.4): Planar unit heading frame properties on
   `InnerProductSpace.polarUnitVec` and `InnerProductSpace.polarTanVec`, ensemble probability
   weights via `ProbabilityTheory.IsProbDist`, single-model and ensemble UUV transport ODEs
   `IsUUVTransportOn`, `IsEnsembleTransportOn`, control-direction ODE `IsControlDirectionTrajOn`,
   maximum ground speed `maxGroundSpeed`, and optimal propulsion `optPropulsion`.
2. **`MaxSpeedAndProjection.lean`** (Section 2.4): Orthogonal projection derivation of
   `maxGroundSpeed` (`groundSpeed_le_maxGroundSpeed_of_norm_le`,
   `eq_maxGroundSpeed_iff_eq_optPropulsion`), subcritical positivity equivalence
   (`forall_Ico_maxGroundSpeed_pos_iff`: `∀ θ ∈ [0, 2π), s_{i,max}(θ) > 0 ↔ ‖v_c‖ < s_{max}`),
   smoothness and derivatives of `maxGroundSpeed`, and equivalence between
   `IsControlDirectionTrajOn` and `IsUUVTransportOn` under `optPropulsion`.
3. **`UnitSpeedPaths.lean`** (Section 2.3): Piecewise-$C^1$ arc-length parameterized geometric
   paths `UnitSpeedPath` in planar domains $\Omega \subseteq \mathbb{R}^2$, with `trivial`,
   `straight`, `take`, and `concat` operations, fundamental theorem of calculus along paths, and
   the chord-length lower bound `UnitSpeedPath.norm_sub_le_len`.
4. **`IndepTravelTime.lean`** (Sections 2.3, 2.4): Time-independent path travel time
   `indepTravelTime`, cumulative-time homeomorphism reparameterization into classical UUV
   transport trajectories (`exists_transport_of_indepTravelTime`), global straight-line optimality
   in subcritical constant currents (`indepTravelTime_constant_straight_le`), and directional
   segment and path-tail derivative limits.
5. **`TimeDepTravel.lean`** (Section 2.3): Carathéodory–Lipschitz well-posedness of the
   cumulative travel-time ODE along piecewise-$C^1$ paths (`isCaratheodoryLipschitzOn_inv_maxGroundSpeed`,
   `timeDepTravelFun`, `timeDepTravelTime`), time-shifted Bellman concatenation laws
   (`timeDepTravelFun_concat_right`, `timeDepTravelTime_concat`), and time-dependent directional
   segment and path-tail derivative limits.
6. **`MeanReachability.lean`** (Sections 2.3, 3.6, 4.1, 4.4a): Ensemble mean travel times and
   minimal mean reachability value functions (`indepMeanReachabilityTime`,
   `minMeanReachabilityTimeIndep`, `timeDepMeanReachabilityTime`, `minMeanReachabilityTime`),
   origin boundary conditions $u(\mathbf{x}_S, \mathbf{x}_S) = 0$, straight-segment and
   $(2 / s_{\max}) \lVert \mathbf{x} - \mathbf{x}_S \rVert$ initialization bounds, Bellman
   dynamic-programming inequalities, identical-ensemble reduction to deterministic path planning
   (Example 1), and five-member symmetric constant-current straight-line optimality (Example 4a).
7. **`HamiltonJacobiSystem.lean`** (Sections 2.5, 2.6): Variable-speed and maximum-speed
   Hamiltonian objectives (`hjVariableSpeedObj`, `hjObjective`, `hjHamiltonian`), proof of the
   speed-maximization reduction $s_i = s_{i,\max}$, and the central Hamilton–Jacobi PDE system
   Proposition (`hamiltonJacobi_system_indep`, `hamiltonJacobi_system_timeDep`, plus `∇`
   corollaries) establishing the coupled optimality and transport PDEs together with zero boundary
   conditions at $\mathbf{x}_S$.
8. **`HamiltonianMinimization.lean`** (Section 2.5 Remarks 1–2, Section 3.4): Deterministic
   single-model reduction when $p(i_0) = 1$ (`hjObjective_deterministic_eq`,
   `hjHamiltonian_deterministic_eq_zero_iff`), exact reference-model index invariance across
   $j \in \{1, \dots, n\}$ (`hjObjective_index_scale`, `isLeast_hjObjective_zero_iff_index`) and
   printed numerator discrepancy witness (`remark2_numeratorTypo_witness`), $C^\infty$ smoothness
   and 1D Newton minimization (`hjNewtonStep`, `hjInitialSeeds`, `hjWarmStartSeeds`,
   `selectBestSeed`), and an unconditional closed-form two-member heterogeneous ensemble witness
   (`witness_hamiltonJacobi_system_indep`).
9. **`OptimalPathSolver.lean`** (Sections 2.6, 3.5, 3.6): Backward-in-time optimal path terminal
   value ODE (`optimalPathVelocity`, `IsBackwardOptimalPathOn`), equivalence with forward
   transport trajectories and time-reversed initial-value problems (`timeReversedTraj`),
   Carathéodory backward uniqueness, and backward-in-time Forward Euler discretization
   (`backwardForwardEulerStep`, `backwardForwardEulerTraj`) with constant-velocity exactness,
   $O(\Delta t^2)$ local truncation error, and $O(T^* / N)$ global error bound.
10. **`FastSweepingOperators.lean`** (Section 3.1): Uniform 2D rectangular grid `gridNode` and
    interior Lax–Friedrichs stencil (`lfCoeff`, `interiorIdx`, `lfInteriorUpdate`,
    `lfInteriorNodeUpdate`), shift equivariance, constant/affine exactness, monotonicity, and
    $L^\infty$-nonexpansiveness under coordinatewise CFL Lipschitz bounds.
11. **`FastSweepingBoundary.lean`** (Section 3.1): Outflow linear-extrapolation boundary updates
    (`lfOutflowEdge`, `lfApplyBoundary`), boundary monotonicity/descent, and the four directional
    Gauss–Seidel sweep orders (`SweepDir`, `sweepIndices`, `lfInteriorSweep`, `lfSweep`,
    `lfSweepSet`).
12. **`FastSweepingAlternating.lean`** (Sections 3.1–3.3, 3.6): Sweep monotonicity and
    $L^\infty$-nonexpansiveness, Frobenius stopping criteria (`lffsConverged`,
    `lffsSystemConverged`), Sweep Until Convergence Alternating (`sucaStep`) and Single Sweep Set
    Alternating (`sssaStep`) outer iterations, $(2 / s_{\max}) \lVert \mathbf{x} - \mathbf{x}_S \rVert$
    initial guess (`lffsInitGuess`), and affine PDE solution fixed-point theorems.
13. **`LinearInTimeAnalytical.lean`** (Section 4.1, Appendix A): Spatially constant linear-in-time
    currents $\mathbf{v}_c(\mathbf{x}, t) = t \tilde{\mathbf{v}}_c + \hat{\mathbf{v}}_c$
    (`linearInTimeCurrent`), strict concavity of $z \mapsto \sqrt{s_{\max}^2 - z^2}$ and Jensen
    reachability upper bound (`linearInTime_travelTime_le`), optimal constant propulsion
    attainment (`linearInTime_optimal_control_attains`), global time-optimality
    (`linearInTime_optimal_time_le`), uniqueness (`linearInTime_implicitTime_unique`), Example 1
    instantiation (`example1_witness`), and Appendix A statement discrepancy counterexamples.
