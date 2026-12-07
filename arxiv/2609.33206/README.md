# An Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`).

## Source & Attribution

- **Title**: *An Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control*
- **Author(s)**: Luke Bhan, Michael W. Mahoney, Sen Na
- **Copyright**: Copyright © 2026 Luke Bhan, Michael W. Mahoney, Sen Na (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33206 (`arXiv:2609.33206v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, assumptions, lemmas, corollaries, and theorems in Sections 2--5 and Appendices A--B of `arXiv:2609.33206` are formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`. All cited linear-algebraic and optimal-control prerequisites (uniform constraint Jacobian conditioning, local reduced-Hessian coercivity for $\mu \ge \bar{\mu}$, explicit saddle-point KKT inverse operator-norm bounds, and exponential off-diagonal inverse decay for symmetric stage-banded matrices) are proved directly from first principles.

Numerical experiments, empirical benchmarks, FLOP/wall-clock estimates, and ablation plots in Section 6 and Appendix C are empirical illustrations rather than mathematical theorems and are outside the scope of formalization.

## Result Correspondence

| Paper Result | Reference | Lean Declaration (`Papers.arxiv_2609_33206`) | Module |
| --- | --- | --- | --- |
| Assumptions 1--6 | `assumption:uniform-lower-bound-hessian` -- `assumption:local-lipschitz` | `UniformReducedHessian`, `UniformControllability`, `UniformBoundedness`, `CompactnessRegularity`, `ModifiedHessianVanishes`, `LocalLipschitzRegularity` | `Assumptions.lean` |
| Algorithm 1 (AOTD) | `alg:aotd-compact` | `AccuracyLoopTrace`, `DescentLoopTrace`, `AOTDExecution` | `Assumptions.lean` |
| Lemma 1 (Global direction-error bound) | `lem:global-residual-error` | `lemma_global_direction_error_bound` | `DirectionErrorAndAccuracyLoop.lean` |
| Lemma 2 (Finite termination of the accuracy loop) | `lem:global-adaptive-well-posed` | `lemma_accuracy_loop_finite_termination`, `exists_accuracyLoopTrace` | `DirectionErrorAndAccuracyLoop.lean` |
| Lemma 3 (Sufficient condition for a descent direction) | `lem:wellposed-global-descent` | `lemma_wellposed_global_descent`, `globalDescentCond_of_descentThreshold` | `DescentCondition.lean` |
| Corollary 1 (Achievability) | `corr:achievability` | `corollary_achievability`, `corollary_achievability_with_solver` | `Stabilization.lean` |
| Lemma 4 (Stabilization of the adaptive parameters) | `lem:stability` | `lemma_parameter_stabilization` | `Stabilization.lean` |
| Theorem 1 (Global convergence) | `thm:global` | `theorem_global_convergence`, `theorem_global_convergence_stepSize_lower_bound`, `exists_kkt_accumulation_point` | `GlobalConvergence.lean` |
| Lemma 5 (Eventual unit step size) | `lem:unit-step-size` | `lemma_unit_step_size` | `LocalConvergence.lean` |
| Theorem 2 (Local linear convergence) | `thm:local-linear` | `theorem_local_linear_convergence`, `theorem_local_linear_convergence_exists` | `LocalConvergence.lean` |
| Joint non-vacuity witness | Assumptions 1--6 + Algorithm 1 | `exists_nonvacuous_aotd_instance` | `Witness.lean` |

## Module Layout

### Paper Modules (`Papers/arxiv_2609_33206/`)
- `Defs.lean` — Nonlinear optimal control problem (`NonlinearOCP`), Euclidean primal/dual/KKT index types, Lagrangian, exact augmented Lagrangian merit function, and derivatives.
- `Decomposition.lean` — Overlapping temporal decomposition (`HorizonPartition`), restriction/composition operators, and global/local saddle-point KKT systems.
- `Assumptions.lean` — Conditioning constants ($\Psi^\tau, \Upsilon^\tau, \epsilon_{\max}^\tau, \bar{\mu}$), acceptance conditions, adaptive update laws, Algorithm 1 execution traces, and Assumptions 1--6.
- `Calculus.lean` & `CalculusBounds.lean` — Differentiability, block-diagonal Hessian formulas, augmented-Lagrangian gradient/Hessian identities, compact-domain Taylor bounds, and local Lipschitz estimates.
- `JacobianConditioning.lean` & `SubproblemWellPosedness.lean` — Uniform smallest row singular value lower bounds for global and local dynamics Jacobians, local reduced-Hessian coercivity for $\mu \ge \bar{\mu}$, and uniform global/local KKT inverse operator-norm bounds.
- `SensitivityDecay.lean` — Stage bandwidth and symmetry of local KKT matrices, exact boundary perturbation identity, and exponential boundary sensitivity decay.
- `DirectionErrorAndAccuracyLoop.lean` — Lemma 1 (global direction-error bound) and Lemma 2 (finite termination of the inner accuracy loop).
- `DescentCondition.lean` — Global inexact Newton error bounds, Lemma 3 (sufficient condition for a descent direction), and uniform accuracy-cap floor.
- `Stabilization.lean` — Corollary 1 (simultaneous achievability of accuracy and descent conditions), execution parameter invariants, and Lemma 4 (stabilization of adaptive parameters).
- `GlobalConvergence.lean` — Theorem 1 (uniform positive Armijo step size and global convergence $\|\nabla\mathcal{L}^\tau\| \to 0$).
- `LocalConvergence.lean` — Lemma 5 (eventual unit step size $\alpha^\tau = 1$) and Theorem 2 (local linear convergence).
- `Witness.lean` — Concrete two-stage, two-subproblem optimal control instance jointly satisfying Assumptions 1--6, $\mu \ge \bar{\mu}$, and Algorithm 1 convergence from a non-stationary initial iterate to a nonzero KKT point.

### Supporting Reusable Library Modules (`PaperLib/`)
- `PaperLib/NumericalAnalysis/LinearAlgebra/BandedInverseDecay.lean` — Demko-type exponential off-diagonal decay for inverses of symmetric invertible stage-banded matrices.
- `PaperLib/NumericalAnalysis/SaddlePoint/InverseNormBound.lean` — Explicit Euclidean operator-norm bounds for inverses of symmetric saddle-point KKT block matrices.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_33206'
```

## Formalization Notes

Source: Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`).
