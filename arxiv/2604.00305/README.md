# Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for Input-Constrained Discrete-Time Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Mohamed Serry, S. Sivaranjani, and Jun Liu
- **Source**: `arXiv:2604.00305v2` (https://arxiv.org/abs/2604.00305)
- **Umbrella Module**: `Papers.arxiv_2604_00305` (`Papers/arxiv_2604_00305.lean`)

## Source & Attribution

- **Title**: *Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for Input-Constrained Discrete-Time Systems*
- **Authors / Creators**: Mohamed Serry, S. Sivaranjani, and Jun Liu
- **Source Preprint**: `arXiv:2604.00305v2` — https://arxiv.org/abs/2604.00305
- **Copyright Notice**: Copyright © 2026 Mohamed Serry, S. Sivaranjani, and Jun Liu. Retained under the terms of the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided "as-is" and without warranties of any kind, express or implied, as set forth in the Disclaimer of Warranties and Limitation of Liability in Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2604_00305.lean` and `Papers/arxiv_2604_00305/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted and modified from the `arXiv:2604.00305v2` preprint by translating its mathematical definitions, lemmas, theorems, and proofs into formal Lean 4 code.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies any endorsement by the original authors or licensors.

## Overview and Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2604.00305v2` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper develops a Zubov-type set-valued dynamic programming framework for characterizing and approximating the domain of stabilization $\mathcal{D}_{\mathcal{A}}$ of a compact controlled invariant set $\mathcal{A}$ for input-constrained discrete-time nonlinear systems

$$x_{k+1} = f(x_k, u_k), \qquad u_k \in U.$$

Rather than requiring an explicit stabilizing feedback law inside the Bellman/Zubov equation (or solving a pointwise $\inf_{u \in U}$ optimization inside the PDE/difference equation), the paper lifts the dynamics to the space $\mathcal{K}(\Omega)$ of nonempty compact subsets equipped with the Hausdorff metric (`TopologicalSpace.NonemptyCompacts` with `Metric.hausdorffDist`) via the one-step set map $F(X) = f(X, U)$ and defines two set-based value functions:

$$\mathcal{V}(X) = \sum_{k=0}^\infty \Psi(\mathcal{R}(X, k)) \in [0, \infty], \qquad \mathcal{W}(X) = 1 - \exp(-\mathcal{V}(X)) \in [0, 1],$$

where $\mathcal{R}(X, k) = F^k(X)$ is the $k$-step reachable set and $\Psi(X) = \inf_{y \in X} \alpha(y)$ is the infimal stage cost over $X$.

All theoretical sections of the compiled paper (Sections II, III, IV, IV-A, IV-B, V-A, V-B, VI-A, and the mathematical specifications of the 2D/3D benchmark systems and hyper-interval set embeddings in Section VI-B) are formalized under standard Lean axioms. Empirical neural-network training curves and floating-point simulation plots from the numerical experiments in Section VI-B are represented mathematically via their governing loss functionals, set embeddings, three-regime feedback synthesis theorems, and benchmark dynamics.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2604_00305` (reusing `Dynamics.autonomousRollout`
and `Dynamics.IsDiscreteLyapunovStableAtZero` from `PaperLib.Optimization.Control.InfiniteHorizonBellman`,
`Dynamics.IsControlInvariantSet` and `Dynamics.IsPositiveInvariantSet` from `PaperLib.Optimization.Control.InvariantSet`,
`TopologicalSpace.NonemptyCompacts` with `Metric.hausdorffDist`, and `TauCeti.exists_uniform_quadratic_bounds`
from `TauCeti.Analysis.Matrix.QuadraticBounds`):

| Paper Section / Result | Lean Module | Key Declarations (`namespace Papers.arxiv_2604_00305`) |
|:--- |:--- |:--- |
| **Core Definitions & APIs** (Sections II–VI-A) | `Papers/arxiv_2604_00305/Defs.lean` | `setStepMap`, `admissibleSignals`, `concatSignal`, `reachableSet`, `reachableCompacts`, `IsLocallyLpStabilizable`, `domainOfStabilization`, `compactsIntersectingDOS`, `IsAdmissibleStageCost`, `setStageCost`, `setValueV`, `setValueVReal`, `setValueW`, `sublevelVInfty`, `sublevelWOne`, `zubovXi`, `zubovBeta` |
| **Section II & III**: Problem Formulation (Equation (1), Assumption 1), Reachable Sets & Lemma 1 | `Papers/arxiv_2604_00305/Reachability.lean` | `continuous_setStepMap`, `continuous_setStepMap_hausdorffDist`, `concatSignal_mem_admissibleSignals`, `reachableSet_add`, `reachableCompacts_semigroup`, `continuous_reachableCompacts`, `continuous_reachableCompacts_hausdorffDist`, `exists_admissibleSignal_mem_of_isControlInvariantSet`, `IsLocallyLpStabilizable.of_exponential`, `domainOfStabilization_eq_setOf_tendsto_infDist`, `isOpen_domainOfStabilization` |
| **Section IV & IV-A**: Set-Based Value Functions (Equations (3)–(5)), Theorem 2, Lemmas 3–6, Theorems 7–9 | `Papers/arxiv_2604_00305/ValueFunctions.lean` | `isAdmissibleStageCost_infDist_rpow`, `sublevelVInfty_eq_domainOfStabilization`, `sublevelWOne_eq_domainOfStabilization`, `setValueV_pos_of_disjoint`, `setValueV_eq_zero_of_inter_nonempty`, `setValueV_anti`, `setValueW_anti`, `setValueV_lt_top_iff_mem_compactsIntersectingDOS`, `setValueW_lt_one_iff_mem_compactsIntersectingDOS`, `continuous_sInf_image`, `continuous_sInf_image_hausdorffDist`, `continuous_setStageCost`, `continuous_setStageCost_hausdorffDist`, `continuousOn_setValueVReal`, `tendsto_setValueV_atTop_of_disjoint`, `continuous_setValueW` |
| **Section IV-B**: Theorems 10–11, Lemma 12, Theorems 13–15 | `Papers/arxiv_2604_00305/BellmanZubov.lean` | `setValueV_eq_add_setStepMap`, `setValueVReal_eq_add_setStepMap`, `tendsto_setValueVReal_reachableCompacts_zero`, `tendsto_setValueW_reachableCompacts_zero`, `zubovEqn1_iff_zubovEqn2`, `setValueW_sub_setStepMap_eq_zubovXi`, `setValueW_sub_setStepMap_eq_zubovBeta`, `lt_one_of_zubovEqn2_of_tendsto_zero`, `eq_setValueVReal_of_lyapunovEqn_of_tendsto_zero`, `eq_setValueW_of_zubovEqn1_of_bounded_of_tendsto_zero`, `iInf_setValueV_singleton_lt`, `sInf_setValueVReal_singleton_lt`, `sInf_setValueW_singleton_lt` |
| **Section V-A & V-B**: Finite-Horizon & Sampled Approximations, Set Embeddings (Assumption 2), PINN Learning | `Papers/arxiv_2604_00305/Approximation.lean` | `finiteHorizonValueV`, `finiteHorizonValueW`, `tendsto_finiteHorizonValueV_setValueVReal`, `tendsto_finiteHorizonValueW_setValueW`, `trajApproxReachableCompacts`, `trajApproxReachableCompacts_le_reachableCompacts`, `sampledFiniteHorizonValueV`, `sampledFiniteHorizonValueW`, `finiteHorizonValueV_singleton_le_sampled_trajApprox`, `setEmbeddingDomain`, `IsInjectiveSetEmbedding`, `exists_factor_through_setEmbedding`, `pinnDataResidual`, `pinnPhysicsResidual`, `pinnDataLoss`, `pinnPhysicsLoss`, `pinnCompositeLoss`, `stateSpaceValueApprox` |
| **Section VI-A**: Quadratic Lyapunov Stage Costs, Ellipsoidal & Neural Sublevels, Three-Regime Control Synthesis | `Papers/arxiv_2604_00305/ControlSynthesis.lean` | `quadLyapunov`, `linearFeedback`, `isAdmissibleStageCost_const_mul_quadLyapunov`, `ellipsoidSublevel`, `neuralSublevel`, `decreasingControlsNu`, `decreasingControlsOmega`, `IsThreeRegimeController`, `exists_threeRegimeController`, `isControlInvariantSet_ellipsoidSublevel`, `isControlInvariantSet_neuralSublevel_union_ellipsoidSublevel`, `isPositiveInvariantSet_neuralSublevel_of_ellipsoid_subset` |
| **Section VI-B**: Hyper-Interval Embedding, 2D & 3D Benchmark Systems (Equations (16)–(17)), Concrete Joint Non-Vacuity Witness | `Papers/arxiv_2604_00305/Examples.lean` | `hyperIntervalEmbedding`, `hyperBox`, `benchmark2DStep`, `not_isDiscreteLyapunovStableAtZero_benchmark2D_uncontrolled`, `isLocallyLpStabilizable_benchmark2D`, `isInjectiveSetEmbedding_benchmark2D`, `benchmark3DStep`, `not_isDiscreteLyapunovStableAtZero_benchmark3D_uncontrolled`, `isLocallyLpStabilizable_benchmark3D`, `isInjectiveSetEmbedding_benchmark3D`, `unstableConstrainedStep`, `isLocallyLpStabilizable_unstableConstrained`, `unstableConstrained_joint_main_theorems_witness` |

## Intended-Domain Joint Non-Vacuity Verification

In `Papers/arxiv_2604_00305/Examples.lean`, the input-constrained unstable scalar discrete-time system

$$x_{k+1} = 2x_k + u_k, \qquad U = [-1/2, 1/2], \qquad \mathcal{A} = \{0\}, \qquad \alpha(x) = x^2$$

(`unstableConstrainedStep`, `unstableConstrainedInputSet` in `namespace Papers.arxiv_2604_00305`) is proved to simultaneously satisfy all standing hypotheses of the paper:

1. Joint continuity of $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ (`continuous_unstableConstrainedStep`),
2. Controlled invariance of $\mathcal{A} = \{0\}$ (`isControlInvariantSet_unstableConstrained_origin`),
3. Local $\ell_1$-stabilizability (Assumption 1) with $r = 1/4$ and deadbeat feedback $u = -2x \in [-1/2, 1/2]$ (`isLocallyLpStabilizable_unstableConstrained`), and
4. Stage-cost admissibility (Equation (3)) for both $\alpha(x) = |x|$ (`isAdmissibleStageCost_unstableConstrained`) and $\alpha(x) = x^2$ (`isAdmissibleStageCost_unstableConstrained_sq`, radial $\bar{p} = 2 \ge 1 = p$),

with a non-degenerate, proper domain of stabilization: $1/4 \in \mathcal{D}_{\mathcal{A}} \setminus \mathcal{A}$ (`quarter_mem_domainOfStabilization_diff_origin`), whereas $1/2 \notin \mathcal{D}_{\mathcal{A}}$ (`half_notMem_domainOfStabilization`). The theorem `unstableConstrained_joint_main_theorems_witness` simultaneously witnesses Theorems 2, 7, 8, and 15 (and hence Theorems 10, 11, 13, and 14) on this genuine input-constrained system.
