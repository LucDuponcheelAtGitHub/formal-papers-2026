# An Optimal Control Approach for Neural Network Architecture Adaptation with A Posteriori Error Estimation (`arXiv:2607.07637v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical framework, variational optimality system, Dual Weighted Residual (DWR) a posteriori error estimation, piecewise-linear interpolation bounds, two-level discretization, and adaptive midpoint refinement algorithm from:

> C G Krishnanunni, Thomas Scott, Tan Bui-Thanh, *An optimal control approach for neural network architecture adaptation with a posteriori error estimation*, `arXiv:2607.07637v1`.

All mathematical results in this formalization are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions. All mathematical claims from Sections 1–5 (including Theorem 1, Corollary 1, the Section 5.1 quadratic interpolation error bounds, the Section 5.2 two-level discretization and `K = 1` reduction, Algorithm 1 invariants, and an explicit joint non-vacuity witness) are proved in full; Section 6 and Appendices A–B contain empirical numerical experiments and hyperparameter specifications rather than mathematical theorems.

## Source & Attribution

- **Title**: *An optimal control approach for neural network architecture adaptation with a posteriori error estimation*
- **Author(s)**: C G Krishnanunni, Thomas Scott, Tan Bui-Thanh
- **Copyright**: Copyright © 2026 C G Krishnanunni, Thomas Scott, Tan Bui-Thanh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07637 (`arXiv:2607.07637v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2607_07637.lean`](Papers/arxiv_2607_07637/): Root umbrella importing all five modules below inside `namespace Papers.arxiv_2607_07637`.
- [`Defs.lean`](Papers/arxiv_2607_07637/Defs.lean): Mesh partitions (`tFirst`, `tLast`, `stepSize`), component-wise activations (`compAct`), canonical matrix Frobenius inner product via `TauCeti.Analysis.Matrix.Frobenius` (`inner_matToLin_left`, `inner_fderiv_matVec_eq_inner`), discrete ResNet forward map and loss (`discreteHiddenState`, `discreteLoss`, `nnReducedLoss`), continuous-time parameter and state spaces (`ParamTrueSpace`, `ParamFemSpace`, `mem_paramFemSpace_eq_convexComb`, `StateSpace`, `StateVarSpace`, `stateDeriv`), the DWR Lagrangian (`lagrangian`, `lagrangianDeriv`, `IsForwardSol`, `IsAdjointSol`, bridged via `lagrangian_eq_dwrLagrangian`), and adaptive architecture state (`AlgoArchitecture`).
- [`Optimality.lean`](Papers/arxiv_2607_07637/Optimality.lean): Line differentiation of the DWR Lagrangian (`hasDerivAt_lagrangian_line`, `continuous_lagrangianDeriv_line`), 1D integration by parts (`integral_inner_deriv_eq_sub`), smooth bump-function Fundamental Lemma of the Calculus of Variations (`fundamental_lemma_cal_var_Icc`), weak-to-strong equivalences (`weak_forward_iff_forward_ode`, `weak_form_x_iff_adjoint_ode`), and full optimality-system equivalences (`IsFirstOrderOptimal`, `IsFirstOrderOptimalTrue`, `IsFirstOrderOptimalFem`, `first_order_true_iff_opt_system`, `first_order_fem_iff_opt_system`).
- [`ErrorEstimation.lean`](Papers/arxiv_2607_07637/ErrorEstimation.lean): Cell-wise residuals (`rhoW`, `rhoB`) and trapezoidal remainder (`trapRemainder`), Theorem 1 (`theo_one`) and its bridge to `ContinuousLinearMap.dwrRemainder` (`goal_error_eq_dwrRemainder`), interval-wise computable factors and error indicators (`omegaW`, `omegaB`, `resNormW`, `resNormB`, `errorIndicator`), Corollary 1 (`cor_one`), and Section 5.1 piecewise-linear `O(h_n^3)` interpolation error estimates (`norm_sub_lineMap_le_of_contDiffOn_two`, `supNormOn_sub_polygonalInterp_le`, `exists_paramFem_interp_bounds`, `cor_one_interp_est`).
- [`Discretization.lean`](Papers/arxiv_2607_07637/Discretization.lean): Section 5.2 two-level forward and backward adjoint sub-discretizations (`substepTime`, `polygonalInterp_substepTime_eq`, `twoLevelInputState`, `twoLevelIntervalSubstates`, `twoLevelForwardHidden`, `twoLevelForwardOutput`, `twoLevelForwardLoss`, `twoLevelBackwardSubstep`, `twoLevelIntervalAdjoints`, `twoLevelBackwardAdjoint`, `twoLevelSubstepInterp`, `twoLevelSubstepInterp_node`, `twoLevelSubstepInterp_mem_paramFemSpace`), the `K = 1` reductions (`twoLevelForwardHidden_one_eq_discrete`, `twoLevelForwardLoss_one_eq_discrete`, `twoLevelBackwardAdjoint_one_eq`), and Algorithm 1 (`maxErrorInterval`, `le_maxErrorInterval`, `error_maxErrorInterval_eq_maxIndicator`, `insertMidpointNodes`, `insertMidpointValues`, `strictMono_insertMidpointNodes`, `polygonalInterp_insertMidpoint`, `paramFemSpace_le_insertMidpoint`, `stepSize_insertMidpointNodes_*`, `twoLevelIntervalSubstates_insertMidpoint_*`, `twoLevelForwardHidden_insertMidpoint_le`, `twoLevelIntervalAdjoints_insertMidpoint_*`, `algoRefineStep`, `algoRefineStep_preserves_polygonalInterp`, `algoRefineStep_preserves_hidden_le`, `algoWhileGuard`, `algo_while_loop_terminates`).
- [`NonVacuity.lean`](Papers/arxiv_2607_07637/NonVacuity.lean): Joint non-vacuity witnesses (`exists_joint_nonvacuous_error_estimation` and `exists_nonvacuous_nonlinear_twoLevel_refinement`) explicitly inhabiting all hypotheses of `theo_one`, `cor_one`, `cor_one_interp_est`, `maxErrorInterval`, and `algoRefineStep` on non-uniform meshes with nonlinear parameters, nonlinear `tanh` activation, `K = 4` sub-discretization, and strictly ordered positive interval indicators.

## Formalization Notes

None.

## Scope

Formalizes all definitions, spaces, variational optimality equivalences, a posteriori error estimates, interpolation bounds, two-level forward/adjoint discretization properties, and adaptive refinement invariants of Sections 1–5 of `arXiv:2607.07637v1`. The empirical benchmarks and hyperparameter configurations in Section 6 and Appendices A–B are not mathematical theorems and are not formalized as numerical runs.
