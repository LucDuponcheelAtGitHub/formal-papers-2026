# Nonlinear Trajectory Optimization Models for Uncrewed Aerial Vehicles with Mobile Charging Support

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical models, reformulations, smooth approximation bounds, and numerical formulations in Minsen Yuan, Amanuel Adane, James Humann, and Yue Yu, *Nonlinear Trajectory Optimization Models for Uncrewed Aerial Vehicles with Mobile Charging Support* (`arXiv:2609.40201v1`).

## Source & Attribution

- **Title**: *Nonlinear Trajectory Optimization Models for Uncrewed Aerial Vehicles with Mobile Charging Support*
- **Author(s)**: Minsen Yuan, Amanuel Adane, James Humann, Yue Yu
- **Copyright**: Copyright © 2026 Minsen Yuan, Amanuel Adane, James Humann, Yue Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.40201 (`arXiv:2609.40201v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, reformulations, Theorem 1 approximation bounds, smoothness results, homotopy parameter schedules, and concrete non-vacuity and sharpness witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Empirical solver runtimes, Monte Carlo simulation distributions, and numerical solver benchmark plots in Section IV-B (`comparison_figure.pdf`, `SCIP`/`Juniper`/`MATLAB` `fminunc` runtime comparisons) are experimental evaluations rather than mathematical theorems and are outside the scope of formalization; the mathematical problem setup, constant-current--constant-voltage (CC--CV) battery model, circular charging-region constraints, homotopy parameters, and Appendix B mixed-integer reformulations are formalized in full.

## Module Map

- [`Papers/arxiv_2609_40201.lean`](Papers/arxiv_2609_40201/): Top-level module re-exporting all six formalization modules.
- [`Defs.lean`](Papers/arxiv_2609_40201/Defs.lean): Section II decision variables (`UAVTrajectory`), stacked finite-dimensional real Hilbert space (`TrajectorySpace`), mission-time objective, zero-duration battery identity, unified charging/discharging transition (`unifiedBatteryStep`), smooth and disjunctive trajectory constraints, and general disjunctive optimal control problem (`TrajectoryProblem.IsGeneralOCPFeasible`).
- [`MINLP.lean`](Papers/arxiv_2609_40201/MINLP.lean): Section III-A Big-M mixed-integer nonlinear programming reformulation (`MINLPSchedule`, `IsBinaryFeasible`, `IsMINLPFeasible`), unconditional soundness, Big-M completeness, existence of valid Big-M bounds on individual trajectories and compact trajectory sets, optimal mission-time equivalence, and a planar non-vacuity and Big-M sharpness benchmark.
- [`PowerSoftmin.lean`](Papers/arxiv_2609_40201/PowerSoftmin.lean): Section III-B smooth $\ell_{-p}$ minimum approximation $\phi_p(z) = (\sum_{i=1}^n z_i^{-p})^{-1/p}$ (`powerSoftmin`), active minimum set $A_{\min}(z)$ and minimum gap $\Delta$, Clarke generalized gradient membership of the uniform active-set vector $v^\star$ (`nominalMinGrad_mem_clarkeGradSubdiff`), $C^\infty$ regularity, and exact Euclidean Fréchet gradient formula.
- [`PowerSoftminBounds.lean`](Papers/arxiv_2609_40201/PowerSoftminBounds.lean): Theorem 1 (`powerSoftmin_value_and_gradient_bounds`) and Appendix A proof, establishing exponential lower bounds on both scaled function value $m^{1/p}\phi_p(z)$ and gradient-direction alignment cosine with $v^\star$, together with asymptotic convergence as $p \to \infty$.
- [`SmoothingNLP.lean`](Papers/arxiv_2609_40201/SmoothingNLP.lean): Section III-B $C^1$ Huber-type inequality-violation smoothing $\psi_\delta$ (`smoothViolationScalar`), nonsmooth lifted-norm disjunctive reformulation, smooth NLP instantiation of `Optimization.NonlinearProgram` (`toSmoothNLP`), global $C^1$ smoothness (`contDiff_one_toSmoothNLP`), Theorem 1 residual bounds, asymptotic convergence, and the homotopy continuation schedule (`homotopyRun`, `homotopy_eventually_const`).
- [`NumericalModels.lean`](Papers/arxiv_2609_40201/NumericalModels.lean): Section IV-A circular mobile charging regions (`circularChargeConstr`) and convexity preservation, nonlinear CC--CV charging (`cccvChargeMap`) and linear discharging (`linearDischargeMap`), global $C^1$ slope-continuous regularity (`contDiffOn_one_cccvChargeMap_Ici`), Section IV-A numerical constants, a planar CC--CV non-vacuity witness, Appendix B.2 piecewise Big-M CC--CV reformulation (`IsCCCVBatteryBinaryFeasible`), and Appendix B.3 non-redundant circular Big-M reformulation (`IsReducedCircularBinaryFeasible`).

## Source Correspondence

| Source Reference (`arXiv:2609.40201v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section II | `UAVTrajectory`, `TrajectorySpace`, `UAVTrajectory.equivSpace`, `UAVTrajectory.missionTime` |
| Equations `\label{eqn:zero_duration_identity}`, `\label{eq:batteryDynamics}` | `HasZeroDurationIdentity`, `unifiedBatteryStep`, `unifiedBatteryStep_zero_charge`, `unifiedBatteryStep_full_charge`, `contDiff_unifiedBatteryStep` |
| Equations `\label{eqn: speed_const}`, `\label{opt: General_OCP}` | `TrajectoryProblem`, `speed_le_iff_norm_sq_le`, `TrajectoryProblem.IsSmoothFeasible`, `TrajectoryProblem.IsDisjunctiveFeasible`, `TrajectoryProblem.IsGeneralOCPFeasible` |
| Section III-A | `MINLPSchedule`, `TrajectoryProblem.IsBinaryFeasible`, `TrajectoryProblem.IsMINLPFeasible`, `TrajectoryProblem.exists_isMINLPFeasible_iff_isGeneralOCPFeasible`, `TrajectoryProblem.sInf_missionTime_isMINLPFeasible_eq` |
| Section III-B | `powerSoftmin`, `coordMin`, `activeMinSet`, `minGap`, `nominalMinGrad`, `nominalMinGrad_mem_clarkeGradSubdiff`, `hasGradientAt_powerSoftmin`, `gradient_powerSoftmin_apply` |
| Theorem 1 & Appendix A | `softminResidualQ`, `powerSoftmin_eq_coordMin_mul`, `powerSoftmin_value_bounds`, `powerSoftmin_gradient_cosine_lower_bound`, `powerSoftmin_value_and_gradient_bounds`, `tendsto_powerSoftmin_coordMin_atTop`, `tendsto_powerSoftmin_gradient_cosine_one_atTop` |
| Section III-B | `smoothViolationScalar`, `TrajectoryProblem.IsNonsmoothFeasible`, `TrajectoryProblem.toSmoothNLP`, `TrajectoryProblem.contDiff_one_toSmoothNLP`, `TrajectoryProblem.IsSmoothNLPEqFeasible.disjunctive_residual_bounds`, `HomotopyConfig`, `homotopyRun`, `homotopy_eventually_const` |
| Section IV-A | `circularChargeConstr`, `segment_subset_closedBall_of_circularChargeConstr`, `cccvChargeMap`, `linearDischargeMap`, `contDiffOn_one_cccvChargeMap_Ici`, `numericalSetupProblem` |
| Appendix B.2 | `cccvBranchMap`, `IsCCCVBatteryBinaryFeasible`, `exists_isCCCVBatteryBinaryFeasible_iff_unifiedBatteryStep` |
| Appendix B.3 | `IsReducedCircularBinaryFeasible`, `isBinaryFeasible_circular_iff_isReducedCircularBinaryFeasible` |
