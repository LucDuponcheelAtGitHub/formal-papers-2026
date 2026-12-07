# Learning Closure of Dynamical Systems with Kernel Ridge Regression (`arXiv:2610.02564`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, error analysis, numerical scheme properties, and closure models from Evan Habbershaw, John Harlim, and Senwei Liang, *Learning Closure of Dynamical Systems with Kernel Ridge Regression* (`arXiv:2610.02564`).

## Source & Attribution

- **Title**: *Learning Closure of Dynamical Systems with Kernel Ridge Regression*
- **Author(s)**: Evan Habbershaw, John Harlim, Senwei Liang
- **Copyright**: Copyright © 2026 Evan Habbershaw, John Harlim, Senwei Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02564 (`arXiv:2610.02564v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

- **Included**: All analytical definitions, matrix/RKHS optimality and spectral identities for Diffusion Maps Kernel Ridge Regression (DMKRR), rollout-aware intrinsic-dimension hyperparameter selection, the coupled ODE closure rollout error bound (`Theorem 2.1` / `thm1`) and its Grönwall-based proof, the Lorenz-63 and Kuramoto–Sivashinsky benchmark systems (with Heun, RK4, and ETDRK4 integrators, VPT metrics, cosine-annealing learning rate, and LSTM step complexity), the 1D BGK continuum moment-flux identities and macroscopic wave speeds, existence and uniqueness of Mieussens' conservative discrete Maxwellian, the intrinsic kinetic-upwind vs. macroscopic-Rusanov flux discrepancy, the second-order L-stable Pareschi–Russo IMEX-RK2 tableau, discrete conservation of the hybrid rollout, global PCA–KRR and translation-equivariant local KRR closures, periodic Gaussian thermal initial conditions, normalized discrete $L^2$ evaluation metrics, and concrete non-vacuity witnesses on genuine finite-dimensional Euclidean spaces and function/measure spaces.
- **Outside scope**: Empirical numerical training runs, hyperparameter sweeps, and reported Monte Carlo VPT/error statistics (Tables 1–7 and Figures 1–8 across Sections 3–5 and Appendices C–D) are not executed as floating-point simulations; instead, the exact mathematical objects, hyperparameter grids, and solver/metric properties governing those experiments are formalized.

## Section-to-Module Mapping

| Source section / appendix | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Sec. 2.1 (DMKRR) & App. A (Model selection) | [`KRRAndDM.lean`](Papers/arxiv_2610_02564/KRRAndDM.lean) | `concatState`, `gramMatrix`, `krrCoeffMatrix`, `krrPredictor`, `isLeast_krrRegObj`, `rkhs_krrEstimator_eq_gram_solve`, `rbfKernel`, `dmKernel`, `dmTransition`, spectral similarity and eigenvalues in $[0, 1]$ with top eigenvalue $1$, `modelSelSum`, `estIntrinsicDim`, `manifoldEpsInit`, `chaoticEpsInit`, `hyperparamWindow` |
| Sec. 2.2 & App. B (Closure rollout error bound) | [`ClosureErrorTheory.lean`](Papers/arxiv_2610_02564/ClosureErrorTheory.lean) | `localExactSol` (Picard–Banach flow and uniqueness), `hybridRollout`, `interp_perturbation_bound`, `localExactSol_sub_exact_le`, `oneStep_error_recurrence`, `closure_rollout_error_bound`, `closure_rollout_error_bound_with_init`, `closure_rollout_max_error_bound`, `closure_rollout_sSup_error_bound` |
| Sec. 2.2 & App. B (Closure rollout witness) | [`ClosureErrorWitness.lean`](Papers/arxiv_2610_02564/ClosureErrorWitness.lean) | `witnessF`, `witnessG`, `witnessXSol`, `witnessYSol`, `witnessI`, `witnessPhiX`, `witnessPhiTildeY`, `witness_closure_rollout_error_bound` |
| Sec. 3 (Lorenz-63 benchmark & metrics) | [`Lorenz63Benchmark.lean`](Papers/arxiv_2610_02564/Lorenz63Benchmark.lean) | `lorenz63Field`, `lorenz63Jacobian` (divergence $-41/3$), equilibria, Heun/RK4 couplings, `standardizedRMSE`, `validPredictionIndex`, `validPredictionTime`, `cosineAnnealingLR`, `lstmStepOps` |
| Sec. 4 & App. C (Kuramoto–Sivashinsky benchmark) | [`KuramotoSivashinskyBenchmark.lean`](Papers/arxiv_2610_02564/KuramotoSivashinskyBenchmark.lean) | `ksWaveNumber`, `ksLinearEigenval`, `ksConvNonlin`, `ksResolvedNonlin`, `ksUnresolvedClosure`, `ksComplexToRealEquiv`, `ksLinearMatrix`, `ksETDRK4Step`, `ksHyperparamGrid` |
| Sec. 5.1 & App. D.1 (1D BGK & Mieussens discrete Maxwellian) | [`KineticBGK.lean`](Papers/arxiv_2610_02564/KineticBGK.lean) | `stdGaussianKernel`, `isKineticKernel_stdGaussianKernel`, `contMaxwellian` moments and zero heat flux, `kineticMoments_bgkCollision_eq_zero`, `kineticMomentFlux_eq_macroFlux`, `macroFluxZeroJacobian`, `discreteMaxwellian`, `strictConvexOn_mieussensDualObj`, `mieussensDualHess_posDef`, `existsUnique_discreteMaxwellian_of_realizable`, `dotProduct_mieussensDualGrad_newtonDir_neg` |
| Sec. 5.1–5.4 & App. D.1–D.2 (FV solvers, IMEX-RK2, closures, metrics) | [`KineticFVAndClosure.lean`](Papers/arxiv_2610_02564/KineticFVAndClosure.lean) | `kinDistFlux`, `kinMomentInterfaceFlux`, `kinReconstructLeft`/`Right`, `macRusanovFlux`, `kinMomentInterfaceFlux_ne_macRusanovFlux`, `prImex2ImplicitTableau`, `imexRK2Tableau`, `kineticHybridRollout`, `sum_kineticHybridRollout_eq`, `globalPCAClosure`, `zerothOrderLocalClosure`, `firstOrderLocalClosure` (shift equivariance), `periodicDist`, `icTemperature`, `discreteL2Norm`, `fieldRelError`, `familyMacroError`, `validationObjective` |
| Public umbrella | [`Papers/arxiv_2610_02564.lean`](Papers/arxiv_2610_02564/) | Re-exports all seven modules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2610_02564
lake exe axioms --module Papers.arxiv_2610_02564.KRRAndDM
lake exe axioms --module Papers.arxiv_2610_02564.ClosureErrorTheory
lake exe axioms --module Papers.arxiv_2610_02564.ClosureErrorWitness
lake exe axioms --module Papers.arxiv_2610_02564.Lorenz63Benchmark
lake exe axioms --module Papers.arxiv_2610_02564.KuramotoSivashinskyBenchmark
lake exe axioms --module Papers.arxiv_2610_02564.KineticBGK
lake exe axioms --module Papers.arxiv_2610_02564.KineticFVAndClosure
```
