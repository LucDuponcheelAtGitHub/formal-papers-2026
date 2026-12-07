# Koopman Observers for Diffusion Acceleration: Correcting Feature Forecasts with Shallow Measurements (`arXiv:2610.10366v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, observer recursion, error propagation identities, refresh-schedule properties, and one-step variance reduction theorem (Proposition 1) from Hanru Bai, Yuanchao Xu, and Fengyi Li, *Koopman Observers for Diffusion Acceleration: Correcting Feature Forecasts with Shallow Measurements* (`arXiv:2610.10366v1`).

## Source & Attribution

- **Title**: *Koopman Observers for Diffusion Acceleration: Correcting Feature Forecasts with Shallow Measurements*
- **Author(s)**: Hanru Bai, Yuanchao Xu, Fengyi Li
- **Copyright**: Copyright © 2026 Hanru Bai, Yuanchao Xu, Fengyi Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10366 (`arXiv:2610.10366v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, algebraic identities, refresh-schedule counts, and Proposition 1 are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2610_10366`.

- **Formalized**:
  - Deterministic diffusion sampling, shallow/deep denoiser decomposition, causal feature estimation, linearity of the time-dependent Koopman operator, finite-dimensional affine Koopman approximation residuals, the 50-step DDIM grid, uint8 quantization, and paired feature MSE (Section 3, Appendices B, C, F).
  - Normalized joint shallow–deep increment observables, selector matrices `J` and `H`, offline EDMD operator and residual-gain ridge regression objectives (with exact excess-objective trace identity and global optimality), the prediction–correction Koopman observer update, exact shallow assimilation `H v̂_k = y_k`, the fused affine form, refresh schedule step counts `(28, 22)`, `(23, 27)`, `(20, 30)` for `s ∈ {2, 3, 4}`, and the online computational cost model (Sections 4.1–4.4, Appendix C).
  - Closed-loop joint increment estimation error identity, vanishing of the shallow estimation error, the block-partitioned Luenberger observer deep-error recursion and its block-diagonal specialization, multi-step unrolled episode error recursion, and telescoping deep-feature reconstruction error accumulation over an episode (Section 4.5, Appendix A).
  - Proposition 1: one-step ridge mean squared error reduction identity and nonnegativity (`γ ≥ 0`), global mean squared error optimality over all linear gains when `γ = 0`, the Schur complement second-moment identity, positive semidefiniteness of the Schur complement, `[0, 1]` bounds on the linearly predictable residual fraction, and a concrete two-state non-vacuity witness (Section 4.5, Appendix A).
- **Outside scope**: Empirical GPU experiments, neural-network checkpoint training/inference benchmarks, FID/KID measurements, and bootstrap evaluations on CIFAR-10 and ImageNet-10 (Section 5, Appendices B–G).

## Module Overview

| Module | Source Correspondence (`arXiv:2610.10366v1`) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.10366.lean` | Root export | Exports all formalization modules for `arXiv:2610.10366v1`. |
| `Papers/arxiv-2610.10366/SamplingAndKoopman.lean` | Section 3 (`\eqref{eq:full_sampling}`–`\eqref{eq:finite_koopman}`), Appendices B, C, F | `fullTrajectory`, `DenoiserDecomposition`, `causalFeatureEstimate`, `acceleratedTrajectory`, `koopmanOperatorLinearMap`, `koopmanResidual`, `ddimTimeGrid`, `quantizeUint8`, `pairedFeatureMSE`. |
| `Papers/arxiv-2610.10366/JointObservablesAndObserver.lean` | Sections 4.1–4.4 (`\eqref{eq:joint_increments}`–`\eqref{eq:observer_cost}`), Appendix C | `normalizedIncrement`, `deepSelector`, `shallowSelector`, `operatorRidgeObjective`, `gainRidgeObjective`, `gainRidgeObjective_sub_eq_trace`, `observerCorrectedState`, `shallowSelector_mulVec_observerCorrectedState`, `observerCorrectedState_eq_fused`, `full_partial_counts_s2`/`s3`/`s4`, `exists_initPair_before_partial`. |
| `Papers/arxiv-2610.10366/ErrorPropagation.lean` | Section 4.5 (`\eqref{eq:observer_error_identity}`, `\eqref{eq:deep_error_recursion}`, `\eqref{eq:deep_feature_accumulation}`), Appendix A | `observer_error_identity`, `shallow_error_eq_zero`, `observer_deep_error_recursion`, `observer_deep_error_recursion_of_blockDiag`, `unrolled_deep_error_eq`, `deep_feature_error_accumulation`, `deep_feature_error_accumulation_of_orthonormal_basis`. |
| `Papers/arxiv-2610.10366/OneStepVarianceReduction.lean` | Section 4.5, Proposition 1 (`\label{prop:onestep}`), Appendix A (`\label{app:proof}`) | `SecondMomentIntegrable`, `secondMomentCross`, `secondMoment`, `expectedSqNorm`, `prop_onestep_ridge_reduction_eq`, `prop_onestep_ridge_reduction_nonneg`, `prop_onestep_ols_excess_risk`, `prop_onestep_ols_le`, `prop_onestep_schur_complement`, `schur_complement_posSemidef_and_predictable_fraction`, `predictable_fraction_mem_Icc`, `intended_domain_nonvacuity_example`. |
