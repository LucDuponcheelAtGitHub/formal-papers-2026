# Liquid Random Feature Methods for Time-Dependent Partial Differential Equations (`arXiv:2606.15571v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions, theorems,
and closed-form analytical PDE reference solutions in Jiale Linghu and Yangshuai Wang, *Liquid
Random Feature Methods for Time-Dependent Partial Differential Equations* (`arXiv:2606.15571v1`).

## Formalization Notes

Source paper: Jiale Linghu and Yangshuai Wang, *Liquid Random Feature Methods for Time-Dependent
Partial Differential Equations*, `arXiv:2606.15571v1` (2026).

None.

## Source & Attribution

- **Title**: *Liquid Random Feature Methods for Time-Dependent Partial Differential Equations*
- **Author(s)**: Jiale Linghu, Yangshuai Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.15571 (`arXiv:2606.15571v1`); arXiv physics.comp-ph (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2606_15571` and depend only on **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero open-conjecture hypotheses.

- **Formalized mathematical content**:
  - Section 3 (`03_method.tex`): shared closed-form liquid primitive (`LiquidParam`, `eta0`,
    `etaDeriv`, `liquidFeature`), scalar frozen liquid ODE initial-value problem and uniqueness
    (`hasDerivAt_liquidFeature_time`, `eq_liquidFeature_of_ode`), steady-state and removable-limit
    representations (`liquidFeature_eq_steadyState`, `liquidFeature_eq_of_rate_zero`,
    `tendsto_liquidFeature_atTop`), finite-window rate and exponential bounds, closed-form first
    and second spatial derivatives (`partialX_liquidFeature`, `partialXX_liquidFeature`), canonical
    Euclidean gradient and Laplacian Leibniz formulas (`gradient_localTrialFun`,
    `laplacian_localTrialFun`), smooth $C^\infty$ compact-support tensor-product partition of unity
    (`pouBump1D`, `rawPatchBump`, `pouWeight`, `pouPartitionOfUnity`) with exterior block sparsity
    (`localTrialFun_derivs_zero_outside_closedPatchBox`), weighted collocation least-squares
    mean-squared block balancing and readout existence (`weightedStackedResidualSq_eq_mean_sq_sum`,
    `exists_isLeastSquaresReadout`), Picard-linearized residual expansion
    (`picardStepResidual_eq_affine`), and multi-block space-time marching trace continuity
    (`continuousOn_blockMarchConcat`, `continuousAt_blockMarchConcat_interface`).
  - Section 4 & Appendix A (`04_theory.tex`, `08_appendix.tex`): Assumption 1
    (`AdmissibleLRFMSetting`), Lemma 1 temporal exponential span density via the entire Laplace dual
    functional and analytic identity principle (`analyticOnNhd_laplaceDualEntire`,
    `dense_temporal_exp_span`, `dense_invTau_exp_span`), compact $\tanh$ ridge approximation and
    affine chart invariance (`exists_tanh_ridge_approx_compact`, `exists_affineEquiv_inner_add_eq`),
    Theorem 1 supremum-norm and $L^p(Q, \mu)$ ($1 \le p < \infty$) universal trial-space density
    (`dense_globalTrialSpace`, `dense_localTrialSpace`, `lrfm_universal_density`), the infinite
    i.i.d. Borel–Cantelli almost-sure trial-space density consequence
    (`ae_dense_iidGlobalTrialSpace`, `ae_dense_iidLocalTrialSpace`), a concrete 2D $2 \times 2$
    smooth-PoU setting (`unitSquare2x2Setting`, `unitSquare2x2_universal_density`), and
    Proposition 1 finite-feature temporal rank, unique multi-rate representation, and sharp
    single-rate $\ell^2$ orthogonal-projection positivity (`rank_temporalFeatureMatrix`,
    `linearIndependent_cols_temporalFeatureMatrix`, `scale_identifiability`,
    `singleRateError_pos_of_two_active_modes`).
  - Section 5 & Appendix B (`05_experiments.tex`, `08_appendix.tex`): three-decade temporal
    benchmark separation (`mms_three_scale_identifiability`) and exact verification of all
    closed-form analytical PDE reference solutions: 1D and 2D Heat (`heat1DExact_pde`,
    `heat2DExact_pde`, `heat2DExact_laplacian_pde`), 1D Korteweg–de Vries single soliton
    (`kdvSolitonExact_pde`, `kdvSolitonExact_benchmark`), 1D focusing cubic Nonlinear Schrödinger
    bright soliton (`nlsSoliton_pde`, `nlsSoliton_benchmark`), and 1D and 3D prescribed multi-scale
    forced heat (`mms1DExact_pde`, `mms3DExact_pde`, `mms3DExact_laplacian_pde`,
    `mms3DExact_periodic`).
- **Empirical boundary**: Five-seed floating-point error tables, singular-value condition-number
  sweeps, numerical Fourier pseudospectral and quadrature reference runs (Allen–Cahn and Burgers),
  and CPU wall-clock timing measurements in Section 5 and Appendix B are empirical computational
  benchmarks rather than mathematical theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_15571/Defs.lean` | `LiquidParam`, `PatchGeom`, `eta0`, `etaDeriv`, `liquidFeature`, `separableSlice`, local/global/complex readouts, `globalTrialSpace`, `localTrialSpace`, `AdmissibleLRFMSetting` |
| `Papers/arxiv_2606_15571/DerivativesAndPoU.lean` | Frozen liquid ODE IVP & uniqueness, steady-state & removable limits, window bounds, closed-form spatial derivatives, Euclidean `∇`/`Δ` PoU Leibniz rules, smooth `expNegInvGlue` PoU, `admissibleSettingOfSmoothPoU` |
| `Papers/arxiv_2606_15571/SolverAndMarching.lean` | Collocation matrices, row-weighted least-squares block balancing & minimizer existence, Picard residual expansion, multi-block time marching continuity |
| `Papers/arxiv_2606_15571/TemporalAndRidgeDensity.lean` | Entire Laplace dual functional, Lemma 1 temporal exponential density, $\tau$-slice corollary, compact $\tanh$ ridge density, affine chart invariance |
| `Papers/arxiv_2606_15571/Density.lean` | Parameter continuity away from $\tau = 0$, Stone–Weierstrass product-slice approximation, Theorem 1 deterministic universal density in $C(Q, \mathbb{R})$ and $L^p(Q, \mu)$ |
| `Papers/arxiv_2606_15571/RandomAndWitness.lean` | Infinite i.i.d. Borel–Cantelli almost-sure trial-space density (`ae_dense_iidGlobalTrialSpace`, `ae_dense_iidLocalTrialSpace`) and 2D $2 \times 2$ smooth-PoU witness `unitSquare2x2Setting` |
| `Papers/arxiv_2606_15571/TemporalRank.lean` | Chebyshev-system zero bound, Proposition 1 full column rank $\mathrm{rank}(V) = J$, unique representation, single-rate $\ell^2$ projection & positivity, 3-scale benchmark separation |
| `Papers/arxiv_2606_15571/VerificationSolutions.lean` | Closed-form PDE verification solutions: 1D/2D Heat (`Δ`), 1D KdV single soliton, 1D focusing NLS bright soliton, and 1D/3D prescribed multi-scale forced heat (`Δ` & periodic matching) |
| `Papers/arxiv_2606_15571.lean` | Top-level umbrella re-exporting all modules |
