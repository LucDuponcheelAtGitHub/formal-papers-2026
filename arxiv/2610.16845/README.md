# Formalization of *Feature Normalization under Finite Training Budgets* (`arXiv:2610.16845v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Johan Larsson, *"Feature Normalization under Finite Training Budgets"* (`arXiv:2610.16845v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `TauCeti` measure-theoretic, probability-theoretic, and matrix carriers.

## Scope

All mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, certified fixed-point interval bounds, and proofs in the compiled source of `arXiv:2610.16845v1` are formalized inside `namespace Papers.arxiv_2610_16845` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Independent binary SGD model & oracle gaps**: Concrete probability-space realization (`exists_isFreshBinarySGD` via `Measure.infinitePi`), conditional rare-subgroup risk `rareSubgroupRisk` (`P[|{ω | JTest ω = 1}]`), variance decomposition, exact diagonal moment recurrences (`coord_second_moments_eq_momentPair`), deterministic oracle equivalence, Theorem 3.1 (`thm_conference_predictive`, `thm_conference_predictive_stable`), Corollary 2 (`cor_small_prevalence`, `cor_small_prevalence_stable`), all six Table 1 rows, point bounds at `(q, M) = (1/50, 102)`, and joint satisfiability (`exists_thm_conference_predictive_witness`).
- **Limiting oracle risk characterizations**: Uniform `O(b)` and `O(b log(1/b))` approximation rates (`eq:oracle-limit-errors`), Theorem 3.2 (`thm_oracle_limits`, `thm_oracle_limits_stable`, and deterministic/uniform forms), vanishing-rate and vanishing-time transient limits, and `τ = 0` counterexamples attaining `1/4` and `0`.
- **Variational optimal rates, crossings, and asymptotic regimes**: Dimensionless objectives `J_S`, `J_U`, monotone quotients `Q_S`, `Q_U`, Corollary 1 (`cor_oracle_allocation`), fixed-`r` common-signal boundary (`existsUnique_common_signal_boundary`), variational `sSup` characterizations, noise monotonicity/concavity/1-Lipschitz continuity, large-noise limits (`L_S - L_U → s/8`), two-crossing theorem (`exists_two_noise_crossings`), Table 2 regime verification (`ν ∈ {0, 0.1, 1, 100}`), budget monotonicity/continuity, small-budget `O(τ^2)` expansion (`α_S → v/(v+ν)`), large-budget log-asymptotics (`L_S / L_U → 4/5`), budget crossing (`exists_budget_crossing`), and boundary cases.
- **Multi-feature common block extension (Appendix D)**: Concrete `m`-common-feature probability-space model (`IsCommonBlockSGD`, `exists_isCommonBlockSGD`), exact moment reduction, Proposition 1 (`prop_increasing_common_dim`), `2 × 2` determinant transition, and stability threshold `α_stab` (`commonBlockStabRate`).
- **Least-squares paths & controlled-study bridge (Section 4, Appendices E.4 & F)**: 200-row least-squares dataset paths (`olsPath_unscaled_eq`, `olsPath_standardized_eq`, strict loss monotonicity, convergence, step-20 separation), homogeneous rank-1 nonexpansiveness (`rankOneStepMatrix_nonexpansive`), adaptation vs. calibration Jensen inequality, general-dimension `n` matrix recursion (`errorCovMatrix_succ`), rare-risk trace formula, empirical/theoretical selection gains, pooled intercept–rare cancellation (`pooledCancellationFraction_le_one`, `integral_add_sq_half_eq_cancellation`), paired 4-term gap accounting, and joint `n = 3` fitted-intercept binary model satisfiability (`exists_fittedInterceptBinaryModel`).

Numerical illustrations, plotting routines, and simulation scripts in the source paper that do not assert mathematical theorems are outside the scope of theorem formalization.

## Module Map

- [`Defs.lean`](Papers/arxiv_2610_16845/Defs.lean): Core `FeatureScaling`, `IsFreshBinarySGD`, SGD iterates, subgroup/population risks, mean-square stability threshold `α_stab` (`commonBlockStabRate`), deterministic recurrences, and limiting scalar objectives.
- [`StochasticDecomposition.lean`](Papers/arxiv_2610_16845/StochasticDecomposition.lean): Conditional test-subgroup laws, joint Bernoulli moments up to order 4, block-sigma measurability, `MemLp`, and coordinate risk decompositions.
- [`StochasticVariance.lean`](Papers/arxiv_2610_16845/StochasticVariance.lean): Mean error trajectory, feature-sampling/noise covariance recursions, step operator PSD bounds, and matched-rate comparison.
- [`StochasticMoments.lean`](Papers/arxiv_2610_16845/StochasticMoments.lean): `Measure.infinitePi` realization (`exists_isFreshBinarySGD`), rescaling invariance, and exact moment equivalence (`coord_second_moments_eq_momentPair`).
- [`FinitePrevalenceBounds.lean`](Papers/arxiv_2610_16845/FinitePrevalenceBounds.lean): Explicit finite-prevalence lower (`L_R`, `L_C`) and upper (`V_S`, `V_U`) trajectory bounds across all `α ≥ 0`, `k ≤ M`.
- [`FinitePrevalenceInterval.lean`](Papers/arxiv_2610_16845/FinitePrevalenceInterval.lean): Fixed-point `Int` interval arithmetic (`S = 10^16`), `exp(-x)` enclosure, and verified binary branch-and-bound checker (`verifyTree_sound`).
- [`FinitePrevalenceRareMVT.lean`](Papers/arxiv_2610_16845/FinitePrevalenceRareMVT.lean): Derivative enclosures and MVT box evaluator certifying `Δ_R(q, τ)`.
- [`FinitePrevalenceCert.lean`](Papers/arxiv_2610_16845/FinitePrevalenceCert.lean): Certified kernel-verified (`decide`) Table 1 rows, `(1/50, 102)` point bounds, and deterministic Theorem 3.1 / Corollary 2 bounds.
- [`FinitePrevalenceGaps.lean`](Papers/arxiv_2610_16845/FinitePrevalenceGaps.lean): Stochastic Theorem 3.1, Corollary 2, Table 1, and joint witness (`exists_thm_conference_predictive_witness`).
- [`LimitingApproximation.lean`](Papers/arxiv_2610_16845/LimitingApproximation.lean): Large-rate cutoffs and uniform `O(b)` standardized trajectory approximation (`eq:limit-s-uniform`).
- [`LimitingTransient.lean`](Papers/arxiv_2610_16845/LimitingTransient.lean): Unscaled uniform `O(b)` approximation (`eq:limit-u-uniform`), vanishing-rate limits, and vanishing-time limits.
- [`LimitingOracles.lean`](Papers/arxiv_2610_16845/LimitingOracles.lean): Limiting trajectory reductions (`eq:limit-trajectory-reduction`) and uniform rate/time-Lipschitz regularity.
- [`LimitingOracleLimits.lean`](Papers/arxiv_2610_16845/LimitingOracleLimits.lean): Full-domain lower/upper oracle bounds, Theorem 3.2 (`thm_oracle_limits`), uniform error rates, and `τ = 0` counterexamples.
- [`VariationalRates.lean`](Papers/arxiv_2610_16845/VariationalRates.lean): Dimensionless objectives `J_S`, `J_U`, monotone quotients `Q_S`, `Q_U`, and unique optimal learning rate classification.
- [`VariationalBoundaries.lean`](Papers/arxiv_2610_16845/VariationalBoundaries.lean): Signal-strength slope bounds, Corollary 1 (`cor_oracle_allocation`), common-signal boundary, and `sSup` characterizations.
- [`VariationalRegimes.lean`](Papers/arxiv_2610_16845/VariationalRegimes.lean): Noise regularity, large-noise limits, two-crossing theorem (`exists_two_noise_crossings`), and Table 2 verification.
- [`VariationalBudgetRegimes.lean`](Papers/arxiv_2610_16845/VariationalBudgetRegimes.lean): Budget regularity, small-budget `O(τ^2)` expansion, large-budget log-asymptotics, `4/5` ratio, budget crossing, and boundary cases.
- [`CommonBlockModel.lean`](Papers/arxiv_2610_16845/CommonBlockModel.lean): `m`-common-feature `IsCommonBlockSGD` setup, `Measure.infinitePi` realization, and deterministic recurrence.
- [`CommonBlockMoments.lean`](Papers/arxiv_2610_16845/CommonBlockMoments.lean): Measurability, `MemLp`, coordinatewise moment recurrence, and scalar moment reduction (`eq:common-block-moments`).
- [`CommonBlock.lean`](Papers/arxiv_2610_16845/CommonBlock.lean): Conditional rare-risk decomposition, Proposition 1 (`prop_increasing_common_dim`), stability determinant, and `α_stab`.
- [`SharedLeastSquaresPaths.lean`](Papers/arxiv_2610_16845/SharedLeastSquaresPaths.lean): Appendix E.4 200-row least-squares dataset, diagonal Gram matrix, trajectory formulas, convergence, and step-20 separation.
- [`ControlledBridge.lean`](Papers/arxiv_2610_16845/ControlledBridge.lean): Rank-1 SGD nonexpansiveness, 4-cell Lipschitz bound, Jensen adaptation inequality, and 4-cell rare excess risk decomposition.
- [`ControlledBridgeMatrix.lean`](Papers/arxiv_2610_16845/ControlledBridgeMatrix.lean): General-dimension `n` matrix recursion (`errorCovMatrix_succ`), rare-risk trace formula, and 4-cell discrete law specializations.
- [`ControlledBridgeGains.lean`](Papers/arxiv_2610_16845/ControlledBridgeGains.lean): Empirical/theoretical selection gains, intercept–rare cancellation (`pooledCancellationFraction`), paired 4-term gap accounting, and `n = 3` joint satisfiability.

## Formalization Notes

None.

All definitions, intermediate lemmas, propositions, theorems, corollaries, and proof arguments in the compiled source of Johan Larsson, *"Feature Normalization under Finite Training Budgets"* (`arXiv:2610.16845v1`) formalize verbatim without mathematical falsehood under their standing assumptions.

## Source & Attribution

- **Title**: *Feature Normalization under Finite Training Budgets*
- **Author(s)**: Johan Larsson
- **Copyright**: Copyright © 2026 Johan Larsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16845 (`arXiv:2610.16845v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
