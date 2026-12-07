# Improved Variance Estimation in Homoskedastic Nonparametric Random-Design Regression via a Two-Scale Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.08783v1` inside `namespace Papers.arxiv_2609_08783`, exported by [`Papers/arxiv-2609.08783.lean`](Papers/arxiv_2609_08783/).

## Source & Attribution

- **Title**: *Improved Variance Estimation in Homoskedastic Nonparametric Random-Design Regression via a Two-Scale Approach*
- **Author(s)**: Edgar Dobriban, Rajarshi Mukherjee, James M. Robins, Zixiao Wang
- **Copyright**: Copyright © 2026 Edgar Dobriban, Rajarshi Mukherjee, James M. Robins, Zixiao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08783 (`arXiv:2609.08783v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope and Results

All 22 leaf modules and the umbrella export [`Papers/arxiv-2609.08783.lean`](Papers/arxiv_2609_08783/) compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no axiomatized external theorems.

- **Formalized results**: All 15 active compiled mathematical claims (1 theorem, 4 propositions, 10 lemmas) in `m.tex` are proved under standard Lean axioms, together with all supporting constructions (isotropic Hölder balls, multivariate polynomial bases and Taylor remainders, equal-volume dyadic cube partitions, projection/residual Gram matrices, two-scale witness screening, unisolvent certificate boxes, second-moment and tilted Poissonized/de-Poissonized availability bounds, the ideal variational estimator, the feasible witness estimator, the all-pairs ridge-intercept extension, and the direct close-pair sharp minimax benchmark).
- **Conditional branch in Theorem 2.1 (`thm:main`)**: Part 1 (`main_feasible_rate`, `main_feasible_rate_sSup`) proves the low-regularity feasible rate $n^{-4(\beta_b+1)/(d+4)}$ unconditionally over $\Theta(\beta_b, \beta_g, d)$ for every $\beta_g > 0$. Part 2 (`main_sharp_piecewise`, `main_sharp_piecewise_sSup`) proves both regimes of the piecewise sharp estimator $\widehat\sigma_{n,\mathrm{sharp}}^2$: for $0 < \beta_g \leq \beta_g^\star$ it uses the unconditionally proved feasible witness bound, while for $\beta_g > \beta_g^\star$ it assumes an estimator satisfying the uniform integrated conditional bias and variance bounds of `(eq:hoif-uniform-moment-condition)` (the specialized higher-order influence function condition of Robins, Li, Tchetgen Tchetgen, and van der Vaart, 2008), faithfully matching `thm:main` (`m.tex:254–276, 1621–1661`), paired with the proved covariance specialization identity `hoif_covariance_specialization`.
- **Non-theorem source material**: Section 5 (`sec:numerical-rate`, `m.tex:724–1090`) describes numerical Monte Carlo experiments, hyperparameter tuning tables, and semi-synthetic benchmarks (containing no theorem/lemma claims), and `%`-commented draft fragments in `m.tex` are excluded from the compiled manuscript.

## Compiled Result Correspondence

| TeX Label | Kind | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| `thm:main`, `eq:sharp-smooth-piecewise` | Theorem | `main_feasible_rate`, `sharpVarEst`, `main_sharp_piecewise`, `main_sharp_piecewise_sSup`, `hoif_covariance_specialization` | `IdealAndFeasibleEstimators`, `ModelAndDesign` |
| `lem:existence_aqstar` | Lemma | `idealContrastVec`, `measurable_idealContrastVec`, `idealContrastVec_mem`, `idealContrastVec_eq_idealCellOptVal` | `BiasAndIdealExistence` |
| `lem:enough_good_Q` | Lemma | `goodWitnessCells_subset_idealGoodCells`, `enough_good_ideal_cells` | `IdealAndFeasibleEstimators` |
| `prop:ideal_est_lr` | Proposition | `idealVarEst`, `prop_ideal_est_lr`, `prop_ideal_est_lr_sSup` | `IdealAndFeasibleEstimators` |
| `prop:ideal_est_lr2` | Proposition | `feasibleVarEst`, `prop_ideal_est_lr2`, `prop_ideal_est_lr2_sSup` | `IdealAndFeasibleEstimators` |
| `lem:pe-bias bound` | Lemma | `projected_pair_bias_bound`, `feasibleCellContrastGlobal_bias_bound` | `ProjectedPairBias` |
| `lem:pe-availability` | Lemma | `availability_poisson_of_pos`, `availability_poisson` | `AvailabilityPoisson` |
| `lem:pe-availability-chebyshev` | Lemma | `fixed_sample_availability_bound`, `availability_chebyshev` | `AvailabilityFixedSample` |
| `lem:cell-average-risk` | Lemma | `cell_average_cond_mse_le` | `BiasAndIdealExistence` |
| `prop:stable-est-lr` | Proposition | `allPairs_generic_risk_bound`, `allPairs_optimal_rate`, `allPairs_optimal_rate_sSup` | `AllPairsExtension` |
| `lem:pe-weights-stability` | Lemma | `stableWeight_sum_eq_one`, `abs_stableWeight_le`, `sum_abs_stableWeight_le`, `allPairsUnclippedEst_eq_ridge_intercept` | `AllPairsWeights` |
| `lem:pe-conditional risk-new` | Lemma | `allPairs_condBias_le`, `allPairs_condVar_le`, `allPairs_condMSE_le`, `allPairsClipped_condMSE_le` | `AllPairsExtension` |
| `prop:raw-close-pair` | Proposition | `prop_raw_close_pair_sharp`, `prop_raw_close_pair_minimax`, `prop_raw_close_pair_opt_bw_necessary`, `prop_raw_close_pair` | `ClosePairLower`, `ClosePairMinimax` |
| `lem:direct-pair-geometry` | Lemma | `directPair_geometry` | `ClosePairGeometry` |
| `lem:clipped-average-variance-lower` | Lemma | `clipped_average_variance_lower` | `ClosePairBenchmark` |

## Module Architecture (`Papers/arxiv-2609.08783/`)

1. [`HolderClasses.lean`](Papers/arxiv_2609_08783/HolderClasses.lean): Isotropic Hölder spaces and balls `HolderBall s L U`, `unitCube`, `openUnitCube`, and smooth cutoff construction `exists_smooth_cutoff_linear_mem_holderBall`.
2. [`PolySpace.lean`](Papers/arxiv_2609_08783/PolySpace.lean): Degree-`≤ ℓ` multivariate polynomial submodule `polyDegLeSubmodule`, dimension `polyDim`, canonical basis `canonicalPolyBasis`, boundedness and Lipschitz estimates, and Zariski identity `eq_zero_of_mem_polyDegLeSubmodule_eq_zero_on_openUnitCube`.
3. [`TaylorCellBounds.lean`](Papers/arxiv_2609_08783/TaylorCellBounds.lean): High-order Taylor polynomial approximations `cellTaylorPoly_mem_polyDegLeSubmodule` and remainder/gradient estimates `cell_taylor_remainder_bounds` on Hölder balls.
4. [`ModelAndDesign.lean`](Papers/arxiv_2609_08783/ModelAndDesign.lean): Parameter space `InTheta`, moment predicate `ErrorMomentsAt`, sample law `jointSampleLaw`, conditional MSE Pythagoras decomposition `integral_sub_sq_eq_condExp_pythagoras`, clipping `clipInterval`, threshold `betaStar`, HOIF score specialization `hoif_covariance_specialization`, and joint non-vacuity witnesses `exists_mem_inTheta`, `exists_modelConstants_lowReg`, and `exists_modelConstants_highReg`.
5. [`ErrorMoments.lean`](Papers/arxiv_2609_08783/ErrorMoments.lean): Conditional error moment lemmas `ErrorMomentsAt.integrable_pow` and `ErrorMomentsAt.integral_sq_sub_sq_le`, exact quadratic form moments `integral_pi_quadForm_eq_trace` and variance upper bound `integral_pi_quadForm_centered_sq_le`, conditional affine quadratic MSE `integral_pi_affine_quadForm_mse_le`, and Gaussian fourth-moment identity `condMSE_quadraticForm_gaussian_eq`.
6. [`DyadicPartition.lean`](Papers/arxiv_2609_08783/DyadicPartition.lean): Bounded-aspect dyadic-split partition `cellCount`, `cellScale`, `CellIndex`, coordinate rescaling `cellMap`/`normCoord`, design cell probability bounds `designMeasure_cellSet_bounds`, and sample occupancies `cellIndices`/`cellOccupancy`.
7. [`ProjectionMatrices.lean`](Papers/arxiv_2609_08783/ProjectionMatrices.lean): Local design/Gram/projection matrices `designMatrix`, `gramMatrix`, `projMatrix`, `residMatrix`, Rayleigh bounds `minGramEig`/`scaledGramMinEig`, submatrix monotonicity, and measurability.
8. [`WitnessScreen.lean`](Papers/arxiv_2609_08783/WitnessScreen.lean): Lexicographically first eligible close pair `firstEligiblePair`, unit-norm projected witness contrast `feasibleContrastVec` / `feasibleCellContrastGlobal`, witness cell screen `isGoodWitnessCell` / `goodWitnessCells`, and measurability.
9. [`CertificateBoxes.lean`](Papers/arxiv_2609_08783/CertificateBoxes.lean): Unisolvent $q+2$-tuple certificate boxes `certBox0`, `certBox0Inner`, `certBox`, deterministic screen thresholds `certKappa`, `certV0`, `certH0`, and `certified_cell_isGoodWitnessCell`.
10. [`ProjectedPairBias.lean`](Papers/arxiv_2609_08783/ProjectedPairBias.lean): Worst-case cell bias functional `worstCaseCellBias`, feasibility compactness `isCompact_idealCellFeasibleSet`, and deterministic bias bounds `projected_pair_bias_bound` and `feasibleCellContrastGlobal_bias_bound` (`lem:pe-bias bound`).
11. [`BiasAndIdealExistence.lean`](Papers/arxiv_2609_08783/BiasAndIdealExistence.lean): Measurable attainment of the ideal cell variational problem `idealContrastVec` (`lem:existence_aqstar`), ideal good cells `idealGoodCells`, and conditional cell-average MSE bound `cell_average_cond_mse_le` (`lem:cell-average-risk`).
12. [`AvailabilityFixedSample.lean`](Papers/arxiv_2609_08783/AvailabilityFixedSample.lean): Second-moment / symmetry-broken certificate availability bound `fixed_sample_availability_bound` and `availability_chebyshev` (`lem:pe-availability-chebyshev`).
13. [`TiltedDePoissonization.lean`](Papers/arxiv_2609_08783/TiltedDePoissonization.lean): Stirling-type Poisson and binomial anti-concentration bounds, universal tilted `finitePoissonLaw` de-Poissonization `poisson_tilted_depoissonization`, and cellwise design de-Poissonization `designPiMeasure_cellSet_tilted_depoissonization`.
14. [`AvailabilityPoisson.lean`](Papers/arxiv_2609_08783/AvailabilityPoisson.lean): Disjoint certificate grid boxes and exponential-tail fixed-sample availability `availability_poisson_of_pos` / `availability_poisson` (`lem:pe-availability`).
15. [`IdealAndFeasibleEstimators.lean`](Papers/arxiv_2609_08783/IdealAndFeasibleEstimators.lean): Optimal bandwidth scaling `lr_bandwidth_balance`, witness-to-ideal inclusion `goodWitnessCells_subset_idealGoodCells` and `enough_good_ideal_cells` (`lem:enough_good_Q`), ideal estimator `idealVarEst` (`prop:ideal_est_lr`), feasible witness estimator `feasibleVarEst` (`prop:ideal_est_lr2`), and main theorem `main_feasible_rate`, `sharpVarEst`, and `main_sharp_piecewise` (`thm:main`).
16. [`AllPairsWeights.lean`](Papers/arxiv_2609_08783/AllPairsWeights.lean): All-pairs retained set `stableRetainedPairs`, ridge-intercept weights `stableWeight` and stability bounds (`lem:pe-weights-stability`), ridge objective equivalence `allPairsUnclippedEst_eq_ridge_intercept`, and estimators `allPairsUnclippedEst`/`allPairsClippedEst`.
17. [`AllPairsExtension.lean`](Papers/arxiv_2609_08783/AllPairsExtension.lean): Conditional risk analysis `allPairs_condBias_le`, `allPairs_condVar_le`, `allPairs_condMSE_le` (`lem:pe-conditional risk-new`), generic exponential-tail risk `allPairs_generic_risk_bound`, and optimal rate `allPairs_optimal_rate` (`prop:stable-est-lr`).
18. [`ClosePairEstimators.lean`](Papers/arxiv_2609_08783/ClosePairEstimators.lean): Direct consecutive close-pair estimator `directClosePairs`, `directPairUnclippedEst`, `directPairClippedEst`, quadratic representation, and conditional expectation.
19. [`ClosePairGeometry.lean`](Papers/arxiv_2609_08783/ClosePairGeometry.lean): Uniform design measure `isProbabilityMeasure_designUnif` and exponential-tail count and directional spread bounds `directPair_geometry` (`lem:direct-pair-geometry`).
20. [`ClosePairBenchmark.lean`](Papers/arxiv_2609_08783/ClosePairBenchmark.lean): Clipped-average variance-order risk lower bound `clipped_average_variance_lower` (`lem:clipped-average-variance-lower`), close-pair availability, and upper risk bound `directPair_risk_upper`.
21. [`ClosePairLower.lean`](Papers/arxiv_2609_08783/ClosePairLower.lean): Three-point error law variance lower bound `directPair_variance_lower`, cutoff affine bias/variance witnesses `directPair_affine_bias_variance_bounds`, and two-sided generic rate `prop_raw_close_pair_sharp` (`prop:raw-close-pair`).
22. [`ClosePairMinimax.lean`](Papers/arxiv_2609_08783/ClosePairMinimax.lean): Saturation rate $n^{-8/(d+4)}$ (`prop_raw_close_pair_minimax`), optimal bandwidth necessity (`prop_raw_close_pair_opt_bw_necessary`), unified Proposition B.4 (`prop_raw_close_pair`), and joint headline non-vacuity witness `headline_theorems_nonvacuous`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_08783'
```
